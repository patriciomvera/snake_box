import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1bc3582f) (leaf 0x13b846))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xba56d236)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2023fc778df)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x12c8a8)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1da394668ad)) (.fork (leaf 0xf61cc2d83b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xd9dac248)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xee19c2b847)) (.fork (leaf 0x16a2b4528a3) (leaf 0x185703604))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x10d613424)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1f23a473869)) (.fork (leaf 0x1ea1d439865) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xca58d240)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x18620c21803)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x101dfc260)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x13e2444788b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1288a0)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ba354668c5)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x117e2826c)) (leaf 0x2023846f8dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 23 3 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 29 5 (by decide))⟩,(up h 112 [111, 110, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1de39c53867)) (.fork (leaf 0xee1cc31853) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xc357f23c)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x5b036)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xfb5ef25c)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ee3d479873)) (.fork (leaf 0x1922a444809) (leaf 0x146685508))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdfdb836e)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba3544e895)) (.fork (leaf 0x15229c52889) (leaf 0x2bf))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x13583a)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x106a0b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xd613425843) (leaf 0xd259d338)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x14227c4c821) (leaf 0x152874))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1328b4)) (leaf 0x1be35c63897)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x13a2644a893) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xeb5cf252)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xb255d2b8)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11fe38270)) (leaf 0x1e63ac738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 5 4 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(prev h 0 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 31 7 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ee3a473867)) (.fork (leaf 0x108a0f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xbf57723a)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x85)) (.fork (leaf 0x1722844c889) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xf75e725a)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1121ef)) (.fork (leaf 0x14624c41803) (leaf 0x144681286))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xdcdb2362)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xf61cc35863)) (.fork (leaf 0x1ca2d452825) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xea19422825) (leaf 0x110619268)) (leaf 0x3e86f0dc1b63484d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da3ac658ab)) (.fork (leaf 0xee1cc33857) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd214424809) (leaf 0xce595242)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1318b2)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16224447889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xe7dc8250)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1d239c728e3)) (leaf 0x17a2c4568a5)) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x11be3026e)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 20 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 27 4 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 30 6 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xc6d8623e)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x610a212422843084)) (.fork (leaf 0x1be2844f88f) (leaf 0x168eca592))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xfedf625e)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x10611b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19a2744688b) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xe2dbe24e)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee39c5b8a7)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x114e22442)) (leaf 0x1fa3746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13de74282))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd5da4346)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822844e821) (leaf 0x154878))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x10ae0e264)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x12b826)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xb6565234)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x13a844)) (leaf 0x1ea3b472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 6 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 2 (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 14 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 28 6 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 10 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xbd5732e4)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x2023fc60881)) (.fork (leaf 0x1422644b889) (leaf 0x14b866))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xf55e3258)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xdbdb035e)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x20238440861)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x10e615428)) (leaf 0x1b634c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f23a4728a9)) (.fork (leaf 0xf21dc33837) (leaf 0x13766727e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x121812)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x19222424809)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x102dfe3fa)) (leaf 0x1ea3746a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x11318f) (leaf 0x1468dc))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xe6dc6250)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ba36c6a8d3)) (leaf 0x17a2b4558a5)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x1378be)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 19 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(prev h 26 7 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 23 5 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1e61cc31853) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xca13422843) (leaf 0xc4d82302)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x72064)) (.fork (leaf 0x17e2844f897) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xfc5f13e0)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x148689510))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xe0dba372)) (leaf 0x1141bf))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ee35c5b897)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x113e2043e)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1021e42c839) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xd45a1246)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xde19c17827)) (.fork (leaf 0x1822844e899) (leaf 0x153876))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x109e0c264)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1aa2d44a893) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xed5d3254)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xb4561234)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x121e3c272)) (leaf 0x1e63ac718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 13 7 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 25 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 32 4 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xee1d439853) (leaf 0x12d653278))) (.fork (.fork (leaf 0x9611421803) (leaf 0xc157b2f4)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x4f01e)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf95eb25a)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x2023c4778b1)) (.fork (leaf 0x15224444809) (leaf 0x145683504))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdedb624c)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x2b7))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11161b268)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1d638c658ab)) (.fork (leaf 0xfe1dc2b837) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x122894)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xbe15c0f817)) (.fork (leaf 0x1c22844f89d) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xe619431843) (leaf 0x106605262)) (leaf 0x1be3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16228448889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xe95cb252)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ee3cc738e3)) (leaf 0x1da2f45688d)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x11de34270)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 20 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 27 6 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 24 5 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 31 3 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d239c72869)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13466127c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc8589310)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xffdf83ee)) (leaf 0x1b235469895)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x19a2b44888d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xe3dc037e)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x17a2ec5a8b3)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1368bc)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1da3ac668ad)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd7da8248)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x20230440841)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15587a))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x10c611266)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16e27c4c897) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xf15db256)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xb8569236)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x125643484)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 22 6 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 14 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(prev h 33 4 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xfe1bc3382f) (leaf 0x128649276))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xbc5712e0)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xf45e1258)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1da3945686d)) (.fork (leaf 0x102a03) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xdb5af24a)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1568fc))) (.fork (.fork (leaf 0xd219422825) (leaf 0x10de14426)) (leaf 0x1ba36c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1d239c54869)) (.fork (leaf 0xf21dc39837) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb212423809) (leaf 0xcb58f240)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1322240c809)) (.fork (leaf 0x1be27c4781f) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1025fd3f8)) (leaf 0x1ea3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x14d693524))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xe65c5250)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ee39c6b8c7)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x118e2a26c)) (leaf 0x2023846e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 19 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 26 6 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 23 4 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 29 7 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1e61ec39863) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc3d802fe)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x6604c)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xfbdf025c)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x19623445883) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe05b9370)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x17e2dc4f897)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x11361f26a)) (leaf 0x1ba36c6a85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1021e43a859) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x123816)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x14227c1081f)) (.fork (leaf 0x1c22844f891) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x10960b264)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16a2744a893) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x12a8a4)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb355f2bc)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x1398c2)) (leaf 0x1d639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 5 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 28 3 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 25 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d239c63867)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xc05792f0)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x87)) (.fork (leaf 0x1b22e44c889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xf85e925a)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1161ef)) (.fork (leaf 0x18628c41803) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12681c)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x2023e440879)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x2b3))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x110e1a268)) (leaf 0x3e86f0dc1b63486505a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1de3ac658ab)) (.fork (leaf 0xee1cc2b837) (leaf 0x140850))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xcf597242)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x13a2540e815)) (.fork (leaf 0x14227c4e891) (leaf 0x151872))) (.fork (.fork (leaf 0xd619431823) (leaf 0x105e04262)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ea3545a875)) (.fork (leaf 0x16224446889) (leaf 0x1478de))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x129822)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1ea3cc728e3)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x138840)) (leaf 0x1e63ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 27 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 24 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d239c728c9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xc758730c)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x640a813024043084)) (.fork (leaf 0x17e2844f81f) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xff5f725e)) (leaf 0x1b2354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15a2744888d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xe35bf24e)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1da3ac568ab)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x115623444)) (leaf 0x1c237c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1da3ac728ad)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x124818)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1722dc1c837)) (.fork (leaf 0x340380600a113826048020) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x10c163) (leaf 0x133836)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x2023e47a8d9)) (.fork (leaf 0x13e2644b893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xf05d9256)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x11b806)) (leaf 0x10e1b1)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x124e42274)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 6 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 22 5 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 14 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 28 7 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(bitC h 48 0 5 (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 2 0 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 33 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x11d80a)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x2023c460881)) (.fork (leaf 0x1722644a889) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x12d82a)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1de3ac7386f)) (.fork (leaf 0x14622c41803) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xdc5b1360)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xea1cc32863)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1348b8)) (leaf 0x3e86e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d239454869)) (.fork (leaf 0xfe1dc39857) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xd212422809) (leaf 0xcd593242)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x13a2340e80d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1508f0))) (.fork (.fork (leaf 0xce19431823) (leaf 0x103e003fe)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x12223c46889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xe75c7250)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1be36c6b8d3)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x11ae2e26e)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 23 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 30 4 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1e61cc29833) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x11f88e)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x79072)) (.fork (leaf 0x14227c4b81f) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x12f8ae)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15a2444688b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12789e)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1da394568a5)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x114621440)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e23b4758cd)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1418d2))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xd55a3246)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1822844e891) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x10a60d264)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1aa2744c895) (leaf 0x1498e2))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xee5d53a8)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xb5563234)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x122e3e272)) (leaf 0x1e63ac71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 10 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 17 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 32 6 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1de39c638a7)) (.fork (leaf 0xea1cc29833) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x11e88c)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x5702e)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x12e8ac)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15226444809) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xdf5b736c)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1da3345688d)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x2bb))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x111e1c268)) (leaf 0x1c23746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xd159b244)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xee15c1b817)) (.fork (leaf 0x1822844f899) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x107607262)) (leaf 0x1be3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1a625c49883) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xea5cd252)) (leaf 0x1151c7))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xb155b2b4)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x11ee36270)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 27 7 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 24 7 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 16 5 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(prev h 0 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 31 5 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e23a473869)) (.fork (leaf 0xf21d439865) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x120890)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x12620c09803)) (.fork (leaf 0x1be2fc4f897) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x130830)) (leaf 0x1aa34c62895)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15a2744680d) (leaf 0x14c691520))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe45c1380)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x17e2ec5b8b3)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11762726c)) (leaf 0x1fe37c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e23b4728ad)) (.fork (leaf 0xf61cc3585b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd8daa248)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xbe15c27847)) (.fork (leaf 0x16a2a4528a3) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x10ce12422)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xf25dd256)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xb956b236)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x126645274)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 29 4 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 18 7 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 33 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d239c718a7)) (.fork (leaf 0xde1ac2782f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xbbd702de)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xf3de0258)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1da3946686d)) (.fork (leaf 0xf61ac2d83b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xde14427847) (leaf 0x12589a)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xa213c2684b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15687c))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x10de14266)) (leaf 0x1be3746d8cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d239c64869)) (.fork (leaf 0xf21dc39857) (leaf 0x13666527e))) (.fork (.fork (leaf 0xa212423809) (leaf 0xcad8e240)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x12222408809)) (.fork (leaf 0x17e27c4781f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1025fd260)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xe5dc4250)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ea3946a8c5)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x11862926c)) (leaf 0x2023846f8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 26 6 (by decide))⟩,(up h 109 [110, 111, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 23 4 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 29 6 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1e61dc39863) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xc357f2fc)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x5d03a)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xfb5ef3dc)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ea3cc69873)) (.fork (leaf 0x11e23445883) (leaf 0x144858))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe05b924c)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea3545a895)) (.fork (leaf 0x1622a453889) (leaf 0x63e))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x1358ba)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1021e43a869) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xd2d9e33a)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1422741081d)) (.fork (leaf 0x1822844f891) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x108e0a264)) (leaf 0x1ee37c6b897)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1aa2644a893) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x12a824)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xb2d5e2ba)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x139842)) (leaf 0x1d639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 5 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(finish h)⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 25 3 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 0 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d239c638a7)) (.fork (leaf 0x1021c434831) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xbfd782ee)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x7)) (.fork (leaf 0x1b22844c889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xf7de825a)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x114a27)) (.fork (leaf 0x18624c41803) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xdd5b324a)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x2023c440871)) (.fork (leaf 0x16e2a4538a3) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x110619430)) (leaf 0x3786e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1de3ac718cb)) (.fork (leaf 0xee1cc33837) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd216424809) (leaf 0xced96242)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xde13c1780f)) (.fork (leaf 0x14227c4e899) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xd619431843) (leaf 0x105603262)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ea3945a875)) (.fork (leaf 0x14224446889) (leaf 0x14785e))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xe7dc838e)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1da3ac728e3)) (leaf 0x17a2c45688d)) (.fork (.fork (leaf 0x107169) (leaf 0x11c63126e)) (leaf 0x1ce39471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 20 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 27 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 24 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨⟨(bitC h 51 0 3 (by decide)),(inc h 30 7 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xc758723e)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x2402803004003004)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xfedf63ea)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19a2b44688b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xe2dbe37a)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x17a2ec568ab)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11562326a)) (leaf 0x1c237c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1da3ac728cd)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xd65a5348)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xf61cc1d833)) (.fork (leaf 0x1c22844e821) (leaf 0x1548f8))) (.fork (.fork (leaf 0x103163) (leaf 0x10ae0e41a)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x112a23)) (.fork (leaf 0x1aa2d44a815) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x12b8a6)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xb6d66234)) (leaf 0x3603c0600b115c2a048030)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x13a8c4)) (leaf 0x1da39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 6 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 14 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 28 7 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 10 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(bitC h 48 0 1 (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 1 7 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1de3a473867)) (.fork (leaf 0x1de1bc3382f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xbdd742e6)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x2023f460881)) (.fork (leaf 0x1422644a889) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xf5de4258)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x12622c41803) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xdc5b124a)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xd219c32863)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15787e))) (.fork (.fork (leaf 0xea1b432825) (leaf 0x134838)) (leaf 0x3e86f0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d239464869)) (.fork (leaf 0xf21dc2b837) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xb212422809) (leaf 0x121892)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xba1340e80d)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x150870))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1035ff3fc)) (leaf 0x1ba35462895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x11518f) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xe6dc638a)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ea3cc6a8d3)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x11a62d26e)) (leaf 0x1d639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 23 6 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 15 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 30 3 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1e61cc31833) (leaf 0x13e84c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x11f80e)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x73066)) (.fork (leaf 0x1be2844f897) (leaf 0x14d86a))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xfcdf225c)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x13a2444688b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x12781e)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x17a2d4568a5)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11462126a)) (leaf 0x1fa3746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e23b4758e5)) (.fork (leaf 0xfa1ec3986b) (leaf 0x141852))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xd4da2246)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0xee19c1b827)) (.fork (leaf 0x1c22844e899) (leaf 0x1538f6))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x109e0c416)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16a2744c895) (leaf 0x149862))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xeddd4254)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xb4d62234)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x12263d272)) (leaf 0x1e63ac718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 10 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 25 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 17 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 32 5 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12de54278))) (.fork (.fork (leaf 0xa611421803) (leaf 0x11e80c)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x5602c)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x12e82c)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x2023c4748d1)) (.fork (leaf 0x19224444809) (leaf 0x145e84286))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdf5b724c)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ce2dc53827) (leaf 0x2b9))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11161b434)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d638c6586b)) (.fork (leaf 0xee19c2b837) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd0d9a244)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x13e25c0f817)) (.fork (leaf 0x14227c4e821) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xe619431823) (leaf 0x106e06262)) (leaf 0x1be3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1a22c448889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe9dcc252)) (leaf 0x38c3986b0ce19031c43046))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xb0d5a2b2)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x11e635270)) (leaf 0x1d639471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 27 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 24 6 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 16 4 (by decide))⟩,(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(prev h 0 2 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 31 4 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x120810)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x11620c05803)) (.fork (leaf 0x1be27c4b88f) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1005f93f0)) (leaf 0x1ea354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xe45c124e)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ea3cc5a8b3)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x116e2626c)) (leaf 0x1fe37c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1da3ac6686d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x142854))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd85a9248)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xda19426845)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1558fa))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x10ce12266)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x10ea1b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xf1ddc256)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xb8d6a236)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x125e44274)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 22 7 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 14 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 29 3 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 33 5 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1de3a4738c7)) (.fork (leaf 0xde19c2782f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xbcd722e2)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16e27c4b817) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xf4de2258)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x104a07) (leaf 0x14267d284))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xdbdb024a)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xf61cc2d853)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x10e615266)) (leaf 0x1be36c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f23a4728c9)) (.fork (leaf 0xf21dc33857) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xd212423809) (leaf 0xcbd9031e)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x15222414809)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x102dfe260)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x10d18f) (leaf 0x14685c))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xe65c5388)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ba36c668cb)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x13783e)) (leaf 0x2023846c8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 19 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 26 7 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 23 5 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1e61ec39853) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xc4581300)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x6704e)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xfbdf03de)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e638c69873)) (.fork (leaf 0x19623c45883) (leaf 0x148689288))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe0dba24c)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1be35c4f897)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x113e2026a)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1021e434839) (leaf 0x13be70280))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x123896)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x7e0dc17827)) (.fork (leaf 0x14227c48821) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x10960b414)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1aa2744a893) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xecdd2254)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x11a804)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x12163b272)) (leaf 0x1d639c71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 5 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 13 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 25 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 32 3 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ee3bc738c7)) (.fork (leaf 0xee1d439863) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xc0d7a2f2)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x4e01c)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xf8dea25a)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x2023c4778d1)) (.fork (leaf 0x13224444809) (leaf 0x145683286))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x12689c)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x2023f44087d)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x2b5))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x110e1a432)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1de3ac6586b)) (.fork (leaf 0xfe1dc33837) (leaf 0x1408d0))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x122814)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1822844f89d) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x105e04406)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1a224446889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x1298a2)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1de3ac738e3)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x1388c0)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 27 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 24 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d239c728a9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x133e604be))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xc7d8830e)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1be2844f81f) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xff5f73ec)) (leaf 0x1ea3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x19a2744888d) (leaf 0x14585a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xe35bf37c)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1722dc5a8b3)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x13683c)) (leaf 0x1fe37c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x124898)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x10e1a1) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x1338b6)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x2023e4748d9)) (.fork (leaf 0x1ae2644b893) (leaf 0x14a864))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xf0dda256)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xb7d68236)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x125643274)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 6 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 22 5 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 14 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 33 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1de1bc2782f) (leaf 0x13c848))) (.fork (.fork (leaf 0x10ca17) (leaf 0x11d88a)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x5)) (.fork (leaf 0x1b22644a889) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12d8aa)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x18622c41803) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xdcdb224a)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xee1cc33863)) (.fork (leaf 0x16a2b452825) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x10fe18268)) (leaf 0x3e86f0dc1b63284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de3b4758cb)) (.fork (leaf 0xfe1dc39837) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xb214424809) (leaf 0xcdd94242)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x131832)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14224447889) (leaf 0x15069928c))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xe75c738c)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1ee3cc6b8d3)) (leaf 0x17a2b45588d)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x11b62f26e)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 27 3 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 61] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 30 5 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xae12423843) (leaf 0xc658523e)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2102202402803004)) (.fork (leaf 0x17e2844f88f) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xfe5f525e)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15a2744688b) (leaf 0x14968b288))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xe25bd24e)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3945a8a5)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x114e2226a)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e23b4758ad)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xd5da4246)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1c22844e891) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x10a60d418)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xeedd63aa)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xb5d64234)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x12363f272)) (leaf 0x1da3a4728c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 14 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 10 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(prev h 25 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 32 7 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1de39c63867)) (.fork (leaf 0xf61dc39853) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xc2d7e23c)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x5a034)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xfadee25c)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x19226444809) (leaf 0x146685286))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xdfdb824c)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x17a2d44e895)) (.fork (leaf 0x1111a7) (leaf 0x2bd))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x111e1c436)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb613425843) (leaf 0xd1d9c244)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x4207c0e81b)) (.fork (leaf 0x1c22844f899) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x132834)) (leaf 0x1be35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x148860))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xeadce252)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xb1d5c2b6)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x11f637270)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 5 3 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 27 7 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(prev h 0 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(inc h 31 6 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f23a4738a9)) (.fork (leaf 0xfa1d439865) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xc9d8c240)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x14620c11803)) (.fork (leaf 0x17e27c4b81f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1308b0)) (leaf 0x1ba3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19a2b44680d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x128820)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ee3cc5b8b3)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x11762744c)) (leaf 0x116a2b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xf61cc3583b) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xd95ab248)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xde19c27847)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x10d613266)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x16e27c4b893) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x12c828)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xb9d6c236)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x126e46274)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 23 1 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 29 4 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 33 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c8c5f74f6f9e462fb27b6cf2317d53dae7918be89ed33c8c5f34f119e222c2a7b3cf1116113d967888b069ec73c445824f619e222c0a77dcefb15f93d7e77d8afa9ebb3bec57c4f5b9df62bda7accefb15e93bfe77f8ae09eaf3bfc56f4f559dfe2b727a9ceff15b53d4677f8ad89e9f3c4c5684f019e0229fa7a6cf0114f93d2e7808a7a9e933c0453c4f0d9e1a297a783cf07149d3d1e7838a4c9e133c245204efd9e1228fa77cca311df23bf45114f459df2287a7a1c9150db53d0648a84c49e7f24542614f3d922601da79dc22d0da624a279cc8c309e2189a79bc91900e23cd619a80de9e670acc7674f31924e0fec797c23d05193cb62b1856512713cae76c84e90e3e137a794c0e312313c9e6008c031e4b08fc4934f2397c63b745f24f2195c6163c5724f1f8c7e190432186451daa1c2c38689389e3b05dc48e4f1b92263bdc09b4f19923a00fc4934f178fd21fac7684ef39236178c2f086fd04ea12f401889169deb246c2f0899b0bbd3c0e283807512413bfe56a8edb15ad3bee5788af31def247409981351242166c4954f05961a2c3c785c15d12393c4657f8ee316013c565608abf152a258c54b4f1395063c4c7878f0115763c545378a7f151e3c4c7808f0d15763c5455e8aa3154a2a5454b8a8b14fa3c445364f15955a2aac532895b14cd3c4e7898f151e022a047878a731e16298c7838a551e0a3bdc77d8eff1e063bd47798da11b3e2792779cef313e53bd677a8a009e073c0c5054eff9dfe286277dcefb14513bde77b8a389e0b3c145234f1595062a4a789cf011e1e3c345538aa9152a2a5c5418a8f14fe29c4788ca5f14ae255452c4ef99df2283476b8a0e9df33be45084f0194ea3b8453b4f0f9e1a3c2c5304f0d9e1a3c3c7808efd1df228cc51a8a2d1442288c50e8a111cba283a787cf0914853c367838a509e173c2c7848f0514893c2e7838a529e1328ec76f8a3c9e0f292476c8a4a9e0b3bdc7808a369def3bec77b8a269df73bfc77d8a169dff3c0c77f8a089e073c0c7828d9f1b3a278a782cef313e13c0e77a89fe9e033bdc77e8a249def3bec77b8a149df73bfc77d8a069dff3bfc7808d9d1b362782780cef313dd3bfe77a89fc9dfb3bdc77c8a129def3bec77b8a049df73bec77e8d9b1b32277a77ecef313d93bee77a89fa9df33bdc5018ef91df6365c6ca89da9df73bcc4f44ef99dea27da77bcef71df236646cb89dc9df33bcc4f54ef793f23bd648989f49de7243c4f34ef1801226640054eef8012265c0054eed801226540054eeb8012264c0054ee9801226240054ee7801225e40054ee5800a25240034ee3800a251c0034ee1800a25140034edf800a250c0034edd800225040014edb800224fc0014ed9800224f40014ed7800224ec0014ed5922a244449a4ed39226243c4994ed1922224544984ecf921e244c4974ecd801624340044ecb8016242c0044ec9801624240044ec7920a002a762c90300153b0e480800a9d8323fc0054ebf91ee002a75ec8f500153aee44d800a9d7322640054eb7912e002a75ac7c700153ace3e2800a9d631f0c0054eaf8f82002a756c6e9000d3aae37380069d531b940034ea78dc6001a752c6e1000d3a8e36f80069d431ae40014e9f8d6e000a74ec6b500053a6e35980029d331ac40014e978d5e000a74ac6ab00153a4e2d880069d2316bc0034e8f8b5a001a746c5ab000d3a2e2d480069d13169c0034e878b4a001a742c5a3000d3a0e2d080069d0314540034e7f8a26001a73ec511000d39ee28780069cf314340034e778a16001a73ac509000d39ce26e80029ce3136c0034e6f89b2001a736c4d7000d39ae26a80069cd3134c0034e6789a2001a732c4cf000d398e26680069cc3129c0014e5f894a000a72ec4a30005396e00384a100093966003849f0009395e003849d00093956003849b0009394e00384990009394600384970009393e00184950001393600184930001392e001849100013926001848f0001391e001848d00013916001848b0001390e23480089c83119c0044e3f88ca002271ec463001138ee20980089c730d0c0044e378682002271ac253000938ce12880049c63093c0024e2f849a0012716c24b000938ae12480049c53091c0024e27848a0012712c2430009388e12080049c43088c0004e1f8442000270ec21f0001386e10e80009c33086c0004e178432000270ac2170001384e10a80089c23084c0044e0f84220022706c1530009382e0a880049c13053c0024e07829a0012702c14b0009380e0a480049c03051c0024dff828a00126fec143000937ee0a080049bf304640004df7822e00026fac115000137ce08980009be304440004def821e00026f6c08d000937ae04580049bd302240024de7810e00126f2c0850009378e04180049bc302040024ddf80fe00126eec07d0009376e03d80049bb3016c0004dd780b200026eac0570001374e02a80009ba301440024dcf809e00126e6c04d0009372e02580049b9301240024dc7808e00126e2c0450009370e02180049b8300a40004dbf804e00026dec025000136ee0028023000d36e60028021000d36de002801f000d36d6002801d000d36ce002801b000d36c60028019000d36be0008017000536b60008015000536ae0008013000536a600080110005369e000800f00053696000800d0005) (ReplayFast.packedGroup 6 0x440e0bf891ca20322f445c8938a1ff3e5c3c850fd8ed61d9c49c4f9b9f3624b287dc91701a6252c06750f988b6434a87bc6f521eb12cc37f50f38b6e16fc76850f1a1e243cc106891ca1e71a8448c50f19246080410389210d4a2462877c1a503463b3a876c5050a9143ae1498926a1d317042e18ed0a1cf24a41a883e9073543961d5892aa12b101c84a4f139dae12a27a7c5850c393d366fc8e1f1d9d3c0649085970c8218d277fc71f0e363b4277dc9191e5225640744f1198aa0ab462b4ef98f1e27243c550e1a1c23be47888efb1eae2bbc77f8f0115063d345458f4f1e2a2a7a780cf4f1e2a3c045518ab91e262b4a77ccf051631438658d8b2a9e133c1458b4f579eae3c247838ab921c23c045524f09959e3c1c55a8aab155a2b345608965157d3c1e8708aa11506438e7a58a86a1c33d2c7a68a8c9e973d2c87090e31e0e3c2486f8ef8a1c7435452e50e1a19a29aa86fc927123a28b40208a2aa1bb2f547738bd6a1b7303c7728c10a1b3307437d8c1e9e1b334c8028cd4a11b246c84689291a6e221469c508d9a6e418469c5047a08e358c8468d60a08f411c49650d79b063bbc6c24f0f9b163bc46c64f019e9a2a4478090cd1e1e29ba7a6cf4d21ae435478650d7a19a29b286aca57123e13cc52c4f05961a3c1449185c5161d434e0d78920a1a3247c46090cf8b1a1872866ca651e06299a865c4af0a39432649286f30f5212c437f4dfd923a05dc6fe817aa18f3b8476950c5925a23042fe88b0a18708dc1358224a17f3b7412f90bea18321dc42f50bf8452089285ec91f0b1a247c46086910c4542ee311891ea173346c1e28d1ca16f21d443150b5895e12a2859c72509ce137a858c5291f3942be3df86dca15b24a43fd89c30ff942ae30d891ea15324840da81af00d23b4c0e081bb126d429e0348ed2a14b2e2c5c6865b123d428e651877f194942864968229125222fc39288aaa13f24b445489cb11613cce1578f32a13b06dc490508d88824234494509b886a24b284cc92d11c61f844544e2785b6389c170509792323c6479a8926a12b08f41d350938fae1f6476850918bba246a847cf0b0b7a248a846c8d3123d422e48c854b20e642262aa8ed4a10f22fc49450858a46245a841c12f035d42061dc83bb1da541fe04b809b1d9d41f61b6836b1d9d41ee4939005052d41e6384870f1da941de367879f0e3a22fc3a64e419dca390c7208254a0eb1d444e18752a0e724642a58e750a9141c67b98278a0df079c0f889770ce941b63fb8928a0d715b42b78938a0d320dc4198831106a3b542b4856b1271419e68d88391a3941963bd87811da9418e42e906320ca0d3c42e506590ba1f9c49550638fb624a2830c3f110f6249282fc92b046a0ee482ec3b112d20eaa82dc7330f1541665c581c91719415e2f685f11271415648e89272016100c7f9828d02ee3894829cdfd1da53f2e3998fcaa0a3248c2da86170cd9413e3768ed0a0971cc4825504d9ad2117c6b5504b8dda1e32824c7330f19411e6b088c51ac54116491869b0c2219c2821c6830cd9410637787e910bd40fe4b3817ca07b1f943f18ed0a0770a44493503996862d5281bc5570ab2400a81ac6c91da940ce07389189fcf236c7f3503183ce248a817c3cb126d40b62ab85e50d5940ae48e8fdb12d23e9a814c4070525409e48c820301d140962da90238b0615e2810cd4b1dd6353280fc96f03cd3f7e49181fd1fbd407668d8d1d1086211476a501b81d2246280cced50d921d5280bc91912ae038a781c0731e06246280acc791915404e66f8ee919c140266b69008a023246410180e2a01f0d74217500d8c762482805c92708060a427f7cfef1aed40267f78d74a00f20cc4188938a00b0cdc493500391be235c49c5001905224aa7ffc9170d06147a7fdc91b0d063fea7fec6410c753fee2dd8e889ff3237c34f89069d13246c2ee8e890bb53fde2dd88649feb162476a4ff3923a100c7d34ff19a360ef468e4fef9ae23bb46b94fed87f624aa7f5c6190c2e3b427eec72f1fb93fa62cc892a9fcf238449c4fe58c2a184c7684fe38a3a245a7f0c5bb10c93f7e491819b1fa13f763968ed09fb7060448e4fd99cfa3a2c76a4fd7971606fc5c64fbd922e1a0c7de4fd5924616ec3394fd383d2248a7e8c1e512453f3e399861509bd3f361d68981075d3f2e3988ed09f93249c7e2897f05213f1e37888609f8b0a544934fc383de248a7ddc91b0d0616ec7dd4fc1886624b27dfc6c30dfd3ef648b87a90a393eee48d84bb10f2176a7dcc25d04ae3b3a7dbc91d02620ff478e4f8d84ce3e327dacedb0c1216042bc4fb382620e9a7d8c92d0c123ebe46188aa9f5b17942f58f909f573b6c2c085b70af13ea60f7897303d13e9e0bd891c9f4b193c2f686ac9f471a2434789389f4322c44964f9f869210ea7cec521122d3e6e229842e9f331ecc3db89389f231da47c84f978f421e6449c4f95857a0afc7674f939d4e1d447c8c76d1da93e3e29289169f1b09847674f8b9242114c03581ae9f030d74495835106de24a44688f809f1303b40778ed29f0f248422a806f035d3e1646a88c3086d3e0e22a842e9f031b3441a87f89eff1c4c38b8ed09efb10bc7bdc2b9056e3b3a7bcc921036e25ac0d94ea78e9a3a9c3a84f7786620cf47bac7110f213dce14d82a11da53dc66c98da29e47)) (q (ReplayFast.packedGroup 6 0x357c82352579aba411a89acd5b226949566ac9134a04334d481052539a66408286fcd3121bd3c3669790de9e8b34b47a24efd99a23bf27a3cccf1e8d404e66690131e1a3362809d01319c94946648924f98fa4936637924b98b2446e6218f27a1b230ba7a9cbff1ea53d6e5fe8f5a9ebb2fec7ae50db97ee3d9286ccf6921b2436c5fa8f271809436e86d8c12a1b343646104f23978a3c8a7b7cbc31edd3db65e08f6ca1bb2ef47b54f69a4923da486e8bbb22362f2a86ed0dd17b149265d29247971e49165bc924396c649065a9923f96823d465978f599e0a2c7a7b0cac521993c168468f051ec23d645738ac31ea13c167828b10a11b2abc86bca8515313d2650e8f489e1f286c7a44f719ee23c3c86b8d889e1f3c3c6c84f719ee2423486b8d86a11b3c3c6c75021a04235248468d3ea04340846a950dfa1be351c8468d3ca1bf40846a84f459e8a35148468d3a9e8b40846a74efd9dfa3c3466e4efda02633a27a3cf471e1a336a7a3d01319cd435686a8f0d19ad43568098ce29ea73d4c86a8f271819435686d8c1a9ea743646144f5b9eb63d4c7938c0a9ea7436c60c4f5ba1b2309a7aecf5d1eb63c9c6044f5ba1b6305a7aed0d918493d967b28f5d1e4e301a7aed0db18293d9686c8c229e473c8c7b2911b17a53d9686e8be09edf3dbc7b2911b17a13d9686e8bde9edb3db47b2911b179d3d9686e8bdc9ed73dac7b2911b17993d9686e8bda9ec73d8c7b28f5515d63d727b1cf05162943368668f631eb63d4c57450cd9e0a2c4a7a4cf49219a43547a38efd1e8a437a91ec591123d48ee25e8f07122d48e61b1892b06ae1f4c494523799921e946634f7d925a11447be5235925a11547be52339db6055c095811aa22f328c65290a3222d48c676c84e309bd44464958451222148be4328409124d430e76e90c2a1673b64859522d9db242ca85aced72169421e79d8229210e1d3a811cedb204541a676c806f00b941ae418883320d641a2915cedd04520d2c11252299db60554096811aa44f3b6426f4ff991c624ac47388e91f6624827e7ced91f9d3bc67788ff8a44b21bc4448862a44743c43535221925a0aec7c1521f8c063caa90ec3ff1de20cbc23c84889bcf379c6ed82dea43737746f582dea4330b8c4ac82de9f1f245c28f89a11f1d485e491903112da07aa90ac91f0c4a268c311521389de3b8432b877d0a2d48464968437130e10ca907c92d087225cc2195017a02e40ca906cee1011d482e21b892ca41310bc4965207887224b2902c3a71255480e31c8920a40318d449051ff8c42247a8fec61f123d47ee31b8920a3f318cc49051f79dce1ab28fac5e3123547ce76e86baa3e33bac44e51ef8ff224a28f6c825125547ae416892aa3d3209c4954eed9dda23e28f3cee50dd54796411892aa3c720ac49551e1819e245a8efc51d122d477628f8916a3b719c449151d98cda248a8ebcee10a2d3cf67818f3ca3ab3b7411251d39dd21f228e8c7071249473e3828924a39b3b6c08d51cb9dd20d128e4cee30b65471e76c805ca38b032448b51c38196245a8e0c0cd122d46fe0688916a37b09dc49251bb9dae00aa8dcc17d123946de13a8924a36b3b9412a51b3874224a28d8c399125146be1cf8928a35b0e7449451ab875224aa8d4c3b11255469e1d7892aa34b0eb449551a39dd610528d0c1791239467e76f8052a33b3bdc48a859ca3373b6c2bc5199836224828cbc1b3124146560da8920a3270a3c493519184fa24928c7c279124946363fd8928a3171ff449451898bbe246a8c3c5e1123546162ed891aa3071ffc49451818dfe24928bfceef11f945f63818924a2f70a5c4935179851a249a8bbc8ad125945d6458892ca2e73bc44835171915224b28b7c673124545b630e891ea2d71fd44945169916624b28b3c8af12594596455892ca2c7038448c516181be24628afc431125945760f58922a2b707b44914fa99f52248a8acc54d1231455e76c84dea2ab154448c51538a9224628a8c54f1231453e2a58918a29b19bc49150e38cd6248a8a5cef109113c1e0188925097e246a7aacf551e0e2b245658ac1157e3c548a58f0715923c5455f8ac11596156c5568ab115362a0c871514b922e03d45558ab115362a0c8714f079e0e452c8a68f071506438c54e8a851e92433486a8f471dfa437c7a28a1b129a28728a6cf07152e2a6c54190e2a2972a5454d8a8321c5452613582711d9d451e49688e50c22427a8a2c92b08b624ac0989094a287029c0518ecea283245c33f84f11f393ffe48b84bb1ffd44fe3c589c70f2144f61aa8ecea2773bc423d8488a273039448c5137924e0a3414882311b9e3b4a86fd0df145d411e8238d66a26b411c6b24f079e0e2ada86ad0d514b543368668a68a26722244325131924201c410490d2a25f1c044924fe790d621c47f3512d862e0c6c49286cf0ea944ae6a0888d1a8544a662a82a318ad449e77084ef0f02145a892cb8b0c8e2e32891cca30ede3292890d0f10672151c0704e978f1a3a5c3a6511f8df609b43c6511d9dca3b4a88dcbc921e22f1a88ccb9917362e2c5c68b7f12ea2dda88bc777127144563188920a22719f43365111847a0ec2887c131075d4436492827f129609ea6f8cdf11bde3c72885cf9508754426490845b00d2434a883c921036a434c1d78ddf21014416054848103e1) (ReplayFast.packedGroup 6 0x320c64b8caaa19b247c8fe89ab23fd3c5627f91149eab3d5478a90cca75f3c1c25d91c2a6e74dcc48f53ad98be4eae61a8c48a7532cf42f48b3e9e73161c3468f38a74f346c4268d1ca74b328c17a8ca4a1cb24ac872897f234d39c625c8e71268d4e8e48d85870bd2461a9d0ccfd1a1d4e7e48c807122c14e7622e845122cd4e6e5b08b68a733080c7e95377a1e64dda9cbc7e9271941966519065194939e67408e790ea14e568fd8e8722294e4e43c885ea723247c2c38689217539ee3aa8e7b0e994e3e11d9204a71b1b0c8f9538b881624729c4cf3b1cd94e1e13782691d9d4e160cb81991d9d4e0e2c08ed0a6e3247c3209370a70300cc8d0537f9256342c7f8927b1a26348c9a8537d97e23cec5f9534f876e4d3a9bdc6cf10014de60fa81f3126d4dde2bd919aa6cb18fc9b2536da6da24aa9bac6c923a23aac3aa51cf933a473a983c9210c824c1a9b9c58d12354dc648f81f72176161c48d536f95822afc08181091da54db611d905c9d1b3a3485d5367a6ce24629b5c205080a452a9b4c18d23454d9e1019160a6cb191449c5363993632ba9b0c05f238d4d7e6578cbea6bb056c7e84e6ba30a39ac8c3535b90de21dc49c5359a1e6217a9abcd0126ab344c69153539a82102c6a15351a4a63c347f792551e1240247af534f876a24da9a6c6431da94cf699e892aa697081449b534996d22dfa9a3c925097221e48bed12f138245f29a2c4e922ad4d0e43c891aa68313bc3ab533f8b0e45b299ec3b507ee469a99dc4e522ad4ce625c912f1ce339c48485337a36a3b4a99ac6c31cd94cce8aa89a7229d4cc649288730d9e39b68c08e6d23a140667c98f9109de4062997c4b70aaa421296fc92910e61f2c96f532d8d9e23443a6532b924a12ec4409180a65314048ab532787e60f82992c9170f5e12ec991c91709e21a348ef5321924607cc0fc8fa8a63f248422d813122614c768b68e7921754c6e48b855309d63e7296fc92925924b7a98cc92912361634442918aa5a34b444905317a4124c5622a8920a627026404e8ecea62319f497b8674a61f1e743d59006a61b37a46f291bea61746644b39196a613114422e9170a60f165c901530590da219a981c6cd22d54c06086810b126d42c648b84e72162489a97fd0e31366476a97ec91720d64b2425a8f8ea5f724a449c900710fa463297cc32d012a0c3a97bc5b90b6a3b4297ac4f90c9647e2979c4b31e254bc61a6834b1d9d4bbe3f6892d25db0da43f3892aa5d7463c4bd9190a5d313a446892a2a5cf245c33f855309d61ea47ce52e58b6a408a951c6cf25454b8e48b84ed0aa63e72970c9170f4613b42a986831f393ff649085971ff94b7e494918323161b2c2c58ed49d53462c754906ca5bb1e6c3d39006a5b71f3c3e88ed0a5b31b148f952d78cfa4b562dd8674a5a713bc8ff8e810ea14b4627c8643259f40344d891faa59b372c6e691bea597115422f9170a59320d441b8ed4a58f13d491852c582b6246c8479042a47348e41a3835d12524b0e4609164a58343c40fe91daa13b24848ca895d213940fe48e903f1f4d4afe2dd887510d144f61a9913c9be708ec8ea4df59bea37cc90452bda3b219d40cd869b12414aee496845524124ae60d0819f1d9d4ade87881fd21c54ad609591cca5670d9c1b28ecea56302a4196830ea0bb417449552af925a22fc3ea9164a55b00b40af91baa5571f743ef8ed0a55317f448f52a78df21e2a79dcf3b0da22492952ccb1192e31ec64152a38f3e1d32950c7090546249294fc92b076e111c8d4529d99f6344294dccfb1a1943566778ccb21a94a666538cb8a497492c64c529798fe326294acc7f19254a4e62d8c70a1b3436462252419862311286dcc311895437686e90daa4932e445d34f6b97222eb27b4d23f16f53d965b28b7aa48f2d945c04f519ea22d5288dcb21166d3c167828b30a49b2c845985251a49e4944654524fa496493c64a524ba4964934640524b9e4e492c6394f279e4e446c62e4f27a1b23c9c62350d9a1b2491c7b28f6917f1436686c8c32a48f491c7b59249177d491e92292471751491692192451725490e91f924316f948fe91f924116cd48fe7a8923f16ad3d467ac8f5116893d667828f5916653c167b08f051645444e0ad892302c2444c48d502d8d163b9c8164fa58d123b9c7d252918e5e139476c860b0a02137a812cedb0fbe185c8124eef8d1e3bbc3d68887119e23f2947c7bf09954a3644984c8a51723cc2cf528991f617d2943c8fb0aed4a16107813ea5070cfc05a504788220f4a86bc46100f14236243813a9e9712140ca4f559eaa3d2a866cf55156243348468ac69ec33d547b090d7156540868109046a4af408492b5253a4a6495a940cd191a5149fe68b8d28a4fb3464693527b9a2e349a93cccf51a0d49de67a8d04a4eb330c77e5273994232d2938cc9f196949be6508cb2a4db327c659526b98f23232934cc5118cd499e6298c68a4cb3d4c61e4f2397663c8a931cbb51e4549865c48b9ca4bf2e1c5ce525d97122e7a7abcb5d16e143868708b4c9e972ac47b04f559eaa3d2c5444f55950a2a727b8cd7b1ee13d7e6bc8f709ecf35ec6bf4f099af235fa92dd25b1671438692d90e116753d8e7b18b24a4b7496c7848f671ebe3d547ab8aeca4b73d8c59452599ec62c9a7b8cd7d1ee13fbe6b78feea08f))) (q (q (ReplayFast.packedGroup 6 0x50daa7ac917152e383a9abcf0d28da4d5aa79c79f12493f5e46193e0a0b341647eb89369c53481471491a6a9e3247c32090cca9df1c9c3958ed0a9db1bdc393878ca9d71cac2819156a77b0f9c9de5119973644645ba8b7ea9d3249c12d8f30a85b1e7c38e942d20963b42a73d15b12c23f42a72c19b033a45c2a71c92721d625f481d542b8e3a50aaa70c4af1e25537e48b87a909764772a6ec71d29b71e8c3c650839242116c841502f9a36347485c902ea9b32e2ca2f8b8ca0e324941f49070a9af163c48d5495877a0f344958ed310865252a6ac31d126d534e493900520f640ec11880371da5534611891b4a99f51b468054cd88063c72a65d403259224ac09790e4a99313b476a54c792560ff490254c5a1124542a61c3bf107224aaa60d16112be458aa5fc91f023e246c33e916ca47b24a491e916aa97b1844a5dc8e7116952e627386c71da152de170897d05bd52d609590d2a94f392472294a71245445634d9114a9670cd4493500b807e402aa58c7a50f19528ea5189289fe7249c48e8037080640ec6e88ff2a02f00d480b54af925222fc3e694a2a95b19fc48f54ab8cfe13c48ef54a9a8063b7c76954a78cfa4bdc8ec54a58c0a230c45a54a3a3de26b48c154a18c22239445a549f8f024b24a4ecedf05de3b4aa4dc605123d41c6492825b20e152660969204a92f047c48d891f0cfa1814461916ca92b3b7c76a54938db247caa48c8c111694b663ee92d8a33324848ca89572331523e3d4878ca5b31bb496c548d8f164a9c37b8feaa917248c878820928924bfaa44d0f124054346868891ea90f082478e4fbd922e12ec7de54858f9a238c45a50d18c0a4342a41cf291bba4582a40ce271da53aae8e88e6d1d563b52a0cd419033a24826f1c91901da019c89c51c3a386378c8e0532787c64c9aa3fc92d03363e0aa3ec33500e20b6a844c553211151ee48c914f134a4542a3cc7a90f1d51de07880f3126d51d671a8ed2a8e7246c1f489290b1a22148c250d59236163443a9184a4eb01044934e0f9eaa3d849f98aaa9c2338447078fa6a6ff3b8c76a53dfa7be1d3a895d12b26fd4d468959350a46f48dc93a5353a6a648dc86a4f45a2563d12809d237202549667909258a1bb4df486e4f5da6fa3d72922cf211e9249145d64f5ba6fa3d6a932d37d24c93d8e7908f62a4b73c8492d50d99e923c849be90d89ed33c847a48f68a4873c847a49242a49f3d249be8f21249d3c9e7a48f2126fa3c9c6384f059e923c8478254719e923c849228ba69ea33c847a48f509eb33c847a48f589ec33c847a48f609eab3c847a48f54a47f3c847a4923f17013d5ea058f56a4973c849be8f492495494e8959252a04344ac8105257a256495a86fd12b21bd3c368958f0ca4f34d4c93c5277a6a649da7a3d2371e8d3bf691b8cc51df951be9a98cf0a8db4d4c679546b825e4732a34c23b05b5519e0aa81591d9d51960989194a8c744645af8b68a8c321ac4388938a8bf196432a8ed4a8bb40143dc8927047a0b6aa2dd431239624daa2cc74f13821d42a2bc7230e4a3b429e1c8bf278547d648d91f5135a42429f0c7a327c15156492802d25d53f563088fd4a8a70ba41788936a8a32494150802f2321513e279891ea89b24b430888e722e1512e984845b28931844490544785860b1486954459582156c55f50459246184449190450d3626cc33554438f9a4b248c55441a5563b443638800a87f4aac7878ed0a87b248c0ad81fd22b550ee3668ed4a873246c25794378d1a4612a1acf491e422cb47a854338f461e32a18c29d053e24daa17cf73046645eaa16c6f328571e7c3c65429898212b47895427923a07f40989102a84b31044938c6318ca508e8948c49185630d2a10cc5f18c244a46159240a83f44ac68a93bb2502495c786941d9fde4954804940ca83747e44db91149e2b1a6c3078f14a83317fc48f541790f24d62a0ac64309f24802a09c839078224aaa08d00522f1503e43988669e1f24a445f90e18d8e41b2a05cf211636502c870535399d64bbc6764f2192363c8448f512ba25624ac9a9891c9e93246c7a4923b1e1d50366c08f70a8173d8c92d540989fe455a8f0cddd1bb64782a03c925096643dc752912ea80b0fec1f0537383ee4dcc8b65095a12a24aaa01c84d10963b52a00c40b07fa21829ffc15b02ba217a814c927047a40a29fec8e50fc222d29fdd0050f720b8a9fcc40b07fa219a9fbc03721014fd635e86d523e54fce56080f5157d4fc649489250d964744756916aa7df027c3c653ed847a0cac1715375a6ea24929f5ced1207a16647d55389924a1e7c9c453e98faa22d29f3d1591cca454a9f2c92d11ce459a997c9170aaa12dc997899f23b94f8e2ab855912714cbe9978916a7c313c43a653df93421d529eec9190aa613e48ac53db87fa0f829ecc4ff244d4f5e44193d5a0c224a29e9d12f1d4a46029e8c91d007a2474203813102b23c72745d16d1d1647fa99fc91f0d1a4cfa9e7c23923a94d860319360a79b110c9e453cb8c8e43329e4c43d08754f1e2af855d12714f1690291a7046a382c76953c38f9a45da8e7d1cf23a14f06282863ca77f0a9476953bd87c624da9aec92303fa4d729ddcd231a4a3fc46848d0ea7731afc8f953b7967a063c59f4fcd9256049c1dd8fcca76b2cb492653b3923e190c27790cca763) (ReplayFast.packedGroup 6 0x586e3ad9156ac3338048d456178ece474a7c9c92921ce0fa470391b2a99353247c955b58ed256d2b0ac1ff21a5584e3ef9022a98f24ac09894c6ac23248c0ae8fdeac1f0194a9c55af8df256bab06c6f10f3e1e32b05cef71f5558263058f2aac0f249c8bd895121d55816304860b1da141e662a907918ad580e4938407007e45e2a6ac31f29a95806afd919aabff1bc4a1555fd8bfa4ff2afbd5f7125557ee77b8599123a24ac2039204abf3101c49355f7880e3eca971d061125221d448d5085922e42144cd92e2abeb24b43ea95b0a7c3543448f950927c14dce48d88d126e557ce48c8331007646ec0608f28abe32ee4ace8bb6a4b7496c5968b349fdb3b5c13883e1207a3fb2af7cc6d0e4231aaa4acd1b292a3472af6c68d22d9567eacf8926abd7247c460916cabd324a42c686cf2bcf45ac4e8906ca60724a446886430c824b249818ed49cdf39bc76a55e58ac2159c76a55e38a0a4f9aaf0c30f06320c4c49b55df923619f486a55dd924a0fa411491bc9f6724ac2298fb2abb7181c48f55d98faa3fac45a55d789ce455aaeac9390c8a23248ff55d390ce26d442e55d192564254203823d131646aaae7c91f11861a343049572ab9b37146e691a0ab9743bcaa191cca03f248c80f8fd2a9b73bfca6d55c98e42536aae3c8ed22e5571647285fd11824fa2ae1c6c32b833bfc8f955bf8d36456296ac69b25a956f6874869b0ce956ee6558cad2246323c94a51f5923612d48fa55b992321a642ab9154ab6f3c6478e55b58d9a4f7a8face6723e956b672495aca10b421448b555b8e7a41b28eed1dd2ab542162768553210950ee49488bf2592510ca578589287556ce1af83612abd56c638e925cab5f1ca43dc878aab5b43cc85a50d7a1ae02c2a69cf7329a553a680294e8ab571bdc37c8fe4a4bb22fc93c52ed925611449769094a6b321d49ac5261a4c249745c58b8d17062ddc4ba8b74ab531e7c38e8796ab4f1be442f4e77923e230498e51dda3ba39dc8ef55a59b5236bc799823706560b6aad1d00505b608dc4935279925a45944df91689ebb027c8ec546d95562a0c7aa5107a20e24aa837d06f23b13bf677e946ca4ef3bf493b4f6d9eda3d7292dd25b169551b6a3692789ea751b46815013a026329c65e4f5b9eb64df47a98c3eab433d6c61d546f9eb630e2809d01328dd3d1e6608f46aabf02acaaf559f881e2472acec91b0d22247aa20c8bf28814f169e2892aa0ab181c2dd867d25793fce7f99054aac336b4ab0551b8daa546aa8cce4d2a31510ea218928a87f50fc49452d3a5a6247aacdc6050b7619f433a559986564014ac453298e2213a499455978e3a52928dfc7a5237d552e38a954aaa0f02b404d9506a917080ca454fd59faa248aa0ad41512414e5e3779396ab2b1a5c2ab914ea6330fa498c53178c0a24b430385f7262d564e30184e922ad4ab613392aca1ef43dc492510f9256114c88753eb9c9e4faaac8c72b26514b6639892d8a92b0f3ca4a54e7a9ce248a78acf15124145f68be8924ab1f0d2c157823b217d44ee200820522754bfe97f8922ab1b18042c085b523354bae97589249e17506478586691fa1446e92c911aab1743c434d8fa8ab131e8c3c854eb8bf653aaa0dd41b1241561e37c86f71da156164719168ab0721e49e9558187de0fb449b557f925222fc754557d9186459aabdc35f06c23b3aabcc60522c955de97e90acaaeb24b423f915eaae716048b651bf8f3e1e8c8df8924aae31b3c49253c3925a1c5447193c2aadf32fc7a34fb1925a1fac7d8556d8c02555aab5c1592ad300f48dd5565815255928dfc917005a46faab3c92d0df23c5c8b8556581263dd448b55639cc64212ab0d2b3279d4f964968715118617f49f2554d8e2a5532aafc0ad1d9d557625d923b2379556e9e98ed4aab3246c25790d4aaaf16148cd5555925620d436b91e8aaa7163448f5551925a120484d554f919e45faaa6cf172a97230caa4c5fd2975551e9f58ed0aa8b46fc4b091c4aa870d641ad8ecea9fb247ca7e916ca6e7247c348858d29fa4dcaa7fd4ff12515506959892aa9d713a4a75553f86620c3a9f5ce4b1c8e17e49f54f758f463dd2819c0a1014a3b3a995c6cf265544e648c9139129e40ca91bd23724ed54f63788924aa3b419c4955515aa2a547449b5275a4ea2472a9dc7a30f2154e648c913912a2406aa9bccab2a6b51bc65d9012a23f1a0ca9054f384b653cc88f5057967a415c59f5533967a064459f553181ee156c48c5011923200fc808530ba6162482a97c9171f3a266c842552d8d3619d2a95c60f0c1a3b42748ce911da954a66dc8db715822afc9b780f7122e511448c55278e421e8c3c655258d362462a91c8cb22fd54868a689bd23b1547e64d935fa6be3d1aa8ecc552a26315aa8dd2db0d8247caa8cd0932a2f1b1c8f9551598ae31541548926aa270aac4935299a5324d4aa88c6f721d1543e491914d23b243c44de9196a09f1bcc827550d925a457c4c2920aa99b24740ad94ccaa171e8c3cb550991aa247aa83d48f122d541649583bb0252439298ac4f92629540ea778ed10dee1e2a707ce0f15063d545568aab288a024c54a8f609c1f245c54b8a831c1d540627285fb29d553fe2c6887520d953f64db90aaa9f74d3c0808107210153e67188ed2a9ef24845ba912516fe2e52a1bc91b0976)) (q (ReplayFast.packedGroup 6 0x48a448e54d3925a3df4b35891ca79f025c04d92f12d76024c48c809f03b2078c0e8950d12364f3c8308dc512394f3e83f95ff1dba418449283e90b76249c7dc93cf056e2474b2b87e1295e569c7f553cf86964f3aa57c7e1295e427ab2bc927228a2484b59891e9b8b48a4a6b9497123e246c278867d238a3c1c2dd91849ef324b44609578ad775aec4968f791186247a7bcd6bb125a027caff8925123a024c48c8f790e42249c20381df03ae371405c80b70136025c0ec81e32cae5aec496809f2bfe249448e8f790e42249c20381d903ae077c3ea95b1255e2484b5586690c2e1864a4694271bd23824ac394d304b6217c43a891aacaf24a497896571c5e24b409695d89c5f41fc7dc8e19237a4b8c48d8e2f0fc252bc8b44e2fa28a2484b59891ea95f206c7fb4f79813e5aec49681df03ae371448e8f790126246404d809703b257fc4928927047a52bc4968e2f1186247a717c12d125a1c7449384071c5e24a497895d8a95f41fc7dc922b125222fc71755d99236247c30296b322ca4e743f091069c5f24b438e8927047a1f549578e0727f65232703d69f2c7d5b0633485c31f964592b5dc1df03ae371448e8f79017202dc0498919013e026c04b81d903c6114495996c32d765b0c95984511b8a2474096966b29ae5b0439089272bfe08f420390950766381c71788c3123d5b0648e812d08a25b0421d56bba0fe3dec21d950908a23dec11d93fb1dba57fc38e8ef9124a4a9c37d8927245637cc20389291e76089cb5d95d91da6593c48d8811295d38be3f08925294244247b98ed3210238bc1df91b725c6462ab61d2b308a224749058f7d025a59acb60d4d72a121144b548927124a08f4203909507660e0449488390f96462c8f792e31e7646f44c191b6ad7f564c48f56bda00a1ee416e56bb917e1f546ee8de9232e1844afa94bb2d6f3deca5b56b990ea2192716c8730faa217a6ffce0521395aa637896b0acaf096cb2b4f799ef2246c05c80b7013e026c04b81d703be16ecb5492ef25e24accb52892910ea48bc4968deb1b8a37fc71656a992363de4b548deb012624640ec81d703be247cb5989212d720b2c0d3891d1b8a5adc1d98407124d5ae649090d302622472b5bce352d6b383476956b38d36566e2fb92d69bff38246ff91029b8b37146e6902a9b9f37ac6e794f89ef3246c04989190136025c0ec81d703c62474b55869b1ef24acc496959b123d3de6b55869b1ef2247a8a5c33322953de67bc92d6ad631e7ca15878d0e424822b57c38107653de62fb931705823de2b56c093123207640eb891d2d561a6c96b56ab924204c484e56a99236024c48c845b2d3e248434d92d7123d5a9eaff8924ad4b0d841af907e9c5b3b4c7168e310e3a57fc95791910cd21bec42f56a38faa503ab50c92d0e3a55f2b4fc45108b65124496504da09a5a7c4958d6911e235aa826d04d12415a7e6b4845d1ad544665c29118a017402c4934e8d9d263a32b4ec647038e2482b4dc48123b14e0e2579382a3ff45b47ec91fead332d3ca0c8b50a8c724845bb8b8328c55a5e49682b108aa59ce496967324115a5607d9162acc332acb305693890245a2b48ccaf2cf55a3ea678d12ad1b24a441a9182a493492486e5071924a3b4c0179070ad1748ec48d56899d9e41fc7bd9068ad0f3804706909cad0b24a441a94a2ad072e2c0e18b8cabb7248c241943ca9eb11548984f6195063d84a7a562b96d62dfcb155419a832576c49156818f3e59fe77f878cac2b01c4b0a567da8de3132b3dd56f26ad59e637786f51da159de03782daaceb24a44399182ace7263484d56718c02180c7684f619ec23d54a228aacacdf1e7c3aa566d8d064532a5cd3df297241d27f2cfe51fd6594c490549992564acc11e9498acd74acc91456698b82466a800d001138a478a9bfc2ef0ef64dfa7e7cf0300e23f3c49056679eda2e545d556659c123b4ab31cdf721a55986a9a8cfcacbf597c8b84f6dabe23db286ed5f121b93dbeaf88f6ea4c757c49314f23abe23c8a86cd5f121b13c9eaf88f26acbf26ec8b4565d8f521e5aa2fc58b21114dfe9bf8ed2acb7596ca2f86412139596e76a945f0c864272b2cc22f23a9595e89e83e907c1595619380f901d5573e48f84f12b9d594e49181fd1fa1594605380392375593e495823d22223804902564d8f521e32b25c92308fe50f2b24d00527f65904a7c54bb8e5252eab23c1ab03523c72b22c1310765590e6ea8dd905b559061718de105b558fe228845d22e958f648b87af0976477ab1dcc4f28493ebe496871d1f5d58e648c803f26cd58de496872922e158d633f8674a9131f64aab540d99063274939923724f6494c7f7940d201249547868d231a26533cab78caf254a448c647539b97324464892939a9fd311542288fe91241407e48c803f1df53f4e7e9901f291158ce9d290651dbe4202a09c8c1123d530ea6194131da558c63d283170e3a1e32b17d45f123d50f6491943d12c24d72b16cb3d0bde2cfab15cb9716be3d92a54d41329513a467358e91230d4f5e1f593d7124947b649591e513a247b2b14cd1f1a42419c67c929aa92b346c68e884529293c4662a8c571e224efab13c8bf2909589676886f30f25535ea6b891eac47247c274860b22d9588633c86851271587e7728ed4a953530ca54561d924207fc8cb8dff21a5) (q (ReplayFast.packedGroup 6 0x58a292ad25520115a6621e843f126d503638887b92b114136826940cabdf57bc54196992be24d4c9be8f491e42494465c541fa09a507aa1ad699150650d2895d04d22554d468269350a52757bc949524595065a64922526babde49aa80ad5ef20294366541969921b13da654196991ed1490e54196992485493eaf79699150657c49274f0595063c12a38ca832d3251c27a8ca832d323d427acca831eb13d565418f54a0735a6481c523fad322a0c91f4f57ad323d5aa05d69928162d745b9524babde5a6454195f124953fbe8268feea013413480456bbabde31d283bd69916b55afeb4c8b58a21357bc63b532d8f5e4cb2717d03d0b324792b62c92d087a110c90351ef925a481c4b8915ea58f422429351ff9d4e47fa9a6c641269938163d1878c9c0f01948b156c382464732793d6992bde2a0c6208f26a83b413492b941ca4534f6c49556a5a9863b84a0156a783be078c0eb81d90126026cb5389272d4a48a4b61871d1c0e381448c8edb28d6561c49084ff2b26247a702c1df2d4e3f5c0f181d703b2024c04d89272d4a48a4b6186f70df23fac3ea88bf279e1bc449286fb047a41fc7bd956124563cec836891b0b1a247a8e2cee7126d381e0ef81e303ae0764049809b2d4e249cb5292292d861c7437b86f91fd61f5445f88b51c0e4f3c37889250df608f448c94d7238a535c37889250df63b6c6f795871c0a4b1c8f796c5297d47be8f78def1022439471794a8a3df47bc7b9910909fe5afa8e2d07f1ef655849158f3b20da21d448d56c589d2247ab61c6fb047a24644968f7d2a1a114476d950924121bc4ac38721124a5b0c8e694d7072a38147178f732d8a101c48e56c58766481441c87cb23df42b48f792e31e764432717d10909fe564c48f4e05a39a381448f891b2d664272b61c919025e248427f9593123d48a6b528927047a027c04d809703b2078c0ef922907f65b0c49392292d4a5a9c049891903c6077c3ea8e2f2d8a5a9c8e2944f20ed5b16492825b280a246c95f891f12364c6440596c4ad8724b422892091df25aa4390892529e6501483d82732d8547168e2809f2d4a07640f196bb2d6224928e2c09f0f4a1c743c656bb924e48a41fd96a5047a5aec04f81e303a2077c12d94051df253748e2827320f548a6b5381d90136078cb52892724523df43ea891b2d8f21d42dd885ea45348a4b6385bb12355b1e6f796c710be21d448d5229a4522472b61d6c324121e94390878cad8f1f543e5892d25da2472b52d6a70136025c97792b32d4a24b4b63809b012e4acc49692ef2d4e5b043998f79123d5b0676e809b012e4acc49696a525de5a9cb6086f91fd64f3ab60d35912355b1e83f8edb2d8e504c7eb96c110bd3f5e43a891a9c5f230448f56c7925a1be47e58f79123d4f3e496871d255d531e22d94c6a7174e2c1fe885cad4f249c04b809b12524bc40ec81e3047a247420396a7123a101c9e781e303ae076404f8093012e026c49487a52d8e249418e831f047a2464b18871d0df61e4483d900505360a8414f8e2f08a2247c9b5891b2d66248409890a89c5f246c0f181d9013e024c04b809b12524f3cb638925123258c437b86f91fd64bc448f96c50fc23ebab53c92d1efa5434228812d2d5e48a2a57d69915062c6c7a856bd9bda5af2b63d2f10de25ac29e7d3cf0176025c04d892925e2027c0ec81e32d8e52bc9e789292d4e025c04d92f103b2513ca4b922912395a9eb63809f012e026c049891903b2075cb53892925e2249c7dc8e2f123d5a9eaff8924a95f24b47be8451295e5aa48de91b7124a260c49356c7813e025c04d892925e2024c48c81d903c6077cb6396a7123e077c0f181d90136024c48c8929012e4bc49e796c7289e246c30289292d662484a3588c3297d5a9e83f82292d4d5b1e7be950d0722247ca35891b2d6624829e7c097013624a497881d903c64f3cb63809f1e76025c04d92f12d76024c48c81d903ae07440ef95ff0e3a2494114822b20fe247c48d8fd72d6647144909083005e595ab63cf7d2a1a0e44914891ca79f4f3c04f81d90136078c04b80931232075c493892925e23df4aff89251f7238bc48f4f6b9ed63db2717d5ff1c5d4f3e48f93cf012e026c49492f1012624640ec81d703c65b1c493823d03a2078c0ec809f012e026c04989192d7624a49e796ad25e252bc8308dc512395ab697881d70c0a57fc38e88c3124a38bc9ce891b13065ab4b5991b71bda248448e802f080e4204b2256c7925a114490482c121065acc48d54afa5e224b4a86838b2cd624729e7c1df03c6024c04f8097013624a497893cf123207640eb8927047a52bcb5889252d8e260c7dc91b7005e246c48f96b312424cdc84156c783c6027c0498919012e026c49492f1124e0764a5796b103ae38bc48f56c5ad665766490914512394cde034946b2102047499b5657a8d601a408e8ed2ad6357fc49684512d6138be11e945112365acc48e8921080e38baa57c929012e026c97880931232249c11e81d903ae1bec378945112362474203891f2d662484717c45b026259148849080a9a759c448f53cf812e026c97881d903c64f3c1c594d3279e0e2c04b809b25e2024c48c809f03b238bc4938daf20c257fc48d892507d23ee42dd94af2b4e1f84b2b891ca95f08ec91582b707d23b748308feb295e595c48e4e2fa0fe) (ReplayFast.packedGroup 6 0x53d6a7a8920a98f531c49555bfab7e2462ad6ce452b5954667249518aac336a4ab055b1ab6224b2ad1c7b92b4543769778370af4f5e9c49157618e3e5d82b91c7d12e454df6272937ca003400449553978e464e5aacad59512314b9630687d10b324b927a1cf251e853d0693a8f409e7f49d479f57b7af6e4372becc3c707923e22bddd03d2f7546be8d78928ae3f2464a3b971f126d405e48c80ef202d5f5e87e8653107e3bb2beac59922295e365608abf2f1a4dbaa92c09f012a54948ed4f219e42347288ac9210a0a4452949d241252632129e0c8ef0b324f02be9c92b106e165480057d19f123ca2be7c7b12a4551c6a3890dcaf9b1a1c33d9006ae4f5c9c68d57cb907a3472b99d237195e5cca703c9192a62381abe4c5f70ce95f1e8698ddf23295f165ca8f6aa6bf32749af5743ae8658aa8f3cf912592479c76a4f6d9fd6589a922d2451ed952aea558916af8724a443986cf20d95f063cf87b90f214a3694686a8ae530c2cb9453dd9232141449588ef27ba45649f392c9200247ac2cb86d721115efe3dc9714af7b13ec8eb53379232422499b908aaddf2e2c5c690a52ddd5eeeb3c97051da15ee681c9246af6f2d7ca3857b58f3e1bc43ca57b38f721e42bd8c0f51df537163d18dc4af5f3c3489a57ad91ba5182bd5c2572e59479e36b86cd23cd471692891c5222d5ea67819158ad773184b5d57a78d365db2bd2d0f122dd5c662409718aaf324b478b9578a257533c89557a3a5de0d24abc5743af1e2e5271fce3f126d3a067408756aed35da417152199b9e3e2411a9218a75b4eb4ba1572b847a5caa804c6f10faa503a9fdd3fb0f2544d68108f451fde44d47b390091ee15e8619a9750af3f392ca6d579daa121d32bcdc20303e14e362e090e92cf24e32bccd50923fd575eaeb8ed0af2f12048b288c312595e5647888e52f255d4e7819752abab247c27885710ae6575448f5793925a0ac4b3957919dc63c42bacd75912315e3e8928b76a18f346c68e901d079e0f34863578d9dca5792bc5c92329ce3ea404d90eeaf1314f490f54c1a9822462b69cb8b171a070cb69578782da434abc2c20922c15e0e95d81a11e995e06496819b090259cabbfcb8b171a53640e381c3223946c67a98d12ae330cac12c9718a09b413464192a51a36347464b956f079e2114a67949d2cc2507ab91c5f92e4546be8d7898d23615df66168925124e31048949706a7c720ec9f14e699cd2477abbdcc492eb95de6bbc80952a495de604f90e2aeef1e7c378878caeeb328c65282eb05e624dabb9c10529f55dc65d78f6eaedf346ca618d1caedb17dc33f91daabf357e448e576ba1d2424c432546988a23b3c7bd9468aed35904a7ccdd129f15d9e5a396beaecb21844e9885ca4bb24b43ea925caebf3ee4baf5763a93a54daba8c2b92ea159de15c9676aec313a4baa575f9ef65584767575d98be5aeabadc92d1186182c8b2575984123cda796cf2d259152c6b7f94b123795d5e6ef8ded296d5d562fd9408aea717ec795575180da0b6aba7c12b22615c9eb938d1ca39319048e4574da0722daaba5c7f30fe21d32ba4d0391ec94dfe6518ca5274a4dfaba3d13520114dfe3c0937eae8b317cba1d6bb19055086a1096baae83400c45a56758d9e59d2b9fc92704620a6c7e25731a99e355cb98573d990633f4b9dcc972a6d429e17182e10462429ab9ccbab1ed95cde7698f73236951d6171964128e95cd6038961cae6755bc93d94cf2e63344c6918f0d28395cbe49696051f5d5cb611b91d4ae5759047b9572985f246f29a8d3ad2d754d5693d94cf26aa4d42b93c3cd079e3b4ab92cc85192e31ecadd57238b32555ab90c06722714ab601c809125595c7e0fd8f28ae3b15f42ca9668ae37161c90a55f1abe23b3aafec8c32bf95c661588317013e0c3aa60c07129815c5e33e891eae2b1e7c3788796ae27233c4648938ae233b44b87c5012b255c364948f278d9e21cc468906ca1b3436479392932e1744a461557098fc2238ca525707a4824a4ab82c6c329255c0e2fc85fb1da15c063b69458adff249418b91bcadfb1b3440052d3a9822462abcc92d118655e2867c91f11a2433ab4ecb8b2d3a2e3299fc91f0d1a4cfc9698ed4adf7248c2dd860523b1493eaf7924f191e448c94c56f9ab0e5372b0ad61512415bde45b9166adeb12d42aa8f8ea7731b549dc52f985620c5c97c52d58c224b52b79c91b097621e474456f1ad3a3dca7c1c2b11f055bbe3288938addb42247c756d58c1e5b52b75c9230b764762b74d0f129cd5b96b72891eab930ac4ae456e78f964afab72c8d12dc71634a7e56e1923a100c49356df9db6561ab6ed41903364762734ce691f393d3e27888d11e9d4eb66208927124a30b489493acadb724b42288df32db343bc90456d78f46477ab6ac5032bad4cb6278932cada75a7476956d1a74a3b4cb67cca305de3292b13c7152c4d50866208927186e3124a1051738f7a45caa4ecca3194a4e94a4e9064a7b3139c9ec56cd92521b34b4656cbab6a5322b64c45f08a645a299bc9a722a93716ac390618f721e5ab56d0891f39595e3f791eaa1073b8476a56c190b645929e4c44527915ac686c9292a4a3328c1758ca49e4320f442089389c5f24ac7178ed09e9312c48ef537d8bf64f629a9c62b0c524792af8cf7b218558a64958d091a1e))))) (q (q (q (ReplayFast.packedGroup 6 0x5ce4924956f186a5df4a67977b2e4a4a54a9a929919fa4a7468a93bb2502507486f96291fe2347ac32d04f1df25a042a092f2a5f717dc49084550c0618043028f3b07260e5c468858d1f8248cc3908f7b1dae59c496d88752b0e5b9ca8c880710014f362dd94a91322247c79d867d08fe24a4468858d279a17dc49091450c06180423e914d0d2e1a7cac38ef90f6a1f2c49494a310664beac39c1bb286161d67698f73006e0a629e6c5bb23b152a648f8f3b29524bbc1a8892911a2163443a906cae3f24840d0816f02e23e1aa54d4a9123e19f479d971f080616eca54891f0cfa3cec9e6987530e6506430293172a1a386415c838930820f82c39c5bb0cfa61dc4bd8389124a5ddcaff96eb257a1c84aba53cda28a4f34c39571f923200fc19a971f30ca61b40af81571c2a3dec98b4e1592320cd401f84030b7619f489c90f11c2a01b49698fbd124a25ecc3b4e158806610470a9178b0db3cec20183e127ae25ec4928fbd20d624849f5986ca273056c8b7571f923e61d4798892aa79b17dc49054a9923e3ceca5492ef06a224a4468858d10ea41b2a54c32b0562247c33e8f3b08064c5c2dd94a90806247c33e82b1262e61dc1958f3b30e661d44bd83e3124a3ef48ec92bd1eba444c83781f303964f34c2a95e0a953246401f94a930ca5c7c15893170cfa056cb75571fa64e0f849eb83e712f60e244928fbd20d654fc04a892106264fac87a95fd2d8a481c226971ea9532464195891f125261d443a88d10b1a433c888931d22d613c4a54891700ce03b489c5313a6260c5c187586588064514888892106f2619289cc095227161de1f0815b2dd561d6494887511a21634af35873a28a248434d8674a2434d1497f8f03224161c63dc913eb0df1ee48ec8ef90c02561a7dec91709e23ef2ab9c6012ae55c467bf9710b0db43d4bbb584182be61028e7d1cf124961ae77b8f1ca3470f0c8d15869923251dc49b81fb2a71619e58d93b4ac9f24ac228964ea0d7246401f8209298160eec1d81571fe55f7e48c82812fbe3dca97ed2fd20d613b4a9758658b760f840ad9520b0c747e490089bd124161862828f910dae23bc3b2585fab0e1e5ac2ec5892111616ea148ed0a5f724a497d887f12524bec465906cb0b3113449b5857820e467a87ac92513921c7c77f904f21e93cb641888331e596156226914ab0a749d401f9152b0a32484229813121a5613e2299644a8cb24842299464b09b19f4b3891d8a76b446c9da96bea1db1a6c87657d1923237f4be84e2b925611446d54e239c4638ac14c560f923203b4b075849b09224aac25ce231c56464ac24c12707764392c1dd83b22f1530648c8335298160f641888330f221ed43dd90072c4260f2be5d7cb1a35611e01b82a129c5611648b868325c25bd49645843923200fc22a975900e256948a1584182ae3b3ac1fc925097621e4b3c9180b07b21fc8bf583b9c2a3b3c0af8ff2b073181433e91d89c7f2d7c5b48e3f123d60de8b389d922c960d6468858509e219fc30e583383c64762c18c67f23b160be5ca8f6eb05b0c748e05825a5de2172beac92111de5f528f2c92b11de1f2c48c869b27ba1d7c71791e523d63984c12582b8cc22172967d2cf12413dc661b8f70b0535c8cac39764b04f318c88458258b2e20d499b5823a492449448f5821925a0d242288fc09ed3247c7b4912524913d6e74f8f5ab03f11fc38e892caae355c48c0581d84d25cb297cc26325f1606e6eb82daa38b329417991c4b0333c447709078b02f5ce4a7bcb6929ed5dee4938c4122525dea7b8cc492e893fbe7f78f70b02b19fc33a535f99064d7ac09c4551ef610eac08c3811a35603e48f86410bf215f48fe580da83218149045805b00a247ab80c8d12e015e3e7b5978f24893aae7b79262ae0313bcb804e7b9cf63aac3aa580b99563d1ac04d7251e8d54fe04a953eb00f56846265791af2241e2c02c4f10cfe3a2ac01d07d2be14d063b69340b00326a480654a1917e5282bffd21f1da15ff676892db0b0a41b2bfdd509117e5432ba7c92108aa067cba757f98bee5fde9a692149c7f491cba14e399c7238fabfac6c729255fce2fb934d0c4d3d7ea8488bf22bd3c267848f5eacef1154b3b579ba0665e6abf8d4f72e71579656095e5157d5fbe27784fd23ad5fb64c7915e9e9f247c300867f1e9d5fae7aa924cafd3318c83b57e385625f8abf3cf951f355f9646896caa6032b049808abeacd31f64306857f0b2659a2b1ac5f72c695f8e2289208ad7730acb5d54a18f9a5282bf0d0c71a45490664e8caead77436cb5d8c41248144d668f9134acdf1e7cb3789a30ea55f7e03292d2a4d71ee43c84f5b9cc254aa7c5c92104123e2aa64ce571ca25322b48cc9d2d2152eead594baa93340cc83f8919281a245a6d5cdab1b4e5262af9c09d04de57caae5cdaf1b56572ab35c1a31b5659aaae1c6ed1c9e570a96ac68325a95e7e722979eae3b1f94300971caa373924726951aa4c7498c7ad4f239e463d6a932d26324c93d9e79192649fdf3fbc7b34f099fde3c22884d10924d55f768848c88a0ef4424643525ba4b641da7b7cbb11edd5afe5a496beafb7117449588f108be248299fcea7267d5a269c29688ac931ee4b244fe5a8323f92a83ced71f96541a7f6d2ef1fd94af6a0c92bcaedb5db449156f5adea245a7a4cf49122d) (ReplayFast.packedGroup 6 0x16341ae892b0cfa4c74c4d557f922e622c9695623925221d4b1195e9123200fc494891f0b1a19f4abf94190bee180c4908209230e3ecc96d94392982245a7d9c921041200fc201892b221e3ecca32813130a208e41198ddf1c1a3e2cc208ed3031e060aabfc929123e23442c6867d08064c7473598791daa1b348b589d1123e234498e8e6b28064442b11c92910ea57a448c803f1252247c468858d20da1b1cb1185f72ce2248410494392982245ab11c929123e23442c68ea9215a19f498e8e90abd3247c33e892911a21634af496232afe16e42da8875287d55fe48f89290cfa57a486884ef0b1a21d449487d52afe3a4485655e99252247c468858d0cfa57a4977989d0b7216d443a906d0d8e59c4c428ed0b13b24a449695e9313a48ec49488750e3624b448f867d2f92248422a92bd12522344af4858d1f024bbc836873d219e42acb388ed720fa01bc9858e6b2c5d48ee43a891f0cfa5f244908455257a0d7449589290b1a3e0497788d120da42b4363923b0cea59c476b989b1cd641f4277806f215658bc98557c98d365f22af4c91f2d6624848a289290f9616ec49488752bd2401c48f867d125a6274b5989212dba24a446891452d0a163483690ad0d8e59c476b923b229a11fc0fe9235313639ac09584ef2cb642aa91dc83310621a5c34f923aabd3401c48f892911a224b4c4e96b312424514af489250cfa100c33a96ed23b21a5c23f983d263261da803c91f0cfa24b4c4e96b312425b7449488d10b1a1c6cc47847f229a613434b869f124224a443a89c912524514856917f200e1ed437c8ef8b13b24b4494891f11a2163433e847d313a4bbc1ae836b06da3e0449595e9124a4c4c48b84f1219e21d4c3f589d925a0ac448f867d262e16ec8ec947f2d662482c4dce6b1fe95bb6494891f11a219f4867874b29fd61fe49488d10b1a41b4c3f86c72dda12bcb38568592521b34b4258998d361844c365897a11254bab1dcf6f2c756256157981ca8b702dca2d589380de6142737c29b1cdd624649488750f9661faa50c71d29415f3e43f97ceb11f1c74910588d87ca0a7c886531386560ac4989588ba00a0cc477c588984660a6c14c5887824a3b4ac42c4e9219d620e9d4962d1da9620633e858d230d61fe4948589106e42b2c3ec20b30a943d62778626a69707e49a55035a06a43d2737c23122f543d687a8e7aa6734ce449253d3896645f2bfac7cf2fe93a26494891f2dca163446884ef215a3aa474854df922e2494b1e84bb29be13b4744909127a639ba995c9250f5e4cac492587b91a257a2c3cc91f0b0e461c7479214ad4b39acb524ff592524b248c596cd1fe948ce748918aaddb245c34196eca79b4f3449692330df609b412d942b124948ce9e6923325de247c70ac92d0c0a3ebaaf4c929110257a2b1dd46f2c755b9eac396e6a50311648a55233a79a24b491991450e3a247c8c7c92d0c0a230cc1b5073a29e41cc796523b9f2e60f2b22c45b2c895c564928879124a1e7cb8a86f10f6a47444348eb72005591611e9644a46716ec9e6892d124248cc91d87e1228d429634191d8a477246419a803f1e6224aa919d3cd125a2484308869b0cea19f448f586d8d0619d297dc15b09060f82c1dc1891da5378e01b903ab09724a443a87d520d955f649686052af95cce2598e88ac7730d4b1d8c4f20ee499c64d910924e65ccaa54c88b12714e2649287af307d385e84c892aa7e35e948b053cd8b764f3437d825b04da4fc41a8891f124a3ef43cf867d1c2e41ac9c494190c0a1804301878d30ca488423f914ca71309b41a8825b124a1e7c37d878d23b250ac390981f28fd385e48f867d279a385c12d89251f7a24842fb827108061bec9f89389123200fc19a97f92952024c101901f2c7201b48a48e2330963e22a54c9210bee19f48ec4e23823a0484ae557f9923244e4c2090f100da4b4a9c4c5f70d3619d29f8c9250f3e247c33e8f3b125223442c688812bd24fc4836938925de5fe48a28920a79b16ec20193cd123200fc19a8e23295211fc48f867d1bc650642fb94f51242259c092845520d601c48b189172a1e37a43d18ed301f645026f1d3cd12320cd401f94a908fe247c33e8403306245bcc19891721e2378c969806d30754f362dd93cd295211fc5d0847d196e11ac4c8847316be3d5c48f867d0806476495e914d0c0a17dc3008603165a43c434b869f1aae24845bb8455228a310463d92fb19f261944928c2d225225ec114822b308e561cc378ef9191e151c299854115562b047aa925924b62db4c33926128c63d9cbb8926928de40546268c6320ee326c939923730da40f476b8f13246648ec39090a51ef61e34775812b0f4a463c854586da95211f465b8403123e26449e6867d08fe476495e85f71242451497d8cf90c0a31ec8a686010c0661944929129188230b45d08b5f21e2561c77c854715563d5492c925b16da2cb4c3394632ee251bc6268c6320ee3d5c9308f6724d24054c378c8f193649cc91b85331582611c115822916ee355c34f86971e7661b43008ed7007a59c477f9281282161b691990a5111261b28c7c29d231d61b64378868a467248422a8fc1253a0e449198ecea5033c948f9529d924211540378f872a1e0494bab8ed2a14b30b44928cb716be1c84ae4878d152e1e847cb94af222e429471f8f65195e)) (q (ReplayFast.packedGroup 6 0x51c2790cf211a355e1648c806b2f0939d673a9230b0cb13dc8ab4e47a5de0d24be152e98e3e4ba2c1dc91f09d25b929dbcb3d167e24749db983a9e3f3c0c29f9160a26324840929130a577501c76a4f29925a1ca484c548b923200fca4583351e5158de49688e32c6d4aa6a0c965325522482a91c7a12a4561aeb3c95191da14b16962825b124a247cbd092ef1c2a0d441ae987b12555e8648f97a130d64b1412d826d124a1bec3cf92bb0f1961ae496871d231d55d62e685cb230161eec3d8928a5774b14136825b124a247c7de867d04d609c4390871d0e361c7c97b92bb258a09b438f871b25ee1c74390825b124a247c7778fbd0cfa09ac13886fb080617dc8898ef92a425f2433a900508fe43bcaba891920d643c476392092a1200fc04992d303e25f6c9d997d130d63c0c9b88ee524023b5478f9346a577248483592bb08fe4534c268e4730c95e86962826d04b6249437d942b125a4b1412d892504da1e7c37d878d1256247c33e92c508061c4438d871f25ee45147158451047a24848a497a12f922462b11c925110255c2962d2c5123e588c9778e14ac474b14496891f2c461c748c75623a58a24b448f88c30c0a19f4b1193cd080624ac889983312564b14496891f0c0a19f4b118403264a4d1448f96b3228a24829a2c919007e522c19a92d31e061c74abe934508ba6124c468093012a4144a165833924a0fa42dd83e125ae5becc1990f10906607c0ed916703a65b0422e8e050f1a3be4c2489170f4a40148868f7323c258e4b5990f8b11b246449594831e5203bc7c4986fa10208cc8d4580d865600dc01e8f3328e94aae49688bf255538967f592caacbb413cb2e50f9924204c487c52aba5564592962d2c51c4a245c48f8601301a4b1448f85f712421814a0c962308fa5a5ac06c7a3264612bcb3886f729b538969628e25123e17dc8358920a77f0ab49df4e259c4a4b14a0c962306a24f34201980d0e420ac448f867d0bee1804301892130de2494c4683e90b7644341f09587053a0a8414d847308fe11ac20f94b1229a00b48788f7b025642a2c37c79f209e1e32c06d2c52832588c1a893cd123e19f42fb86010c066034490931708fa11fc235986f209e5a042dc93f0b0df2494c4683e90b764434c37914d053a0a8414d90f108aa42a40928f7300d24c9ebab9196af773dfcbdd4e2582ae057c7bd92c51c4a4c9c49293cd2c460fa4886829b0542423c0ab815b02be4b14a0c8351123e19f42fb914d21e24a740ad92c5211e247c30195f12c464b1448f835108fa4c5aaf8c67d30dd4a7694e95f09c4b247c2fb906b124160362fb892108e6113cc06532782ae057c7bd908f02b64b14b11932727e2247c2fb906b12414fc61a8914d123e1804301986508fa4c5a830c71120c14c9e33e891ea58b588c96293271232247c33e93f101265baa9f8c5bb27e2247c33e9327123200fc7129327066a2462712d3672f4a035471295e8a58b245c34192c50b76245c3d183510806476423f83e127ae0fa4a9e94de9c4b00fc2018e24a7e34fc40af81571ef54fc648f867d2c460d4420193f1124a0fa42dd90d1306661da868d3f1124a4f34b1183e9221a0a8414d840306a216ecc46891f0cfa4c9c48c803f21a261a49f88925279a588c1f4910d06a216ecc46891f0cfa4c9c868913921e25fe414e82a105360fa448c803f06a2100c19d828123aa6104a9c8f932d32061470091a0b0d30f84239847f08d645bcc1890f130d246b49568f8923aa0a04bd25869853a246401f843d2d3261a4a3b8ddb1ee641bc0c29715235d376e6ed8e1121f54ab648c92ad007e100c8d690e72a7237c47674e019c0237ec8d7553992323e2476980612a714fc648f867d27e24c9c48c803f2792024c88994a7227d4f2648f867d264e246401f93c92ab64f2448f867d264e588c1a893cd211e5fe2aadc5bb26ce5e9406a955aabd3246401f84032fa1556e0768ff2a35b41bc8d68e032e2b37ec0c157f9923200fcb9697f8a7934c9c19a8918a27f47642da8eff227d3896712900aa0df382c7008182a7e34c9c48c803f0b760cc404a891f0cfa5e949f893271232588c2dd8331123e19f41a8803f279a6254bfc53f1a6ce035448c80ed066200fc7f95367a6ce4fc2993d32708fe247c33e96eaa64f4c9cb118351080616ec48f867d2f9261dc95e892107d22494c479776a64f588c1a8840308fa16ec158891f0cfa444cbe48f5d23b24af433a9327124241bc87893c903e6615419595e0af4b246401f90112f4a3ca2712ce2522f1448611983b2a1a316ec868513f8f3e4bfc3c6913f21e2413c802912101da3fca868c91f0cfa434423f91d8a1a3247c2c6962306a2100c43a90d1123e1634201962306a221d433e918511a25c54aad9113123d556e1f083e9124a1b3c3cf84b30de24744aad8e6b1d5a3a4427797f320d62482aadc801212613a486750d1922e50dc49283e9258a0f82b8ac91f11a219f4b11835108065f24c3b90550cea24841be83e9071a1a5c8878925311e54343e586cf1dde5c549f4586ba1e261aa8ddc0912375588e49488751252247cb11892d0c0a19f486888d10b1a1f54aad9164ac4716ec494962310ea4bbcaf48919007e24a448f88d10b1a19f483686c7313617dcb3889211dae082483e806b230a50e472f957eb13724a448f88d125de) (ReplayFast.packedGroup 6 0x249c37889250dee1be4a6083070f125de485f955f1db6247cbaa9586a047248448f947f20893fa64948fe9125224b48f795092046027c0cd89172a5e3e6c2a9855512564b24aa9918aa047248cc26891e9fd32484bbc809f122e247cb7197552a12561c90785f91fd2408a91dc9190152248cc26891ea08b613449150bf846e42fa75ec85510a65bb449386f1124a530418387891d7a4114a0495ab2b0e3b6caaf923b2c263bdc2cc9309123948ee4948237217d3af637b86f91d7a581448f4ebd92423af449088552dda249c37889250df2530418387850f121bec91d92bd0cfa247a95ec8552dda530418387850f120c347ae92bd1cd254bcbcc8455087548ee91d867d123d48ee8ec8f5d0cea02aca97852922ae561c76d923b2abd3af649194c12dda3af40cd809f122e1e14a97855510a60c1c3c4830d259610eca84933e9d7b02ac0568853124e1bc449286f9060e1e2418682ff0df645948b8950908be4aacaaf93851db6561c91395911e060b6ca5b823d125652d448e52ab9b5e48eab76c6f70df25bb495592ef124e1bdc37c94c10f1202b405580a912323af4a1d95b325e24acc494887510ca43cca04965b08ba40dcac895a4a8773af404f80a912321e14a6080ab015a4aac37b87890df650ec495809f0152246448b952f0aae156405580ad25de249c17c88e511be238c46b892126b6117cc1e892b11ca248422f88e3015602b49778927113e5694432913d1252230448f583d9f66400cc1e89172a5e15542a992ef07aa44f4494944325921624a5190891e763a94aae91f10ba2477ac1ec86521e65694305891ea8774bbc37b86f9287621d4494954322e2581448f543b922e54bc977943b2a8645c4b02891eaddb248c2dd984d123d40deb02891eacb745c4b02891ea87724ac2aa85532875569649080ad21e6489c48e8f0303fa5694aaf93852cc53af604f89170f0a5304a9780a91232155c2ac80ab015a4aac9778789109e3af497895431256222c444965b206e3ecc880891e9d7b213c04f89170f0a5304a9780a9123215542a980ab015a4aac97789291d7a4acc49592c91c22247ab2dc6f70df245c4b02891ea00f401c4934ebd8f121be437b92ab12524bbc75e88c1123d3af68b29605123d401eb95823d22f54aae97794c10f0a1e2449692ab1246027c05680ab01524accaa1907d123224ac4948875122e54bc2aa85532592401c49488750aae15542ac85531116222483a8ff51d7a596a803c865200e42b2b2dc8cb1271401e2e485cb23bd4aae37b86f90b764aacc26891e9f0336f483e52ab925a4bbca6087850f12027c05680ab0152245ca9792b32a8624642a98555125624a496488752556199429491572b0e160c85652ab8b76027c48b86f70df261b4b38891ea14345e478e8e1b1bee557a97ed2fd122d48ee91d87e1046e4a7485f90a1255548ee495922b255e24a2955d2ab12515306a6089230df21bdc2dd984d123d62767b98fc49c1b4f9c76a577992465484a9586832ef2245ab32d1031b8e5992984c92b26124252a5ac2c9059610ec8b888e5124207f4a5a4fc5924e3f144a9917aa983027c48b84f1123d4b6e43a8ff4b06f60dc4964fb38d2645faabfc92325ee6132b2cc2272cb15eb6bd691ea9d1b39ac746528d925646a44b591a49ff7246c43c84bb1ff5488e911928d1e7d41b648d90f310f241b2a1cc605118245d2bb9c26d124d53eea7d977301fe4202c4dc91b123e16342fe959d217a39ac9a6506d8b0250daaadc12d1d9d4dde2c99376a27f3b4c0c78ef4b10f1c44bdf4ddb924619fcb3891d8a3230a6c8c891b70df6097497195e91bb540fe81f9103006e621a6f0cded1bc206e26e3d1031b8e3c72871d14d1372438aaf4d5e910c14f264938407007e54f4b014df18faa5b1a873c9230c0a529cc2650fb917e60ca73bc91f0c0a247c2c6867d1ced38462c688c1231548ae11c922aae2b24b415897809e63249c1958f30a0df096c4934ddb92564acc11995f6a59f24849b285f7259d4e4e2dd9392b10b621448f52ad9b5e36a47bd845505b541ee493900520f6254c7e253d5910a4f528d6d005065a1e3aa24d0f104060824491944921c55866b0c92049c035f6c4739208a8131854a04532f922e1ea49974f93925a17f44728fa0a78b3edc8818dc7278961be495986f1da55e86bd0891caa7348fcb9c57a1923611fc49189912f42249a8eaccad2a695fe609291031c124272829c8011e4a0ef482e54918c0a52426e8cdd120a557167e595c4a27304948545869824a434aa42c8c10e525212c3bc9210d36506a900cef724015ebe6848cff1a1e58a469297ae9d1b4c747468ed4a1a31154a3e54df924e567c78c91792a7b260c8c94fc79f8e57a64eb885eabe324b422892b3241d4a767dc972ca1870dac8614deb9bd63774170567fab0e59fa9f8cecf1f7255a6a339568a9632da4a318b85273551e63789478adc7247c34696e29f3b245c27887a31f395ae684796b8ad83062448e581fa5e63b42a16c927047a0cacb01806d270d4146195988d847a5902b3ad67512515d0e37d82591c5a249291fcf6124b22cd4bb38b6b247e5d0c48f54c7925608ec1af94c6a68b348ca0ecf0d283960ce496871d22c94f3643a885ea463246419880a92c7147168e28ca2af1f490cbc75721923203b4b90547196ee))) (q (q (ReplayFast.packedGroup 6 0x54244519206afdb24b487797ec9fcb0fd42008936a15f249c19a823d2c053ade684880b1a153aa6494858d10ea3aa2a82c92b08a60d24a82542fa85e3b4a7efc92328ce3f7a73bce770b1a3a447084f43a58a246a6eecddd261556164719585137645c29c6c92d0faa4312bf6c92d2fda426a804c1e320fe426c76e97db1e2a43a26f5c91908aa01c41048e2722c637ac76955a99e9e3bfa705c91b25ee46128ffc9170f4619fc27891ff228142c639290b0a38f082401f8182a59711549658fcb1259616622198589e6324b47ee9098aee75dcc79851e59cb2395c9f995e512313a7e74f91e4a47f496c58d8f62b06b1804c1a5517aa22545a81fd03f1239607e827981eaf1f5e3c48f4e899d12246abefc2852fbd5ff6bfe8928a48b3d449224dc58e223712adec6112b794dde72593769ea33d4491f55699b5255a296fc67f123d54e67a89538a53b36bc94e5879b0f2246a99cd33912355efe38897bea0db393c8364e119c2224a2ba1c26d2e85591620396449cdf39bc4935839b072248a711cda71c4543b68768918b06360c44915847b08e249abf1d7e3125958d634d9634a9933964a645499aabe5262b82c7132e095c2638a9708ab97369cae55675ab3e223a901c367033e51aa8bac92d22ea273c8b250e3a1c6248a915c25724554d8615c81a5012e4d82a04c7332811600649098012405430e15b90c29e3f43c478f5521aa42248abe7c6932f9d5b5638b96d4ae1f1c5cb87566b9b4e59aaae1ce492b855616ac2892ca68736d46d893b6aca736ec6db93b6a65f24ac723910ea797513c46185fd27955e0ebc1892504b2249aa8bc5c321d2170477f9516a37343c434d90d29d7b1ccc99d5783923a0bf41859783123201c41049161007e249abc1d7831d7a2474184830306161bec8dc932f23725e0c48e830906161bec3f096531d7a46e437d87e12726246ab29c9232ca64d0c9ff532f925a5a5c22a892921361f2c4399509265e57a449385c10b860964b3a532f92464ffcb295675925221cc3e5879f1dfe1b3cb3a88371cf54b9e973932f25bd36fe3da91009de31eec4458ef0a60b222498251b9af063af448e830906060c2c37d892b08b604c48dc8dbf238e248c2e2891d1d7a24ac22d813123721bec185830306125e0c6df8e2d1252574449351c78df6057471689292ba2249a6dfc45b125a4824b4b92ef125221cc42f85c52c2146e6495845b2f063af448e830906060c2c37d9653237236fc8e391b91d7a0c24bc1891d0616594c495813108b6382c72687310df6621cad487bb124e096414495d112521f54492879f0d9e38b48048873271a47447518f431d6e42bc44a888e9c170c2c48e8ebd2f060c24b2991b91c1624ac098845b06061bec7f295a928ba249c03782892ba24e1c6d593cf1251471e49692092d2e426c95992ef1252542476c806f238e21cca27885f21d21c6c9514e0b925604c422d86fb0b8638b449495d1124d46e617e8303123a24ac098845b124e08f420391ab232646e470598872ed15e0ebc1826f124d5e0ebc18269124d44ae4948cf922555e0e9c2892306060c24bc18f4d1db2247c0d097551e2e3852baad419294e246a7a6d38506060c24bc1891f28323b3c7a69755294e246abaac19f1db6248c48e8fcb231e45144935783af0624b275ec26d124d38967e58e24ae835f6c22a96a0a2034404ba04dc9a2f637248bc56eda476246abbcc7d51ef161962709864acc754c476951ff9cd247fa6fccdf92cc5530648b86831cd148ee37c86f72476530449185bb2ef1530604f891724761e24a6086f90dee5bb475e8919124e1bc44928307123e5d5434695871db61604aaf94fd217e2344494523b8f121e14a6086f90dee5bb475e891924760c1c18682f90df624847f491ef1fd21be437b96ed1d7a246437886fb204621648738925060e249c3f0892b24563c5c49082ff05f2027caaf8917123e4a4422d8fc8a1cf439c48f50238f121be437b90232aba1bdc37c984d0df60c1c3788925124e5bb47f4981d1242117c811878529821be437b8ebd123248ec17f82f9214a027c056952f0ab2155caaf93851db6561c8e69291123d47367e488df11ae4d6c8e6908f255547368e6812b1239613648b809f124616ecc26891eaabb22d4b02891ea3df24b48f795092f3a247c7538f3b2bda027cbc089172a5e4c8cbed84530d1a4224aae858725c642ac7498e871d1e478c42c8ef4abdb248c2dd984ca39b4734a6b891f2c0a57b27e4c927124a24aca82972b025e08f49758fc921ca370ca3a52ab82c62192c0ec2293039408e490878929821be437b96ed1d7a246449386f1124a0c1c18682ff0df65424811845f1142227c95586f90dee027c49185bb309a247a955c917214a02b405592ab2abe4e1476d9587244e564478182db296e08f449594b51239408e37c86f7204624843c486f90dee5bb485294e52a120c1c186891f137645c422a843aa047245c04f89230b76613448f4fe99242530437c86f72dda24a47f490232bd6245a852c9230b763fac8525023813e248c2dd984d123d57ae48f858d2c0a1a34af54fe9860e0c34a3f89230b76613448f4ebd8152248c2dd984d123d48ee37b86f910aa48ec427885510a65bb437b86f929820c1c3c28789061a3af44968fe91d7a2154b7686f70df20c1c18690232dda) (ReplayFast.packedGroup 6 0x4f6a6ffc1251bfd37ee1f4840307c1380e7018dfb220556462729590af135e248828925123e3ef448d5105923e078cbc48917220a24840ec8feb2502246448e867f0f4613c473485f729563e7405080a5124e13c43d197c3215e3b6c48d892b095e3bfcbcc95fd2a194e0e8b693831235441648d81df03c65e240ec8feb03ae07449408919220a02940509899123e245c3d194ab095e13c4a6086831f3a52fc0ec81e32502246405298991b5e48d2a5fcecf1db6536c77f86f72ce25e64a86518589764612c4ccfeb03b2077c0eb81d1250224648829789014a028448d8917124e626448f84f111863ef449297c3297e4ad448e4df3925637cc1bf936caf7b154c3b697bcb027398c7c75899b1325372940d28103c63fac0ec9789122e246c341891f30263b5c05687a31f3a5acc490988f08aa56243c68f850a561bdcab997feb02707640ef81e32f123fac48b9281123a604c4939281123a542448d9789122e1a0cab9891f03c63facab393170c06561cae4556792365e2448b86832ae6247c0ec81df0b7645b4a6b9567256a248434d9814aacf246c2dd97891fd6559c48b868321625f0c76c8f9d302a561c2998ef8b027604c48d92d52a19604e490950d3026525c95a4f6ba86a2d7c7b28f61276a38fc48f8f6b248a5a74a6c8ee5276d55ceab9891ea5035e2448b84f1123d559e48d8925264a247ab1ed63d123542c60568f332e5a557a7f5c91b125a1c747f58919123a42bc495918f123d526e11b907ab133186430b95869fd75e2449689271fd65bb448b86830b766264a4d8674b133245c496989912421e8c38e87970f6a1a0c34b86652162150448e90b5258a451478b90c1244a400c8b84feb922e1a0c496871d0f4653743c887bb0f6a16ec96a86f90dee24847f5891d0cea3d0c8a2869721621f84c1b9567117622dc801935b22653a4e4449002af13024c48c81e303b25e24390871d2ce624b422a891f12425acc48d4e818c06561abc4d7891d02027cbbb8925012624644938e93012e026c0f181df03b2246ca8697c30716247cb599280af133a04749809f2eee249448d85bb07d2024c48c892725c6025c04d96a712561f84aae95a722661bdc7f597c31db63b44bc48ef10fc216ec3cc87a1294a235cb109002a94b529448f57898f22247cbc492d6ac435884b78c6970ce95aa62299107924204c48834e819236024c48c892703be07640eb891f2afa463cb5997db1256248448e8131080e371c8834e939d26247c496871d231e5a9c4954e9383c607647498e81013e024c48c81e303be076404d96a903ae246c7bd89852de2249c08e8def123e5acc49090d3123a0b44167806931393a068af843b2fb6247c38e81e303b252943f08f9f12555bc648f96b32503248495a891c9d27246c04f891f012624640f1892703b2026c04b96a91d261ee4b878ef92b0e3b6cbe14e93812624640f181df013e247cb5989211d261c84bbb8419087e10f449381d901365aa40eb8f7b2d864a048868391256a2472940c9211ee601a48cb81bd1bda50c4940833305060b72749c91f2a12027c049891903c6077c49381d90136025cb5481d7123619f4b5989211d2657fc20d8605123a5f0cb6192b50256535c1c8919521765bc48864e93923e5acca3f8920ad532494aff892d2d52115448f89212d66246ab61c11d2d853a3e2dd891a9e271be47894ead8a02248434d88ef0c1e4e52c42c91f0cfa6212ab8d59f29c5410e49185bb2085624ec498920a3c71bc4716538fa71e24aab49c6fb215d503e0fa81f0a78b248409594f4a47348e4495584185ee1e943c653459a2649f49a254c7923a24ac09883fd298e01a4c2093c4b0d7413c3c75389812a1e2abe1d5431d9e3decb96c2292e593e7e2288f9ea01f1144807532b924a57fc492932b0c0a182c30488c10b1a1c7436787d5100250642fe89212f864e2448b891d0c0a182c30496790bfa2484a0c95db1c595f0e49286cf2712245cb3c89230faa5f0c2df908f30d6247479281fd29ce503caed96932ba65f6c406959f12560ef48f1540fac1a24928f1c13123554cae49286f1124a1e7c460871d124a4cac48b91e3281e1b3c2c687d510024cc4ab891cf1d5a3a3c7498ed509de3a02747c6cf118216343ea88010e3a3a3ca2789171d7642f47588eb5225a5ed285ed0bd275d3aee4608eef0d9e16343ea88011d5a1c7474784ef1daa212475d893911821f542c686cf10023ab49c88ed4a81f1f5445a916511c23b04490940f257e21a4bd096111239478eaff809f124619f42dd8f5c9d1f3aec3ab86271d7e3ad47d156238966588a743c92d0f9a3de2955c9290f9653fab74d8772dd2506a8e4c58723915fbe9a68f912fde3b528e6c4ef23ad5c163f19704a14b1bc4aae4fdb89fa1db43b25569813600b4ab45103923a440c4a98fdab03b248c2dd955d0dee1be4822555d8b7657a2c26d84d21e6557437c95e8b09b1f8c37b8866aabb43cc81e8864ae2f248ca0c971723b13f26bbb8c41185a59f2873c9190a0a1ee434d9158a1074ea484193b6aa5b1844a96502388ee6152a3bc7292b095cbe37b86f92e5d5f66bec9476a3df066ca7bc91f16be53da8bac7d522e93fa646886450ef2211c77650bfacca049c7695755923624a42c688751d5243cc9194f4d8e225ed28bac8c122e94a8e0198efa9b57)) (q (ReplayFast.packedGroup 6 0x55de6fb8f1ca91f1bc4a4758139232155472986650cbe604c99b57bd89da5ef2be7c9290d0621d4be79576b0db567c6e35541aa82247abd6c67b2f9a5eb2798d2752b3e3c7272fd183135e4632bd6c92b2f5a219289ecc35227958de3c789cd0f1948e63d4986aaa835504302892d0c06180432f86692f1224a491c836d06d6557c819907f1232245c3dc9636a4735e24494891b2a82180c30092ef2b0e5b1ab1bd5592a05550697797891252550448b809b013e024c04b89192c6e45d4959892b2472397caa0891701264ca448c4e5f9236577c43a955d10ca561caab88091cbd457e37888732bd148e648c87b90b82170c9949502ac6f41f4977892d2c6e1ca491c513f9c1244faaa0c67f25de5e2449481df03b2075c8ba954122be3cc480287b91232024c05280a120fa61b499d8ef730514cee3c189cd12565224ac384e52676619473487630ec25642798cf311ee9564696491e8b05324ac494891d2b6e53d4a809828a2bf07640eb836706ca40cc48c9635123a24848af93d1124d55062dd891aaf1f2d7cbc757238b825c8a798cf31015602b4bc48929256645d2798cf31015224642ac85570aaa154c05580ad0cfe4bbcbc4892903b2075c4959637259241f48b995412c6a56443c495e928c2231c46e945f211255543b88ef71c2e3bb2ac8d78925de19fc05489192c6e02ac056907d22e65504ac885590aae24a439386f72bd2546ca30945f2111564649398150a5e24742aa85532b221ee417f94771252595c76d971d2abe422470d8fc52542479ab2bced12cae617a798c67f013e3e7270bc65b2139595e28c8f12aa8302a448c95910b823712999d3331231397e49488d12e1e42b48c185850d8e5c448748e5f10bd517e49488c70b16194c85d517391d61a7c4459172ad9b24a446896cd28be42b2850d275214151de6e08e1f2f1224a40ef81d903ae51dc48c80a1206655041ee92ef0df624746fb8edb1b8224b4959892b2b6e217443385c329de4f14477950121d21b64b2b9492a2eb45d44965541a90a55048ba55b7ab3e56daa3bc30b281944f6bbd8c82a2bf4acc6ea9850af135e248af913d125a0d641ad955f20fe40cc48b940d123144f68af913d012e02ac0508917281a246289ed789227a02b4978892b2a86457c9779477123d44f68af97890e5244f48af87292f121ee4ad7948d1c2e3b6c1a6835b1e6224aa70bd78922be1ca470b9498a27b246405292f12a8624ac89e90989c2f0d641a58e16a2bf457c0f181d925963764a3e8605123d51f6496967308aa24842fb891ea5975e248af92cb06b20d6caaf907f122e51f4aa18ed703c607648a086f72ce2247a8a0c98d2b92426c22a89210bee247aa3ec6170c325be2965d15f125a181448f513d8c32185c3349789014a44f4ac38927066a61b2712c92704b2627284fd7db213d457e8af80ad2f1202acaa1809f220a24b28a3d6652139457e8af89192f124bbc0eb9147124201c471285c10b864b2c6fc90331c42386ca3e89269c4b457c48c9147124201c405297890142550c496913d25de075c493833530da1be4712892100e24bbc7108e1b05b65f6c84f4e258dee40cc76d8e251bf161b605081df03ae418cacf8f1930d9451e48c80a52f120284aa192f112564bbc8a3586d9e3a37dc81993171c3645e28afd78922be24b41ac835b20fe245c3d181e303b2246c2dd986d0d36248422a96730e4256242999141123d4c5e70f8dc11d9d457ebc492ef123e441404d80972a863852882c91f0e3a230c8ff511dad064474a6c578983b2078cbc486fb220a246404980a9123e245c33f87a329ba5e7c278878d29561c8438d915f2a124c5c9c15105a20a5e24a1589272a4e246c48f892504b609643f086fb0b7643049128ef10c0a4b5c34b8ef90e3a36faa93d7890df650ac8828925124e096449596a729ba245aa15c92703b2078cbc49105124a50aca938917125a1bec12d891b0b7651fc77c8721200a1e343d2950d1f7a247c495867d2d6657a497196c3124210f421f8985220a2494bc481df012e3ee448d85bb130607640eb959f2046247495a812b29ae0e44881909d21a63bcc8db8e1305820644a2d56c3aba61f8cb6186032b2614f496b56c383be441449281d903c65e24a159527122e025c7dc891b04b616ec37d947f1df21ee47de892b2bd221d467c891f2d662484b6192e316ee342463d950d0e421e343d28c8f1db634ac4c1809315562a5c7078cb71aae30b4768942929e6496492d940b16be2db493080b7005e2afcb6890c716362cb4c3394351ed652c471f92652c7553ce8db8391256a2472a3fc91f2d6651fc49055278df6549c48f867f1c0a5e7c38d947f21d25f24490542b86165e22882d789061644127dfc7af1f7d44168828926ad2b24640199694ac7b4ce476a5105a20a24640498917123e19fc278963ca20b5e2488286fb03c60764a1594f324421c6c38f8721123e248498b869b2622246a882d1051236429643c90a4a91f1ea4a4789cd0f1d44168829789061624ac37d8fbd2f120c2c49586fb2d4e245c3d4904b2092249c87495d9123d441648c9789061624ac37d81e303b2024c48b948f0e42441422894dd24113ef649681e303b25a9c22889172a4e4822aecd6352bb14416bc4830b0126245c37d94dd125950161f49404a91f1bc4a4753db87d2) (q (ReplayFast.packedGroup 6 0x5d5c79d9087293e460aad4c91f122e56a48ff5105af1224a40ec81e32ff6247cb53845123fe441439092089f3707649e290329cef24a448f88c1123621d4754867d1ced5216b7686f11df15bc633b96f0aa830ac415a925c9c0338d4c3a56ed83c6027c054891712320764b7687a30f2e623c38f871b124243a4b1a891ea91f248403490d3123e5f6c22a9438a4431c7c9ec5563923e558c48b809f012624643dc92210f161be437b97891252523c495809b1c022484aa081e303b259c4a4297111db648d2910ce01124255040f181d90e524882a47d5632d4e245aab1c92703b2078caa095631c022484a47892d1f3624740eb81df080e24840989829217e00fc1198919309e5034719830105f645ea85fc9210262371ca3298511bbe42faa47d48f12321ee47008921123a558c098956503be07640eb892708b6101c869919530523c0c6ef966524ea3b94a62548faf1224a47008921123a558c09881df03b2075c054948f124a249c20391c708b6434c8cc806501ae38246f186fb04b637c448d5747a1d224a43e588750b1a5b1c43295a72316561c404967129115616ac2892ca84b3104ad08c4d24ce509480a9077193649cc91b927b195e55bca678d131a463c348108f092e8e3d1468f8d0f19fa54d4655913d192d558e3d187112ac65b2c72a892b2f1224a47b6809f0152604cb1393c29edb380449084e72f1224a4495954103c60764a068e0512321bdc37c9587014a3db476d9234aac75b2cbc4892912561f2c48e90750ed61d9cab1940d0f22246449387b70eb23d0c0498e690cc219ec34397ad11123e62ab1ce552aca027c0548e69123219742aa9563266d4f0e7008921013e02a4b658e552a825e24494892b30264f0c0f181d91f055b2ebc489292aca1c443d196cb11a2247a876d4a312353806bc48e0121da024c48b93951e9e24a2876c71121da5594bc489291232439c34d85050f724f9c7c895b511de1d9436b8e0d1daa4f0431e8e75103a5b9c48d55b583b2078cbc489292a825594ada89172d4e24aa8c1c9291fae460aadac7112b6a59a2700d5652a825e2449481e303b2027c0548e01122e59a4adad7fb2b69380687680a9123207640f195410e321c549048e01222a5e244948f5f0d36027c48b956503be075c4938fd903c655040ec87152fc53f667ec9275299a24ac3e5871312321a6c48b96d51e624f7474f875f0a6260ac7c78e2e9fb324a449587cb266e5a1448d51159dee06b488a5829b0522472c3bc68330ed46168c2891a9c1b2464282869b1c1959a648c908921cd61de2dd8674a66724ac79887cb23d5383687387b91cfa38327c7cf8f1cba4cca876c5f7123d5596493956512425e2449490ed122e61dc48c80a92cd24e52756c59722e724ac41b87cb23d14e563d196d52b0e58daa77c03f240561dec3b81d903c65504ab290ed122e2484282869b281a53bc9ca86112fc561de495956512421414477859730ee247aa77d0ed122e07640f195412aca503449088e72fc543b6ab289212f12078c0ef81d903ae026c04f8093012e24643dc90e721da248449494ef24ea24842829203125623bc2cb96e9123d53be7679669123a3b7493a89210d361ee47718e571ca653bc49085050d36396c7298929106e1f2c8b98ead11de165cac391f92c6e19247ec864d1d66518485654ef925608e42038f1d1dee3be437d86f10df243ac7a0892529de54ac7b984c724d6600408192870a363acc3248574a40724740969829880e3c72ab2d7891252559448b809f01262464c1492032d4e24aac14d789125260a497198712aca5a9c48b5871925620dc3e590ad0b16247ac14c92d03b2077c0f197892a82559448b809f0126249cc1489190f721c443c586fb24d661c472b8e53125246f47eb8928a37b46f449697891252078c0ec95092416114c49587cb138624a441b918d0b16247a8ded1bd125220dc3e5918b0b16247a8dec92b1f36114c8de8f3b1c32532c83f51bd8f4a5e2449481df237a5a2c48d85bb0b12509c8c454cba99648f4a355829af1224a449398292aca245c04f959f012624643dc97d3124e101c48e57d392561f2cbe98e81125224ac3e589272b3e20dc8008e833052526442890aca933567c4948fd710c93a063c5885d0b8653ba901c7b90e525234a42891eaacb559433f891eaacb5594bc489290b16247aab2d565240604c448e5203a406523c4929565124e5504bc4892903c607640eb8e8129325e2449495652d92230448f56c98e525e2449487d51cb6394c0ec81d72d9252f48ca962f217552667cd8dd91f7250343d1949912323ddc11c96031239581e11c9606a177247c30290ba9d033b6c48f8e810faa1ca44608605297a116c85d865523293a0648f892d1f36114c390920b2a1238147409804a407559449395412f1224a40f181df03b2075c05692032aca4cecbc4892903be1f5448d88750b761a0c2c4922f284e461a901c92d2fce04bc90194d7295a246c43a85bb220650bc8c354278bd2509abf3d7e712595596bc4892912561f2cab288e30e52524448f5565aaca2464a06892d2a82078c0ec8f82aacb5e24494892b01521e8c388956529da58dc37c891f2e3a234427896712b0e586ca5c533ba676249ac14c40312394cee7a1891ca85f17a448d53dd92321a6c9ee4de3924e3dcc2038de3285d) (ReplayFast.packedGroup 6 0x249c11e832b22f2614c781909f05b550268b9988f12565a9c48b93330dee247cadec67f2b7a1394a045333a0b61e2c39890e92c6a247a8b9d88f12565a9ca429789125224b41b383652abe4a7648b8f4f1d9555de48e8927066a00fc8bc9577262d585638e953ab11f5214bc4892903b2623cb0a9485253a5e244949173106a4ccc8438ee5311e24b40ef81d903ae55b4a42929d2f1224a48b98835210e075c0ef9789290a623c496929d2e5245cc34d8929106a4bbc8f5869b2f12077c0eb95b71e62454c27f89291df2561cb91891ea3d747ac41783a306ce0d942cc8f1d206649d48a984ff293d55b6490909d08aa434c0349664ac2b246404980a9122e585448f8ef725de24a476585c12ad958564969615123e5c8c76554b3a966537a765cef90f461be477f8790ac2b248422a9614a6674bbcacf83a323d5421e9778ef7074a47a2b6fcef92dbe3dea8b9d29d311e24b4a4292ef2f1224a40ef81d903ae45cc843883726663b2476586972e825ea48ff898f21fe41cc97797891252077c0eb95b71fc2246a839d07322b23cc498a84ff26a647b496485991cce561cc1591f6a3ff075cc47892d22e65e24494948525de077c8ff80a5014241f4adb8fe1123547fe0eb81d9311e24b48b9908726661a5cbc489291d925d04bd48ecb106e4a74a4292ef03be41cc8ac84f909fe4b2487f91ff0982399c79893531c5e47dc37b982aaf53248422a90d32c2a5ea2843d48525de5e24843549fab0e3be2999d485311e5ca48b993332f1224a441b892d25de43fc7f0891aa1ff077c0ec81d707b20db41b58f1d20fe40cc93a8dbd122e41f4844947b1f0d4ccebc4892911162024419883125de4ccc38d90fea2e75ca494e988f125a521497797891252077c0eb8ef7074a47a48f691732b3e527c22a89210d364234496845512421a6c4458ef72f1224a4765974125ea3b5484580970142245c839867b1cce47dc31f891ea11724b46fb845512421a6cbc4892911165d0477b92f51daa3b2c8458ef7125a1154490869b25ea3b5476f8f151116567c1d28df725de5e244948edd1b520dac874915f124a518478d813d02724a0c7a596cd2f1224a4ba08ee71d9624b422a89210d36108420b81d7124e077c0ec809b0126025c804907d20e6456498b915f24ea4c544928fa729c63b5414f8e670325422e83f9033122e41cc33d8e6723ee18fc48f508da11a222cacf83a51bee5e2449481df03ae36b404b80a1122e422c98792750f1e37f442b8f1b21ba4a141ba508da11a37f47c09460a11b5e24494888b1bee20cc41883a51dee4bbc78d908d20fe3b74999508da11a0dcc09e92831252222c96e8925122e5b349878da90f1e215c86e549faf1224a494e9485074a3bdc8f6959f2ac6075cc47892d124e247444592ef23d237dcb9481df03b2527cbc48929253a52141d28ef722e647b497791e91bee5ca4a3c9089124a5654ab197291d5a51e4492978912524a74a4283a51dee45cc84491ed124e2474445959f25de47a40ef81d903ae49d46fe90a129c60a8c87682811ee60cd490d8de72eae5544906930b05ea1a6cadf84ff1df256243d195171eb6474cbe650edaf1224a4a4297291bee4a741d28ef723da567c93a90a122e645e470d907f211243b2acad59501b640cc70d94deab2b222c77b89292b2a453c8a8930f0cce19943c8878f1ce6561caab891ea93f245c04d8093012e3dec98b949f1d961a5cba0915920e63c0c93a94b71f4e37f4a7194f92eae4c2c8c18ef8a93f37dc83f8edd11165e24494883310623bdc9779332a5eb4bd449056cd9d9e02bc70d80db29bd460e8c1891ea5bb1bc496e878ea8c3247477b812512423c5448d8fe9ad8e4b94ac3533392523be487f8f9710aa1be438f967f123e59c4aab57cdaf9a19d2850c6fb1df13ab63909588a1db247c33f8f9caaa33c0c03495bf12415ca60ec9789290a4bbcc47892d013e0ac4b9495512a1243b2b94d72903ae623c496888b2f1224a4a4292ef253a02a405580ad2566027c48b81df08aa248475690a1106a47a477b93332b2a51ec2ac891f1fd25184b6650a18d36567c04f89170152077c0eb9089211642846fb8f30ae535214055988f125a02b483e978912524bbc7f0891aa53b4a7404f988f125a52140ec82b12fb65544a8492ef2f124b9c48f50ed923e4b9e48b867f25ce24a43d194ab09e23e7498d8e692d164b2487696cd1e764b8cb94529daf124a7448b89291df2562437c8f4f1dfd4a76a42929d100a527a8c1d7612e46561aa4fd2ef2f12421e494891b10ea42b42c6891ea53b5e24494948525de026cc47892d012e41f448d8fe190ea3f82c47d48525de5e2448d85bb1ced5d06765855d1e5941ce83989189fef21d47fb51ff87460e9478e927523fd428649381df03ae02ac054832b270e4284a3d548d917e1c74a4693e8addb1c74b7651ff9232453c8a88f0323715216a42891cab531c84b76c7a30f215a363ce8790a01f403c496541392521f3436594132d195216a4289252dda249c48f95632f1224a40f181d903ae5fec7a18ef90dee1be4b3893cf2b52247cbc489290f961f644958eff2d4e47faad4d105125656a404d8093012e2464ba0988f1dfe5c8c4905741ae82392cba3891aae83561c79584e92ec23c0c490974121a6465c09581251d9e3dec91a929d296e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x558c0ef81d903ae10a4bb4929d200a370483e956308520b8cbc489291c6245ec37d8df112355da6a5089212c8224748a3903f1bee05a40929769262e0a629c6d38d080e24729c6c91d271a078c0ec9563263e53bcb538917047a4a7480281df03ae3c5418580a9060e37248bd89192c825234b244f1583c6076498f94ef2d4e245c78a931f1b5e36a46d695632d4e245c11e97891252077c0ec929d03ae078c71096ab2d3e51a486b80aea8d3078c0ec9563263e53bc6d78da91b5a5a9c48b823d253a40140ef81d7056e0d94a3496411e7a04c473b9644ad5753bc80295f5047a248487c96ab0262591403496651cee38cc70e8fc49e2b5a4c48c538daf1224a422d892108a25f6c9c6891e9c43078c0ec956329de5a9c48b929d200a077c0eb8e211c3e590478a82e29cef5904a468dc728e953be6d78da9125a0d947be531faac65a9c11e978912524a7480281df03b2075c0f1931f123a101ca778e77125a1144b2198851b4e04b41b3966b22060ecca8697e31f7a380c41c8e3d1c7602bc37d80b322f6411c71983d0b10b40147678dc19b82621273bd789263e24a43e6891b0b7639daa77c91d29de40ca98fd6a703c6076498f988f125a245c22892092b921be437b94d3220a24b2c47d31f2ac65a9c48b978912524a7480281df03a2075c0f1988f1b8224747bc91450faa2464490915b28961cc4ade891ea89708f4a2593092c86556ac47d31f2ac608f4bc48929253a401448e84070faa623cb219095025a5ff4767588faf1224a4bed84512872247a946c92b04660ee4946517396ee2dfa859d7610f4659fa933d26718823132956c33500e208dc95658539ec24932c14c13130515506076806701d5521e48e8131290d47be4918ba323de5ce2a85c7112a155a8e59a9766a7175dc47b791ef1741397e72f8928ae6b5cd44904e9d8df256b2999c85f2bd24bb2973c9271b7236ec9734fb78e420ac43c6587d88ea61f2ad8c8e30e2a22d2b6bd6d7122d579eaf38928a15f24a43e790e0a2b75064308915aab07249425d9582a3b7248c34d91da9c5724ac2038e2aa6732494378891b124a21e499c540584b65012b4fc0d901b651a282dcb8317313a6e493823d08a2590c74d4f799256247405496a72d26245a8eec91b0b7639dab49d69329b94ce648b89250f5212ecb79933923b94c7e495931f12563de4493840712394c7ebc48929014a028495981d9123a57d498f4ddf9bbe37b41704f79aac624ac977929d200a5e244948927047a3de494e892b2ac65a9cbc4892903be07640eb92ef122e24ac82d97db2d3e11447d0892d1182247a82dc92b124e08f4802964320b640144958927047a590c48c90af085256c2857c2e32c8256c478a8dc125653de6490845b2c863a6c496871d1ef2247a82dc92d1d370d9c9599317310b36f48bc55b1a5de56c278ac927047a24747e284071c623724769948d923a36ec093891b25aa451abfecdbd28214ba649492e92ff95216ade8918a1d343a4b3c8e2ca10758b484155f98e6622d294ec91b253a5e2449495f90f9a2474493948524764b14b635485af1224a4a42891d253a57e448d89270f9a4b14a4688171fed4b9e1958e24abf357e448b809312325e24494929d290a4b9c78a81e32f12521494e95f9122e027c0ec809b25ce24a43e5892d08aa6214b6f909b2a12247c48d96c71d365d1a78ac91b12421f2c7f08f152d8d62167268e452f1224a448f9671310a246a78ad2e5103a205c78a9586a5cf249c7a1891c9e9f1e8cad4c4f10a4d57e649695f9056256a2afcd78912524a7449681e303b257e4bc489291e9e5424bc48929253a1f2c04f80a912324b9c48f4f4f9e9e3b2aafcd09b08aa2484afc809f01522464bc48929253a1f2c48f88d125cd57e67659723123d4a760f181d912565a9c48b929d2bf24a7449596a7122e24740ef81d903ae249c48d905b25aa246405090af007e480c8a455f9925a0d74afc505b925624744909145123a248487c8dd52af54a7694e891d20b64a740ec81e312565a9c48b95f91f6e02a448c92d51235416e4909145124d3ede0ec81e312565a9c48b929d2bf25a9cb768916abf324b4bf1845124121e8c3908790a53b24acb53978912524a7449596a7122e24740ef81d903ae57e44928fb725de24acb538917123a521479281df03ae416c49580ab015a4accbc495f51251416e82d93331d3656f448f505b9232028484f905b0f163a74874938b2aed3ede49096ab21f204c40348fb72dd94a76496836706ca557c94e4fb7924e09647db55f9a5de558c49596a7122e521479297891252077c0ec81d728f257e405680ab01524acc48c96a30c22550434d98531c5a17042e190b31da23a747bc891ea167246427f90b2ad4724acafc891d12425aac87c845b026201a478191ab2cca5a8c71986fb124e0cac7e25485af1224a4a4292ef22e6623c214871d1ef2247ac47c1d703be623c49590fb124224740ec956321f201a4098845b2d56585471a8926ac2b623c49596a722e6585448b56a3ad4638b4798866722a538d648e892b047a101c9f691ab1c6a59927dbc91d124e0cac2038e6f2cc955eeabd8dbd1f6d43ee8b9988f1256521497797891252184487d988f12565214bc48929281202b405592b32be943ee48c80a501424acc87d509f8df642bac29c91d0df6) (ReplayFast.packedGroup 6 0x2a5a7f9cb6f16d64462b5ed6bd16363d8c92d940b123e2d7c5b6926124ca52c49da8f55155a246c5968b352ece37e4c4e96b31fe54b8609895d09fe73fcc5cc4df992422dd4892905ab13b5a749a1962d22395ef632197bcb10b08ac88656bd96363d8c92d8ba329223d9ab3bc92d0e3a4f647d896f8a923502c9308b5f16d93fce5bb8b82a89b502c5b792609fbb3f74a26539b96de2e0c9cd532d924e3d54555891d007e0cd49968ff2af37502cbcd9260aedb248c34d976caf372d7c5b64df796ea2484a05925f24c244945b08b6c9c37096413690a5124955deac38868a85b24ac4938e2b28594b962159893256544ae17691b4b0473bdc2cc891d124207f47c35243a486608aa8fccf924de48dca8f912aadf719f4b7d576992320cc4bc25471a7262492c11d82328e15e1648c803f2f095c8e4379132a59f1a5496755bba52e56eabacc919007e5d627fbc92100e208248988ff71f125c8c76952ffa1e207f497f560f9232024c0ff960ea3bb24640499016a70324740c79380b07316ecc1c5381923a08249c050af92522344857543985623e7ab6cd6d91259475e27786430eda475a974c92d1e2e3ebab72c91f09de5b92748c3172a7d4c660b5919ea90f247401f8407290d4f5e2038f2ea1ab24ac11c95f6a23f248c2dd911ea7b318549ec568d8f665a32747d295252e47526ecc26308fa0f82bf9c25b02b637ea88fd11f12454a764968e1513b25a82a4dd49b124d382e48d8e491c8a22042598e0aa193567c93a8f2ea79701bc9e581b89cbf328c3bb8ca4a99b247401f94ccaafb24b438a957c9deb246c43a8ef4aff724943d79582ae173104493926724d25c2ca37561d84563b4a9a2d4cf26894346049892103fe066c868807108aa0cd4118961d1fee5fec7695723806603aabfdc0ef006a03aa797c92706563cba7ebceff0f2d5bde46d96f6a65b3d8454a8f552a822aaa9c6d4b12ee150de48d8879286d5bfe1c683932dfd4ec6a9a935127613e6e37d978329b948d648f92351f365e24494938d125607640f1932d246a19fc9c6892b2f1224a47eb8e531caa5fecb9187a309e239a404f8093123242cc25592c6a65b2494439932caff73f5c4908e551ca648d433f891d0f4613c4734906b258e12d448d4fd7af1224a47eb978912524e3449587cb03c607647cd97fb1cbe43249c6892b2f1224a43e581e303b23e6cbfd92350cfe24740ef81d71dc23964275929d0f9624746dd97f312354a7694e8db52fe6246a94ecee11ee643249c6892b123a48d494e90051da608c4712907b0df657a42e185c129b5397e9648e5f2316162c3668ed4afe71634bf98dd8a193078c0ec978912523e6cbfd92350cfe24749c6892b253a40140ef81d70806432412d8e8f0f960f8486a891b27ae4c6425a858d1d523a44c238e6f1dc213ac76997f32ff143269c6892b1f3648d40f197891252249443981d926595feea8488c12a194cb64928929265a5fec367871b21924ba291ac91b246a4b1448e5235922e024c48c923512365acc48f5235af1224a49c6892b0f96248491a97db08aa24b4a1c891ea46b3e6c9c6892b246a5e24494938d12561f2c8ee523583ae0764490891d122e5e2449487cb0136078c91a8edb0256434c781891f243e561cb63891a9f37247448d8f9b0b765da449692e506d60db483f9033122e2464b1a891ea5cb078cbc489291f364e3449588750b764b9497781df03b207440eb955d10ca561cacf8ed92aee3e6cb59891eaaef2464abb95b71c3637dcbcd4dff9bfe24827cdd769125a3e6c48c956312421154977938d12565e24494929d200a077c0ec81d712365244b3b96bd310a42946ec89251b765b1c37d989cb10b100c1b59884a923558c118891b2ed224b4490845503ae4bbc9c6892b2f1224a494e900503be0764a48929d2ed224b47cd89190f76386c490845525de4e3449597891252075c1688df920fe245c97097cf0b1a247aa48cff7258a376685289251fc25b1cacf86fb2ff2611c769589da00a6274b5ec92100d25af48cb588586da6212c2ac40d30a93fde49080691bbe465a7cdc9212ac64ab47cd576992364bbcbc489292ed2567c7fb92c512395da6bb4938d12565e246ec809701422464472891725de24a448f94910e6256f26ecd29d2ed2028448c8097122e37646ea8ed9271a24acbc48929200a558c0ef81d903ae248448e97f91e3a36c46da8dc7006e40fc48d8dd10d06538c8c986fb1e4a37c443a825b124a1ea496c941325ee461278ed0051e3a108c99394809e3b4bbc70a891eaff32474bfc8920aed34e34bc4929d200a558c0ef81d903ae5da470d8f1d124a523c76793171b7a40ec49594a1125140ee81d892b125237f47b993270e3a3a1c48f5327924201a42118429264d523e6fb976904624e34bc4892903be07640eb92ef12565284a474f1daed2386c78e938d12565da4118985d25de5e240ef81d903ae3b6c6fb8da72b8a247a6d3cdf725de24a448f948f1182369c76d92ef21893c76bc4892903be075c7678dbd0de23c74a838ef7204a246aae2d38d12565e2449481df03b2075c72295c5291d431647290c527fa41f439890e8b0bb181448f548fa91e451a8c2c91712364614c2e8ffeaed35da4bed92ef08465e244949439123d5da6bb4891f25de3852bb4d29d200a4e3449597891252)) (q (ReplayFast.packedGroup 6 0x3efc76851cb8202472a9c9c92d08aa5c527ddd00506561e526fbc927053a0c948bd5437a832066c7d7891ead7f1e9418b878ca547246407792a2a26f3bfc83a4dfdab3e37f489b54718df60964a384f619ec25afc5969852ae732d7c48f96672e7244945bb9748a5274a4c64b50b7ace6482449492ef216d4e5ec3c931d2dfb3b5496496fcb07300bc975532da65a120cc1c891ea65b4cb448f5457923a00fc1018dfcaf2f2c6c7aa532da65a16ec49184810b6e16fc3f097972c0a26ec37795d30fc2515c9cb881722d15e5e99685bb124616dc2df87e12f2d375658d8f64a65b1f846e85039ab3e100c432537b91024deab15d7b72e0d3aae468874eac47588c49254cd923a080ca6650cb8d06432ac40d8811235518ebc794629c7f3bb43b987711da93cd601f8f34a3a31b3c3cf91d0adc7247c27888d12dc544be49284bb0f5244ba7f9c2c1059a3f02926cb7f305d4b86970892a9eab3d54b5f8b2d2fd54e367ab938ca5b3491cbc792611bf24b628c8d1911249441e883892aa0ef319483b57dd98ca5f72884cc652211499e63197dcab435684933544dab42313aa37d46f24cd3dbe5cb8f6eae732e5cb9c523fa47e2db2945d23f16dd502e91f940aa4b7496c5b6578fa4b62dba923d25b281550d6a1a92469ecb50d47b2511ba86a2daa7b0cf61223549667b092589eab3d5488d54f7910253dab6fc2b12dbd42fe85f891c9ea33d44bc754c780de531a797c969124e3cbc09693869bf7096c6fd53db868e4f6abe1cfb92f85608e0d29822a33b3ae47429675233a4a2c44853778e3a57f2b7bd6f712593a4612c8e90b0fb1034c3e4fbf9f7e2492b96c2572e593ab61588eacae2f066cb8b556984ba55a2727ce4f26ed5de6bbc892cadf75bec4915545aa8a245ac1cd8391245597eb2f892ca3af13f48eb53d98e4a4f629dad0f11e0603748aa4fb390ee1eac7d957058dde5c12836ce4b20d95fd638997f49c4705547114f278b1a3c9a726ce4d152e3d8492c925b16364ed4a26924d12322ab49f994351fe638fc755524d9c9a2a5c7b0925924b62c6c9da8b6f289a246c596924d2c565acc48d562b92422ddca318eab2c5640e4c4e8b9516fe2d7c5b44e4dad8224b4b5e8c2d1c9a4cb4493891d04b6246c25d847f0cfe056c2018dd506a224a42c685bb286d37561f085bb28e553de2c692c90d9e2344400532d9c9a5b04b5e8c2d123a4cb4a7b8dd50de237dc49684810336246c7dd9393214a535c977892b2cd65f9a6fbc91b124248fc6fb8b75125a12042dd9393214a5f3c977892b30ce4e6c931938b2fc553de48e94f72d7a5b047268c2d0f521bc43c687212c6e4cb433f892d124e4344be485c10b863bfaa7bcaad1eaa53dc8358926a9ef48fcc338b6f289a37e4a7b8eaaa65b5af448e8c2d12321bc4493932d12364e4c85292ef22894cb649096b3123539365d096c1125a5af46168e4d265a2ab47aa925924b6504c2fb904312354cb65d097a7247e504ea2694129c9b393448d867f30ce3d54555932d1c8a410c8a686010cc6150c2a392390f12607c75092f9272545362dd914ca65b619c7aa8aab2086180c33f932d0c02151cb2e532d8b764532726caad1eaa619a97cc47d25f139167228e4d2bd95b0691f96c117464cb4b609449174648fcbcd8aab1eaa619ca268b6f1e465dc45af94b0a65b37dc79197711bf22d7c5b6579b924624740fe815b174648fcbcd80931e462d7cbb88b6d2962619c493825b26595b06a24891b123a4b144935449923648fca248a971ec2619ca2696c129222cb491f9449152e3d84c33944d2a524fcca578aad2d6624845bb8f1d24c6522c7b75529a92216ec33e9449152e2cb448c8aab295e2b0455f95290ace0424a969449247e2a5c7b09867289a24845bb8f1d223a498c7b78b9516fe2d7c5b456c19fe6498c71f8f6eaf2f515cbcb548b96362d7c9268b6920722dfcc4e8b94a92348fca248a971ec2619c5b7944d17463c8cbb88b5f29615126596923f28921814a488ba31e465dc4a45891aa893512448d548ba47e17f478e8b7712422d7c5b68b1b17063d8c5cc9767966a6274bb35449a47e51242dd8ba329165af461694490b765b0437885bf0b6e1a3425d8fcaa9172aac7aa9867289a2dbc791977116be52c27e5c7a91f961e5c29b8f4ead832e8c91f8aad2f363d5479198672ee22dbc5af94b0a89348fca248ba32d825af461686f129165af4616887910c251248208e2d10be57a449487eb2c9a24ac9798ba3124648fc48e937d09ca455c49094911e064bfc22d81311e46563c8699771270a3c746ea946ca5e73b44979892704b24322b60caad1eaa619ca268b6f1e465dc45af94b0a8db51b4c33548bad7a30b443c95e912565af461695ff10f2218442f87eb2916567c93a95d8a9174bcca2b55d9924e09647975449ad7a30b4a248927214a1bc49c992ef2bb15126b5e8c2d247e2ab47aa9867289a512491f8aad1eaa619c5b78b5f2961512693197711ede2e846e887e1123a21e425d868d1232512497787d5124e24ac494891901262ab47aa9867123a00fc203948b2d824a34a7b56c1923224747c4812723425b04848538da4c24e32a09cf231e3a5dc296cd7711e454e369c68f229ba321e4378885e9e3b2dbca314dd5805a0564b28c2652ca156f67aa9258af9f3d547b08aad2c6a) (ReplayFast.packedGroup 6 0x1872a9ec927200a54f4a084fd790ea6072a2cc4e90e2e51628acd3c722b148ce494891b0b7621d42c68ea924654f5e9eb8926b087246c58d93a927155ce632a8587215537d66fa966aaf13246410197891df55ee6bdc9738a60f24844779306a68b2ddc9a24f6f9636446ac1cc92504b20a84c1c541dab7a518c48d8b1b223660baa51c92911a21b1ca5152db92521f2c96d4e3f8cae38fab2ec5bb21c53cde91a8f7923ea3b2c3d184f124ea566c96b89210c0607f479b967f0a625972945cf63248e4a2c9308c8f28c64994934901524da48dc93d941d1a46344ca67956f195e326cbf4967d1ede5facc298aab21a22a527b7d74d1edd47d630085c130293de67bc8f43124d39865bf989c9ef33de473091f50c0a24b42fb86030c02506433f8927308614bc2a095871e9e1e8c72e8fd69cc339844935139853a0a7c89c4e619ef2180430195870bee248476594db0f46150472e906b2955610e4908919278a610a8fad1f512523de4302892d283239842fb892122c2114c1a49211087e10f493a90f10c02180c331946502625f1c7a087af1cca59e4278867f269e246cb3a8ffb0976560c44a92c7251e3cfa8fad27521e23de430086630bee24848b0813109e219fc49384072342246c8fa955910ea59c47bf93a30d8e3e447554f41a4ea43c47bc94190c0a17dc4909161125a519422981312f8e398449289290692484421e843f269f249c2038259234238247098de31ee60cbc19190eb269e24dcac0823326d23b4a730cf790c061804ac387a32c6d45867bc892b0c0618048b0903d1b8a3de42fb8e5d1cc23d04763950aa2c33de42fb86630c0618048b08e611cba21747628dc51e8145867bc86030c0237147bc96711dba17dc8b08605125a43c493a91429e8319fc7a092231d2a3d3a7a0c7a31cc945867bc86030c02561c3d196369baf246419893870146375c8b05675923641b425d88792cf259d48485563aac6476278ec8732126217ab3ad5e910c23b14b3a4fdd9e2e3f72c37d84930dd3d1e64b8cab1e8d3dbe5bb8b7f20ee3dbab3aceb92ce9433ec039422b13b599cc4e9738b06b2ddcc1a8920a73f5d34bf857b1986a5ec29a2d74d26894b86495845b25c1450e48c832d12425d3c8a1939eabfb1c74afe516388a20d2490355319232019ca989162af6351349cd583596be4d24c1a55a9897624643d793252b520254bd84f79a1e219fc93a891b1ef21bec73086f10dee16ec4928927219e1a7c34b852f0d3614e44908f1d1e823c747bc86f1124a249c48d927521e23984867869b0a7214bc34f867f2dd616ec37b8ebd1e2e3b4476d8fb51dee5634a41972eab1b3c5c48d85bb1da23ed42c0892910ea3bd4bb58e11101246727a0c92d20aa11547a0892d0cfe5bac795892108aa4b8481e8ed11db6563477b94829e8324a42c68ef523ea3d0426392891e5621d42c689270b76424c768976b2b1a3ae48ce95711dee16542f9829b213a5f1c89f582f96ee2dfc490982f1ede627483bcb5f2e91520e82a8f870cfe5f0cab48f9c9e3b246c9628926a19f249c33f96eb246a1bdc48c8f371e6a427c4908f0312563cacaa354af9c465f0ac1ad739313a599a7bcc91b0cfe13c43d196eb1ef214bc34d85412cba248477c87970e3a3bfc9c9983512513de633f891b2dd61e8c27890f124ea24648d68f791232246c878867f24ea52bc48d84f10cfe433aa57c929289252bc878891b1e3a57243d18919235a19fcb7584f124ea512477d939f22c23c7ca419077124201b47958e5d2d164fc46d5848103b65374a6d93eb125655ccc104daba0ee39740368dab2ca2519c76e958f25f1594683b968b1cba57243d191ad24ea36acb28937728595946b289113125640f4ae98f231bf93de6496929d1ef23bec8b090771f9e39749745573aa1255ca97cd54712554fc61ac835b27e2249a889c4512b1e5b626d5d5c909e219fc70294db27d655cc49584511b553c7648c84f10cfe49d478e9449295e19fcb75847f222657243d18919235a49d41a883e928923bec9cf916120ee24840368e5d25f20fa41a894dd2dc2376297cd6c525f23b6c9f58f8d24514be6a6d92f904c64ac46ec8f9d06220c5407e8fe49e3b433c49454af9df6249425d90769cc7608cbe150778f4619fc83b94aa9ccb399473195a8aa531a6cbe35491924e08f419a93c89e470964493579b8d3a1a54b895449af125baa87ad2c9100139e673c90f4a36724a4aa191b2acbb1a0c25785269d431c7445a5173923e2d7c2fe8b6922e541de07a8f4ea8475fa4a119076a68b2dfcb9c4f479e8e4d12939cc37188250846248c832fba32749399277195e32c48918c8f192d48e6495834920bd37766f48ddcac7b48d480857fb92365fecb1e55a98cfe56a26fdc3511bf5453648c8203203d3efe4908f731f7e50c2a07c46f281d40ae8e485e920553916878869b1fa14f6e133815f27b5410e64297070f3e30b28d2c92b2356263c8d25413880e515aae3c88b2b8d4e66491809327314b0e961892cb113101c01f833131116236228988ca0f341e44929129124d3c467888926a213619c88457e3924a3b4c7b99839862e60e29c5d7eb2e914e6e83b986798823122be7c9190662405abf3d5691d9d6216492829b31093efe034844b038a465a97dc26d08064bea818d59d0cfa40c2827c925209e))) (q (q (ReplayFast.packedGroup 6 0x7840e9846f08ee07f449292352ff24a2c0379197296e389c721903f1da6372c0c6818b1b9a60b449b528b924207f44968455033659cc0f097f91bbe43445558b2d2f2e11bc23b89252e3232dc8948c2d1aae55a4aa197c31636483c09592b5087a371c84e914722060e04b9390a72da20b9c7099645126e34240c88b3f25153816c21978c9e6f5c6479b87a31c0a5e7cad6871b2cfe40f4b388edb1f56608c971d5692f85503e49490a5124a48d49f596b31232453401f8335040603b407880f325a63c0c03695692f86487c0aa8e230346561c7c48f73281e5574118822b25c6464c20683f92fb25a648d9559b924e44e491a891b2bfa566c4909759308a44e4afe89271236566c49092352eb2245c2dd8e6310de5c5437b86f92ce2605434f869722d95c5689c95fd125a248422a9715124e48d4bac891b122e19f4be48f9d1df214cc8fa4e63a27257f449689271236566c49084552e2a48d4bac90a5124a245c2dd867d2aba1bec37b86f92ce260547ce87a3295614a4299968b243e3b2cab5903d1db6398c7d558459252163443a87cb12526114856560b9db23e1cb059586a2db245c33e8f9d09e21e8ca5585590bae5c4c8b6559b922e16ecb1a8919246a566c9f596eb122e16ecb1a8919246a566c19a803f1e3e1a748a693eb0bee19f449682b10902386c95887a51f3a13c490f90cb2b0e40f4ba192252ba95bae19a803f1e3e5f2490f9586a273246c49395fd125a44e449596eb12424b848a2813112524bbc43a85bb1c495bae48d85f70cfa5baa712d5a726661bdcaf65139abfa249c48d91391c4a41acb598b7717422cb42dd867d1aae34ac64790a5303a3f5c8ec8925185a21dc437892919f2597430086032252393434f86972b0e5c9449391391c4a41ac48d965d0d2e1a7c87890a5124a39347eb8cf912526074437887725c630b4afe892d0b765c5cb598b7708aa2e846ab8d2b191e0cac158987d2f06376c18b96973072377cc428a9708da0c34b938ed31fee5b4c92c8b5f024a5a1c555925b1f0e4274bcb905b038206ec5b49771286231ec5bf946f28aa445cb3390152a8649b461a97b12c8a326c6848caf2ef649dc6418f46ae4b32dcb928f792b5a536ab92ca9724b23d04a31977128de5c943908ef918f63f243da85330a8e445c80a97e92dde2b04555926d193648dc6578f6f2ade2dfca6796672e7a507ab92c91b214a24947268c2d24b23d04a31977128de32dc493906b0d2e1a7c8948cf910de21dcafe892d0b765c5c5bb84551a56323c63d9101222e3be480a8ddf18821ed4299853d0a8e49b4b3e935b2dde2b04555923724263c147b78b7f2cce30d4b0f97249bff37246845873b0e63dcab9ed3512e79587e9d4962d2c3d389689c8917123616ecc188df10c06561cbe48ddbabfa24b46f8891b0b7660c430195872b9219f4b6e84552bd221d4494967325c659b47bc90f1214a249488f8927065661f4bc1846d1bbe56b46ed92e71c4a40f479295d32b3e611c7698dff2d0e46bc79d95c0a273246c49085f70cfa5baa712c25906564b9c7e28e25054244e2952cc8f25495c966248cf91252355c647975d30ce326c657956f299e507c67e95352e4a5c1c83b9248a09b4d448264dc9a10259126efc0691bbe4c2a880d00506563be29ebd80d27ad4a96952986719355f766479271193631ecbd85867b0ce5f727d9d64f30e95caeb27972aa53b420cbdc538ba4922aac9c54df18c021704c1857438b7621dcaf45789923200cc07d9788a09b323c64d9271246e31ec82657c9922e13c43d190cb29b557f6afe8927123619f42dd97c92e8637c4be495fd124e246c33e85bb2e861f84b91929d0fc218144618ea111be245c2dd867d2892605438e8f9d1f665d6434b855922014a7694e85bb0fc2374294ec6050b7619f48ec89252e324a72ba1c32b123624ac9709145080e08f4098845b12524bbc8d588c12e86163443a8dc92d4a462a6f8c7e10c0a24a44608df11fc2163443a86f723165d1c40295f8af931814be495fd124e246c2dd9831246a5bc4bac57c9923657f4493891720d65bc62dd86050cfa19d434f96f123b25f2496088c30e3a4b943f097232b2e3c4473288d70f6a400c9ad917ea5cb24ac970914527a224a49729778a5cf08c4973538f85620ad48c752f192560564a3392f1271d57f649095fd1256246c33e89271242519496a9693123200fc7ea95a929222492a32c92b1242519449096b3122e230c495823d080e19f44908605123200fc19a8fd525a6019cb7d9235254642049a79832a8cb24a443a932b29225acc48c5833b0665a849779464ad27230c27887a30e3a5a4c74b9484a69f24ac1a49110acf3492461b977aa53b181494e55d9924e101caec4f51925608d41dc91aa9ed73dac7a84f118e3a39943c856f18c0a5bc26ddcdbb1b723c4283cce511ca641e26d8cdb11b663c427ead0f11fa93bee495834924723bea7b5d62d1ed539964618ea111ae3e5a8bac92d0c0a45d27eac2031fa93d0658d8f60a3a34744492561fac3e4eda86dcc2b2d76436cbee5307a60e3c7c7804efb923216eca248fcd1f125e2477d90f122dd606e9d994f6a7af249c495845105624f5c1958e2b047a606c9c35465afb64172908d56f26ab355c9aa55238d0221c4a91578782d65e1a8b0c4e90c39504633e860309d2) (ReplayFast.packedGroup 6 0x40847f756ff92320cd416c92d2ad235a449674e79a59e3fbaa08cc832e61406e9678f08ae6349c464b92372a4a5cc2813c5bb2892409c80d56dd9c465f9a997c02f054246da8b7cb1b1ea95cc693d956f2e613bee49584511df55a6e67e969aa04f409c878916ea42349b49b19237242151c6641927ca6af3fa4ab793571e11577ea679730acf73fa49b1967b1fdd4d5e9ab92ceacf759ec967569b99f224a48af93bb1e1a4b3c7849021a042411693f94cf1fe23422ad3ccfd22bd49f69388c97246e497c93d956f24a65a3c7f78d231e1a4952809ccab20254a6e94d8d209ea73d4c93e54cfa99e49f28afd4cf1a29549664e8cb0a4e3326c938525f993632c2923d24724bd3d5e7ab925ea4c3491c93052539aaa494a92bcd5524ad49566aa92549fd3355c92955699aae495a967cd5724a93abe3c58eaf0f1960a62039828a85316fca144e719ce22492764cec9259d377e6ef89209beb37d449654c792ba531ac3cd879125147668ec8922af135e2448e5739ae72247ac1ad835123d458e8b1892cacdb59b44915413a8262472a02c34728094cae43a932aa5cf4b9c4935435a23650d26d2cda52ad1433e8678926a2373d8488d524d9256469c8839081039a470aa8fc92d2ba21c5449595d12afa5e8cbed986e9ce321e473852659aae24848928b75248e497cbc78df924ca49a480a951f2fd259f49268b5f16d161be495840730dd4c1e49088ef260d476633e85bb23b153aea759586aa5343c4a94530da61a06e286ac92b06ca4352bbbd5d12eee45d47f4891b10ea16ec49395250f9655748af95a70dee2494b8c9044aa4b249cbbb891b2ba245d47f4892b2a4a5a6c30086030bee561c49096c702624bb2a92c927125657448ba952502624bb4bbb95d10e2245d4495952508a623444938407123616ecaef8f0710ea19f42c68e6b1fd2569ca3893cd265e1e1437b923b2dba4114b3894112ad639e476892331db60d24b7f910aa65f23442c6932f2e02500c9bd5525924e24ac2039777123616ec2c6867d2ba245d47f489210bee5494b5994eb12324684198803f2f4a4d9c06a8e0b124a3a44c4482bf057a5f44a3392b89c17246c2dd8e0b0de23c72b4dc5bb0cfa5a6a8d0c91b04b251c44928e0b21255dde7a18926b0f31b34425916aa63b39ac98e98791da93fa67f495d10e225dda8ddc03f02be09c48dd4fe99fd257448d085c10b863e2c3dc970f2a0546868d0891926524e0437b86f92ce23fa4ae8891b0cfa163443a92d7310239ac34f869711a21c44a91970f2e2249ac849976b29121e6475c919d1d0a202440c89391c7e5bf27c5c92720d624828d0c9252ba245d47f493810df61bdc37c891b10ea62048d0892b0f9619f42c6967111a24e5a8d0c67d124e00fc49082090262101ca4391a10312249c203892108a604c410495ed2dba05540ac8f8b2f8e3b3c7b99606a7034e04ae8910f1fd24ca4bb2510f92321ee477c538192564ca43e593cd12355d9649082092ba245d422981312eca567c48d867d10ea5b1cc4095e925de4e048878e292dba4664be396b49fd34ca448d95d11fd242fc4924fe992561f2ca758fe8a573246c2dd867d0bee476285fc91b2d66524448c5829924260a485f803d25714ca649392c51235529ea5393292afd4b3e9678920a49b24845ba9125249937c6b878df11b8952ae48b87a32955507e67c89291aae321464e8caf2ade533ca0f8cfd2a6a31ecadd55d1923657449628926a72f39ac9cb5541866a00fcaa04f3580da3cd2730c6f1124a5fcc493523f952e3d82a05d40b24c22d7c91f4f6f825a42527a0cf411e0a3dbc73055fd9e6a2462ae8d5d12bfa24b449391392b365e242fb892b08a208f42039235123616ec33e96b31232453401f83350406550484f80ef1df624a443a93cd26664bbc09391111da638cc8c955d1abfa24b449391392b365e2448b891b2bfa249c89c959b2ba224a443a892d1256114411e84071c5648d42dd867d2d6624648a6803f066a427cba895c926660b8c09393391b9e3ee414c57899c5624ac490914503fa066c1b293d131263b3aae8c92d1256114497095d1247224840938917246a19f4b598f9d229a5e24b315429924a21e4a1492baab37246cacd88752aba1bdc2dd87cb2b4e59c433e858d11a239ac9cb559babfa24b4acd9139124e246c85289252e3232dc7269129185a2cb46ab8d2b191e24a467c940f12422ddc22a906b03fa066c620926918f6405494582b705725f9cab48edb0256388c9e28b1b21a62d7c5558f552fd63c0c160923f16d252c490f8ca316fe60bcac396df24da59f4ba1955d1e6e1eec3da92372fd221bc54b96ef193632bcab794cf283e33f4a9a8cab192e320c9a897c51c0a3daa945d1392bfa24b4493891b2b36503c490819b03fa24a485289250cfa4a2c37b86f92ce2458476c903d2c15458637b86f92ce224b44908455033659cc0f095692a865f0c9078edb256a5424ac394d722c14a2e49395fd125a566c89c891b281e43445558b2d2f2e248422a819b125259cc2378477214a2494726912920d631049348b7719f25c6465b8c2d0b76355c69597432aba21bc63d91011df240543dd87b52dde3cdc54b928b2b3e101c1fc90631a12483c5af843d16d24c045bf8f05283a3754b3e97c52fd24132945c921125a11540cd8ddf2ce6)) (q (ReplayFast.packedGroup 6 0x4e5e77d8ba3155a56f448c8b1b1eaa249c83592d92f1e37e4bb895e7185651bc491809304062d7c5b497f1186a513488494a930aa5504951891b25662494c3d97270de21e7c49093772bfa01b480f80f1066a00fc0ad815928ce34acaa18f7b1dba08dcb62981b19f24e5c4938efb1246246404982032bfa01b4a338237295205647bd891b2566579c492987b2a866154378879f20d624849bb901f01e20cd4b87803f2dfe1c44904920728325424b4c930707f240648c99513268d4e5e64797dd272e08dc9c395e107f245e29cbccb7246e31049cb8335007e101c84084510766464c0939218a72f342493d93571fd241e478492cf1e1a348cb47956f18f6508c9bf9362b037249446887cb2c464cc4b81981aabcf24644938efb1246024c10195fd00da41ac49092b312363694af3847f272e3ea4ace90af1df62e8c55695bd12322c6c7aa978f124e41ac6fc977125b2248c101809312364accafe806d1b4a579c23f93971f522d7c5b497f12b4224848928b7527e6407c0628a971eca492461b944d22120304061959d08de11dcb8c8cb722524ddc078954125465c3c01f97c32e4e550c71196d11ee63e24115823129665f6443a983b30995f6667c8c7b2fd249bc91b97d908fe34ac65b8879309a1c7c90197b51a12516493d8c8f2cf55f668db83ed2b025f6489550af9252163446888750f965b94c1d90af2ea95166b7f82d30eba483ca849458a72f0554a3397c3046e24a4a5987cb2d71579e77d8923124e369448c8093040657f4036906b12424acc48d94a92f865f9c4948edd046e163446888750f9652ccaf38f3b21865ae44328fa91e1656749cb54a9924605540d194e6a21b0e3c886554f8f421a3caa74fc790f21bc47e34e6b923616343e58e6b10ca5c8c344868f29514d0649288d10f961b3c998934129ed5c8646187e12c0a56c29cbc91b307643cc9cb5187923643f43448fad230d4ace9598925124e24ac2038efb1232246c4918203012621e495195412e4224a42c688d10d9e391c8b594c3222157ce0d18919007e080c04983312be63e546eb9011018654fa959c9271df6248c6d2892b080e24641018093066a5504afe823d1c5601b47bd97e725663ee4b2c8fb2acc359848af5731990a5cc295bc74523994e5e48d858d11a21f2c43a9396a6af601c61a97dd189248dcbae927b254a4d5a949d249252654dab8dc6412e355f5611591b6af470d24a88d20f07064172b87c91901260ca40799010a04f561c9ac520582de05cc90256799eaa2da44908b752fe244947b29678ad3733e4b4d515f99f2457c4944efb92363bec96289269df7246cae88efb0f72409c77c86f70df259c4b8795112b0e5e8cbea92b7207a3b6c3889579124e621c492977712525acc82a94a71b4a582cbe157a392363bec81389271256101cbbb89292ba21c44bd1970f0f723be4ac38edb0dee1be4b3895790df649ac3d2940d310e249433e96b320aa529ca24892103fa3694a8290d50262114cafb985120aa5acc098960eb0a361447678de3220e3dcc6e9828b2b9a00bc966919ea04f409cae88efb310e2494b8787b90e225ddc494891b0b765acc493983904b2547c794970920aa4764300958730be55749ea98851bba249cbbb89292ba23becc43892504b2246ca8f970f23b21804ac3955d27aa62142dd8f2920aa5c24c1c96b3204e0494abe91b906565c64c3e82d71f8a438c14e829f21e242a423696969bbb3b4cabe8ddd2cba19f4332952902564e3c03496972a1e0c346f29069237e5f0ab2ed65d03fa3694bc097c702563e52bebd7132fae24e2abec4551e514766ae88efb310e2494493891b2a3e3ca4b8c91d8aa3f5ddc49495d11df6621c493983912365acc813871112565e8c098951f2afa249c49584072eee24a4ae887112f463becc43983912365acc2dd90272e1e4adc7ae86f92af24154b544f5d923616ec33e8f5d1df6409c95b91d92eee24a449395d1310e60e4388892b2f46547c2038131124a0964b5983170f724184a8592d710de218475c90911e0e470c92692eb03ea07cc22b84492861547e495951f08a661baabed4190c0a24b4b07c4532a52583cbe352d7a5ae1a5c34f8f972afa116c82a9528a3735acc86991b92c1f07f4b2e557d925a2364abe50279df62484b59891a9df7246477d8927007e409cb07806504124b4cc4586f70df257b448d5027924e246c33e89191df603b4bbb8929124217dc01f8067204d577e67c89291256342c7f895de9df72464ae887112eee24a477d892d27ca3854abe918f12424bbcbed892b02624cf4493951f3092101c87280ef1ff20edcbe7900523ba5bec48d4efb924e41ac77d5411a6a2504277dcefb1232249c01f891b0b7619f4ae889210bee23bc9f5956329d65d0caae886f214a3be480287b30f6e4d9c9b28f0330c647ec764979b1f3243f477688091006574a852c91b1df619f449390a5124a16ecb8c95209df7249cae887112eee24a449597a3228a249c49584072eee24a448c803f123619f449085f71df55f3ebe78919041200fc7a689252fbe00bc8cf818b202e249419d8329050e24dc18f92eaa02f405c6f186fb27115f3e48c80952f9d3ca649686051e515c86495840712324d3c19a972121013b3676693c71f49408667c9271252a48dc8ea969aa2bf457c9dd8f0d259e) (q (ReplayFast.packedGroup 6 0x248c0d281a3125611449f9937b12520d248b18927080e08f484a964f269e4b8c4928f57114e5834bdf980d1e5d3d5e77d892326f624a449392e3124a1bc43cf8fb718823bec495892726f624a41a4823d080e4a7c9a783b527e65aec49192e312e624943788f57270e32dc63d879f03362484bb08879077a1144b2790951dee458c0d281a3240e54241bf83770f1a1c4438d8c8f21e64dd47f69802a6eb34ac9ba93991f522aac0ea9101303251d48e48037285e3e9ac0ccc2b124a24a449598192c6645bc93257c18e225f029bad419033624849d98c7b124a1e7c43c8c2b12e656749ba93712ff639c458d87112e1e606454b8f61191e49929c3c923034a068c4b98451013e0ac4195938726424dacaf04f579246066c5af925b1bf224848928b751eae2e8cbb89263185651bc494892b18f64054492879f10f2101c9a783bd0692114484a8ef72c9e33e40d281a32832056c0ac946702ca34ac58d8f7b2be237cc5968b3d2a1209a4b5191ef2f623104829971b29e247242e991810e7a1e32829c92b1fe2342cc0c963320a54ef61f193bd06425782736cf052e91458e9bd89291df6248c0cd892128324fccbb09163136a16dc8799587124e4b8c492879f2b861b0caba8e6d239e460475185cf2fed458e77d8923033624849f9976112564dec4948349034650642288927080e08f484a964f269e3bdc7d5958725c624943cf91630e3a230caa493d70f19458e9f98efb1246066c4909761124e5064495937b12520d2422890951dee3eacac392e3124a21e43cf8407269e0ef40d191631246066c490892510f25d84a0c8ef71f56561c9ff5163a2c6542420e93b3206a3ea40ea907f1dba3b44c0f942924ea40aa8b1d37b125224ac77d892312e64fcc0cd89212ec2249ca0c834908a2425477b8fab2b0e4b8c492879f1f6e458a7d4c43f1256101c9a783b5069208f494f8451212a248c9908fa9040a05d49a5832523260a9c1548e371c7261bc89791e105c940d6492879f10f256749b88e7120694b8e0d281a325c5414e937892312e632dc91b927b1fd23c249678f0d1a465a3cab793632482323c641940d2eba2a5c6248f6123de30d29bdcefb1246066c49093f326f616fc82997612125414e9bd85b70b7e21d42c68efb1246066c490892b08a24fccbb088d11dfe43ccac390e10d8e54641a49052a6f73bec491819b1242068c4b99419125611449f9937b2ec223449d9960125de1f5c3ea87d92126616c76b94031ef64db2b00cefb124606940d1892b2c020d9479389252fce249ab00d4191df6248c0cd892111a24ecc9f9976126f621d42c6892b08a2249c203823d222258041de940321c2616a9b6d36d2db14dee43a8efb124606940d1937b085a10ac99587d51c22249cb9697e6a6f7234477d8923033624849f9976110ea16340d18973283224ac228937b25de1f5c3ec909330b63b5c7bd96d904764db4a88987922d64d3479d91fd2db61d2cac3962304ae249a9bdd4191246066c49093b32dc621d40d281a312e624ac228937b215a200449292390d9a1b1c98e93db07760e0c1da83b722c60adc7bd907f28ce5e2c76b802d1da2393c76a8edf1da6470c18e831f26954f6e495834912e65064228936d21de3b5c9ed8ed110ca469c8cd531dab3a4c72b48cc832d223c22b5dcb1b1ec5403629d854120195ed658d8f609d1b5674746515989f24562847cd2b1e195c3e65290650e7253c2793d2ef06923c9c49456178f32585a9d8d6672761616eac3985aabcf0fe48d1c18723454b669f5958721e6616a780c9210b2e3c04a0c96e89e9b12043dc8f4cabfb3424a08532fa65e2492a08cc2d2f625042bb3cb7728c65d9c82d506b82b60574af44e7b8d321a8c49c50e192521f5c870501ba1be406a9bac925123621e49ba959d26e23b5473d8e710d8643ca951cef72dd14ace67b93a0a03755a480d55bd9e0e5512aa6d5af2a99469e77b959f234d4fce77d8ba31246246455693f30126080cade891b16363d54bc78927007e4acc951906b203e5504afe892116ea37e496c912527d64ddcbb895e7124a30ac43c879f0de261eca3797272e1e11fc24095e91a5632dc2df908f1dfe3ea4bda959d018a2d7c54b8b691eca5fc49248c352d76513488494f719f2504c37888792bd2423c2df8eef12424ddc9f58f03123223bcb8297bb0f661edcb81945925de4c14ae99365240256daa09cc8f2fba4a9491b956f22be533c67e8fe91fde4b3c7868d232d1e3424a098c7b2e755c3e77d891912364accaf3892530f6249c491809320d624849bb82032bfa01b480f80f12e1e6154a5493971f520304af9840322920d441f091bb277a3decb6255f39df6246448d92b3124e41ac49095e71246024c492879f0de2080c9cb8fa92b3a539ca0c971b2be6249443c858d11a21f2c99896e52df957ce67c8c2b17462ab458d8f5516be2da4bf88c35224a2dd49f9901f018a2a5c7b292492d7656f4bc78df92ee2513486d95f3196e4b64a3791092a824a8cc3d972726ee03d469596ff1a564494556891927e63d9492489250de21e7c615937722461c448eb934124de5e4467c923718825c1ca0f56ff991e5f74952956f1dfa5a6ca678fe91e124b3c7868d232d1e34242038349210208f422883b318f6049cb9d54f7924a1f2c99896e529ed5cee64196d12e75) (ReplayFast.packedGroup 6 0x32dc89492e327e65d848a595471dae3df468495c7188234ac90b959d18f62c6c80a96791cae1904b99901d185a59f4bf4969112425d8487993eb2b0e1f2c9e6569199f25a4443b886f205a24842cb95c70e22141447797b328361e6434c97d6a05b323c9ab92112fe2428c72f911716d239ec816923ead235d8487993eb2b0e57a2b3ccefb2d762d7c92d8df9124244945ba924717465dc4931970b124e4b8c9f997612296551c76b8c7b202a248cb8c8cb722523df46848c411a564194b3c8c2d2cfa5fa4b48892722524b8c49093f32ec2452caa38ed718f6310477d8ba32d762d7c92d8df92ee259e4616967d2fd241948928b75248e498cb8590151246485c58d959d2e3232dc7be8d0921e64facac395c71a56479432196e519f23be4af487b90f6a21dc64792111e4215748fb85d51e262cb49095691a03a3b54c308c8f242233e43e5858d11a25bf643a96fcb0c31ee43889860afdf39648328cb712425034bf78a970abe15747b08f2116d249ecbf88fe926a25a42b3cc92127e65d848a590f327d6561c43c95e8a5474fcc77d89232f86519c95195caa427248427c912516ea1ed4298854524263d3c5559057152e59e4a9c90d91906433c94b924130164082971c92122964fcc77d892303464b8c99a981f27ea3b7483f53f5924a1e7c43c8923034a506449093eb2ec2561cc0f8edd0e361f8c36195c327ea519c8c0934d1fa624943cf892125a2562cace92152aea219440e881728293f4e76a85972e3656742e78fd3102e219299ac9250f3e21e49f597612b0e4cd496c581f924a1e7c43c81a5283224849f597612b0e43ccaa3981f1dae43dca0390ef2a863cec9a6989527663b542cb900d2c4a1cec39e90cca767248427c92d1276614bc95b51f78d3247da7bec451080e08f41a48f7d2cd604b4b57920aae6721e487997332a8d508eb5d97972f1e49845d18f671246066cb258d2b16be2c6ca588b692fd65dc4a37967d202a49b491b927b1fd23fbc9678f0d1a465a3cab793632fd2508c6dd929ca6bf4b3c5b48f0d2fe2348c9a8935f2d1d5506bcb96a315564edc1019540ab8f1a8c3dd95c6a1bf056cb5c5629ac52437a8a5d14b124e38acc10937b12563bec49181fd228a4354212907f27963f7a8a5c9271c566084461937b12564fcc77d8923124217f4bb0914b25de0d241b2842512523aa4a7f907f0b1a21d4363921721e64c728a5d3f312425d84c1089270e3a3bec491914b090211dc23784272c1a55344928ef70faa1fac4949587286658c4c374ef7b0424fcc38e8efb12461204b0689252ec25534213846f08ee11fc493892b08a2425477b85fd11863eacac398410f1a1e8cc3794eea297249c4958451212a3bdc203911127e62484bb098210bfa08f471588c30e3a4dec77d89232296552c3ea87e9114a1fac78b892921e65054ac38ed7253e3dec7cf843f06ee0dfca7d8e890f3e58349f79719206a485aaa5c921124e24ac22890951dee4fccbb098210bfa1c749bd8efb12463eacac3954b02b6539c0ba97732c1a2494a748ef8aa974fcc4909761124e24ac22890951dee60842fe8fab2b0e230ca778d2b27e62484bb089271256114484a8ef7304217f47d595872a96101c888964f047a38ac9bd8d0b1df6248c91c929f077a4dbca12858d10ea4f342df9440a84b33e4a12809f0136025caff97c31249509663d83b51fe2323c77d892308a2101c8a596bb16ea248489292470e3a2e8c90b81f503e64de45af8b1b2eea0c9492d8df92ee2498ca1283b5047a101c22882b127da6034a1c8e392325509665b960d0f1a249461687a32922509454b92ecb0df36944958407222208f47158451253e0ed4a7d97c3012e4d84c37802f238255149bc8dd3064a0b6aa77c92929fe1b1c9ac52ed955650d4b3353cb82621144c4982b9279641a2c10d37b12563bec491982103fa04c449391451c56435497092ed1e4e24a44928da52fce3deca779892a82f570ca0b58219df6248cc1082b9056e249c71597e7124a1bc43cf8fb6b0433becb5d8b751242449492393f32ec231ec9bd892b08a22e8c491982125de48247e0847f090211dc23795091a5632dca00892919f210f45af925b1bf25dc49318927080e4bb4b2791111dee0ef41da94fb06ee0dfc74488790de23d343cf8c8f0f1a1c6c879886118825c2c80a95df1dde3294a4e97750e724724773980f0bce445c761986aabbf49b491b95df2ade4d8c86797f116d2590454b84f10d1a51e425d94fd1e9e1604298981eac832c6c7b05401a5de24ac22888750fb21f5cac390f328023be449390050f7208f4b2791112c8251d401b953d23264efc8e85821a7e62484bb0937b1256114477d892329de24a4b399821087a10fc23f848108ee249c203934f29f60ddc1bf8e890de21e7ca0b871b0f193a264958407269e0ed42288349309238ac492922b2fce4d84c378f73006e4cbc017919f03165352a77d3f32ec24dec49584511df6248c2c688d110ea53bc23f8e892e1a5e8c495570dae1a438485694ff124a43cc9ac90271e7648bc37d8edb0bf2249cc23919b2ac23bdca6197e6a9df21d4468858d1df6248ca778df52ce6403c83f90e1215a3aa4813921721e617e47464e89847a249a818c92320fe40c474454c3a98646928a5c2052295458e9538f16a9874d84a61537b9df6))))) (q (q (q (ReplayFast.packedGroup 6 0x43c410281f918f610fc21e90152396484463d8efb17465aec92d8df92ee21c6c86797e92fe259f45b48c2d2c821b0c9f08a96a4234844af18c8eae0b3becb5d89231b4a2d7c92d8df9124244945ba924717465dc4931970b1efa3424b8c8cb727e63b7c7288c41242e07d40f98c7b202a5c146518ca524a25b441798e231ef659cc22695e730b15c16b82892303e607d46d28d1b1a3a42e4a4a83cb26c25f0ca54820526965354a189452ae0b5c1492d8df92ee2433cbf88b69165a5a8ab82d26f242248dc647927b281a5c147f48a971e1259049af55e38f72578a8e5d4312172525481794d528a7514c19291caabcf50c4ac095e6acf3249c971914b12424fac9f997612b0e34ac77d89232cf21c6c3f18f97124a21e43cf97050d86570cc1f9181152e5ba472b93a921ea407467c90db0b2e207c40a88630b8e472286dcd0927de323c77d96bb124244945ba9247174630ac7b38c411246485c5af81f503e6496c58d8df9165a3d84c29977116d25d24b85967d2fe2492461a942121b64424952927124ee4d54ab78cb72f26113422195152e0e6022b74c92127e65d847cb89250f3e452c9f596790d8660fc54b87e32e0a323cac38efb2d7644945ba9247174630ac7b3871b27723b7449392e3188234ac49190651daa590427c84ef2f1e5ba4bce8df919f25434bb88f2706b65c2cb3e8d0920fe2cb490b8b5f03ea07cc5b48b1b2fe2614c61a9109189249b49cd936324ee36c465b9793089a110ca8a975d18f633e46418c9730165a6cb47901324fe4a547f497071e12492496797491e1a4d0cbf04f97a29659e43f18edd124e4b8c49093eb27e65d84ac395c7188234ac77d96bb224a2dd49238ba312463694b8c8f7d196e34245af925b1bf25dc4931970b1f2e395c2c3901d21ea33e4b8d8093012e41fc555954328ce52a4a868f01040a07e463d9509087e323c80a96cf0e3632948518e5f26fe5dd401b8eeb07f23e8ca7e87470e8647cc3c98f252a795b3e90890cf2fe25e5c5b4571ba29659e47cb90f519f2395c80e93a91df62e8cb5d892725c6248c6d28b5f24b637e4bb88f7d1a125c6465b89210fc61c6c9f593f32ec2561c9dc934d188234ac90b959d18f65c6cb678efb124624842cb87e30e364facbb095872b8e1ee428288ef1e021b648fc815d0eca47a434c8ebf26b657a2b67cc8f2d9e433cbf88b69165a5a8ab67cefb2d76496c6fc8921224a2dd49238ba32ee2498cb859015242e56749d4921124e25b3c91b927b1fd23c249678f0d1a465a3cab7925f192e320cae58b1b124244945ba8efb2d762e8c4918b2d2a822da4bf8942124925d24c21985315562a5c1018f0b2de5572e9a897f116d22cb4b51535b8ece4d6a87ac5871cae1f8c46888750d8e43d27cbcefb2d76249c97189231b4a2d7c92d8df9124244945ba924717465dc4931970b1efa3424b8c8cb7229659e43f1871b27d64fccbb095872772310469590651daa13e4b748cf91fb6323c7cb8093012e2aacaa1950d18f64054ae583811a362c6c9088f55302e433a7cbd14b2cf21f8c38d892127d64fccbb0958727723b542778efb17465aec49392e316be496c6fc97712252310490b959d18f62c6c7cb90cf2fd25fc4b3e8b69185a3d843cf86c32cde2a5c73f84bb0a4d3e5e77d96bb124e4b8c4918da516be496c6fc8921224a2dd49238ba32ee2498cb858c7b202a4fcc8a596790fc61c6c9f597612b0e4ee476a8fdb191e13e4b748cf920ca3df46849719196e3924ae38d2b2422346c68e97cb108259fcae987990f423e5c40288091cf64bd27edc71b0f7223bc36c8fdaadd31f8c38d892127d65d84ac38efb1246163446888750d8e5464400880d100e204c86f96e8acf3452c49093f32ec259e49f59587124a21e487995e8a73731ec9cd4db199f248449b190c72ade4d0c6d8969b2e925d7494956799df6248c4939719196e4b8c49093f32ec2452caa38ed71efa342487993eb2b0e571c6208d2b2d7644945ba924717462d7c92d8df92ee2498cb8596790126025c55597c32a860554a54950d040a07e463d843f087a4054a1892a32d22395c80e93690f964f329b4ccf91e02323c90890a324a2397c9bf97752b0200dc0178eeb07f206347d19369233e0dfc05c9733265d5a4677d8ba327e65aec62089212ec2452caa3892716be248cb3c809315564b8c76b80972a8631ec951925b1bf244945ba92472ee2498cb8590152a1a5424b8c8cb71efa342469590652d224fcc77d892312425d848a595471dae249cb3c80972f86388cbc690652d762d7c92d8df9224a2dd49238ba32ee2498cb8592e32a8631ec80a950d2a12024c5559719196e3df468495c7188234ac27c84ef24e624849f99761229643cc9f595870f964f32939ccf92b96535c1c094fd1a362c6c346868f1eaa2a5c5b48f652fe24924c0390cf24e6484464797c12fdd5a4680e8ed52d221f2cb7e5691b0c233e4b484f01924214144778f00ad23323c90852a3a4b637e4bb890cf2fe25e5c5b456fd8b1a5bf2ae5cefb12465f0ca5481f9040a550ca86843f087a50c463d81551b5e2e8cb5d925b1bf25dc4b8c8cb71efa342449095cb254605d40b388ef165a2cf464796a316d25fc48679211218e40bc0179856acf33becb5d8b5f24b637e4490912516ea491c5d1977124c65c2c49189272e32) (ReplayFast.packedGroup 6 0x5914a9991269bd34fcc8a58efb30f64facbb0958721e6551c491819b2c9657a459693d509023be44938da52cf233e44949519196e4ddc22a81fd0f1a50cc3d297d503ba025c8c897c300d204ac0dc8f311bd23794ade8f129e9f5dc4c12967d304e31ec93697e9246e4d8cab794cf22be3fa467e8fef2a6e4b3c64b8f0d1906348c9a8968f2cce3424a48964515560ee41dd936f163650d274ec68d1d3a12bc2988f4eafab2a5c5d1892716be5aec92d94b12ee22da44918da50336592c695845503fa2c6cc2996b70256388c0aa986d1e623c4c78397d500d24c32beacf732faa3b4ab5bc927225230b4b5e8c4124d259f4c1387b9191e11545d189231ef65f0c9b0806f2c3e31eca2e9127af7257f28c8cda503fa077404b97c30256388cc368f311da63c4c1158f0723213f0e3dc8c8f1246249c6d2819b2c9634ac22a81fd17462c6cc298fc302aa3decbe1806f18f651747138d092106591ebdc9410ab3b13bc27c959f0f7211540fe959d039e53f42eb8f1324ea3cc429896470256449cb5b51cd91924f1c8e687410e6e1e3285bcefb30f6452c9f593f32ec2561cae393771246066cb25845503fa539ca54815d02b23dec85b909b2ce6275c444950912524b6c49392ab0b1a21d427c84ef0c865c64856954f26e620cc9e39217239a449c83f873f0e6a08dc9fd587ba2962484c3d937725c561ee8a5892127e63bec491892930f61f2c2c688d110ea249487090ad255620c44198f3b2ec2571c96c90f32a8e3fd49818ed709f213bc9b996c502b6553c23f9399278e473449387750806096c8618e7b21de40c492384f9278e45648aa87b51cba3e8ca39524786da0f82b62c9212ec24fac3e59026a5c73bec490914b27d64fcc491892725c6056c23f8dfb2ec224943cf96c5248e3924b3f52479df6249c97196c5196e4fcc8a58921124611fc0ad8dfb124a31046158ba32d762d7c92d8df92ee259f48928b75248e3d9cb85879f10f24cd41a88e612b8e5d84aa3981f30365f0476b90f70966501ca73950d19f2323c7be8b2d040608140fc8c7b2a1210fc21e8d0915564054a8a97972fd22da493897f1246e30d4624975d254a320cab78c972d1e49fc9dd8ca52146397c83297750e8e161c7758fa329f94eeea8a8921224a2dd4a9b8cfd2776343c80d8d1f2536346c68e90b92f964074863902f25322114420930109de4d0c77492951f464b1cb838a971cda4922b62c351124611fc0ad809f056209b497d93212d8a4ef4226820524394b8e493914b12424fac77d96bb27e62e8c4918d2b18824b8c240847708de32dcbb095c72b0e59e467c9519124a30b48948ee52d7a394c7288e551dbe58b496c92692bca392438d87e3216659fcae98a970f321e84acf88892c822cb4bc792631bf25dc4b3e98272396471493792372e0a249467c93632ade457c67e9537192e533c7f48fef259e3c34691968f1a12524463d8aab19063c149cf93509dcb3bec49192e30902452c49093eb27e65d84ac395c71dca3424c2b8e490e361f8c9dc967f2ba64d343cc87a111123adc410881f103647cc39f87491dda39ec49c92f51daa17948e458579dca3424a488aab1df6248c63d8927047a101c8a592e3090224849f9976127d6561cb3c8cf92b8e32dc2378477188234acb5d8ba321e6551c77c8fc72bd21ee43da953d10ee21bc647927530ae4dfc596926d216a3c4cbcb9237152e17549318b1b167e4d8cc29956f2e9a457cbf8973ca38b5b448e283ed053e468a8e5cd1b1a3a3c841e58ee7239554667e385bf2d013b9649391291df6248c8a592e3090224849f9976127d6561cb3c8cf92b8e32dc2378477188234acb5d8ba31dca392438d87e3216659fcb4095d3152e1e643d08c2d11123b34b5e937f24d25ed4bc78df92ee259f4c13926324de48dc93d8fe91fde4b3c7868d232d1e55bcb8293629dcb3bec491892722964b8c240892127e65d849f595872cf233e4ae38cb708de11dc6208d2b2d762e8c87995471df23f1caf487b90f6a21dc4378c8f26fe3b34c2b926d246e49ec7f48fef259e3c34691968f2ade4d8c59692632d465e5c9d48aab01263becb5d89232a825a8c8fb8ee4ae0b323c3dc850511de524c36c873f0ec9498e616912918825e3c6fc97712cfa499c9a897f116be2da2772cee5310547de9f98e5909de590454b87a3222f1a3425792c6b0af44a461696bd24d2609cb3e97711bf22d7c92d4ecd9a36347480e90c71e42210401b82a1005e3b9c34c8ecd30ae40ba9bfd36527e6428c832937f238a445c7d18037054200bc0c685e523ee04248cf56798f961634468887526b21b1c40095d30e36201c8f952e3988234ac4938efb2d7624848928b75248e452c9f98ba312465d8497196791ca6394483c962d25b24cd476e8da52e323df465b8d0916be496c6fc977124c65c2cb828efb2d76249c971892327e6452c4909679266a36945af925b1bf244945ba924717465dc4931970b1efa3424b8c8cb72ec24b643f1871b1caa394caf2962d20f24facac38c411a56419c2c688d110ea5b8c36395192fea200454b8b2d191e201cb2090df16d2539cbf88203300e2aacc138f052e92492461b9421254a619cab792711dfa49ec7f48f09259e3c3469191b1174631ec58d8c832d623a3ab82ccf92e0a024c04b907f2a865b74a54950d293a)) (q (ReplayFast.packedGroup 6 0x44d6b478d231e1a49bca9b923719fa3d4c68791349fe73becc3d93f32296248c0cd964b242e12044938b5f2a32369485b845503fa31ec7f9977f1dbe394c68d8d1d2e4e0f349d2969d2f8e04ac82d4e53a7e65dfc72a8e532bca3b7c77d8923229661ec0cd964b216e485c24089271b4a3fcc67c8c7b22523104a8c8c2d2d7a49a480a8b5f196e2ddc695845503fa5aec5d190d11db604ac1ad974f16365f1c5558f5528c62da4bb88b7f1df23a743dc8a97191e3d64c4e8dfea1a3248c0cd964b0902546465b8ef90f724342bbfcefb1246452cc3d819b2c9642dc90b93f30902249c6d28ff318f62d7ca8c84552efe346c68e90c7108621141e694d920ca416c0aa835b256a0dec1c08385241e4cbc3d28fb6aeff3bec491914b30f6066cb2590b7242e4fcc24089271b4a3fcc67c8c7b22523104a8c8c2d2d7a49a480a8b5f196e2ddc695845503fa5aec5d18ef90f72323c8688edb02560d6c711974f16365f1c5558f5528c62da4bb88b7f2efe36d401b936f1d3a2a5c7ac989d28223424203823d2a795dfe493977f2cce37fa82dccf9196e249c8948c41185a5af4934901517462ddcb5d925b20b65dc4b3e97e924de48dc4918da51a563decbe1809716363be488087b91fee323c55593631eaa55bc5b4915f16fe4ec467e4e9d9df23a74a6d4dff9bfe5042868cc8f1246249c6d28c7b2252310461696bd24d240540cd964b1a5607f4b5d8ba31ef65f0c86898931556342458d8f5528c65dc4a089835165a5faa7f9c455033607f43e588752cf2574c8358ed92b3e5fe4be1954302564ad4c3697c721a60e541cb83871da63dcc7f994d0aa3354642db8fc6a42f3becc3d90b71246066c0fe914b29ce52a40ac8f7b20d621d443c93d5125259cc38e96bf124e5f0c04b93612e3e41a47c39217017a031c09281651ee646dc8cf961ca16f42dc49286f1216e249443c914b27d63bec491987b0336592c0fe906b29ce1204a8c50b7a2964fac77d892330f6066cb258d2b03fa5aec9f98ba326ee5d84ae39587216e394c7288e551dbe41e4b1692d92bca39243f196792ba624a467c89271882567c44493931b4a408c5968cb72cfe5a048598b5f2d461e643d08c2d152e496c9c68b69296249a4bb8967d304e59cc23791c523963be480287b928ba323c0aa812b24da2c6cadb923730a62aac63d97b924865fa49a8977d20864d8c94b956f2cc159ce22a8923033607f4a548f7b2ce542de77d987b22964fac9f997612b0e571c9bb89230336592c69581fd2d762e8c85b848108ee11bcb3c8cb72a3224a467c8c2d2d7a249c620912924d22d7c92d937f1c921c6c3f193b92cfe42ccae987990f422a5c7668b2d2f6a2da4a5897712cfa609cb2393f322963bec491987b0336592c9f59761216e120449391292b0e546461696bd188249a45d1967912522d7cb5d925b26fe39248598a970fc6574c59697b529625dc4b3e982708ee11bcae3967f0f421e6476688890e364ee49a68cf9196e4ddc69581fd09f213bc8f28fdb239a4334647862f0c5a3be4880945d02aa04ac58d95b71e62614c555915518f650d473f93c7313a389c7765647b1063b542cb8ef9200a1ee4a2e8c8f02aa04ac8818b1b0bd2614c63d91c92f72389e75b9410a8bb323c4939129185a5af4620926917462d7cb5d925b2f6a52c4bb8967d304e2da44918da50336592c69584551ef65f0c0378c7b28ba389c58d8d092106614cb23537f9df65aecc3d914b1246066cb2593eb27e65d84ac390b72cf224a4240892716be496ca8c8c2d2d7a3104894926919f232dc23784772b8e4ddc8928d2b174643ccaa38ef92bd21ee43da887710de323c766937f1e9e4fcc77d987b22964facbb095871246120477c87b9191e551c87996bb0336592cb3c8929124e2d7c92d9519185a5af4620912924d233e465b93771a562e8c72b8ee123ee60949f997612296551c8798e571cb213bca1989c9222e2a5c9f9914b1df661ecae393eb2ec2561c49184810336592caf4887710de3be43da936509f24734b5d8e5723ee5e3c2778e59165a249c8809519185a5af4620912924d23694b3c8cf9125232dc9bb81fd17462d7cace8b6929625dc4b3e98271f86077404b97c32a8604ac95a8f3129ae3c4c2ec90aaa8674fcc77d97612296551c87993eb12461204ac39433152e3bec491914b30f6066cb2593f327d65d84ac384812a3259e449489271dc21e343d291912b8e57a443b886f1df21ed49b284f9239a5aec72b91f72f1e39645969101185a5af4620912924d2369467c8cb726ee2e8c5af959d16d252c4bb88fc9304e3f0ac12d4b1304a5dc4b3e8c7b304e5fa49369363246e55bca678fe91fde4b3c7868d232d1e3424203823d2c8a4fdca9e4f4f9d3a2a5cbda94b11e9e4fcc77d987b22964facbb095472b0e248c2408ef91d3a2a5c879819b2c9657a459687b9191e4f5449391012d7659e44948b5f24b6546461696bd188244a49348da519f232dc23b93771a5611540fe8ba316d252c4bb8967d304e37a439097d503ba025cbe195430256388c95a8fc118f62c6cc36838130a6429cb228de11a12587cb2357d592462c6c4939129185a5af4620926917462d7cb5d925b29625dc4b3e982716d21ee46478da50336592c6958455152e5f54c29831d2d6e31ec0aa835b256a4c847e083812d32) (q (ReplayFast.packedGroup 6 0x8f449085fd11861c743cf93e5273a4fbc7dd905f240a45e48c9898324965834bb08f3320a23c5c9df93d2a49724647c4901ea927246ca49924b29261bec85b8efb124661ec0cd964b1a5611540fe914b2d764fcc5d186f10df230b44938c412d7a44a4b8c9269196e59cc4948cf720ce1f2c2c688d110ea42b49558b2d10723cecb5c8edb1b5e0554095974f2b0e3bfc88197c7213a434c5558e091ee63c0cbcb960928c65dc458d967d2fd6609c75b93b71da660a49a294510f4a5ecc63d8c8f2bf95ae6b5c9673229624a446892ab1e761f2c77d8923292661ec4938da50df21bdc85b819b03fa3decb4284252c0a5eacb058ecead0b3bec491949330f6249c6d28f7b2d7211bc23b9673229624a446892ab1e7621d43e5858d215a20e49f998912d0a57940cd964b165a419c67b9719196e44a462086f1185a5af493486fb216e2ddc69584552d762e8c7c38131024a3424a4e984d1b725a749b0806921065f9c9858b5f2d4608dcbab8ded16d2518ca0682e516fe5dc454b83352cce59f45559351304e499c58d90d9190a4902c26cefb1246452cc3d819b2c9642dca4986fb124e59cc49496b908ee11bc9f986f119ee419c3e588750b1a42b441c88d125563cec7c381311a120494c4896852bca2cb4b8c8cb72252310461696bd24d22ddc6958ba31ee66134a498efb30f6249c7b9914b2ce66244a4e892911a24aac79d88750f96163485688392d0a248c596906719ee5c6465b8c410de230b437d959f2ae2611c01f8ed3155608c473791b518f60b1c6479422b09b61347258ed90e3e5f9c11b949b1f8a3b2c3c88335152e1e9455596411e823c14a288c7b283a5cdc80a82c72821492e37889249d6f249c1188eb723694906920924b252d504664794109f0f2cb449189272e3232dc8948c41185a5af49348da50336592c695845503fa5aec5d18f872f8e427486994f52fce5d7c55582371a125e5ca3197712cfa609c709892712462e8c0ae90391636611cbf59447124e44a45bb96532d0607049a28b5f30e64d44ba48fc524ce492416a977d191e5cc2a23cf731d6e5cda709d1031c2638247df949b1f8a511cb9b986d28a261343d2871f0f213ade1628fc4ad73452cb39892910ea1f2c2c690ad10623bec491987b0336592c596954f11a2419c67b9493124e5c6465b912918821bc461696bd24d21be437b90b71a5611540fe96bb27e62e8ca73815d2d72222c75b8805100e3d548a58efb30f659cc49489230336592c3e581fd29ce5ae44459493124e3694a548f7b02ba21d42c690ad1066553c46886fb216e11549f9812502de55c41518f731dc24d8403492db1e5a5f9c9858e6b2b46585cbab4f559eaa1c748344f559636434ca7a8f0315562d7c7aa97eb28c62da4c1798352cfa609c9ab87b90e22461c3b25069ac0a4fa2b39cefb1246524cc3d89272e3232dc8948c410de230b4b5e92690df21bec85b8b770336592c695845503fa452cb5d93f317462d7cb39847708de41a449189271b4a11540cd81fd10ea5c7cbe1954302aa04ac71192b52f8e3dcc886506999f241a476d815502560d6c71192b52e9e561c77f8b1b2f8e434c7b98aab1e063d54795946316d25dc45bf8e411da600dc017984720524bac1fc8d090f4a0c74bd9879120b2323c83d966705a2182c22a819b18f64054a0898111f8141a649189271b4a11540cd81fd1ef65f0c04b936120d201bc7c3971f024a4f547b998851da600dc017984725d65e1c8cf56739df6248ca49987b124e369437c86f7216e066c0fe914b295259ccbe187e12c0a582a720c927046208acc428fc506f6511c8da519f817e467a886c39722195c7e49389230336592c22a81fd1db2025c9b0806f1f0e613498581252b3e3dccc2394e31da65c7c118822b1c8262149908df72b01524e77d892330f6066cb2581fd2296524c85b8efb124661ec0cd964b1a5607f48a596bb27e62e8c90b8481196e249c62091292a3230b4b5e926920d64fcc8a58efb124661ec0cd964b242e120449391291882546461696bd24d211bc23b90b716ee34ac22a81fd2d762e8c5af925b1fe61f8438e84252ba61e34acf888b11121e643d187a1165a2a5cb7797672f6a5dc45b4967d16fe609cb33935124ce5a240aa812b16365f1c869986d30a63c0c8e297272c1259e467c8dc91a1231ec38e878d196e320cad79720ad134fcc8a58efb124661ec0cd964b242e12046209519185a2e8cb5d892716be496c85b8ff30fc2574c59697672ee259f4894871d0f1a1e6444588890f425bbc5bb87a3152e5ed45b48b7f2cce4d4493396bd24d2609c21384252e5a230c6d28cb708de11dc695845503fa5f0c83f96891db2624c9b0806f1f0e31eca2796791a124c2c0928c83163633e4c2995af2a4a55bcb47926f2da23b7c85190651f465ce2937d26f2a6e44d491b8d1b1a3a42e4b938f2124fe0f2c9809343006e3b9cbd7924f205e5954555506b925233dcc4890670f96163443a96792ba642b4aa7906b165a1c7cbcf959f111620cc75b97f91df23abc54b9057293a1ee4b208c8f18f6518c80a97712cfa5fa49b1956f226a325c6419351268a2c6cc295493924a21e483594e709025462b90d241252f602c89a55af992e323c3dc95af0e3a1f8464b9297191e5df447197210db2524c92493b90e7e5d243b284fb3105) (ReplayFast.packedGroup 6 0x3d9654a891712322aaca228f64aa3b54749594f49925a3d248b85635925a58d494885c10b863f727a4c9d522cd4ba681980eaa44324b42fe922125d145de496871d11861f848bb51ab925608f420391aaa09f43f48274fd18406519c7e85147922e246c346892509761ea48a384f11e9241b4492504fae261d42836c91b20da12ec43c904eac1b574448e5147922e139428e53e3a11220fc9f190889f5b3eb487e517b924e08f4acc917aa243248409881fd08a65f1a875c9270472095c8755081a10244847694fa7adea3b52a90c6830b765482bf9c47f2fe537367698dcd1f4d3cd648c820301423cd2bf9c3512fe54bbe3f596f8a1836184844551d9fe2547277dc92d11ce1c548b35493a92624b477d8ba31246246c58d90c125de451c63d960d1f26249c75095851f5e1c74b9794370c16597ca1e8c412cf25f6c46f88d71a56574c67c959f100a205c40d8b2d1a3a505c684940b124a30b47b3912924d2405482b8925225231046168efb1746502c7b39269202a611c6478b7712463d8ca49892d013e4b9caa096d316be518c8b996672ee24d44c038c352fba320c9528c9724ee49ec9298fef24aa3c34691968f301660249d296d12efa4edcb9a938aa0af32dc3c687a30f321e8454b90572eb53e4ea49892d1186451c86092ef1f262482b06cc7b228e4304977891b292624b477d8ba30df60f744938c412ba6222cb0689271df6248c92e81fd2182387c37d914725de246ca49892d04de09649c2892510f24cb49ff94e6ac1b32dc38e965f2c1a1e3446b89250f461e643d096c122522a5c82b9269202a5d6a92ed493125a230c8a390c125de3e4c490543d87b650f2750c8c30bfa23947505147a1824bbca49972f1df6248c8a38929292624b448d871d24ba24840fe88c121824bbc8b288750b1a43849ff92ef2832182ca7383db26b1451e493914725c224828a3d493125a430497785fd1f5d3d467a89146a183246ca49892d2182409c38e9493125a24a446087d510ea16348c5984b306e182c304965f100a55dc2df943eb06f24b4c1b8fa11d321ccc402880f21e63eacabb5027a92624b438e892b2182524c49689291182246c3ea8875204e3bec491965f258649e4bed94190c16182449081fd02624654be3958727f238a4b3250c1a04e2c6c7b1891b292624b477d8ba31246430465b91450fc25614647871d1f5e4ddcb97965f283224845bb97db11be235c0fe94e718f6249cb06878d3082249461687a30f321e84b609129152e415c7b094632ee251bc80a975b080611c423d83df07ae621462098472cfa5b4cbf48b5f22e649c4b339351186a4a94641956f192e3bf4bfc907126de5b4477080692a6e472c8cb90f91ea606f46848fbf2362538c691803f24ae2aac5968fef2bde495467f9628aeb724b49bb8b1b1ec63d84a319771185a1f8438e965f2eb65cbcac28c8f123634acb3c95d319f2310440d88052cfa2cb46848d1d2fd2614c93e934527594516a49892d218232dc58d8f6312363bec5d189231256342c7f88927228a08f4203892116ea4a7c7e685fd11861c749f295f52dee3ebcb50939d1f62323c67c87e911c2425482f91a9025a4dbc7c483b52c1a59dcbb08925152e4ba487995871df244043c68eaf18825b0489494912d7e3d84a9e87a120ae49a4555978f24ea446c6fc8f13165a5fc4bb88f071ed2601c9a88c7b2086609cbf4927d1a565fcc12d8471227657746fb94fb26f241fc8e04f899232024c7c4914ca183409c48d9493125a3bec491809f21822494c0687e1265a4aa47d7580da926249c8a2892127ca24b42fe892b080e3f3411e832b1186246c860892510f21c74378939d212a46a4096980d1e5e464c76c82b325d251d425982ad22f9430677d8923292624b486087e11256230c493832b1b4a09648a2823d080e24847e685fd27ca61d4a49892d228a24842fe905f2fb65a82c3ad8751e66414438e939c9e6724ac15a8f33273a3dba860cefb1246027c813891b292624b4493832b04b2430449081fd228a1c747d7972f286e5614b2f92a92bb65f6c182932d2ba64b9c6ef959f2ff25f8a860c92d0bfa3eba813c91b292624b477d892302b6230c8139493125a43043f08dd1228a249a6e8d493125a43043f0892b0e3a230c6e889251df6248c49085fd273a612490294671db23c5c4938407212a08f40b7953d254d409e494858d10ea1c748709026a40b524c49687e112561c7446185fd273a08ec90289272922101c48c953d2ec2458ac24d493125a1f84495871d118617f49ce905f27ca249477d892302b20554799892704b2612482897e2a183524c496871d1186374449296c1185a3bec491815b1a56057458d8f6312362e8c7d7972f24f2597ca0c90c12ba64f34bed8ec12b3e33e49789493125a3bec491815b2e5e574cacf871d2cbe5f6c461927912423ebca0c892502b225b40aa8f332f06611c49392e7220e5cb4195958528ce377c03798692fc54bc665b92f12b0a235c402881b124e31046478c7b165a3474684912924d21e3480a87990f46415c54b96a330a6518c9a2977126a25ec4a3852f1924225b449590f9026201bc9785027925a1f547d8975b204d561649687290fc256126e8cefb124605644b6815502ba056c48d9493125a21e43788dd123c62184af489292b3e24ac7e68927228a)))) (q (q (ReplayFast.packedGroup 6 0x245c27887a32a5e155c2ac954f2a424a44388940d1caa4e4c49095c72182179c827561fac3e58aa6e3cdc721013f8e48b84f10f46246ca97855b0d1a3f8cb4593f9123a54848a388c326ee1c74b568921124e56647cd95cf2dda248422a8923033607f4771892705624b9c6ef97391da63dcc84e80372632611ab76d6ed2cfe14ac9164e55922e13c43d1952f2a9e5484a0693931242571c72a90c127c6165c8e454af92522344a9096f525b554c6a9089170f464fe4aa34ef58b1a3bd2b9fc9271232451c48b8203007e58e4b4a973f2a620294a578ed2aa771204a9d57c383460694be155a7ab4e41147f492cf1fdd49c63d18916ad5b245c75396acaf2b5064bca52cfa59e49c48478ff11a124e82948c8c32a421f8448b92912b6218246e2522d8c1648b2b7ac9170d1a5bd2a90c91d2a4258d448f94912ba2248cbc48926a2ff23348bf5491922e524448c891f1be2249cb1a95212f1159b649185bb2cd95486a909635122e4b7c48f88c3222224a4a4889190bfa24ac1a493d925de5be4b1f8927047a57ec7d5891aa22358d4a488919122e4b7c48f9521125624a41a4871d228e247449391112f7a246c48b84f111861e8c7538f38a5bf548496f9619123a245ca488919228e58d438e906f12560d741fe940d2dda45ec493900508a238acb955619922e5484a489619123222fc3ea94baac334b7c48e96351256451c1ae9111124d4b7e96f9521117e245ca4889192c6a1c7449589272c32108c21494dd2a421f5445f906127d95376a06959929ba562411e82e30df656ac9ef93e9123a58d4a908423125608f421482db1e06524448c87b5311a245c2158425228e101c6f1953d1d363b8c93a90892b7245549da8fe70d3639148ae815d31354fb648b89272c6a5484b0c8429084a4b7c495836506ce557c2158423117e1c749f693df125608f419582db1e06451c12c952120a21f54a488919122e2474aec8de324ea3b8c844915528f639143c3815d279a246ab0cc9272a4258d438e9491123224ac8a38917123a101cb0c9491123a451c49395210faa22fc48b89192c6a52ec8885619a81a5664a6e8451047a38ac37d96189e73245c3468f391f4d4186a9094911232245ca5dc7a32976418296fd52112461844a488919122e4b7c8ed5521923a54848a397a7124e24ac48d89171e86248ca0296e3125144461589110aa432474bd3892729222464b1a892b228e245c3d1891b2a4245bca06871120c2096437c86f724765c0c48b96e312355c0e494891f09e25d84b81868d264654bc6e296f52d163b6cbcc956b1f2a48acbf6516f923624748b7892b2c6a245c4938e2b228e44441a496e312514f7e366877b27bd5e9ebd39635122e524448c891f2eda12048b7891caf4f58d4a488919122e11fcbd3891ea36346c493f8fe91fde4b3c938951d211d45be48b9635125645bc1a489292dc6246a8b7c9271c5624ac20394911232245c620914722522d7c54a9259155645bcbc7891f281a43ac5d1938d24d252c4bb88c8f196e13c4bb69125047a58d42288c7b1a1657dc82e964f241e2dd4a8493492cce433c80a8f65125233e47f8923724f63fa47f792cf24e25a3cab79363293a5b44c0780372a7a3b2a7b2d147124e44a45af8a9524b2245ca488aab22de5e3c9c6926918f652c4bb8891f224a4d24b3390cf202a342cb718383163a33dc7b2923724923dc49d34e2bac6a38ac4958407047a451c48b8ead1ef600f4a9e53a7992e4e9ca928db31b6e55bcbb7968f299e55a49388e78a74f325ca92956f2d1e49fc7f48fef259e49c484793a72ec64e82888c92b080e0cac11e84512222593c203825927da41447004e559caa396cc30508f9a4a423aab4cd232ad149c6691908e9fd334ac7f45015a02a49c288dd11b2231371e6e38926a18315548604fd19fa2248a6f8cdf112455486a908922aa9f21dcaa7517f8f5621c48bf53f9a7f2245aa48c92b228e524448e51378df21e8cac384e7226d58664959619200d43aeae8891cac6b58d448f4dc7923a101c15080371b8e43aca335635923a24acb1a9491228d58d6b1a93cf27ca45d4494891d12424b844935635922e4f9448c9635279d3ce62fe86411e714f9648f8917279e24b49f2940d1232248c4958efb1242521c49687151f62230c37b86f92b0e581475e8f750ec6459a9f2d3e5123d3bee49688c30bfa3bea9f2c927279e4f947a4892112524b8448e555992361a34aac4f49924e4f3c49687151e922484491892b122e3ec495787d52e5e182c6e289192ed2533476e93591235521e48e8927290e05540ff93d10e52451c3c583350f724f2411c90332f0a3b3aa66c91d02625332bb4c0a9123a521cbb494669e9324b447385fd1e914fe62579322a79f4f3c48e95d1123d4f3e9e7891ea80b056ca0255598b7e55629e7c91d125a4f3c2fe892127f2245c49593cf2832247449685fd1242116c49181fd0262434cbe3860b228e531c49391ab2d0e3dcc787891aa7f324a497089269e1f24744958927080e1c7478786fb22f53c3e3ea858d26b221d4787891d124207f4495845b02625f1c9fc93ff1ea1531e037891d124607f4495815b298e0f6cabd935ca79f24ac9e79147292224729e7c91b123a4f3c48c892725c2248448b868d09e25b5c2579220a79f4f3c4945147a28e247ab06d60d1245) (ReplayFast.packedGroup 5 0x13c43d187111f3a542c6e290050f6e1ecc827891d1d2a15c4b1e966caab3245c98d867f2a421f2c48d95590b765b1c37b96710cea5324a90931b0f96246c7f0888b2d8e16ecb9189170cfe45fc7d687890f0a41d2a64d4c9122e4c6c33f917f2a421f2c7d684f10f461c447ce88d11eea5d2c3a88e950f6e44cc87e54c9aa421f2c98d89171f5a19fc3d1871111a253249194fada636574448e507589e241d47d68ef4b123548448b892931225f92ae9c91d0406451cae989272b3e425c78c94b31e6a407c033823128ce515c6e6531b9246247498d891b23164a44b9789212a424fac48b84f10f4654bcb9f93f91dfe1e3448b87a312364c8cb4595212e5e24849bb892d25222474491931b2316451c24080a90562249c79a82592ad65f0caa1972d1fa15cfea909377125a5cfcba99586ae5f4a4448e89232636245c3d1952100e25cbc98d80712522246c48e89232316245c3d184f12a5e5724b9f8f9b272658daae4c203231601c448b84f10f4654bcb9f93f908aa066ca908f9b272657248d694db2d2a4fac8988f191bd55cbe49687e10e3a5cbc49392310f195cfe37d973e9f3701c448b8f9b2e7f249c19a8f352e7d4a4648d891d12464c6c8c589170f4613c4a9096f525224fe4a97855b0ab2155c29b852d0a6a3a4c7f18edb12424facbb08eff2a7654c481e95870f224ee4c4b934d1ffa165cbca91f89db7080c9c980710f223bfc76d8927007e0cd495692e8a317553c48b868d09e2548449487cb11a221d42c6918b125221d4a9087cb122e1e8ca978e6925fa4b6c4458e7f10ca574c2db9136b12f625c48b531baa42246c48b891909e21e8ca9785590aae3a4c346931b1246571c94894aeab8f246c48b868d12321e8c98d84f12a5e155c2ac93f92dea553ca9095c71232246c48b868d0f464c6ca578fe312464e4c9fc952124b24fac8595259991e31ec54a9259165a5ed4bc792611746246c48c9325185a3d9c5558917288a2c6c88d977128de1e8c346931b295e3f8c4919393188259f48a3892722525fa480a8cb716ee3d049d59745192e5494ab78efd2b4e323c63d8a9524b22cb4bda978f24c22e8c48d8919264a30b47b38aab122e511458d911b2ee251bc3d1868d263652bc7f1892327263104b3e9147124e44a4bf49015123a2ddc7a093ab2e8a325ca928cb72ade3bf422a819b03fa5bd4a9087cb11a25bf477193a92f6e5df494a91d523623424203834902624484c498dc6ab4f33e4ad3953723aa4e94b0f9294ab8f24849f597612b8e3bfca98903d2b0e4ee476a93e30b0e165c8e485e72e2653f2749d54f125a1f84461871d2e5e574c7499168a523)) (q (ReplayFast.packedGroup 4 0x574448f56a1ad42248c490891b123e42ac496871d122e1e8c48e892727f2080c98d8335007e451c12d900b118613c434687511d4e54bc7348e7f1daa3b8c7b9960d1c0d5a8648f9521215624b447285fd2d414fe648f952121564fe449685fd11ca45da9fcc919123a248448d960d923e574448b868d215624b4b0689270f461c749fc88c309e2573cb7a90851d164b2476892fb1d2d4b2648b891f09e2548449487cd2592528caf552fba28e4c6c1f48483122e247c27892fb06aa0d4caaf87a328324d729fcc9170f464fe2a0cd419267d3a2e48f88c3122e13c430587251d165ab2855d31b228e247c48e95d1124642acbf98926a157246c48f89290b1a548448b868d0f4613c446890ab2a5e39a473e92daa637247ca908917263619fc7d695591252558c2fb9501123a561c48d911f2d6616eca24987712323de4a709547207a3b74ae95587922e5404a9086f90dee551c48d5563a636246c49395630c02180cac35563a636245c48d85bb0cfe19d47d6956330625c24493952109e252ac3d187111f3a3dd4a06954f095e53b4b468e95200a1edc82797230fca575c781963912395c2698d891b124e5c2430086032b0d5c2648b931b123616ec7d6952130622484aac89292e124e4aac3d521263616ecac395e910de5d0c48b8fad0cfe) (q (ReplayFast.packedGroup 1 0x4b1448e5493a9262472b50d6a1228e247cac29520a28f247498d815b08fe245c48f84f12d42451c4938dfb24e2246c34687111cd26242b50c91d2d42) (ReplayFast.packedGroup 0 0x123e524c493931b2d42248a98dd31b1236)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080008204000000040000400000000000000009000000010100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080008204000000040000400000000000000009000000010100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080008204000000040000400000000000000009000000010100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 52, 84, 87, 154, 174, 206, 213, 219, 235, 250] 0x400080008204000000040000400000000000000009000000010100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
