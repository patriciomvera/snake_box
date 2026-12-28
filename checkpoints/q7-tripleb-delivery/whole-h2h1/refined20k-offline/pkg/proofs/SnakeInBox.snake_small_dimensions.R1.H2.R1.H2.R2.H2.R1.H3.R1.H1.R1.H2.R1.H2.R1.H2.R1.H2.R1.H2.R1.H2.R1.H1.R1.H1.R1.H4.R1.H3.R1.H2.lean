import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b635469893)) (.fork (leaf 0xfa1b435865) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee39c6b877)) (.fork (leaf 0x15e2b45588b) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ea3a472865)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1da3ac728e3)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xfa1d439865) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xde19c17827)) (.fork (leaf 0x1e22c456891) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1b627c4d893) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xcf597242)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1be3646b8c7)) (.fork (leaf 0x108a0f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x6b056)) (.fork (leaf 0x1622bc4782f) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1e23a472869)) (.fork (leaf 0x1a626c49883) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xc05792f0)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be35c4f85f)) (.fork (leaf 0x102a03) (leaf 0x10e615266))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1de33c5788f)) (.fork (leaf 0x16e29c4b837) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16a2a4528a3) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xdcdb2362)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 8 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 4 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 12 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b235462855)) (.fork (leaf 0xe21bc3382f) (leaf 0x12b826))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023e478881)) (.fork (leaf 0x1da2c45688d) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee39c53867)) (.fork (leaf 0x1a224447889) (leaf 0x1398c2))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x11b806)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x1ee1dc33837) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xde19c27847)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xd65a5348)) (leaf 0x1ba3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e61dc39833) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x19222424809)) (.fork (leaf 0x1622bc568a9) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d638c658ab)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xc758730c)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1d639c718c3)) (.fork (leaf 0x13224444809) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1722dc4c839) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0xe35bf24e)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(prev h 10 7 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 6 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(inc h 14 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e635c69893)) (.fork (leaf 0xfa1b43284d) (leaf 0x12a824))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x10ea1b)) (.fork (leaf 0x1622b45582d) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19e27c4788b) (leaf 0x138840))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xb355f2bc)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf21dc39867) (leaf 0x106605262))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1e62d459893) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e23bc758cf)) (.fork (leaf 0x13e26c4781f) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xd2d9e33a)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1e61ec3a873) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1de2fc5782f) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1de3b4758cb)) (.fork (leaf 0x111195) (leaf 0x12be50278))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xc3d802fe)) (leaf 0x38c398670c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ce394718a3)) (.fork (leaf 0x2022043c861) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x17e2dc578a7)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2d452825) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xe05b924c)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 0 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(prev h 9 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 5 5 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 13 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1aa3144a855)) (.fork (leaf 0x1de1bc3584f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x4f01e)) (.fork (leaf 0x1622bc558a7) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23a4738e5)) (.fork (leaf 0x12e25449883) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xbc5712e0)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1021e42c839) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xf61cc35863)) (.fork (leaf 0x1ee2e45b837) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c22844f821) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12581a)) (leaf 0x1de344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f23646b859)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x130830))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x13e25c0f817)) (.fork (leaf 0x1822c457891) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b22644b889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xce19431823) (leaf 0xcb58f240)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d239471865)) (.fork (leaf 0x13623c45883) (leaf 0x13683c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ba36c668cb)) (.fork (leaf 0x3783f0600bd1742b04e03c) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x10b139) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1622a452889) (leaf 0x148689510))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xe5dc4250)) (leaf 0x1c234448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 3 4 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 7 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(low h 94 [93, 96, 86, 78, 126, 30] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 27 0 5 (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 15 3 (by decide))⟩,(up h 104 [112, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfa1b43582d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1d62b45588b) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea39462865)) (.fork (leaf 0x15e27c4888f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xb155b2b4)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf21d432855) (leaf 0x1318b2))) (.fork (.fork (leaf 0xa212422809) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1da3946686d)) (.fork (leaf 0x14227c4d88f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xd159b244)) (leaf 0x1a2334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1021c436869) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x610a212422843084)) (.fork (leaf 0x1de2fc578a7) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d239464869)) (.fork (leaf 0x1aa2d44a893) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x11e88c)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021fc3783f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1be36c4f89b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16a2b4548a5) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xdedb624c)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 0 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 9 4 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 13 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ba35462895)) (.fork (leaf 0xde1ac3382f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x85)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16228448889) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xb956b236)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021e43b875) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xea1cc2a853)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1de33c5786f)) (.fork (leaf 0x1822844f891) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xd85a9248)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c23646b899)) (.fork (leaf 0xe618c29833) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1622bc56831) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x120890)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e639c718a3)) (.fork (leaf 0x19226444809) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1be35c678c7)) (.fork (leaf 0x1f22e45a839) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f23dc738d7)) (.fork (leaf 0x15229c52889) (leaf 0x144858))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xe45c124e)) (leaf 0x1c234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 2 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 11 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 14 7 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1da1b42682d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1da2c4568a5) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x19e2bc4780f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xb5563234)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xee1cc33837) (leaf 0x132834))) (.fork (.fork (leaf 0xd613425843) (leaf 0x20230440841)) (.fork (leaf 0x17a2e45a895) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xd4da2246)) (leaf 0x1ba3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xf61dc39853) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x18620c21803)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1da3ac6586b)) (.fork (leaf 0x16e27c4c897) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x11f88e)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d639471863)) (.fork (leaf 0x18622c41803) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x144e82286))) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x12789e)) (leaf 0x1c234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 1 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 10 4 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1de1bc3384f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x5d03a)) (.fork (leaf 0x1622bc5382f) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e23a4738a9)) (.fork (leaf 0x13625c49883) (leaf 0x125e44486))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11d80a)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xfa1ec3583b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1662ac51883) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xdbdb035e)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f23646a899)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1822c4568a9) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1722844c889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xcd593242)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ca38c52865)) (.fork (leaf 0x19a2444688b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1822fc5789f) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d22c454889) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe6dc638a)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 12 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 8 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 95 [96, 87, 79] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 15 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e635469893)) (.fork (leaf 0xda1ac3282d) (leaf 0x1298a2))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee35c5b877)) (.fork (leaf 0x15e2b45582b) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3b472865)) (.fork (leaf 0x11218d) (leaf 0x1378be))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1de3ac738e3)) (leaf 0x17e2bc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xea1cc32855) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb212423809) (leaf 0x620bc1682b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b627c4d81b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x122894)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1021c437851) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x79072)) (.fork (leaf 0x17e2bc5582f) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xc157b2f4)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023846e8a1)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x134838))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1be35c4f897)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xdd5b3364)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(filled h 56 (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 4 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 12 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ea3646a855)) (.fork (leaf 0xfe1bc35867) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x20238460881)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16224446889) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xb8569236)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x106a0b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xda1ac2684b)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1de39c678af)) (.fork (leaf 0x1c22844f899) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x124898)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61ec39853) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xca15422843) (leaf 0xba1340e80d)) (.fork (leaf 0x1622bc56891) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1d638c5586b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xc8589310)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1d639c71863)) (.fork (leaf 0x19224444809) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1da394668c5)) (.fork (leaf 0x1722d454839) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ea3545a875)) (.fork (leaf 0x16e2bc53827) (leaf 0x146685286))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xe3dc024e)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 2 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 6 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 14 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e636c69893)) (.fork (leaf 0xda1942682d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2023f46e8bd)) (.fork (leaf 0x15a2ac4682d) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xb4561234)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfe1dc39867) (leaf 0x107607262))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xf61cc1d833)) (.fork (leaf 0x1e62dc59893) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e23bc678af)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x140850))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x123896)) (leaf 0x1ba3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1e61d439853) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x12620c09803)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1da3ac7186b)) (.fork (leaf 0x13e2644b893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xc4d82302)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1d6394718c3)) (.fork (leaf 0x12622c41803) (leaf 0x11161b434))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xe0dba24c)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 1 2 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 5 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 13 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1bc3382f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x5a034)) (.fork (leaf 0x1622bc5388f) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d239c728a9)) (.fork (leaf 0x16625449883) (leaf 0x125643484))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbd5732e4)) (leaf 0x1131c5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1be36c6789f)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023e440879)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ea3cc71873)) (.fork (leaf 0x16629c51883) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xdb5af24a)) (leaf 0x1de33c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c23646a899)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xce12423843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1622bc48831) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1722644a889) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe619431843) (leaf 0x121812)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea39471865)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1822fc5b8af) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1d22a452889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0xe65c5388)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 3 6 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 12 3 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 95 [96, 91, 87] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(prev h 15 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b635c69853)) (.fork (leaf 0xe21b43284d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023e4748d9)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb255d2b8)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1622b41882d)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13e26c4b81f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xd1d9c336)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be35c63897)) (.fork (leaf 0xee1d439833) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x640a813024043084)) (.fork (leaf 0x15e29c4782f) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13c848))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xc357f23c)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1e639c728e3)) (.fork (leaf 0x2022043f879) (leaf 0x110619430))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x1da394568a5)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xdf5b736c)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 0 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(prev h 9 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 5 4 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 13 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ea3746a855)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x87)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1a22c448889) (leaf 0x13a844))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xba56d236)) (leaf 0x388350660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021e43a839) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xea1cc32863)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2023c4778e9)) (.fork (leaf 0x14227c48821) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xd95ab248)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61cc29833) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xca15424845) (leaf 0xba1540e815)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1422644b889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xca58d240)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e63ac718a3)) (.fork (leaf 0x11e23445883) (leaf 0x11562326a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1722a453889) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x128820)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 2 7 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 11 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 7 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ba3646a855)) (.fork (leaf 0xe21bc3584f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023fc78881)) (.fork (leaf 0x1da2f4588ad) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ee3a473867)) (.fork (leaf 0x14224447889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xb6565234)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ee1dc39837) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xda19426845)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd5da4246)) (leaf 0x19a3144684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1c23646b8d5)) (.fork (leaf 0xee1cc29833) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1322240c809)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xc6d8623e)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1e6394718a3)) (.fork (leaf 0x18624c41803) (leaf 0x1358ba))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1822e45b8a9) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x145683286))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xe2dbe24e)) (leaf 0x1e234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 1 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 10 6 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 6 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 14 4 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x12d82a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x6704e)) (.fork (leaf 0x1de2fc588af) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1a625c49883) (leaf 0x126e46274))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xbf57723a)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be35c6785f)) (.fork (leaf 0xfe1ec3583b) (leaf 0x10de14266))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17e2dc4b837) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e638c59873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x142854))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdc5b1360)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ba36c6589b)) (.fork (leaf 0xf21d439865) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0xda19416825)) (.fork (leaf 0x1622b454831) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1b22e44c889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xce595242)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da3a4728c5)) (.fork (leaf 0x19a2b44888d) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1fe2fc5b8af) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xe75c738c)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 4 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 12 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 8 5 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 95 [91, 87, 127] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 15 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e6354698c3)) (.fork (leaf 0xda1ac3284d) (leaf 0x129822))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1d239452865)) (.fork (leaf 0x10e18d) (leaf 0x13783e))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1ea3cc728e3)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfa1d439855) (leaf 0x103e00260))) (.fork (.fork (leaf 0xa212423809) (leaf 0xee19c1b827)) (.fork (leaf 0x1622b448831) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x122814)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021c437869) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x10413f) (leaf 0x73066)) (.fork (leaf 0x1de2c45782f) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1a62cc49883) (leaf 0x128649276))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xc0d7a2f2)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2023846e8d9)) (.fork (leaf 0x104a07) (leaf 0x10e615428))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ee2dc53837) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14167b284))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xdd5b324a)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(filled h 50 (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 4 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 12 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ea3646a895)) (.fork (leaf 0xe21bc2782f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023c460881)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x14224446889) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xb7d68236)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x10e1dd)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xa213c2684b)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1de3ac678af)) (.fork (leaf 0x1822844f899) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x124818)) (leaf 0x1da3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61ec39863) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1822c4578ad) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xc7d8830e)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1d639c718a3)) (.fork (leaf 0x15224444809) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ba354668c5)) (.fork (leaf 0x1822e45a839) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0xe35bf37c)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 2 2 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 6 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(prev h 14 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e636c698c3)) (.fork (leaf 0xfa1b43282d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x110a1f)) (.fork (leaf 0x17a2b45582d) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x11a804)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf21dc39837) (leaf 0x106e06262))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xee1cc1b833)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e23bc758af)) (.fork (leaf 0x17e27c4d81f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd219422825) (leaf 0x123816)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xea1cc29833) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xa611421803) (leaf 0x11620c05803)) (.fork (leaf 0x1de2bc4782f) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1da3ac718cb)) (.fork (leaf 0x114195) (leaf 0x12c651278))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xc4581300)) (leaf 0x10d1c7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1e63ac728e3)) (.fork (leaf 0x2022043c841) (leaf 0x11161b268))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1de39c578a7)) (.fork (leaf 0x1822e45b8b5) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x143856))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xe05b9370)) (leaf 0x1e2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 5 6 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 13 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x5602c)) (.fork (leaf 0x17e2c4578ab) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d239c728c9)) (.fork (leaf 0x13625449883) (leaf 0x125643274))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xbcd722e2)) (leaf 0x1111c5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023c440871)) (.fork (leaf 0x17e2dc59897) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ee3d479873)) (.fork (leaf 0x15629c51883) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12589a)) (leaf 0x1a233c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b235c4c859)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1308b0))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x4207c0e81b)) (.fork (leaf 0x1822c457831) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1422644a889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xcbd9031e)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1da39471865)) (.fork (leaf 0x15626c45883) (leaf 0x1368bc))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1da3ac668cb)) (.fork (leaf 0x10e1bd) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1722a452889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xe65c5250)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 3 5 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 7 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(bitC h 29 1 0 (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 15 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b635c69893)) (.fork (leaf 0xda1ac2682d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19e27c4888f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xe615429843) (leaf 0xb1d5c2b6)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfa1d432855) (leaf 0x105603262))) (.fork (.fork (leaf 0xb214424809) (leaf 0xf61ac1d82b)) (.fork (leaf 0x16e2d459833) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1da3945686d)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xd1d9c244)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2402803004003004)) (.fork (leaf 0x1de2bc5388f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d239454869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xc2d7e23c)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1d639c728e3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x110619268))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14267d284))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xdf5b724c)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 0 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 9 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 5 3 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 13 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ba35462855)) (.fork (leaf 0x1de1bc35867) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1a228448889) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xb9d6c236)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1021e43b859) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x20238440861)) (.fork (leaf 0x17e2e45b897) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x114a27)) (.fork (leaf 0x1c22844f891) (leaf 0x141852))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xd8daa248)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c23646b859)) (.fork (leaf 0x1e61cc31833) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x420740c815)) (.fork (leaf 0x1822c4578a9) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13225c4a889) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xc9d8c240)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1922a444809) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1de39c678c7)) (.fork (leaf 0x1822f45a8ad) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1622a453889) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xe45c1380)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 2 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 11 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 7 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 14 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ba3646a895)) (.fork (leaf 0xe21bc35867) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1622b45282d) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1de3a4738c7)) (.fork (leaf 0x12223c46889) (leaf 0x11f637270))) (.fork (.fork (leaf 0xb215422815) (leaf 0xb5d64234)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1ee1dc39867) (leaf 0x1328b4))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xba15426845)) (.fork (leaf 0x1ea2e45a895) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1de3ac738af)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xd55a3246)) (leaf 0x1ba3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61ec3b873) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x12222408809)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13d84a))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xc658523e)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1e6394718c3)) (.fork (leaf 0x14624c41803) (leaf 0x13583a))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1722dc5a839) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x144e82502))) (.fork (.fork (leaf 0x107169) (leaf 0xe25bd24e)) (leaf 0x1e234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 1 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 10 5 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 6 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(bitC h 51 0 3 (by decide)),(inc h 14 3 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1de1bc3382f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x6604c)) (.fork (leaf 0x17e2c45788f) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16625c49883) (leaf 0x126645274))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x11d88a)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1be35c6789f)) (.fork (leaf 0xfe1ec3983b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1da3345688d)) (.fork (leaf 0x1ee2dc59837) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1c62cc51883) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xdc5b124a)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b23544c859)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x14227c1081f)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1b22844c889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xcdd94242)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x19a2b44688b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x17e2dc5789f) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1d22e454889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xe75c7250)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 12 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 8 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 95 [91, 87, 79] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 15 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1b43584d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x112a23)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da39462865)) (.fork (leaf 0x13e2444788b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xb0d5a2b2)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1ea1d439855) (leaf 0x131832))) (.fork (.fork (leaf 0xd212423809) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16e2d459893) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c4d897) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xd0d9a244)) (leaf 0x1d636c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee3646b897)) (.fork (leaf 0x1021c437831) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2102202402803004)) (.fork (leaf 0x15e2ac4782f) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23a472869)) (.fork (leaf 0x16a2644a893) (leaf 0x12964b276))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x11e80c)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023846c8d1)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1348b8))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x12689c)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 0 2 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 9 3 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1b23544a855)) (.fork (leaf 0xde1ac3384f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x5)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1a224446889) (leaf 0x12263d272))) (.fork (.fork (leaf 0xea15422815) (leaf 0xb8d6a236)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x10c177) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1a233c2884f)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1de39c6786f)) (.fork (leaf 0x14227c4c821) (leaf 0x13be70280))) (.fork (.fork (leaf 0xde19c31827) (leaf 0xd7da8248)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1e61ec39833) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x18a15422843) (leaf 0xda1341680d)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x120810)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e639c718c3)) (.fork (leaf 0x15226444809) (leaf 0x114621440))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1722d44c839) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ce2bc53827) (leaf 0x146685508))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xe3dc037e)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 2 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 11 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 14 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xfa1b42682d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622b45288d) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15e27c4780f) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xb4d62234)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfe1dc39837) (leaf 0x10760740c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xd45a1246)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1e61d439833) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x14620c11803)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1da3ac658ab)) (.fork (leaf 0x16e2644b893) (leaf 0x12d653278))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x11f80e)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1d6394718a3)) (.fork (leaf 0x14622c41803) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1622bc568ab)) (.fork (leaf 0x1722dc5a899) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x144681286))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x12781e)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 1 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 10 3 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xde19c2782f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x5b036)) (.fork (leaf 0x1de2c4578a7) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d239c72869)) (.fork (leaf 0x1a625449883) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xbdd742e6)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfa1ec3983b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2dc59837) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1c629c51883) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xdbdb024a)) (leaf 0x19e31c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b235464859)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1e22c457831) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1b22644a889) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe619431823) (leaf 0x121892)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ca38c62865)) (.fork (leaf 0x15a2444688b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1822fc5b89f) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1722c454889) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0xe6dc6250)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 12 4 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 95 [96, 91, 79] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 15 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21b42682d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x15e27c4788b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb215429815) (leaf 0xb2d5e2ba)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x10c175) (leaf 0x105e04406))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1622bc1882f)) (.fork (leaf 0x16a2cc51833) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1be27c4d88f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xd259d338)) (leaf 0x1a23346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xf61d439853) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1de2bc5382f) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1101e9)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xc357f2fc)) (leaf 0x38c3986b0c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ce394718c3)) (.fork (leaf 0x2022043e879) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xdfdb824c)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 0 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 9 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 5 4 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 13 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ba3544a855)) (.fork (leaf 0xde1ac2782f) (leaf 0x12c828))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x4e01c)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x340580a012223846010) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xbbd702de)) (leaf 0x10e1c5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1021e434839) (leaf 0x133836))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xee1cc33863)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x2023c4748d1)) (.fork (leaf 0x1822844f821) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xd9dac248)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f23646b899)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xca15426845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622bc54831) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1722644b889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xce19431843) (leaf 0xcad8e240)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e63ac71863)) (.fork (leaf 0x13623445883) (leaf 0x115623444))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1a233c668cb)) (.fork (leaf 0x17a2d45683d) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1d22a453889) (leaf 0x148689288))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x1288a0)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 3 3 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 11 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 7 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b235462895)) (.fork (leaf 0xe21bc3384f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x2023f478881)) (.fork (leaf 0x17a2c45682d) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1d239c63867)) (.fork (leaf 0x16224447889) (leaf 0x139842))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xb6d66234)) (leaf 0x1ca31461845)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ba3546685d)) (.fork (leaf 0xfe1dc33837) (leaf 0x10960b264))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xea1942a845)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xd5da4346)) (leaf 0x1da3746684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61dc39853) (leaf 0x12f82e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x15222414809)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x16e27c4b893) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xc758723e)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1e63ac738e3)) (.fork (leaf 0x18628c41803) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x145683504))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xe2dbe37a)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 1 7 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 10 6 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 6 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 14 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x10616f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x6a054)) (.fork (leaf 0x1de2c45788f) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16626c49883) (leaf 0x13b846))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xbfd782ee)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf61cc3583b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1428d4))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xdcdb224a)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1be36c6589b)) (.fork (leaf 0xf21d439855) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x15a29416825)) (.fork (leaf 0x1822c456891) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13f84e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xced96242)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1da3a472865)) (.fork (leaf 0x19a2b44680d) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1d239c728e3)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14585a))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xe7dc8250)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 4 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 12 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 8 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 15 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x126c365451f8a9a28bc062851d81ea03dc1b1451b93ca274c23b45058e4a24cc48741df946e077c54181da8a0704f4361807b09420752280c7bf14790b3651f8835059a20e227fca3b145e13dc1a9833b04c20ab227bca2f06a601bc05e44f3945e0d4c03980bc89e30c34185833a89471fcc25144ef85da0bcc1b144ed9dda3bf2210c4211a5513ae2108d2889d3108469344e788423492272c4211a45036606c8c3a89c7036461c44e181b230da26fc0d91869137606c8c3287cb0f9461644db87ca30aa26cc3e51851135e1f28c2689ab0f9461243e787ce303a269c3e7181913461f38c0a899f0f9c60444cd87ce301a265c443175913262218baa898f110c5d444c188862e9a258c401171510ae2158b7a895f10ac5bc443188622db2223c43116d50fde5ae844707ee2d3a256c447169512ae516874e827f28ac09f4125944e0492040ca2b010112a63a48922894f2024251c8ab1101127e32f8ac10cb9123e2ec865c891b001c37586e30e11121e2d485ab14a1116e1bd854910021512224c0eb1461111669f8d41086b1d3452044219a3e000469044078da61b5436b86d906ca1f9c3f58a5087fb23ac476835e87e3159c52043e798060e1c60243e59842308c09ec5e50bce28dc09e8a4287c7304453f8c1282bf30f461f815e81b330bc1c68c3081972f5c0658bd88017002c5f48bd717b20f8c005843b08862fa406c8b9d175a2efc0058beb178e2f421f1cbb114f22eca06ccbd917ae2e4c5388b948017112406c8443175e10ec5d08435172210ac5c083e707ca0fc41fe840707c6002c77d8ef91621002e0058b1e87c70f8c5964407880e2cda1fec3fd16890fc61f88b5487cb0f945b243e788422dca06cc44308761004215843117862f145d88bb3175a2e745cf8b93172a2e345bd8b6d01b20fdc1f38b4d169e2d2459e81a3167503665ae8b5716b203642224449978e2f52223c44716720d9c59d444787ce2cf2222c58b1461110e5d1838b174910ee2008435171d100621d844308020fdc1f38b5f16c22d645a68b4f16922cf40d08b3a888710c45b7443b88562df221ac435086210845b8443588562dfa218cb6700062da2215cb7506f62dda210c3e508022d8a1f2c3f107ca2d4a1f8c3fd07e22d0a1fec40707fa2cd2203c40708423be477b8b0e8843002c58e440787c62caa200c3e507ee2d421f2c3f107ca2d021f8c3fd07e22cca1fec3fd08023bdc77a8b0c8803002c58d43fd87c62ca21fbc3e507ce2cfa1f2c3f107ca2cc21f8c3f107ee3bd47798b0a87ef002c58c43f187c62c9a1f3c3e5165e0f9c1f88ef11dde2c1a1f8c00b16290f9e1f18b2287cb0f941f38ef31de22c221f3c00b162d0f9659283e394562c82005ca27162500260048ab900150f7e0048ab700150e860048ab500150e660048ab300150e460048aab0015001e0048a99001500160028a61000d0e360028a5f000d0e2e0028a5d000d000e0028a5b000d00060008a5900050e1e0008a5700050dee0008a5500050d9e0008a5300050d965168a2914990d8e5158a2714950d7e5148a2d14910cee5138a2b148d0cde0058a2500110c8e50c800a861f285400543039416002a17fca0900150b7e461800a85bb1d9400342db8ec6001a16ac761000d0b363af800685971d6c00342c58eb2001a15ec757000d0ae63aa8006854f1c4400142a18e1e000a147c70b00050a362fd8006851717dc00342898bea001a143c5f3000d0a162f78006850717b400342818bd6001a13ec5e9000d09b62dc800284b716dc00142598b6a000a12bc5b3000509562be800684a715ec00342518af2001a127c577000d09362ba8006849715cc00342498ae2001a123c56f000d09162b68006847f15ac003423d8a86000a11dc541000508a629f8002844f14f400142198a72000a0fec537000507de299800283eb14b400341f38a56001a0f8c527000d07be291800683c3148400341d78a3e001a0e7c51d000d072628d8006838f13cc00141a589e2000a0d1c4ef0005068627680028317001c2758004830f001c2748004830b001c273800482d7001c272800482d3001c2718004829f001c2708004829b000c26f80008297000c26e80008293000c26d8000828f000c26c8000828b000c26b80008287000c26a8000825b0024269800a82570024268800a824f0024267800a82470024266800a822b13240044113898e0022088c4b10011043e257800881bf112400440dd888e002205cc445001102de2218008816b0d9c00440b386ca002204dc28f000902661468004812f0a2c002409585120012049c283000902461408004811f096c000408d84ae0002045c255000102261298000810f09440004083849a002203fc249001101de0a7800480eb0534002406d82960012035c1490009019e0a3800480cb0514002406382860012030c10f0001017604d800480b702640024059812e001202bc09500090156049800480a702440024051811e0012026c08d0009011e045800480830224002403f80ba001201ec05b000900ae02c8004804f0154002402580a60012011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2f5c5ee8bcb08621d565d885851765131e2638bd70eaa28bc5e38bcb08622ec40528bb28ec737a43118dea8ec30a7414f833a8ebf220457888868cd331c43348c7281db03b4518448f8cc2123a140c521050219941b2475d90ea21e4528475b807a0d8a3acc99b12de2bcc4b3470f8e1e2d6a263c4c717c11bbe3778ec08eaf1bbc75f4755898e2f8a371c6e3170d1b7636e8b968ea328ec01b803f055d1d3e51f8727113e20d239ece9b1d3a1cf421c8a428e9b10cc20f8a4e8e7b3a6c4ce8e9c85eb365417a8d968e6f331436d8cc68e6b37a44328dea8e6728ec1568095055d1cc633a81ab06ca1cbe00283628e5b34141188d028e43334c66a8cc5198e32e454b8cb08e2736543e78d968d8b1b1451b42b1856228ea388ca2f017a29cc05d470194760ad453282b08c1328dc0ee86df0772013433f460793461a044b3458790c2217452845318a6229122a6c54d0aa328bc0628a65018113d651b85650aa11326217815707f112c627d87a68473181c304835e846328e41188239146e1c0451844439472084c30242039472084c101843b838206fc19d44018aca16521f3c5e30ca90f961a28865147d0b9e1738a3c876b0ed452143e386ce13d217ec60d0c160d7a06cca370bb61b5436440cb90021ff41af40c99b2a0bf46cb40b1910a2be4440400b87c61c4406c83e50856307c1f384c90962002c200843b08862ffc5f68c0117622f1c0648bb117da2e0c0588a2e81932e2c5cf80cb17662ec45f78bed17262e5406485871461032e5d68b9b17562f045e880cb17c912c62588bbb178e2f3a264cbc709922f445f3800b18011c460af8c4887c7317462d871107c63132388c42b1836136c27184d382be311a215c4d30e22131c5f3842b09922f4a388cbfd098e2f845eb8bd917f62fbc53d8bec898f10ac5e38bce88630fdc5db442b87ee12c45de43f7898e1c44389842b08621c3c1fb47138dc62e22388c6dd17311c3e3878a3116b2145c5ab470f96ae013c5ac470d9a22001c689470b9a9a00146a747079ab61e1c6ae46259c46189471047058e0a3a4c4c48e908e0b28ec74884191d251bbe75e86991d751ba676e83df1dbd132e77280091dcd13262588bc109961b7421d8b9c8963132437486e309611ba636e8b9a8dc72e0c51a8b8500e628ba0afc15f1471111652086e31a8234fc222827f14851b8e51e8d3f0e96350236fc1d5146d1b765c9807d17291b3e6c78da31b4a36546cb8d89154e35fa361c36507160d8a34bca450ffe1a5a360c5d90cb50ae616582b912151afe36b86d50a651af64b78af512d11aee4bf896c8d7304f403e86c103a90c1e18387cf14751ade51a89d30d411ad673883cd1ce51ace32c828103ea0d92358c833147d06b60d68a4e8503195414086588d5f0c2418083628d5b1bec2ee8654827f28dc0ed81d500ca04fa355c96915b625c223ac47514890b9651e84ef06c6010c17246a982ba102c0bf469d91aa235c1af469993c628d234bc9cf119a271a341c51d06c600d406346818ef61e041af467f87860f141b1467d814e02a419d467b870a0e0c19d46798fca1fbc1b2465f800a044408782908caf28fc41c8ae7107509165188599048a1652327c4ef055d190e41a8a3e8c8339c449b8e728c7f23644b3463b8ce2294231cc97d0ee225a231aca39046618b60aa853a8c570eec54083b48a33229c4598a50809f013c28c8a3c83db33140f68cc68c5336f440e8dbe80c7018c1b1456f902a15ba313c76f06bd18964588a408c4721cc43683648c43238c470835e8c3331dc64646178ab21b2a30ac859158a214a077c0ef1461184e41e8a3e8ae71d244d285728bab0db42ea461190b22b1c42b4605840628e22ffcea507323a9a2fdca91040503c60788a308bf32904457853881d728c453780ea87e3180c4b6407d80fa0fc451845f79b72373a2face2f072238c22f9c9a312e517ae76385ea8be32aa423b45ef8d9e28da2f6c37308e116de2db8ed08bd716dc76745e9918229022f3c7730f4d179637d87050b1a28da2eac48508f1172e4938a428b7f166c55e859c838728dc0e18a350daa1b3a2d9c9ff0b65112e1cc844a8b7739c41e38e7288970fec1df841b089516e63e18ac10f8116de76583a11d9916d62138a428a6b14d44df45b38bc61b122d5c6950d260d7a2d4c76b0ae1163651c81b7040115f630189728af722d4442428784a20a1c1b24435886a290a2bcc25306c915de4f389ef14a115d63a087b883cb33140f28cc68ae728f43dd8aef0f7108161028a388403080451c4571901222ac445456f90260d7a2b6c9830c06268c3b6896a85cb28f41748aa105c915a63b9896a85d30ba451e44b3874212ca03ec07d146e15a4520420b947208cc105456b841628e22b3c4731489154e14b8293067501ce039854d147d149e14d8526858b213c16288548aa328dc4fa86c48a9f04ec1d84543948a1a342a0c9d3138114fe1c385c30c0e16f229eca410e8a213a29dc20b152a081229cc85715da215229bc537149e06a40ca86568a6f06640d686568a6b239c474835e8a671f343e383648a631264237452f914a22b4528449d893a281451b452990be14a2296c895111e2942295ca4313d21cfc49d89248a53218c1b2452785320cea292ca37093201ec0ea45238a9613cc51f45218cbe2b4c32c449b8932) (ReplayFast.packedGroup 6 0x327c65d44ad895a32320afc15f18d11bce6288c688ddf057c63146e998a2318a361c4e5105e37c2272c4e51052376a272c4e5104e3712272c4d9104a36ca26cc4c110463672260c4451042361a222c445098213642728d34888b11146b844c18d86130440f8cf88d8713743fd8ce289bb13543f78ccc89ab130c3f68cb68987130c3f58ca0898712b43878c8e895b0c2426e8c788613057c26a8c6482bf13340af8c528053003c00683670092154c014406986f6029c03781b500d10c0618487d50fbe0c0436144a58cde069c398444194221bca1edc44107b5050625281408487130c12141b1898606c21fbc3f717ba12b43828bf4899b0fdc26686e917bd17fe2ff86ee906320c437748358bfe20d245bc831106922c67378e80915339b474048a59cde39fa451ce6d1cfd22867258e5c913b392c72d487b9c1a17a243bcde71bf921d66f28dfc90e7379c6fd486f9bca37ea436cdb91ba121a66dd8dce90cf36446d348599b26369a42bcd931b5121562738d7a884333b4210485399de1082428ccc319ad213e6608cd69097330c66c483d992a32aa41dcc971959002e0058c849073002c64143f790720fdc5dc4839976a2f32265ced50995138e76984ca89b73b5476c44d39da63b62215c42b18d912be2158c6a801710ac0058c6e886312bc62a442b9072134c27184db086210ac60e4839895e316241bc4af18ad132e76b84ca8b6f3b242db46ef9d721bba41aceb70ddd1d5e75a875690673acc3ab45ff9d1e17fa418ce8d0bfd1b8e74586e28dbb3a2437146259d0a1b722f4ce1f0bd113ae70e84ea8beb386c2fa86251c5117d62fa8e36905f375c414cdc1104f36bc412cd991047360c410c4451ad9139e69e84e689c334ec27044df9a72137a385cd3709bd1c1e69984d8888b1394383870b1a6211146a1470b8e163542383c7071abd1086680842089af33fc26b44cf99fa133a396ccfb099d1c3667b84c089cb207c272870d19ea1cb4683470d8e1a345240fccdf0ff733243f7ccb30fdb32743f5cc8b0e1f31d426ecc6109ab057c62744cd97e612b20afc70502be137426a8c1517e213320afc15f18811c165ed86e9976a2f22223cb49088d13b65a38446899713b426586e91dc5132e2658eea89db13b438286e91dc11c162658ee88bff17fc75187051d3117fe2ff8eac8dc71b8c75087051d2d1b8e2ff8eaa8dbb1b7474f87051d291b762ff8ea88bd317a43128e2c8bd317d471d44eb89d6189471544eb8bea38e2274c4e90c4a389a274c5f51c69139e27384e9088a352a274c70b1ab1139e3838d6689c3138427384451a91139e3858d5689c31c1c6b244df89be13842228d4689c31c2c6aa44df8e0e358a26cc4d909be11146a244df8e16354a26cc7071ac1108621084d90e5a343a26cc70d1a39135e27584d70e5a343226bc70d1a35133e27484cf0e5a342a267c70d1a31130627384c10e5a3422260c70d1a2d12be25784e10862306426c44af82be3112256c4ad09be135c2678c16895b057c621444789821b7437184af088e12b438745d18ba228d21b0c8dd0b8e1a342de42ab9c2638441558e1106aa384a155c897147d02fe2f48a3106c228f445e8a40817b28ec5178039017e02f41558a6b0d5d18ee430885d0c7614a238ac0010ef21d0c38a47e99472057422146c18cc21b0235ec6bd12de10e451e4117870e0dc408e8116813f0dec04f807b00d10976000826306de0972004c009143515ce2b98a3c838706dc0e141d5946e0eac1d781d4848308c412047e7948a274446d89c08d4f19bc0d38bef17da169c3988103145d1a964418ac91115081e51c86051512081a23cca350d4e2b0c3524473948a11e454a847281d703ac07742c5858a29022dcc5b9147902761c5809c88ef11dc522446f88de29123f2c47914890ec61d88a428d9b1b3451b46c98d9228da351c6a314691a863508a348fbb1a9c51a46cb8d9628da363c6c7146d1c26003870886630cc451f47db80021c523ecc39913611f5e4928a428fa7248c52147b99252290a262c7b914790f7e1ef84c481830304517457f871615fa3e8c83b147d1f2e42b8a408f93214452047c790b229023e2c837147d020603e80808f87000412e47c1907228fa3dfc39111911eb63d68a3a8f7b1f0c51e47bb8f8228f23dbc7bd14791ed61c38116865f0cbc51f4333866628fa19ac335147d0ce619c8a3e86d30e441b445fd871a17f205dc0bb145d03160628a2e8f6702f451747b1817e28ba061c0c3145d0ab61568a3a8f5f0d9c01447ab855628ea148c00505210ece1d98a4287770eec52143b98772290a1dbc3b7148505461c6815080bf000c02f45bd870e16f20ecc1d9146d076e0ed8a3683bb077451b42e385c628f215ac2b514750ace1598a3a855f0abc51d47a78f4e28ea3d4c3df142d1e963d48a3a85d70bac51e42e185c228f23d1c85514811e764278a408f17271452247818012286a3b4c9bf14891a7e34f8a348ecf271c522476593862912347c9c1148903a60748a3081cf039c518447188e229122cfc207147108261048a388a7714ec51c459b8b3628c229cc539148115161bd85448b3b167c51845958b2a28c22ccc59d1461165e2cb8a3089a3166451843c987920f3c52744c7870e1a3c0db85bd0bba28da218c4d1098e2fdc5fc8bef17da2f1c51780fd1462))) (q (q (ReplayFast.packedGroup 6 0x1744609473d8e7a28f44d18e9c93b3111c517435993b2284451d42ab945e0aac1ac8a3a956b3b6c2654ab38b02157c2a24a179472028c1198a169563290c1d883b5022a26da556c0a302b60122555c15d154b109c1fc4a9f947a22d452c43718b06143c1b84a9d945e02a4109802d0f65252e3348c4c8633056c530423b8476089c2ca431186320c443d94949929625241b24a99869a0d5c5274a9386aa1a924d9ca39014626ca548c9f311be2722544c35f05fa0f8a543c8af14810f8e2c1850f07c52a165f780fd17d90b2e16587b8898f0d7c2e382fd146a0d7c34e84c695031c6c4864a7f83ee068c1af4a7d8156220a53dca3114f316042c1835e94e30d7c31085e10a7d25de4bb8a36809301245304a6b91a627223f2c9f5140a1f92190c32706420302530c02d0f5d297e1aa888894bb068c0d08594839f166c0e7859494b729144fa876494b328f44d1851505fa13ea52bc42907f1246e51a86d5123529564c1857c94a71d2449645d3947a268c28a84c48b830d7c17e85d30b81169613c87c284cf099c130890d12fa28ea04dc09b06960d8a165c2cb0fa5168e2d285a314a1293651c821302ba081224fc6610bae127a391ca3b0a660d9439187ac85ef0bdc1b1427b893211ea11fc23f048e28b2128ca39045609ea123c24704a2165a525c66106c909263ce89d70f8e09241b2424b8aca1e7211fc24b047e165a524ce651ced291e4db8489096528ce51a86d70a9628b2369ca350dd61b4c23c448b89160f7a516ca350d422b2c3514617946e14cc35f861687ef2f1c1fb44ed80e2064a223c4ed0076111a515cd9f145335cc6c44a279ce2252c7394a2598e2066c63949bf937e28f23e6ca3d0f9a263230aca410a52185429c873f0ab60d922e0c3fd0b81185630a8a409447283c24c87649443290c1da8aa10771287e431855b0f451ade7298e64849b28d451f824d0a961ada50ec4d309c5075e1f385e303ad286e638867518e51b8664d8ca2851728dc2eb865d051617ba141ca370bae1b34145865c84ab33143708cc6849b095412687c0849f1b2c14186c4836b184c1278642836706cc0da833a943308941024501947a1edc5748500942f28e4109815504092856638866f18e5284e5218e610b76228c7348e7b1375284669687291a5d283e4f884a1148527564ea8a4086b338441ac8e12936f0f044db4a0d998a1b946634211842e08445274a0b8a3a1ec2504c5e313360f9c0ebc1d70cb9278e36989e2940f14545184a038a920d7a4fbc0730f6503ce28e80f293d32fbc5f6810302120d8a4f2c5bd06bd17061af85c10b79278e36c8a5093b737846fb46b382d6053c0f086b293b334b41388d2e84f7059c10041ef84f61f0a0e4c1ef0392165a4ebca3d14821cec3e382db0f7927564b685290f451636116858c939b28f42998365138f1cec3de496d94822b1c2ae896c938b08e44b4498d931a28f24e1ce57138339a473d49bf8e9226643de43e587ca0d8a4ddc8b70dba16dc41984d30bd6138a4d9c9b3147126de1df8a4e936b07840f985969367084c31a49b1836e28dc2ce8ac7127d26be3a0871b11aa1f6a4d6c6d706c926ae36b857e934f08b4518499d9306180c4cd896a932b328c65c498d93162ba451e850d134614024c5ca3d0a1a268c3db49858a9215123c6c78d0b7115ce28a85728af3290451885650f460b142bc859a92f3152c41f49778dae15743654965946222ec4b2496d948214a41b2873b0f8d259651885650a2a1652144c90d051224524afca3904022a1c2cf44f989f20f8a2ceca370bae1b5436644d18b3a2b14268495d947625f4393895b8f4e07c43d6493f836e24fc51b4955947e1c9c4f08642929f15842a2441d883a0fe24a6c60f0885088e51c8211044614ea4a2ca39042208842cf493f8bae070a484ca370bc615944ff86c48e9f242451b472b947e27843a742718e5609c451f493b932225d44b8471f8e3e1c5249cca3b081600e415649338b9a252c485492b932225dc4b84929945e00cc08487b0924f05fc53e8182821b1ccc0c9817e821704340858a4e91df26941f348e5932a199c32c44fb898a1edc15e86b286e313ec1f1436f86e20dbc19d438191de29141c088e5148524961578a9d0565248e51f854913c220be51f8727105d0b5648982d51219246e2e686a092331c6c3ed49098ab21b5c2f78ad50d9523a646788e8920724cc49a83649203274434748e98e3a1c52473c2610f8517562ea8a4491b30dfc1be833a919305ec542817c8327064c0cb8362918f28ec13788c5882a0ab244fc79b0f3e2432315c62b14850d661ac889f147d230e46d88dd06bd230646d88bd8e821f6a44dc78511010d5644d889706aa28fa44dc89b147522e644b8893147628bc2058039055d20be51f88930c85137e51780c514da1ec2267c70f109e33443f6842119ca133c3838855197a137c6ba87ef10ce334c3868da1103e17dc6748db51b92135c2708d771b1a368c6db8dcb10e6378c43d8df7113a382445184eb116e39242db8e5709b639a42658e7b0bd61b74419482980e20302413ce4f1cc513a67218e1709d120966f78e029047370c6ef48219b86376240fcd9b1b611fee2228d848fdf35bc6c2470d9ade362a26fc70d09bd1c1e38687068fdb332c67047eb9996339a398c4c319691c3e64f8cb48e0b) (ReplayFast.packedGroup 6 0x2e3650289f508e60db45224b4b8a922d2a538c149028a1a1453840ad815a02bc19d40a5814a28ba5c5c69d0d552276155889c96f7190452142fb96f60bec5274b8986122c4430c8a2518bd2e162058ad710c92e065c28a410e6a28fa078ce4d01e12cd65bb833b148202244578b35055903c66e48de31bee38245c040ed946203b453480f0961f37cc2facb0f1c0e17d25c0c4eb161a395c55a8b0f0bea2e047034941928239ca525c66514952e1e51d87870efa0ad456b8a3c905b20ac416890c970b37a41a58dea95d3007c00e89e9145d2ad67268e531cd622c445b85b7156a17ac4198ae90db92e0e3be88b511012e066f98dd31bb90bee6ca82fb1b2d2dfe1a9832e96fb1a7438e87da96f7365c6ca82f9060a2a9e51e871314750c1e6ca8aa71b2d0bee18382fb1479209641284e896f322045bbc80d1481189e3ba862696eb28f445a87b78a2a1eda4e3ca3d1156271a5b9ca31116a16525b8c6cb15a21b225b7ca43078a04cc51048e38c16266c471896e96db2d341af8783110113365178bc7014a2ecc2664b6b946208b407644a9933212a25b4c15902b60cea060c0c1145d2d9e4cd8b6585fa259a5b1c5cf12fe24325b0c9b70202041c33f4097812e0d8a5afca37195e1cdc5aeccb9199d2d6e5178bc709992d6642a8ce910ce135c2fb84e110de35dc1558d8d113a368c4518db7116e372c2db8de1156a37dc2f58e09106613ac36e89c3961a270a5abc6cf15950026381800896ab07b40f28a4e945b28d436a8a2c96a7264c4d0858696a33b1424e8ec2969f28dc0e7824f0af116ce2d98a36969b201c405835e9697202c2b1854496930c2c5a3c261052616925a2ca2f0146035426f4b4382de003414d802f16712d0601782ac879303e407d83c90a391c8666a8721195e32e259fc20914ea08020dcc1b703721da259ec809167722bc3af45bf8b7e28c256ac7ff15a92ce619d867d0f5d2a6e1e98a4e8a6b1a2429a46e5998a1b946634435842605fa13fc27f0869219651d82b115360aba259c8650965193e51d84030c9d2cde1a78a4e8ea31ccc3a88362966b0d544434b33961a395a199c11f06652cc61348362965f25244818a4314e704e4510493787aa24dc5214a6d81ce29cc07447298ba2242a138c8ab0f3906064fa89c8823f09c43948a3a80c7047408f890e804f06040138062866728fc19c8a6d06652cb602180ea80e701cc5174b2b88162c9a594c94900060d8a566c90f159a2452593c03902f921964328a408c9f28ec14a864e964b290c09787b5164701b41da48c18e8a1f6a2dac8c10e8a16d451e48db91b624623a3c7450e8d29be51b81dd14de0762590ca3b06a624e248cc76f12311d1e3a383b094ab266c3b98a54963f1d143a383ba95030d7c4618a80919b08c4366439d93ea27c41ce4585919a27c44e4439d94862c2c51b412182420f141ce40478892011c07340a5814a1614518495b9afe28f46cf8da10e2635ac3f747ad947600e420782ac85b71eb44ad82da963b28ec393897d0f5a257416dc2db06c92c6e2c0894e8d1729145078a4110121d9220ec68b037228da1fdc7b300a61ec20d5c3fb0839069e6388c73034e06ac1b14b1982fa01ac0bf4b17827a178c1da4ab781f203ec52749bb825e1ed22f6ca45090a17b23a5c4bf0d1d14d652289f30a6909fe3a5827f147913361fb84cd150a2f5a4d5c355017e222a39ec38d06c91bbe4d58364895b1cf473588b115d226ea223ca1118be28bc2238bc70dde18644a584ac94271cf4509487b8e7a26ea418c73d10610aae155887a89d32adc15584e88c4b1cf431245f5855617d241bca11106d1c1e1ac8706888b28441ac89d9088a362a385c3590e15137650889d909ba339a270c35909c121561ac8854895f28442574431942210c20afc9d91422057a215ca1108551306508835913b213023fdc9d914220d643fd47319422276439844d59422276426a44e593b20d6450884e489b32764508835909b236c258ac9d914221bba589c9d9142213746704b119422276425643099422276418444cd9422276426643f7942227641fb44cf956e0d6439e82ab099d130e50889d9098632ea41ec00b107920ee005883a916f1cf445b45ff8e7a17fa41ac73d10691b8e39e86e28dbb1cf436e48a1956e228244ecab7113913ae15584ea8bd30aac70785e8961f2adc7234b0d956e3922585c1390f692c262c088151101009e0be8027030105960b181650675283e5078a40960f05b40b7833a8c0f183c3034b058e4232646514ae392ea25ec52846e58dce1b941b24a638efa28f2061c21302ba05f2060c0c314c60302402c7c515c61f02401c803100a0d7a57aca3d0a2a26942624af394760bcc01a82b28d7b1af44b78af19336290a039c07314692bbe51c81590885059e51c816715d708ac1044ae99cf639f43208e611cc92b9e73889491ce52b7651c822d0146167a56dc8d30ecd2b6651c821302ba15aa56bc2ef05e2293a56ac8931105287e50f8a4095a71a2451b81b9045615aa565cd81147a368c6d28ac985ea36246b48d72958b367c6d082f51ad21fba560c5b7106617ac55a46c78d8e2b74362468b8d1628d24e2c98313892afe49b83d714852aee2c284de957325f44b848398e3a2432005ca111072002c62f8a24801712bc0054ab79c7a0e0471f4a119822)) (q (ReplayFast.packedGroup 6 0x2904406830b147e023c00080410116290451888df13e22f2402a8a34811b01e4076408b945e2f3451b846d08ca28e456e821280ab146c5e889c880832f3422f845508da1194520880d061636f451f808901160234047800117aa28c45f08a3b14622f8452088af145e28dc51e8a4304222c3451e82f50e5a20dc2158c87192620ec51b854f18be319c5de8c911952212c6588cbd160a214c5188a41145e1d545eb8d811b5a2d4439a8dd31bfe2ba42238ca5197201044a682fd014a158422d8a34808328d464c870f19a233ac26b84e110ce17dc4378041014a29e42c1858114723374672870b14f636346d18db71b9637846fb84eb0bd20bc402c80550aa2084a178cb0d19ba28e46588755190e2ba4223870f147a0bd45178e611b0236b46ff8cc50fda1c1c6ba8d891b3e36d46e38ddd1be617d42738e691162084c3468a37145e251451c8e61148636b46ff8bdb0b3e0d6c1a7822f153639ec50e8e4d1562171c5ee4041946a28c452088af145e221c44d835517a228e434583fd06be0bc45178a7514d228d4020807d03b204f45cc4041946a28bc2df81030082015405d803885e32f6c1094211842225343078a39014a29d44928887044208bc01c835505662e842778ad702660f441da4211903629045e48a3d04222f245f082f117a228d2178ca2f17c628d45ef813d173108461088bd1146908465f088af145e290c51b821106aa0d6c1a78887014a29e44a28a3505e2290c20c86bd076204f45cc42f18e0213bc09983b507620f443a6421194722f8451789bd148628dc17882ef09de04cc1da83b103ba0f4421986bd0442084456b841907bd26f615980389373290c0998b22903729045e488af11da26e44de83fd14f2158459f888710361e8a5f1c35f0d1628d25e4c78517912f863b988930d492f7e52183b5076201dc35e84ef08321c025eec13d13c92f6e51783fb007129a6517805900aa02ec01c4041808204f45cc4041945e076402080bb0071116e348845a8d7b109c35e42eb947a0bac53482e697ab11945e68a37147228bc570821297a713f4332862e97a31a34348835e979b290440689f5179a28d43448a6a943b367c6da8dc71bba37cc2fa8e531cca39dc37185ff0b6e28742f587570c4a3a0c3f446799b2a19e46cb45c98b921b5433085fc979f1acc4c64bcd861628fc4e98a3497970d6c59b4ad58ee62b52548c6891521153e2a78a428ae31df42b84bc98b0629da5e2c9a907ba25ba5e1c77d0945153e21b854e93d728dc4f586d90d912c36679821f19e110ae586842b151e319a215c42b18fd2a3e6388c73151e317a4f2c8c313c92f062e787270b4f242c57f890c84db169c2d68364845308a4136835e92e715940e7427584ea1f0a2a7ca430932153a0b0c7731196266c4be8972809305840244bbf945e0d4c01c871095cb243c572891295ef06640ca8a4e8f9329043ce8af70f91004e009800f1486236424c813907692ef663d866913f731343798c7b18fa289462f86e88bf728e42fd82048f8328fc44b87c091671bf445989fb0f012eee4f9868913a229aa2c6c58d147114d6000814b087606cc5228535146d15be052856f11012ee617e8654952f145454b4b9f8bea37cc6fa87351baa208228bc9a30af9013e28b804f146109fe13f8a40973b290c2f1899b0fa51f1e520852906ca1cfc3e3480390062c6a54bc6fb07cd29de40488af1101214651c860514ee0822425c851109633146638cbd19622a5c657467b897e19ec237437586ea12142394b9b93a224325cbc78512d12b860db8adc860724341818910914329143478ae10ecd1cb65188bd70eaa0fda0f9c1f303c21662304c60914850aae15588a08bd317a4450470b8e5a1c2a257c4af18fd2c362158c8091432c3445044e7961a3962270c4e106b2139c6be4a7b89c235e2502c4e11aed26a64d4899b148512865208a05094228da4d4c439135228f210fc21f145d16d614785b4815728e40558205046629ea5c7c16917352df634e8b9e802b00545ce4b1b82962df256dc14702861e145b349b1883a26c2345c7f30a922c6a300c14b172d12a63fb8b8e86e312a4521400993420022133c4990d15036e300837081432b6c522402381b6008c06784de80930284024426584ca099a4d7c771135d1c7e467871e94e305345384b4986fa2d2259fc80b16351cf63ea86af0fbe1cf246dc81311b52a6e7388e730d6a2a6a492cb3f147120164028a3e863302a418c45578d0e151c2ab854491d3249451d47fd8ffa23a2379c8370de52e1e118853a905320a4517440d8ee628ec2068b8696971a1c5a54bb7846208b4363c6c7146d2ed61168a36975f1e143c1835e86df1fcc1c0837506de291452189d301df27c43b340e9946203bc53b80e8898f131c51a440d882210345274bad8172293a5d5ca45097e11c25d4c72713c220fa308c611148113ae70484ea8a8729144768542974f145432a4ba594821fe42b085389747012c3d74ba1882e0f7a5cfc35f05fa17743428b98973b23642d24a5b948a1fdc4e9868914b52e463fb8b909737240c2e6890e9733171c2de4b97828e1fd43a28b7c94b328f42e9874114b12e56332865a93bf277c3d44b938e7e28241b24b8d93fe2e345214b9187fa2e3a13dc1b704f52e3e4e981818d1206021bbca7106bd0dd61ba83770675) (ReplayFast.packedGroup 6 0x28dc52185b30aba290c4ff8b931739313e342868706bd30de0a78a410a52156c2fc4bb5976a2902536ca6d14612ed65228a4313e2237c51a89d30ecd1ace3408c368d3f331434f8cc689cb180c51e828b15a21aca100ca39083a1a245da820086b30d642728dd50e6a20922dec5dd0b790a0624783650a120a0229cc5290a71312611889249457317c62447ed8e1e1fb24b6cd81147a28ec6b582f514551ace359898a8ddf206c4b685290ddd2ec65d88a429897182c2ee89bc98932c5461c48bd8e3a235445e4c478e3a22f2622c69f06c5117e3fb845e987318644a584e8958b360451e8d751b122b12619c8bf0f01305e38e8642982b19bc33a8364941f283c24c8766982733146674bb193fe0dc2107ca39041e08841044bad8ff6207a5c4ca4318720d7a356c5150d592d966198a428f931f245204b5b8faa0d9250cca39041e28623e4c7490f911ebe51d80310f5e0b1c15847c9948222ec2b289ff0f912c3628984c6957f20cc2f54a13855a0ac40598bac88fb291423e849308ed284623e8481149d2226457888893b32ec45ad4869982a305c43446c3982a305c55f4551982e2d92256cc1709ce12b4509855089d3304c5d88b8881e3305c0784359982a2ec46098b0d09d20d644ec8a110d86380a55acc171569111e5d88c13088d21ee60b887a903f305440f444598262ec4586844489bb2ec460984dc90db305443645f7982a17da0afcbb102bd1fee5d88c130ff51cc65d88c130e6113565d88c1309a9139660a8c1317622c342724b1597622c52589cbb118262c4a588cbb118262c42184cbb106110fde5d883f6899f305c60a84ce8c33304c30c44c398262ec4261483d982620f2005cc130016325465645b7982e16da2f5cc170bd5310e60a8db49883304c6494c3f9826324261ecc151b6d30ee4838642987318842f087d2986f28f445d8511098930d652185d9126a172a4d6c6d5135900a60188028986727fc5ce44d99176174a260cc13182a2ec4260881f18321362560cc17106a2b024a4c937071625225cfcc171c9a208c6fc84eb16662e7c55a4c31807202ea003c007149d1ca62e8890f16021ca2617ccd119361c3a616c98902fd2c9e4be8a3b131225fc5934c2b8b8e2e6a614c515184f091427d4c25916a1df444245078a2a268c32c44f98a0e13e23f5c7eb0e15308e01c811c98432a8c3d54c1f94760d8c277825f0565047608e8c1d882a05f221cc07500da060a1dec7270f7104be1da83bd119610e44b84119825e04643da4c1b947610543d54c199afe0c1c6c04c179482305c5218ec314023b1260bcec309423b1260acdab16ee36b241dcc13192620ea490ccbf0e411a8e09e84a11242288234fc6db03d628da143c69f050e1a8a609cc87083a3222582ca37196232f45824c1180560d8a5f4ce651be62fa2607c03705e621923bfcb331cd11de63bc877f06bd3036296861296830d4c5a043f193060fc2603c353180d302e3f687068c9f28ec1b180350c9d302651c822d015a257a603c035056d301666281e9198d300e0f58c99198e328c5ae420d845a057410980a3097e0832600c22d01462b625ffc7f7148116c65f78bed0b6216bc5284bfd976228c45ec8a8506112fee1af8b4d0fb52ece5ad8bb1976202945d94bf9994a32e42cf441d883a28e25fbcd9f0e1628a257cc7f314811dde5028d8c8ee31dc43bb835e95db25f448a46b1947e1ac457c87c49213174459547b9947e224c30940db8eea036a2e5c5cb15da1ee201eca370df62422012c025007a0ac25faca2f01ee2c8a5f9cd950d5e365a367cda30d9e36546cb87551ae61f543728bf18e16333c672473d9b2a1cf46cb4beb88da11943024be98bea394a5f3ca7917052f965178a3b06a600e41378be3963202f25efca39045a084c29d856b146a10742a04bcd979a1da25eec5e31259015e198805706712f6e09c81168e172c343854707961a1c1a26bcb0d09ad214e586885288432c3421044c1961a13023fdcb0d0ff5136658684d8899f2c342674bd5945e2c645054bcd95be1d9a4c4c989083228ea5dec353147d2e564cc897096cb397c52184e71cd222c443d86411cf513b619c833504d213b25acc47f09062bda5abca3d116a13ea5a8c48307bd2ca651c84bf02cd2c8e517803309bd2bfe4d18b6495cb2b9416a828d06c92afe5868ca9109632f421086e116b1270e2508a4110122722434cd731b1e2ac442b8db710d2372c4378de1113a37dc45184eb138621ea558cd8f16ad150652287ff0a8129a601c80c2943b05340a48515177126f646b8b9892cb1cd46ea46e199a61c8439b86e0919b08142fd88cc926f24dc55f836292730d541a988830ffe28fa145c50d172909462ec866b0cb9059e51c816714ea0942141ca3705162b1c141481b94821cec42f86108faf283451a47559b2a1f7c6cb459f99a2326438745519c9a394a0edcabf03b514be4b286fb1461128e3bf851309890bde52187d315fe1f5a178c8930ed6222a108c2f1042103266ca8d9701920bda22fc9cf0b09116e28686650cb111561aa889312710bc633186670a5d076e49b8b2880cb28dc11681db00ca1b7a033c0670775084652085290f8e157429c408f8ac21652020c8d30082268c1858a3f14821194236877d094628bc04580a512ce1fa2045c0a51299010622f846d08ca)))) (q (q (ReplayFast.packedGroup 6 0x30de0c28c3699eb28ec51e82f51b0237fc01c8d6b1ba6317c5218a410e6a3134218842b188220ec7418a3117ae1cb445789fb0dd22f1c50f8c3f0d4e32a4652884b12421084674885509ae219c5028d8d1b4630f4436886f1262160453c82fd11c633b415d83531b7a372c6f08df719e713ac2f485e4926328c44578887112a0d5415d8ced05fa24c449789030ac2073c2df8703090d33c651c822d036e257a47fcc991625179672f8a430c8223fc4518e4d0bc933be44987731115338e4578a79110d24e646f8a4113e2274c4e486910d1a24e464a48fb947a1df467143eb91f60faa676c98911962f125cec7830c01238652189ff0e8a23845ce4ce78ac216fa671ca3d0e921362670ca3713fe159437d85e30d8d337e4fd8c3e99b71c346364cd99b42310a66bc3fb06c5308e10981591845335665a8cce927328ec01c8baf12721a942c18355199b320c15d4939947600e44d48baf12720aec642860d190512ae13f84aa999728f445a85d2943b1bec50e46cb935a1b2a664ca3906fa0dfc5b4895a817b1df451d8a2f00722e0c2c08583190602f458c860f1601300e30c80051806069a353c6190d4e31ca05ecb750d4a0d5405e4c6597de2fb463289e897c728ec01c8213147a1df46288b010c1e183451e877d18de2dd43528c8306aa2f8a661c9a918de1a941aa82bb1312320c306896a99771e143c18b7c875b28ec01c835b082e0aea097c3ad075e0e941d4812e992b26a451e877d116a2e0c2c085830c422d6c4b3412f8d4a325409748b38ba2244a3fecc6f197502be459877d11962c043fe89710c1e0bf459385d1198500a60578028998728d4343854913c224ec4bd8c9c914f223c453888a998331bc1d683af074a0ea465d889306aa28ec01c82bb1312238c5d7812e99771a945d78685189532de1c680c8996b1cdc65846a7989a1a9a622c00504d907b649381830ba224320f2c1e503da2cda0f4ccc5198e07a46224cb397be28c264ac989012d1cbe6588ccf0b3e325437241eb998a331c37281eb03d21cba656ccc5198e07ac0f484ee99571df45804ca18efa2c0210dc1950435327e2738e68993b278c35048cd8d0a233264bcd6b147628f46c082f518a52d6e64b8a3c8eab36546cb875516b5325e17e874315e9325650d861897bf28e40518bde983b084c60e495b947219f4221430798860c1c4ad4c939b1231b2648c8930ee6220a50ec5dd1439307601c8c1c831f063c62f4105820a2d82353c61909d21a9c6384c8f87022ae2646cce909ad322e73889371ce5025e1aa82ba807f00fc04b4c8998f630fa15dc2bb05592c064b58b0112cd321e34e82fd12dd32164c488d312dd320e4c48b8a990308b42b54c7f845a14ea63cc4eb1be62ccc2fa8ab498ef12946394c7596fa31be2a48c5a98db367c6214c6b807210d2634c0a515a931961c6826c85770aec3d54c6385920b643804c6191261a923d7ca3b052e1eba434ca050e1621a262ec03b00721e9a59bca3b15ae2cdc2144c5b8d0e2aca148c2ed052131666de886898af176c49a85cd0daa17f21f6c8771bee227427583ec98ab18646524c3b84fe1f4a482c907120a190a617c6190e1d309e31287578eae17aa5fbcae312dd2ed64e78c3a972735d46c44ac599ca2fdc6214ac18bea35cc6f98d8915233774533cd9f1886371a50bcac51885271e6388c73034e0e2c60a49c1994a27022e1cb331d62170a4e0ccaf16be32e4617498d9bba2c3a4a4c9cf1391206e672870a8fab0d8c27782908c3b18646528cb8806f28ec01b82f30561179659985c39cd239ec2c6c6dd1581141e5228bd10a8110a62148a3a89cb232c55c449f92da310a214c2b514ce0aca1f6c8a31666270443d43eb91fa184a1eece71129239ca180ca3d0fbe262a12dc25b1479091e51783dd07d61c0451d8167084e0fb41f48a39142e091c22a8b210072084c58c84291462028c4288ae1146a293451b8231147a1df452088ab1362206c180898d0a520d942a58656885328f43be86a484b71f544e3424782ce10a43018a17084e28f43be8a39145e0fb41f489a9148222ac12380a30b1a28dc272849e848f26a41f483ed084e10a451e877d0c0622ac51a8a310a2a174c3a08a91014a160453c85e517722a7c2e1825b0a0e09642a582470afa18743ee4a91947a28c428a8a390a5e28dc0db8a90893f28d42138a3d1472028c2c68a37103626b424f8a3901461074221449f893e08c429d821f0b9e11e224fca35084e28f451b881b0852127c1b289e114652a464928231184d285e0b38a2f07d6109c51e8a4508aa15c4520421b843605fa466c5e1173122364e98a908b1f314c410458b91261dcc4464539948214242c5858f0a71207e393897d13c224323fdc7fb0982207c217c2f51ad1059e5da8a43145e0fa4466842f02ce285c51e8a370f9228c2466cc551486178c1f58a2f08aa28e41098bb507da0fa44d48a4113fe316462b841d007a28d451880a30a76233411886d51725315e1f683e90c0a214462b4c599472084c1f683e9036e17ec1068c57814a28c4457888698ab0fac51784551472084c5da83ed07d228dc0db85fb041a02945188887115e2902629c7ef103d1c6638c88c0972728dc52185b30ac627fc2f188cb05ee2e4c3a282fc98a3028c0528b831461059e51c81b702cd1ea637687a89727) (q (ReplayFast.packedGroup 6 0x200e0518c8089db28fc1a984ec8b6b051c0a6880285430a8440785b4801f00440078b4289c3214c27044218842138242ac85310a916de210885489b716dc26d44d38b6e134a436cc3d10d927ee61e8dcc93d730f46e544af895e3102215c42b1881135e67584d693b331f461f44cf907a133a361c00b0d851bbe3778a4086eb0dd4522467b8cf6291229ac1470a69271e5d78a888b832f442e049858fea311a4b6cc0f147523fe5a08a3a841b06dc10644d989b228f2251c4a31479238e5708a3891a306145c748cd828e2c6a00ac01100291bc610f86f091672004637486991a2233241dc685189520ce4c48bc4824b17440924229838e08a23f6c7830f0a2df23e9cb2f0f5d1a5e52289f10d2d00a60ad80288f5f2f6c4598b0a8ee3056c3d7470791fe1c1a3acccb1160a2fe46748ce509ae21a2396ca3101ee2cb238cc07b06751c2e5f78bed188a27a2359c5631309186658987068c0337dc6ee8c788bd736346d145e59ba631622c5c6df009a077226eccd517f10b5e6e98ddc84170e3429441b989ba1c2a023ca43148228e4023815505ae28bc109858b037228e4115821302aa26cc2f2853a837329144f888df14722f846348a310372082a2c5ca371482162c52d8a348bcb28c405285508b1728bc16b80471366162c51845cb92fa1c9c486458b91261dcc35245519126117e4578886887f28dc2f086850d9110f645589be884728f43a486b285af290c520843d147628bc01c8a390426011c16b822b1bfe055466e8a43148206dc4d9853b124a28c40528113096e22bc64a8bc3110e02c421183550f0e079415d8415146a1e143c18a43087e3ac45e8845e887f28ec17a8d811ad63134218842b1076310439689fb187e32a4425842110aa219c52186411c9a397c39a8e831932328c4908ce909ae28146c68da3187a21b421f8b4b197510fe6588cb9199e3394385896d18863734439889d114622dc2db84db099617ac41986dd1cf639a459984eb1bee374c6f0443d948a27c446f876713a628d21b7ca3b082a0dbc23e8a1284e728f4277836304e60ba216bca43148228dc16b88df095228d216bca43119628bc5228a39008e26cc5188a41042628d451b8565148627fc51c815518de0b5c0528b870d8e178453c8baf0c010b5e51b8c6f0aca22bc52189ff1352221c4408baf0bc21a142e586c713d624bc37f86f70a590b4e457858a8173177c1b04047946a290c02388df15b629044f889a913a612a44e48a370d221a345d780b912ce183c51789391965011e52188cb008d086651c860f027f0bf429d8563176d011e5178a41008e04fc52282191485039e16982d701cd08663b987191472028c1098c910eb22b6c5b3860f045208645ef853b046216ca09fca3111261dcc35240b98ee21c641af40479486232c02340978c321c12023ca451472290c09f85e3146e06dc2ef813d147628bc01c8213148226a404b80a315c208b408984b70a76183c67689670f0e1df43c182b1055a28f405c82c3058e225c6718047089213bc55b849303ce077204bca43027e178c2ef8a2f1d6228c451d8039148629044d48adb19ee32541b8858111c62ebc4c480970d49023e04782fc86e322bc51d888716da0d545d282bb1032205c4c48415122904fe09f8a348283225c1a98656827f04fc51c8a2f042635ac51d8eb1148a374c66e8a4314821cd462684310856310441d8e831bfe0dc45428ae1146e32bc6708bb10e6e2f6451e8d81109e0fdc17a842113f6215461f8867195232f43708ce909ae28146c68da3187a21b4437844713823394385896d188637346f08df709d617a42a885f51be637746e48141192d0dc65178eb11352290452185cb19ba33dc4ff88e1176233d2101cb69040505063838c990fd904fe4d48a411486172c51d8a2f007235ac7588a451ba6317c66e8a390e6a3134218842b188220ec7418113152a37fc1b88a0113fe28dc6588cf7045a2f7c307815912de259c67687870efa0ac41568a3d1b0202e41768cad06a60bd421e884f1b7a10fc4ec8421028227ec3748855027e30fc433807919522c142fb81a719d221bc30c84d717f228146728d8d0e16368c4b68c3d19e50dc66ff89a91482290c2e58a3b145e00e46b58eb11ba631342188c5f18ce337439a842b188220ec74183710fa60b2c51e8d810e8a0bd467a8cf917be183c4b7896719da1e1c15d82b106a60bb46de89c718f630fc654884b0842215443385f710de27643748619194a248467484d7140a36346d18c3d1b9637846fb84eb0bd2179267cca39145e337475889a91482290c2e583710fa61d1467a80a3150a28ec51e82f51b0237fc1098d6b1ba61cd462684310856310441d8a37195e338439b8bd9109e0fdc21089fb10aa30fc4338ca9197a1b8467484d7140a36346d18c3d10da21bc22389c119ca1c2c4b68c431b9a37846fb84eb0bd2290c3e9874515b6172c7588a4514723a0c5be85e50ac625bc5db860f0a7533ce6218cf299ef32c46ff8a3b007235ac6e98c5f19ba290c5208735189a10c42158c41107626a47418a3117ae1cb464a89fb0dd22f1c17a8c3f0d4e32a45828bf91096214c6748ce510aa135c3858a051ae621645588c3d10da21bc61b89310b02238c4c48cf318c6127a679cdcd1bc237dc67948e391c62ebc4b84931946222bc44087831261) (ReplayFast.packedGroup 6 0x132c3ab86251cee39e45738c8b104e286c574835886df26a458081d5016218342c0869c865b37fc6fb84eb1c9a2ccc55a85f51be6374c6ee4311945e0d4c18887b3065a11ca158ca3b145e00e44598cbb1985086651a8a41147202945e18d8114760bd46b58cdd189a10c4215800b008e10dc62f8c67099a1ba44ec8ca9109616dc4338dff096e107c219873513523a0c10c80a51472290451d8b4b145e00e40518a311976330a10cca3719622c146468a051b1a368c4368a2f0072028c5188bd7115e221c4408bc7112e1e1c3c187850d4e0aec0f28bf9082a262440d8e4d190e35cc3458d891ba61a44636886f1d6227ec44e8de11bee13ac5998ab50bea37cc6ee8dc9192e302c64c870e83c72d242d28dd31b7a11946f08dc71d6237dc6ee84eb1be60aac2fa84e7156a04be73485bb1cf622c42c640ad946a28e4520804706fe0df4056812f1bfe0db42318e4d073e39c41d3838101d239846268431086e317c633841f08661cd44d48e8314760bd46b58cdd0856002c2548a371962078c5188bd703960fdc5178bc712ce32143748213075a00e46648c630d4e1e1c4ec84f71b0232945fc81e5195236f465f872109ae206c4278855140a35cc4338ab11b1217dc4f58c6d10e6371c44e8de3114637dc2758b331cd239ec36e85ff09b6132c3ab86251cee399472985f51be6374c6ee40eb8b9a17f2056cd6b19ba3134218842b0016011c21b8c5f18ce08645ec83f70dd22764654884b0b6e28ec17a8a39074e28c40f1837d1d6203ac1bf8c09195e32f43708c8d140a21640568dff06da39341cf8e71070203a47308a410e6a26a474182b112de1064517803918c60aec6c083531b1a36f46d185f713d621cc44e88a310f639ec7348b3309d637dc6e98de0862f13c42f242b1929a28ba10cceb1146a29044578a3b145e00e41c089a91472011c21b837f01d60df44ad860f12de106415d8897110e160c6b58cdd189a10c4215800b18be319c5e38bb30dd22764654884b0b6e084c33e8cc909ee36f46ff836d1c9a0e7c73883a701d2398439a8e8301e2078c5eb86a71ba61d620fcc63b0a121962075c047148228e40fc80eb146907564d481d5147507e651c8a41008e0dfc1be812f096e37fc1b68e4d073e39c41d3838101d239846268431086e317c633841f08661cd44d48e8314760bd46b58cdd085628dc65881e314622f5c1fb8a2f178e1ba410980390d4e27646528ca91972072c31f883319561e1c3b88d8103ca13fc6de8c99099d072e307860b147204bc4d48a3b145e084c01c8bdf0a7608c40e581d483c728dc11680290a4a23620eac9710d4a106444b82ba839722bc3c38783175e29e41bd85611672013c2ca412f8cfa28ba075c37d06fe0e044d4883b01d604bc1bf837d06da20ec07589e1070226a451d860f0c1a03c4518802911b20dec5d782fd190625c4466871d145e084c01c8b2709ee0aec394889707d62104445412f8c7e20cc5d7877106f62362078ca3b18ea28bc3c18039198503ae33e8a2e81d328d4520804707520e9434b8a3901d206dc51d8a2f0072084c0978ced07560ebc20f8aa1086603c4051822d11c614ec0ac80eb147600e415d88970d4a1ff43c3831681d7075467689a9160227fc1168a3b0072028c1d686970f0e1fb4158837b0ac62d2c16182c716d221fc0758a6d0f861e8c55b81cb043107562928553062d03c60238433145e0eb420f8a3b007204bc67682bb069e03a45aa8a4107521a5c51c81b706a636f46ff8c631b02225c1098c4d086210dc62f8c670e6a26a474182f51ad63374215800b14622f5c45789390d4a1ff41fb8bc7110e3ac43c3878319621ba435380a514f20ac442789d9194a2fe42ef85b7195232fc39084d71036219c5028d730bee2ac46c489eb18da21cc6e38de31bee13ac155836f03aa08c411081f90caa293c2c4853908fa03c45f78a1503c50dbe0bf853b0462197432a866f0a710c5e0ea82b083c7326426041d5875a0eac1d7841f086628ec0ee81d5009a13bc0f381e3166d03a651a8047086e28dc5208a2f147600e40978ced05761a5c4d48ce101d20c5c51c8ced07520e941d5841f154210cc4d48b0103f2338451880a3146e178c4ff8a3b00720eb434b87870fda0ac41bd856316961a1c16182c716d221fc36484490f861e8c36d8219156d0c5e5808a3919c228c40518a370bc627fc51d8039075a0ea41d286970756107c55084330f0e1fb4158837b0ac62d2c34382c3058e2da45db887f0d9211243e1895f0f461b6c55b8453096503a651c8a310146178c4ff821302fe14ec1188bb707ce197403e855d0ac6013c25287ed01ea26ac0744219889e12ca097ca351482011c1d48697147210cc20f8437145e08640db8a3b00720eb4109860f075631342188c5f18ce1cd474182f51ad63374215800b1bfe0c5c51d8a2f007228e410980470c1e290434b8a950432200c1d58a31025e28c4306860b0f06258453c8370862f2f1c5d986e913b232a442585b711c617ec5188bd7014a314405480a7041e22bc66089390d4e22046c08cb1160a3ac423b853117f21e1c4338c8d062e206c0f2836f140a36f46b98e4d0bee2ac46c48c9913d631b43878dd310e6371c6058de1113a325c5cf4371986e24c41b842199472084c34b8a3719c227fc2f18a31014608643a287831199))) (q (q (ReplayFast.packedGroup 6 0x26a45e180a50426011c05e8bfd13b228c431a8bd9150a111c6528c990e0a137440d8d731b1210c42158ca9197e1c846468a050016212c2db8d8d10ae1b3c4368113096e0d5451d80390f6203e407d8a9b18be1ecc03983fb114e37fc39a8e8313c22c04057860f038e398429d811d045a3ac4657870f01e61fbc66c89fb10e60864726889d114622dc26d84cb157e1b7473d8e69166613ac0f18df684ab183c114cc7f146d08663078a3b0072084c51e877d1156105460d8c1d1632096c18085d10d5e26b43de86a10e8208a20f1cdd31bc104763be89cf11a6072c4c285aa81e73134605861904aa014e63b8c70804b28e44d480251922224c3b980a50d4a28c40798a35004a014c52089a9023903ce51b822d01e504be5f48e76823b224c3b98c9112ba2ae44f0897d0e4e2c0441d88d50f4e08a453f891b0a522ea2029ca39004a224c3b986a5146226a464880a5023a28e4012804713522a840898a3511261dcc3528a310052323c64880a5096e2a5455c8b0110762354306860f06be28bc49180390426014c08c8110823b28dc11680f38ee628e4580860f0a76084c5174025804a28d2073cb690a7502d637d85910b0229e42ee8bb880f339c40ed8e72804b03a47308a3b05ea28e454a8219015a35ac6268431008e10dc62f8c6719ba290439a842b001601e45178a3117b200e4542821307ee1ba44ec8ca9109616dc0128d6b19ba3134218842b0016011c21b8c5f18ce28e454a807917b20fdc37489d91952212c2db8a2f042628c45428a3b007203a473082f5043202b420f8aa11bfe12dc52087351d06044c0738447070e056408e8ca50a7604647268cbf0e4208b411289e1191a32bc5af8a05103621646b98ab110da014c6de89eb10e622741398b3702562a6c05a877d175e360434381cb1d620b0a05ac27314760bd452080b503c5039e0238079147628c45178a41015a086401c8a39042600a408880e70f0e154c1bd812e81cf35ac66e8c4d086210ac0058047086e317c6338bd907ee1ba44ec8ca9109616dc51d82f514622a147418a4101d239842238ca5197e1c846468a0510b228e40148213007204446de85f7178e37fc4d480e713c235ac218842b0016319c1fb86e913b232a442585b714760bd46528cbf0e42323450288590e6a1df465d8d8106f62d2c2a48d8d067621f46d18b491ba621b46de8657059a21bc4f5886301e631b46c48d731036137404184c281cf2c0405a860f1b0214ec6c6822d1b462d7c562804713522c04306860f13c228ec01c8a410e6a3a0c6de89eb10e603cc1bd8c8305fa1c0415d8b190e3a0bb444b80e6804b2c146468a0510b228e44d48437146228dc116853b0c1e12dc51d815916021df46c08cb100522f6417a8d6b1bfe2a5466e844702222fe46de881b0bee35cc55889eb10e6324c01242c39ba61b0a139ca3b05ea1e1c16c81e39b02324c4f08047086e111c39b8dff14823a0c6de812f1b8e1a1c6f181cb1d622e7c64b8c0b19321c3a029c03909be2efc5fa805307920c7c3ea41cb93ea29aa097c9a913c22c0430682fd19061c7446682bb112e222c420861282232d2427b833a81cf147c32140b5859222ac21488971115020e6388c1518e5009651b8a311476039c51b8a31154226a47418a3b01e60dec292807b074604cc0ef80ed00b2020c2778429016a1d34088865f0faa0b9401289ab13121e0c3c28c8681cf039c03d855281e7078c19d40cd86762d246e98dbd1bc2371c6fb8ddd09d637cc15585f5019a139c09740cd9c9a0cec5a48dd31b7a3784059cdc70c0101e610c8a39096e03a4023841f154210cc5208a3b115e28bc1098039056228dc03c8013070e056429d843906de08843c38783166e338c1e7889715e6335a03cc04701d202b451c8219148228bc10982b1146e28ec01c88af06e202cc5eb822d0a7610dc3078a37045a28ec01488af145e00e41b8849904262a844d4836f0f061df43c280f316d2169403c8a2f135226244198c8711ae072c67180cd112e1ec20e5c0a314760dec63785810676154c032888706aa0fec5798c1e80f300dc3808b3505860b1c2c985910caa04f41da8a6f0dbe01dc03c82728167011c2198cdd01d239840568a39043229045178213056228dc20f84b703ca35ac62684310856002c21b8c5f18ce2f1c5d986e913b232a442585b714760bd45828c8d140a216465886a717f2206c6b98ab110da00e44578dff15421cd44d48e8313c20dbc3c1877d0f0a36046c48c6d062227ec2328bd114d6234c43987c30d16072c5d78c8710662e642e38771006e1c0415d86a309fe02cc44b8dbd1b8e378c6fb84eb05563264126870f1816325c4118df30bea0d647268bb50cfe26dc07f854c862328ec51c88af145e00e41b7849904261cd41888dbd13d621cc51c8a3b145e084c01c8499062236f47588dff0e6a3a0c17a87830efa1e146c08d8918da371c6f18df709d60aac1cf889705761054196439f947228ec5178213007212641888eb113c210cc20f84b7115e1cd44d48e83110e338c2c0860b11ae321c4198701057602cc196890716de241430984ef0a9a03fc02c8b37136e284425940f3946e28ec1bd852500f61a7409988330e020bb416182c701e50dc651d87870aa602c4352837b0b06225c6664359966639a44588e531cca39f436e85ff09b6) (ReplayFast.packedGroup 6 0x28dc2b28538858f133c1638e788b13278c3f184068acf12642b345798cfe09dc1dd45739126189c352449d893a29022acc5f710dd14e60e785788a67064c0c8453180920cea258c4b106bd086646782188a4b2fbc2d78bec89b7278426d44e38aca28da26dc9871781134e4bf88d312190f361e983cd149d06760ce8a4e88e317dc5588d8908e112c651d877509610b663f982d8899f290c73085bb14910da607d8368899b250473844cb8aca14a439f89ff10b513262b0879c896728dc24c813b0dbd12b66518b5d103512a620584c888e331b405944538b8a2432046ca3101ea023204aca4302620f1451040918122025417542ab9932328c1558a3481172814045444f945e2f1c5fe4449883a257a220c4410de110ce6d1886c8833302c39b8a3487d728d439883ea87db1c4c6b543eb8e6e302a1f4c8f30f4d0dc61b887f314810f9e0518a4c875f28f46bf871318a50eb636b8052875732ec580438b81920e2c33c40b39c9a27ac6f08875113a02ca1d4cca316bd0e9e3a084d8874b15943d143a3947a360417a8c92873f22b44fe86fd0f010dc60128a41146e296c51a436f940e2dca1acc5590bdd0cb65188bd70d4d091e26d84ca83eb28f44c5850d03e906be0018675035d059e0b38246863f0294051852e82cf29040b38427147a22ac3b5889311150c5e51e88bb0ae50c4651e874911762bd20dcc7eb196a06e2178c4d709c10b6e28a8244858706d416d8612837b29ec6c64025804a06f40b342b1996e19e20dec2b11481027e0de809e85630ac40128427058628f2152c21d16a1071e51b85d70daa071a151c2a505461c4216cc86312f10b2e51e8533139a143428042c9958e17ba078c5e303ae1974078836483eb07d432d42bb8b8e2432158c24700490aae38284dc849b28f428687df0a01089658c836284331c7446041f78bc60b2a0f2c4d309c5078e52185e30575075639f82f6817b02f460941c78bde2b1c2ce418f96be206a096cbef04da2fb2078c66b0cda2942074caaf08e10336136804f0b2d02d60148b49087502be46a8984815b0fdc374408b9b1a01566d189ea808f374c4104037947205545754025948226a40238025145e00dc393897d1922224c3b98a39014a2c0455c8c5d0d4a222c109860f038e28c44558443040a1a7451e81bf046207dc51a89b112aa2ea44318b1d0052044201bca39015e290451a88d3095228dc0db8a2f135200940458a41004a28bc51c8213015e28d446984a9146e238c51888af179237fc5eb8c4d086210ac64c8ca7196232f40db8047093235ac66e800b109616dc4f08bc717661bcc51d80390e6a26a474183ad086610dc20f80e905ea07540568c5f1cc21e1c3be878300aa1ba40f28d8117a227643538cd310ce1a2c5fc870f191a2ebc64382fd1036302c50289bd0b8e10646b98c970fde1c3435182ad006e2ac466c889706a60d3c43689fb1b92221c6de824d10e6378c41180a51bee37cc4a284eb0bea26dc2f48e4d06b1022e51e8bc3011632aa057ca35145e28e41098bb3135229040128c4d1bfe02bc7588c4d086210ac64c8ca7146a337451c8bb30de628bc51d80391ad6011c21b8c5f0dd227646518cbf0e42323450280b5036e07040df8a37195e2d7c40d8d73156203340788785198503365188d6b19ba3134218842b0016329c42585b714760bd45e38bb30de6011c21b8c5f0dd227646518cbf0e423234502885910da1cdc0748e611bfe28e4109803914821cd47418a85014600a415881111ba62f646de886f187227ac17880cc816b35ac66e8c4d086210ac0058c99194e212c2db8a3b05ea2f1c5d986f3008e10dc62f86e913b2328c65f8721191a281442c80e91cc2107c2198a2f075a37fc7588a351472084c01c8a410e6a3a0c01280ad016a28e41098a3b007226a40c7841f08660eb46ff8eb11472084c66e8d6b14761cd44d48e830f0e1e1465d80f106f62d2c5188bd9014a2a1447188510052089461c8aef13822da4095812d0922206c2d28a9b08ee0b2418b418f9602330c30782d8816b28dc6588add093214c45188bd708ee22bc3538aa906de2fe43878dbd0f0e1df440d85f703ca36046b98c0b1562362464b89eb18da372441188731bc637e415540af947a2f0c3be88ab18a22c0445e88a71116183c1aa82050bf6063c51b86e9015e26a45f140af946235ac66e8c4d086210ac64c8ca71472084c51e877d1602183c2fd8caf197a28d451b873719a63234502800b109616dc6bf8d8d10ae2f1c5d986f313b2328c65c86cf10da2d7c40d8d731b1228ec01c89f707f61ec475889e10e6a3a0c4d98a85016a03dc5ec8c8b015e086461c8e611c9a1c3c60587ef19b227ec0f183ec85e31c3c6368c0b0e190b664288a3085932844726410b97de042c5f642259472084c42880a30c1e257c58082250f0e2cda155c4eb1be60aac2fa84ac804b0fa401242c79c9a209a089cd690225031606287b109be01cc39542c391560bc215dca4313fe1d2417b42738086017a12acde31bed06a64fe8c32823b31c40d48c7282271c346368cd90e2636043f740f391261ee456187d0817b32c451b872f1806167a012ca391482009451e8bc3014a22ac3be888b145e084c44989a9017a28c45808255004a35fc51c8a41147a22ac3be888b112635ac66e8a35189a2f1c5d986f3145e)) (q (ReplayFast.packedGroup 6 0x1b1c28784cf8bae2d342674911947a35fc3898c928cef29140db8910880328c437d8400899f28c437d84ce85d328f417482e313522472339cc7118e619cc33b8a509263268c5d3492d86a628fc1aa87ff110d249e4cd8bdc92471dcc272491d8f0e0a5458048ef823e0aca395c72b131223bc51d4915808a065c0c840ef81de2912464c729159a24544c488c88f7b2cbc39446c39312102c4b740079bd237ac1a080070d8507860f087bc858b159445782c492370d944d6855d0da123be61088ee8993202c2644911948a126423748f39bd20d046f5417f85da05fa477c9890e560ab2370c8551b8e289c37048e9932625d44b748cf947a360406488668bd728f46c080c90bd5230648a8acf1221220e4428afb110518be2e7862e89a3134451848039006291245ecc050e15046e08d89ba833f067c52748119022253a3c5ca2f14760d4c47484ef0207040c03880ba8dcf28ec1a98039118d122651f8489068e0cba2bdc76b0af51b962ed85388797225c15643c987920f2c1e88ab6894b31cc6388cc5198e1a7c37384a483ef07dc521462798161a7c372417f84d20aca018ca3b00621e2c3a8817e8b3b29e43138884803728bc00b801b0066167459148b1947610542ce826b05da1eaa372c7370dca28dc0018c0506c519964658b628a4314243328520915b3124363487f9126338a43dc41d036e00f243bc2310466282223bca45094227fc23b81b7146d21c62158bb3106d00be054802f002114f6520856513fe14f2435ca310a2a22ec37d85650b2d11ee21d847a8a0f1e0c3c285068eb7180c4cd896e8aeb0fec3ad88e8875306dc51a8c9907510f7e2ba8a3c842f085c1ef480391a6200a42dc15518d521563b1800307c9214e455873b8fe633ba102c231040919b652085290e761fcc336483390662912420c40b108116ce25089f508dd0a0e44c889113c5075e51b85b30aba27fc2f1828303ae1cfe1b289030e7e24b2420c295154920ce461880393a21b323fec991133e278a32ac9870ca9055e205852702ad1fe62e7897f05a91fb6522848506da159a3f5c7c500e61eca0ecc07d0aca07623f1ca4309320db45b745f38efa17ca3f0ca3916d2110a271ca31046208ac27185948fbf26644b340ef93e203bc56f87688fb727ac3e847d5846208cc47747d19b8e1b82023c5f5008e37d23e1c56514b91dee052856a88eb27d43e040af8ef602ba074ca4501d211d23e0c7f711a625223dcc881111602941aa85548d8b04f409d86c48c7f180c3164555945e147431f83628a8f151c2aa854482af055c52b44a18942290c5008a408f6f1f0408f82ac8f1700c458c46b3947e053c0c285290fee1f122f3c187030a2a140968a30895f12bc638842b086231345468c728a2f179c51f44c38eda145a0dcc1b91469059658884c2802300440b246a7948628dc0998a6f00ee2882337cb110cdd0b4e3f982d2839720240e544238286108a1f8c37307020db457883f08c6b233c35344a982ba18d21abc29509510a961ab82a48be31fe435943bd877a28fa0ddc37f03762c2a237ca450be211ba366ca450f162bf4347469596e228da04fc30d013d0976149825c8827087420942c9902a1a5214fca3705921b32024c29f009106a637f81a887cb0f946f4420f947206dc10747a78f6e28f2077c0ef14891e8e010801d034d1aee30186ba81e703cc51f478d91a61b6a089c1131475092e52089ff04951dd61c687628ee326a44b7475994860eec54183b68cff04143ac43e59bd62e041f2410596c2041407f867e8eb32c8c414867e8eaf03d44144423947a2664211474d88162192378c6f114851cbe45a80b08e5725f401c8a3a8e43165407e85a08673102c635403f80ae00fc19c409f80de027a388c5cf13a2244a12ec27904b91bf652188d90de309dc2a746e19bc621dc44e88a3116e091c55f86dd1cf639a459984eb05ae37e2238c00b196232a45fc884b160a135c40d8855140a35cc43384708db725f435546cf991219a466f406780ce0ec2364cdeb1bd21bac37686c390d621c452846af94861264539462d919618b2353c71b11811a5634a8ab28d2f12fc51c4091947628f404882ed0e011a1651e842704f20b822bcc7351b7d0bde521857906c509d652189a505ed097e12f82748ceb28bc01a80f70f61137626e8a348cdf130c40d451787fa260c28b466d948222ac30845a98ed622ac2d487410f1a1f6a2bac8ab0ae919ae6fa85f48cbf2c7c3ed453d915e14f232bc36309de09dc17546558b9e2e6a31fc071018114c63b085308b0b274440485848bcf161c60645678ace29122c4ca3b0e4e28ec4be85e688270d5c20944538f0a2ebc34e8452880f16243f08406869b28bc038834d020202ea31dca2f06a60fea31ac60f0c5b266c4b74625947219f44af81c101cd180651c82130c5916f634285bc82cb05945d145ff99462c1465f86e081cf28e410980e68bfb28bc1098c3083c7290c4d281e28bcb28f4455877d0e921312261cbb3106e319c6448ca50986137451a45cd92fe25a22e2ce5f123a39822d7c5c7140506e626a81b88b5732c430c45a594622f645428b14875f35a41d7459f947e200449143a5948222bc1d2459d924e164e58c8c108b231074221448b94ee28c2209c413091516362058aaa899f290451888af093b28c4520849d0932) (ReplayFast.packedGroup 6 0x28ec517803906a618ec3a8425394760a6c47f423b947e184c44b87ea844f1ec43998574806f06dc01b41ff86da09ea0fec9f10fee27220eec221045e293a0c8c9a90eb105d665d8b8a828f1df43b98baf147a28ec1c38b49067504e666d8dc68237051c51886fb138e22bc3e1410f881e1eaa06fc7390e2e2fea05dc27705d102de4d18ca081671bec2b286c6810b32f466940818d3a173203bc883110e202c5d7404d8df21c0c52840338ee61b6a009ca45147208ec0df8a2f014a028c52180a70152236453a80130066004c13f8a4510e2002c64c8ca7109628d451c823b037e0e1c51780a501462f5c5188a43014e02a446c8a75178e39847588cdd016e0cb4550827708de29040ff84bf03f614bc2b288af08023a0c6c085bf009e143c5b68b4d116622043af86111b7e1e1c51d8d6b05ea16dc43385f7009a28ec5178a43090a046c3c5826f006a01dc1a582f680ef22cc62d8a3f00e62dfa026ce4d044e328c2ff8c8d140a36346d1832510360aac5af81390d5e2c2c03689e909d2111c6268175032100ce51b8cb1093219dc09c81fd0d5e07fc0fd81dd0dbe01dc087804d00fa020404283db04ee0d8c5178a31148222bc2df8109148a21c40058c99194e212c5e38bd7147206fc11385ff19ba32342708003034e03244f48dd302721ed433b84bf093209fc1c38bdb006602cc457817902ea0a1c5a680db147625b427782cf00bd02ce62684e90556206c53d885901be28c44578e8317ae37fc5e38eb119ba28e440687f3169a11cc6df860d0f0a143c2fb8883160216541aa89a30ca202ec2f58c5f063a1c1c6f480b281bf1f2c143825301be2cbc1ec428791021d7c3c3896c844f2ecc41b86cf02be04644f44013844e02dc66e8013103628d45228a39047606fc51780a51486029c05488d901460ca42378a31147228bc143837514822ddc45788810ebe1e1c373428799ba29145178bc7148623645eb8c9910e2329c51a8737061e323453d800b1096138451c84bf1d060e1c7308eb11c9a0a1c4d18d811b1a215c565886d064a2902143ce4d19ba29145178bc7148623645eb8c9910e2329c51a8737061e323453d800b1096138451c84bf1d0628c437d83871bfe39847588a41050e15944578401088236040e7850f093e36345b68b4d10ae2b2c18a432d94621bec250849912722902194ca3114821594267432594621bec6ff8565115e10040e7850f16da2d3445985570ebe36fc573849f0fb50c564fd886d1166155c6df8ae70fa10c3e5d988370bfe334c3678cbd18ce250465786f118bd0a9e4be872a850f14bc52040b7947228bc05280a3147a14bc5204013947228bc0518227047602941438c99146a29140df8bc7176620dc51780a317ae28c452180a7015223641538a45037e2ecc41b8a2f01462f5c52180a70152236424c8677002604e42a781ff096e12ec1d88c5f164a02dc63386cf0556111c4f483cf02150a9e5af8ca319be1b3c633815f02b2317c5f78bed15d2046409b843702121c2c1db893704790a1e51e852f148108f62eb85c8844f326451a8a45147208ec0df8bc7176620dc51780a317ae28c452180a70152236466e8a371962126433b8013027207ec25b84bb0762077405b810f0216057c3678ca3197207f42a7823d044e206a11eccdd193229144388ca7178e2ecc41b8a39145e028c5eb8a43014e02a446c8a370cee12ec25b823b002606fc24c81fb0272077408783b1016e042c0af86cf0bfe323453d800b1096138436f804d097e3a0c0ff8b250f6a02945188dff1cc23ac42a780c91456216411e828716ee2de46e9888717061d7c520878706aa17ac51d849f10da13bc4fd8397061e36fc18a8428850f291411d8a370026290c51c8a2f014e02a446c849902720ec405b8677097606fc0fd81dd021e12dc05180a50dbe37fc51881ff164a013466e8871194e2f1c5d9883717ae042c0af86cf0bfe323453d800b1096138406488590a9e28ac11e89a9097e3a0c3da8e611d621fb42b38a41054e1a6419487f3064a02c416988870f0e20ac5798286854f36fc2fb82a70efa3144580880706590a9e2f589eb0882374c18741fd948a28e45218a2f014e02a446c8677097e08ec0df80a5014628c451e877d116a31445bc8ccb0ace0a9c34c81fc88831dcc36d875f16022354196c80b05f90c3e6b58e4d1b02127c3708470850f24dc394423d915e2902059ca17016508ee51c8a2f014a2f1c0518a311486291405380a911b221c47588cdd09e219f4000823b147228bc33e80a9014a028c51880a7047a1594520423d9486291446c84f114621bec1b78a3d168e28ec52088af0802143c5208a3510762d343af423b946e06dc3f684990ace19ec34c8a3503fa2d1c13c8a3b1ad22a1c5d98837146e153c62f8c670d9e1dcc36d88d712fa3a0c5218499146237fc05888850ebe36fc5208b4d0c1a0f8c06d84f916021e4c3cc8c4d1352268c6cb86e90776360419689330ec6374c2384227976620dc62f8c670d9e28bc66784dd141a3014385844683fb28e451780a5014628c451e89a30efa145445a8c51184a2c043d384c50c060bf415e823b044e08f40fe880b0df216640f984ab050e1d4c187844092832ecc41b8a4318ce057c62f89e9086e019a267c499094228c445784010a1e1bec363883b099d24e645785650802))))) (q (q (q (ReplayFast.packedGroup 6 0x2004065869d05751f6e29383f88fb307040df87608e9b1d3451d4419883227223a9c7531ca51bc602a8ac90de11f5e65c8680892b12542488a4e8fa302fc39647cb84de0ada2f2c9990bc9017e0cb804500bd1f0e0428c9b0bfd1a3e6b9868e8f03265c4fc87808f6b26c448d424b948222ec125470d9aea1c320f0ca3d03c229021d9ca4307662abc1db417f82fe28ea3d4c98713ba22643d447a78c3230bc57480528bd71a642f5479f920229123aace71128e39ca33cc6790eaa28ec17a8a3c819303245f98aa688e316ac2388c4c8e07317c381479980aa1bc460c8d888f1700bc19d462394760bb4311421f843e18123bdc34f07f51dd625f837307f1150620e81b70a8228d23b7c8970d4916ae2d58c8913b22a3c1924681993228d45f886810e6e32c461741e191560782140ca1f05011d76249849715ad1d5e60581a7185d1d4e2fa88551be51d2e6448a248e8730bc51243399486109c3ac406b867201ac5954739823e0052395c75d14951c5e3288b048cef291425f86768e1f1e8c1c542719482202c13847099156202c44042cb947a22ac16547058ffe33ba1fbc3f71912276454780ac8e0719ec63389d908e2313405646db8be231543348c4c8c6b18d4328884b010a1b6a379c6350ca2212c58286da82bf19ec0af46f19b4a27aa375cda513f51ba66d2886c86eb29ec1ba46e194f6363a367ca0506e91a3e5028d8e89af334426b468199a2206a257c4af194d19b62578ca8801712bc005442b8856329a328c42b195118d6215800a89d313a4382461989d21c3a2f8c4e9194916ae5d986f28b532ecc41b43f787ee1bca22dc5a91479037e06f835e865b2da422d41b9829a0cb20b2c165037111ae2358a40888316042204037806e28e2162c2c5148116863ab8a2e89c7062c336447793e211da1f3c23309c50a5e20e877a805f0a5c017415387ce28e208bc153022d0d465e68a44860f1574183421586a20852264ca41115e1322211c145084508663fa821889cb1a1c2f844e18ede201c31a42f185e228e226ac79f0d550bc62728bd707ee0bc441b842b09aa3264653808509c2337464642f18bba35ac2d0803309ca0bc451884cf0bba35ac0528b3d14810bc62ee8d6b0b42139451885ab05e2202452045ab8ee61aac3cf86a5101229021f1ca3d13462dd2178c5dd1ad6139451884bf0ee6168435287a107c616ac2ee8d6b09ca28c417880a5167a2902178c4e5097e2a2c5eb83f719ba084c17887e68b572f444e8868e85e320dc215868915a6186462f842118ce323436782f0899f084c26745a191d623b42728a310bba35ac53c8b3d1481139646986510dc2168466e85dd1ad61a04051821302ba16ac2fd8421191a139404246138b4233743098ca90842323464c85fe8dc317746b586510d022744370880914811b8625f80a30e96228420e8a37045a2b6236dcc8d08411a0630189830ee625a2328c6511766337a328ccdd189a10c42158613195210846468c990bfd0bc66548b0485573134218842b07ee337c3098bc709d20aac32882f08cf70fdc41b4651995232944904085946e32bc39b8084818f03d403880c68c4709ac38046198016212c64c8ca68c27002c654884a8bbb2ecc41b842b001633742db884b1932329a2d5c00b1096139664c8ca689ab32bc51b800b109e212c39b8c9b194d10663fb8a40826f26642724117826e045a1d7c4d5083109261d78a3a83c307841244419883216aa2bfc97d173513163758708811b28c4051822d011911ee4b1850688db28c4051872c851b0a1414685ee844b09a4205822488d71594457879c88cf302c30c87d7117907860f084c4859728f43b582ca860f152c36b88630afd02ce0598a3685870e8c1838c6c85130a24161446198da336460c87ee85930b2451b81b7147108761ad821d17410b2651c846708da1184235845705921dcc2ee847b06ce184a2eec2c9146a11b43c38a3b0bba188c52045dd9486005412e811f0f0a2ebc1fe85dd06c2255c615462390122eec51a42c98ca2205451a846d038206fc164833b08d610743c3862314862d2451f8475148119463b98a3a8c4727cc2f188df111a266c51f8b491876239a164ca35145e188c16488b300e628fc3b98a3b06a62a72311ca2f14621e1c55646138f06131a27aca370df6177427a454f948609e42a7455f946216042af836e880328c445784008b9324bc3ec409b8b92000c04d45eb93a203a22e4c623148116fe1a1833d15ed16862158bb3106d16666738a3088b706cc5ed833a8517116c568828a8aeb12844f8846e885f360451e837510ce10bc50244f98efa2e5226ec62d1485004633e833b0ec200b400843a78d020e9a18eca410a2a1bec18e43e38c1a1e141f144cf82ba17ea255c43b097e1fa2251ca6319950af651e877d057911c662f8669059d111e45a8b08888320542a343db94561c3a1ecc74517f50f3e3ba83e4875328f43a489a5094509c6520874904e10e5e521827707861d6210ac215096e105c5a8437590ae216460c8d8c83df00540f78a431482232c5b241d5948627fc0ea891a86972ecc66f830e865b28f445a87430ef21312194c9a5152d0c965d986e8863b159445d85a0862b28f43b689cc817b02f440d430f947233741d4881a857b28f466589a3057a2dd2167cc6719110a1e5ff8a0e84f7) (q (ReplayFast.packedGroup 6 0x22ec51c815714761db40c98423137e081c11581b70c0202943ab857b0c421e4459484f8840f290451b8565049627fc35f843e8327290430b87f3147e2ddc4038809101628e410981551366290c0ab8a3b0cd628f445d897d03260a0c25f8b2906f217b410382090bd628dc23785b3014a08c41f38565039e2d34627869d0b8e126c4bb8ae48507290430b87f3147e202451c86cb0cd628f40ab8a3b1482185c405880712fa20243f98a39042605543b685650a220a0c0098a3e850718045c3822b07ce2d34627869d0bea24ac12b86c7053e051442486d50d7e1eec28582830e451b2e51b822b002618020c9c157147619ac5208617147206dc365823103251b2e52086170fe628fc40480130c01185e51c8155147a055c51d876d148219ac45d8c510c0208c411583e70c2e28f45208157147628e462886010cd61db43ab83e70f71185e22184bf0eae222c44c8891146e1db44be89af10da1a742fa8971189e095c3fe829e8327107451e876d1176064a2e9cdeb13b50b165208565058a1b2a280c55f0dd90cf627488a08327174c28a89a31362212430b850082af29043358a3d1472064c0ab87c9146e08ac3f98c510c01055e5208193147a28e40ab8a3704561fcc628860082af064c51e8a41147205543f98c5102ae110c300866b042622ec25f88b307ce14440578c4f0679055e51e8a39032629043f98c510cd614444598a431176107454a81bf0382084c300815707ce0cf601c87f30efa2784057869d06be24ec2e388371116225c44a89f719390c166498304862329043f985b3103a0e92182ce611486374c1e289db09d617a46e38ddd0679064e520866b147a22ec51c8a3f06a61df41888a37045606dc594884b02aa00e410a8601124a029425d8b790e1222dc2118999137e18845b6892309f20e1c4c4867d10b609841828192916f28fc51c8311146e08ac5208a3d0efa180405284a700250c1618287aa909728e41888a37036e2ca424f8a3c862328f43be8a410cd60c445208a3f0372004c51c8a3d148219ac30083e7148228f43be875711762df43a085d2820f322c0838a9a8f7328f445d85d30e82131a288c99f03510f9e45d85830a220f9a11cc23901010ff65e483fc8eaf160438447539016316a376c0db098d058e51c8163037e2492335ca3113650f5e44a86ed13bd07f64e988df17a207f2074c48509e203a219ec343161e393464f85bb07ad0a4619e8290893f180c05b43439ba629047308ddd107a13ac3bf88a9068a212a19ec33d0686293a1ebc8a311190d167308a431cf639f47388e73144e39941eb8752833f36fc51f8b0f0cd637a46f58b8110420d143ab8248803f127c0cf401d803a007c3dc48a593460b2a125c74904950b3e51282ce887f10fc5a645c3896a091a0cfcdc70b8506760cf80030339212e2a2884a914312d40f245c3906a377444e883d0b85057e512815e8b87228c27585c2911b151473d884b83ca1b7425a43499ca6212a1a0cd7f147a219c1f686ce833b37a46f583e506920d040ce487598ce2762413c8271cf1139e27388a490af139c735484f96662292425cb331cd520f66f18df8906b378443a400b8016213a407c83d109d2036005884a8de33abc45b45f19d5e2afa2a2ceb1116d13a67588834896b3ac455f445b80e61512091c123148d113e42b844e87b30f641af4359901e116a0e5c80d147d06e634481ca828b0d6451b4143829606e208dc143028a046a152c4b50549138e1e184e888831a44220402f82d6138a006c00d005d0f1637881e6878716ac2f8405f80720f141e1810500bd0256521843701290c564bb8314910b0bbc0c9415f82be3222438c261054d064e0c98a3e8a9f17dc439433594860df42a7419383262d6419a47cb882a1f2a193c3270acd0a2651d8d6905111eee51e88bb0f7517962f28a3c90db2d344d7835e8eab27b44bb4639948623642a7833a8273302c09c4117837e045a129ca3b04de094a266ca9b01fe01e2204c4cd0eaa121c436408b9ad228ec51e8d7f0e26022a144cd731221032e51d859f147e1c9c4f0889312fa1a740658288854b102415244ad993212b221cc8d50c7104c6521813106ff10e41d941f7933607da08cc37f02310f461098b2683cf35fc51e81bd068d017e277805f06c505461e881e702a120de3be88a68b7f32e42f8883718a907b661681ec858735d46c482c289db0fb45d640218042007c064414f829e05a433c4187830e062c33c4019802e0064064434780aa0fb43cc43358b7e13b20c9ca3f15ee2d640c98071068e0cd2436ce711ce6133457389470b450d6636b83588207040c517415786f2055a42ccb490f15215e5e38a2f0612071c38545c9931e25d42e4443d887a28f241bc7a30e15194e51d803906a609bc3738aa318350d5e1bc83568c8f191c329896e84e327fc2b182708aaf2d342ab482b8702234c23745338b1614ca2abc55706bd025e04b8680903711846e3474b98ce1d2a3ebccb10fad205663686ea8beb25f434e8968812b025417b44d7902a17d215dccb119720aec26b41cb93a2072a40ac3e51be52036137848500ad1bc60de86f0900337a41a48dea8f3335cc3cc47f581be0d920cfcde91bd60f3c1a48341033d1f5e62a87d68fdf315404b47eb8276397a2c7c58f10491e6637087988577326461740cb93c2) (ReplayFast.packedGroup 6 0x19fc04484a1031a0ee2044ca410aca11ac363827f027a0eca025c56d1b0100460ab8a39002228dc115833502c61892008ca39002202244928233045608c4520866b0aca012c3f988af0136278422180a5110e04c40ab8a430cd6290402587f30112004422180a50aa228ec1ab8e83147202a405388d9115e221c1888dbd1ad6177417a88950aca249411882330b36026c0dc8e4d1bfe08ac39a8e6119ba27f42048c99015504c645683a50a72205c142827d0e520f4448540ab97ae19ec6e98a410856021464686cf0bee21bc44e88a30a8a079425a86dd1cf61dfc27589db00aa1ddc2978d8081370224520804b0fe6004433588af1486055c51c8443022e0294053867d0aa2221c51d88970072154c13188c4812b235441c408994720552025c1571472012c51b822b066a058c312404b8022012c5208a3f0372004c221406d8dc60cf2025ca3902a900465208089002219ac51d88af0e7500466df8a3f147206dc51b8737193232bc4078cdd011235a42db8a3b037e290c0ab81c1040e29043358565086e374c0dc809b08d2117418584f11bfe19f402589b3042600b4530860100222f5c5c38e830cf610ac0428c8d0d9e17dc0368a39037e28fc04d830b0cfa180411a82070cd606dc51b8213170e07040ab801109e200b44d9836708d22ddc5218089147625f420e8a41012a160455d869d026205344fe841301560414351413194761dcc5208a370aca22bc5a782c50b0213f44da81c30f49025651c8a3f01360c2c0df8157040e19ac33e81b7146e084c5c384f1005a26cc1b3845d08d22ddc0448a3b0ee629042b2841d115e297c0e7859b0f620fec49481a9012a1a740a2406d869624fc0c4818d1ae61e640c183b1144220d403682d10716215410440ab8d3a28ec3d48773146e0a7c29f84070156037c38d89ad09fa1e9204dca39148206dc51b81b9147e004c51c8a41013600044d98131101606dc51b811b098d04c60ab8a43086e19ac52088af147206dc51b8565040e026c000827906fa26cc1098601170e28e40db8a37148620ec0c6893f015612741d8411394f21d7a04dca39148210ec1b3809b1016201c263409b9b7e28e40db8a370e6e3264657880f19ba02246b485b713662f5c33d842b010a323436785f7038206fc0ab80111d06180411a843b1bfe081c3358213170e012c530802d144a0d9c1118a43148206e451d87730aca10744578dd3018a2f1c04d838106da39340d4814d189a0d2c6b98799106a22741a18dc70226302c6178619089e2fbc2f3838d0b5a20ec3fa409b978e36fc51c81b7146e1cdc64c8caf101e33740448d690b6e26cc5eb867b0856021464686cf0bee3a0c6ff8213144a081c5218a3b12fa055c52081b9147e1dcc20e84371ba604e4626834b1ae61e6441a809b09421f942ea848308fe393417d889d0686371c0898c6d181636246178d81089e0b44033409b947e29043358a39036e28dc2b2841d115e055c521843708d60e9416286c5049e09fc4da81c907620edc09887a5089a026c19942099b020c120a6c9b3011228ec4be8a390ee6290433581b7146e1594457814509fa26d41044145947206dc4d98089147625f45208a370ee619ac2b2841d115e092c0a6871b01be2d8c4608145051a09b43268596849728e43768a3a8353160422d8a5f153904e66ff89b3011228ec4be8a390ee6290433581b7146e159420e88af027206a4191875f08d60b142c084fd136a1a744e2828f0f4904e651c8a43011228ec3d48dbf036e28dc39b8c99195e203c66e8d690b6e26cc5eb867b0856021464686cf0bee3a0c4be8a41037228fc20e8dd30cd6092c25089ed0fca1754241847f1c9a0bec09c815f061e35cc3cc8835113a0d0c6e38c6d1b1236044d78500849728ec3d48773148228dc2b288af0d2a2d3c16284070b0213f434e82098f4a070e38d89c4828b06dc51b8565083a070c14f81450a7e0d9434d875301bd04be1ee83cf025d04e608583990b6102265208a39148606fc0e0815710b228fc3f987351b7a1e2c13c800d11b2154c10381b7146e326433588af086e374c66e81b9041235ac2ee8dff178e16a42158085191a1b3c2fb886f1366210401c8bd71d060a0c0528887112e04e422e808900ce0acc15682ed082a27a4726815f113a0c3c6b987990686371c29783a282730a0c05281571486081c51c81c1001a23644208e8313662f5c01c8213148206fc42c8a3f0e6a374c6de82091ad6177466e81b7193219ac3c58bc70b5210ac0428c8d0d9e17dc4378dff146e06e413c855305ea1cdc657843704ba097c726889d027222cc1254139989a0d2c0988d730f3227a41a1861902710a0e0ab8a431472070400688d9037e1e2c13c84370c020a0c22e818d07610a0e30081571486081c51c81c1001a23644208e8313662f5c01c8213148206fc42c8a3f0e6a374c6de82091ad6177466e81b7193219ac3c58bc70b5210ac0428c8d0d9e17dc4378dff13c228dc0dc88b30fe600042a9825d04be0054726811f113a08ec42f8c6502be0c3c6b987990686371c1d183e7098d092e52088af12fe278412e8015023e114c05842099472290c0df81c102ae216451f89e114821fcc3c582790002003446c866b12fa1c9c43f85c711ae172c48b825d078e11743154207947205520c9ce4d0d6d055e520866b147a))) (q (q (ReplayFast.packedGroup 6 0x399409788270032163a0c1c1831b8d086e4d186030515085e097806c8413395442b42079cf619041a241fd9346234c3be897f0af907ee4bf860312dd07ce6bf8a3d09da13020f6ca3d185228c20e7c84f1152190473041c991ee0fa20e1c5bb16f506a62d48470833b291440987e6833729144fa819a801b00345204195947600e45c241558cda2c12006c00d148a234c4e88a39032a08ac10981550d9a1a443468ad3052e2ebc051848a83371fdc3b241998aa60ab20cbc4af0109065651b800d148a06e4520418f85e6301a0c6c8d30b99058e0b18a44801327bc004418994622f6454284e283070b0c144416390120d420abc11f04de173c4e884d281df291440488df01dd053653c82d2828b29e453b413b8be2091a09ac0a507f50436741888c81b329e42ab409b8902085a047c8af12e501f645787f3099501164bf863e806f138c5f8401f890e0d92008ce830db900363358cdd147229046e98157002200dc0478a3b1ad60bd42ee8045045606dc5948e83115e1fcc02f8dff178e16a409a8c4d144a26cc10980390c0216ac5eb80a518a2221c4408d810f06219c0fe800d11662e9438b885f102e20643148c8d0bee04e4726864111962344464812d06121f5c00f8e5f0b8a247c264400d8cd6023c51d8045148222bc01b87f3147203640db8b2900be004411581350c020294440878303fa35ac2ee815705ea31446c08867110e225c05389b317ae2f1c62685ab0072084c0aa85a91bfe12dc741800d0e6a374c66e862106be0e1c19d809b1c9a19044f085c700fa171c4f085050c8239343c388970b5231342d58651144a28ec40b862911a2169c0f685f7025a26244ab819507860c2408682af10d2248415d87d70eba007c3f5858a80fb17e403e856509661c5c72f8c8d0eee10cc437889d1146151412384b50dba39ec3bf84eb13b601546de882d04ca0a9a09cca3b1846026a09aca39008a06dc594801112fe232c3ad409b947600e404d41318efa1f7a06cc045147206dc115892502a901160478a3b006e0044520866b147228dc2b289ff136605541098039115e1fcc09c88b3074a017c09d88610c42313c1bb8045110e036437b86ff103214b440b861503da07cc0cd85c881371054098408f806e290433588af0e7500de3358a4102ae28e451f88af002226cc0aa8213028a2ddc185805f029a08ac0db8b29006e180425d84b708b2029433e8b790ebe221c1c381350f0e1e0c51d835516da00e42b085f905be023c4bf898912ea25ec10d8c6b10ca04340cd8ad70b160e844ff8c57013505363358a4119c2004204dc09b0a71051651c821302aa28fc0088157148219ac0a28037097612dc0b18a3b00720d4c0c18787029a29040088a390cd605140c187830456180405281b7165226cc047c8cb115e18b43228647011d060e51c822b0c0202940db8b29119622bc440880b100e2d9a0b1ca39028a06dc5948011119600ca0a6c97f131231ac4428864828b19ac0088ce1148104ee51b80a514f22e1c2f086c6803f35ac3cc801e82732904403853c808b290451b89ff0dca1b1a008c157148219ac51c8a43086e22bc0088a9502aa01143f9873b00be28ec0068145014a07ec05381390276126437e8639122a0e1c08c814d16d904e63358a41115e01143f98145014a02c43c1805f027228da0a6c3631166162a0a2ca390cd60114300822b146e22cc65d8a39002212fc3358a41115e01143f9805f0c0208ac51b88b30d3a055439d8a3b007227841098b7d03122e2c38e897f03d9011651c815500222a545208157148610dc51f804503f602a405381450276126437e8639122a04641b1858b0372004a0a2c045147e290451b81b90025011651f8a39042619ac5208a4302ae18041158a3702c6051451d800d0072011427b8146808b19ac5208a43002228e425d84b7097e26cc0aa82130c0208ac51b81451476046c6df8cdd17ae19ec0b1814d189a0fdc31a8651010a32346b586cf0bee00e402281b9044628fc7268dff1d0639846e98c991946063c3cc8835113a060c42d89891715051651c8601045626cc3358a41002212fc1098a3702c61dcc4be81451715060e6e98a41032e06640ce89db09d61dfc4548545048e12d436e8e7b19160d3454d41638aca22bc0a4858110161a1c03b875f08b60d5451d80390f65053651c8a3f0426290c0ab814d0ee62ebc51d8387001a00e4088414d9472004425f897f0c0208ac51b89b31482046c5c541458456046c51b413991662df208bc0b10b0208e2070c0e105c9026e37b86ff14a1017e2c1889a808b28e40088a9502ae290c21b836d00be28dc115813b09320e5c304804502aa14ca044c80916ee1fb202fca390cd629044578a4302ae026c3f9873b1476045c01c8415026218041158a39002219ac52088af01361cec0ab8a3b042605543f98a4306da12dc25d84370c02088c5c380890072017c3bd89b681130224250818d077104c651d80a5014e19f4443855304c60f2a055c917078e2c7a04dca410cd61594521836d1472004425f8a95115e055c51f84850136202c404880716ee2e342b380131472084c0aa89b30cd62e1c3638a3f0ca61dcc055858314f2095c2fa40ab8c9a165204dca3902ae290c0088a3f0ca61dcc109815506da12dc25d866b148222bc21b875f152602943008b870456) (ReplayFast.packedGroup 6 0x38e1998e4d0e1a0cd411a8ddd07422c3c5c083cf1916053c09540cd8a1e00ec39084de81830ac4095400786663984521834d0256299c1d086b51bba001c587402d946e004c5218a45148212fc1bc80c101661bec52088af0aca12fc51d87731076084c52687e9037e07043b0802d0ec2084c5a2853101ca038c01d80010d0a1d5c4e3402d82362d343af858114f208e400084ab005a0c6406684de818328c45218427148a0de425f801314761dcc4be8213009212ac0ae8153054a28641858279053a00545528237023e0ffc1908491092a2adc54c84df018200ec1ae831b05f21e92190ca43077611cc1e4832088c30c1418487a3142a1c2a194ca4506f219da0a1ca3d146e28c40a18329116a1a1c5ad4143947a268c51b8a310df61d3c28a81430abe2a7a22ec0db0ee6111c261445997b21c0c62f85a506d3095c4a5861c85f30be41b4445398be02b41ed85e70f4d0fde1fb8a150c390276038833f01390b6e51888b505b511161028444889b25f410988cb0952075a224ca450426057422781d700250fb652284f1146e12140748b8d07d910066b4833518160c9461741d7946e00344cd88cb0bc6338427089ff1462028c428813f040a10740eb4207946e28c4200820714f10c3e381830e874b1284224418b9476261c393844c830b062c0c281690df60e92227c21302ba1fa410289b0816728dc2eb80b30df6159449f85b2889b28ec44985290962224c2a4883e861f0c3c3f44449827a02ca16cc9e111261c9c16c419799ba323464c81968413180c4cd82088043205401082fa813b040404e413f8c1e04fa125cce1146228dc4ff85e30aba092c5db8448888b26c4302444394ce008419a41ff890a13c40ff40d9947a1dac26c86fb01b61454356874101b22d5a21fc78705360a6421d81b315b110ce5228433167910ee05180a50e5e28c221bc0a3014a222451844338b06160414b8832885729144e88b3d0b061604419868d1501108e58487950b3a204c3524413948a202412e440993a21e6c44f86551211101e3ff8c6087ef2f5c1fb85bf1461067e51e8a3b0e2636fc548819e87db107412543e9859e20321f3c66d10190b3e167866c87170e2c33643d7961e04321e8c7ef0d0104362758c9f02190d364ed82350e6a0d321d0c4eb07410df640a8d6b192e0bb41be43a18bd20e821d4ca3d11560ea21cfc8cb13fe2b6c5b386ab07b21d1447e8926869335fc51e8b93073d0cf6427834906790f0e58783c2868f228c275877f067b0d2c1b384b5048d04ae40a833d068e22746df88a30e6a04aa1bec23509d60cf46ee889d049e0df21e5c4eb1bba17a458783a0866b1c3440d43118622259419a413b8efe213c09d43a7836e28dc4ff85e3083a08c443b87b4868b19cc43c8082830735fc0c1413b868a0d9c09d437d909e0d241be42098d822af42474187904212d4412820906cd008601081870c4d0e3630583a705f905963bb8a29102a0cf40b2889d1b7e228c39a838c87871dfc35b8e7700210ee63bb83b082cb299c1d1823502c90ec651483468687218442e8b5317ed0046454801106850e7e40a83ed05f50a0e14183ed05d904362f4810c868f205453383a3046a0e7a0f2c357068e0e8c44e88a30696079425a83670efe13ac11a8a6707da206a1a6cdbf14cd0d0e1a68343048d0ebe08d8b90874b26b41b285d70da10e8e6e9833482cb22744518164821b22a4086419386ae01544ed84eb0bd22e4c5338ddd161e327c454834b032607921cfc89d09d60e7a1d0cc9f11520d2c1238193896a0d9c0c980108257276c1a584eb0256091a1cfc77f109e0df61be83670b850e364ed8165869613ac0f2812b8efe0d9c25a412782ca0ebc6ba8444824704ac093812280fb05ac0c5807c859f16a416781a887171c0c33d874a802339f4008437d9cf613a21b3ce7b00210d5e6ba86e0869b3a0c613434b9d0615121a2ce830de10d0e7418830867b10cc41a43358dd220d2199c5f710690c8e374886e86231ba4439430987862482182cc5512410bee23086ea85db11846e4428398da37220afc7fb03e500de0af8036847332ec141401d8472290a00bc0170039001e40080068527201414940e981d22912111c2230c9d0b4625f82d0811f023c51842e78e860f6a004c8bf001109c61388a4085cb26041eb415f82be1b6a16fc9cb13ce272216bc9a1073d0b4e5208a3d1156275c51b81e106ca1d04627824a858f28fc4f08c16842f39ec10b406d9cc239547328e7d058e01b2168c37905150b164d182fd07550b0e6b58ac0835b0de42c6411d98e231cc08e81ac857729144e589e70ecd0ad613c833a852309a4148419b948a274c344819a85271edc3e2428f9086374c2e9425d948a27d4344825c851b198c333872a82bf057c0d4428b852a1632144c5db13fe24d44cc88cb14a50a16202839b02f90a0e41d869d01bd09f639c833a84cb10141b58aaa84bf234c01941938386064a12eca450ed22c0c3b24257878632e205cc60b0171093e5878579008d07de2528c0a812f07dc5214037812e19a42528c4d006d092e51b855d0dae1a5211cc9a50e9230d42ec83810aea09d209bc76d026d011e4118046846b0b5c41e4233947a09e414982e6840f081c51b422b8cae28f2111ca3b08060a5413582ed0569081e34984f480332c3c1038e5300da)) (q (ReplayFast.packedGroup 6 0x2cf42c180a500da236c00d8b1f05ee0414414408990662902013c007148228ec25c84bd0d2e2cf42c0858302ba084c521880913a201b42198833118608845e88a0f12320d64150827f0e36274452183e107de15fc5768747067217441ea83cd038a073404e802680ef00ec5188a41042608b40ae80a30ad61074106880280db2cf42c0880913a2173c4c388c3106610ac5078bd106d6236c38d82a10155011e25f8067089e229451e403b946e001c0dc8a40802f28dc02987550ce5001e01d8017000e290451d87731336248c52281b7090a12fc1b9820d1756133c51880a5115e2de201dc017133628ec5208a45124612fc2264017948a290c00b81b7000e1fb4186830b065229040448013147600cc46a88d7006e28c411680e6806f22bc08940179ad233740068c5f146e1cdc657800b0b6e005c6bf8a3b147a1c4c4338dd3148200b46df803b134615b462681a90cda1f0c646808b06661ddc10982d70ed61f3445580131cc22914019883b016e00dc46a8bc70c1e18345188bd9189e14ec5a68a8517ea095c118888b079e2fc40e388911132036c16983eb13da19ca01dca3b002e28f43b58a41001a1f346b48cdd18be28dc39b8caf001616dc6bf871310ce374c0168dbf0026291464c84af010a32340458333097e39846ff8037178e28c45ec85a5150a0c3c1ed8a2918160d340cf824909d6327c41085e9115201b44128763089d00860d48c5f162a0da200bc0cd146e004c5208a3b006620ec46a8213002e22bc2b286fb14f201dc3af835510162d344e3850f0076073a00bc00d147635a45208cdd1cc2001c6e980cd006623c41098c5f146e1cdc657800b0b6e20ec46a8bc7059e06a43e18c8d0d9e23e447a8773002629146ff8a3117b216945428bf508b22fc43478047097612dc00b8c5f147628dc41d803311aa2f1c16781a90f8632346b4868f0e6e32bc00585b70d9e08f40108a3b0ee6224c4ae87f3031500866df87990666038c6058c9907b5005e6268021178e32bc51b8c5f14521c346c083eb115602dc1628c730c66202c2b186870c62005c1d685ee804303940b48a15079e1cc41f583230042276c1d08b0f1bba0bb464c84c081cb2f1c51b8737032e36fc6b48caf001616dc3678dff0f320ccc0b082351bba0e84587824f11e6200408e8c990981011e66e8c5f147628dc0198bc7059e06a43e18c8d1ad21a3c39b8caf001616dc36788f111f21dcc5218dd3002639845228c9905ce302c38682fb0746038c62680470daa175c07584450c1e05640ad8b0101d218f44d840479ad228dc39b8c0b0e1a317c51d8bc7059e06a43e18c8d0d1e32bc00585b70d9e0bec1d18dff01ca1cd43b18dbf029e286c200834d0982011c1d040e58e1a0bec6ff80db13b636041d0802d161e36fc07241cf8e421ec20cbca3b0ee6224c2c4895d0fe632442948a7f175105866578a371ad228ec19a8a670e1e0faa0a6c6f5098903962218ddc81c725f416b87730ada180c11e8d811602036c4c987630d922f4a06dca291bfe0bec4ed83a1161e3774176833518a636fc16c8678819b001c5218a450026019e25f82650fb21fa2003ca451476001c06084bf1482019c0db80c982c2182c306894d169a028c0528b3b146103064cd892280cf29040038a45147612fc226401991962952003ca45148228ec5218013000e28f43b58019065200cc05b88d50c1e0bf4109853b0eae269a00cca3b1482001c51e802d1b7e1dac3898d7f001a004c7308e4d19ba35a46ff8c5f146e32bc39b800b0b6e219c10980671476001c51b8a41006e0062033c7cd006e2f1c51881a9059e2a145fa87c308b20f746468bf1077100de51e876b0eae22ac251883b07c61d042ce8793138d00660038a3b148228f40168dbf001a317c0098a45097e065c0458d7f1ad21ddc64c8a37089e1c4c66e8737195e002c2db88671cc239346ff8bd9061e28a41d18a67113a08d42758dd30efe073c5188a8517b228dc39b8caf147a1dac3898d7f1c9a37fc62f87cd10a61d8c6df8bc714ce16941738ddd18160062016c8ab0ed6224c3f9888a800f00340098a431c9a33745228a411ad228ec6ff8c5f005a06dc1948499006620ac3b9838111aa235c25d84b703520b3c1f485b7042600dc4578a79029a220c3af8b791b7e0d5444c880b169a159c4e382fd01b6143c23f803b0f2602dc5808c4d1932137c1fd8d971b02264c4d083250bfe219c646877700aa374c0038a2907a231cc029811d0c7a03ec122403799ba0034009802d042635a462f8a3b1482290c1948033178e0fa42db82cf035229140db849907021dcc7308e4d1bfe28c45ec808d0b4a2a14116809f17ea039c2b58c8b04f2374c30780b7160232646c089a90bfe00dc0338c8d0d1e28a406488cf025500b60098a41147628dc01680331076235410980c10aca22bc37d8a790ebe202c5a680cd138d030666e8a37195e00b40068c5f147629045e382cf03521f0c64682131ad21cdc00585b70d9e25f43b980131cc239346ff8a3117b216945428bf506d22fc43478dd301c636fc449872712ba0b644298c5d07ba360426f8a2901ea0302071ca411cc200340098caf146e1cdc0168bc71ad2337462f800b0b6e0b3c0d487c3191a1b3c5ec85a514622a141b48bf10d1e374c1098bf51bfe1e640718a85178e1cdc6058c9907b5) (ReplayFast.packedGroup 6 0x23840ae8213097e338451880a310a204fc02d8445040a10740b581d4804728dc0db820d099e28c405288af0046308c131895a804727842d389590161003e0118a3f13c2003c51b800700160a545208a450cca047c0db87f3097e1fa41068455014a117c5184023948a001c00584bf008e001c0028a410016003c51b8a45036e12fc23e800d147e008a023ca430515008e2018603036e0a543f984bf00720574106820f03561dd44928a31085a08c44578c3704122f2c29082af0f8e0bbc5088476801f001c0058a45097e011c0118a45001a266c3018a41147e12fc0078a3101461fa2023ca43051500be5188bd9150a1cc2011ca45000e002c4cd8a41097e21ec518828b147e2914051800d0bc627fc17286030fe612fc109815d149a113c02d820510ee14ac108865c801f27fc3f986fb115e01f4140400b9482291425f800d147a22ac0ae800f0016001c205815d007210d41098b2b00d628f45208a3f0fe6291425f800d063e11143f48a4d037e070403f87db02ce037408f802302ba0a12007ca37036e133c1068925014a28c411882db06de15843be8a588017290451f8a45097e002c51b81b7001e290c24c851b148a28dc0db84bf005e08c4492815c805f00341068a3d13461df430188ab146207b428a8931008e2d5a007ca37036e12fc47d8a3104262b72005ca3d148228fc52284bf001a0c7c0078a3d14820c7c52284bf0fd200345208a3f147a086c4d1877d05ca180c0028a45037e001c0e08527036e10742018a3d005e26b4006831f11561fcc25f8213007205742278a4d040a1f6c4ea83650a520a7c0058115094227fc5198611009e1454521869904fe2ce4518821d162e098c50c83c11425003e00787e8808f0f7c11f825914f1008e09289e1025208ec0d881af0a5100660ae840b0072084c1a984bf0146214406381bf0382149c3a8400f93c2173c4bf8095147a086c4d1860305ca1df420e800f0cc2175c516865b0a922c32007ca3d083a1b4c51983650e4a0ae448582dd128624f428c85b8801728f447286590cc6187c30d84790dae1b6428c84fa800b1dcc0038005148229141688a43097e002c0db80c88017057410984bf03ad00160028a3f148a002c194820d148628c418b8a40801728f400580070816057401c8435042601ac0028a3f06a6291425f8a371482078c1bc844d1346112400982cb07f61ec427b87e9040a157436b802b083a06fc14f849b06c6089429382b70132024c58b400b800a28fc00583290032290a005ca45000e12fc005800f148a290425f844c801f290c1bc828a8017003462f8a370e6e32bc0058a45000e001451f83531b7e12fc66e8dff147a35fc0078e4d0c06086c4d180231cc2004c64c84af010a32342108341148203645188bd9178e2a1418785a505ce06f40f38c0b1726060c1d18235113a13ac3bf88a91ba6377402386750425011e1ee8216804728dc0038a41147a29c4138843d07522d3431083770f1e1c52007ca3d001a268c3018005147e29140038a37097e084c007815d000e00e4109800d0c0628f451b84bf0286054c42887d5037e070402785130a4e2ce4000827106ed003e52180130fd2293452081bf01b2011c51883ed0046003a002ca45097e224c00284cf15f229f2002c0490e4e27845228007000a0124522800709b6290c1688a3d005a2902002c0390816030c2e8800505a2290c4be85a6800b001c2058039018617440ae8435042601ac51b89e1097e003451e881f0702232c21d8a430fd2293420e81bf038201fc09287db02520dc4212841b0362090c15481af048227dc35089ad000a2f5202dc0a3097e1fa41d38a4c8093291444984bf00922be453e84ce809301243f98a408093001c522889314fa1a94518804900b6001c14a8a45097e006452181ac80b70a541b98403097e057402c83f904c60dc202cc0290955012651e802d148100ee301898307e2267401d896a800f001c520401b87d6276c19a83ca800f01640778059147603040038a3b00b206dc25f80c8800f12fc02c8a3b000e28fc0168a3d0fe6003451b8ce10bc627fc51880a30426006c0ae8049149a1fa41028bb70a6a266c2b187f30e7632445dc884d034a2e2202cca3b00b6291412f8007147e016c0cd8a37148a084c0ae8a3b000e28fc0168a3d1486109c4e987f30e0a2f8456a8059017e28c4046836b08da08b4013829704cd019e27588230785016e521801b000e28ec51f87f31922016451d8773147e224c2cf803312fa07240d18b8a803728ec0038a3f005a28f43f988930036016651d8a3f11261dcc64880cb0346162200dc0670ee610da003ca41003603bc0038a3b04be001c5208a3b097e0164267820d014a2cf451840599482001c00d8a370d12161200dc0071476006c12f403b9352009e5b782f6803729040038809147600ec109815d00ee2cf405284cf0d2e12f425c80270ee61a94549806d003620243528b3d0b020f8c1fe838d0f2217ca00dc8991122290c2138515080a0dac59e8581014a202422e89a307fa006c1a884a113ce2dbc17b882900b2016c08080ff020a048c52783390d460e64160804d0a6e112a036c007147601dc01d8a41167a02942678027147a001c51d815d080a1dcc5208809152612e425e8697167a16042c1821307fa0d44250808917a2290c1b58b6f084e)))) (q (q (q (ReplayFast.packedGroup 6 0x276c6de8a3f1bfe15cc16183a0805f003451f8213000e00e441d801b0fe6016c4598cbb014600b4466827f005e035406880d70a76183c1d582e913522a8c170402f947e15343d88355058d00b62b288af0df620ec6718a79138e2df41aa81a1039d006e2b288af0df61fcc28a80af063e012a00bc01d189a1cdc66e8bc7002e2fc464c8188802f2914002800d1482011c25b84bb00ee28c40518007003a00e41098c4d19ba00bc6e98a45008e2a5403b8e611462028c5428bd9001a317c00e8c4d0862001451f8a41064a21d433687f30e6a0b5c0038039042636f466e8dff0efa22ac05782c5005a02dc453888b178e1a1c6b5860f06aa225418485dd0ad60fec6468231045a0dd43cc8caf002e156400d402f9ba628f417a8d811cc2290c5188a8517b2317c2188a3f064a21d41f3866d0fe61cd44f087371b7a29146ff8bc7061232342108375078a15644ed83a1161e37745338a29172635ac605877305b21c9c2cf806d01e620bc062860d10be01cc07d80f501ee0eac04182a3099a26a4017822b001632bc3f18e4c808f28c4542800d04261cdc66e8a4511c632bc03f8a41148a084c51888e300ee398439b80071ba601646e98a3f14821cd466e800d18be00746268431064a21d43368a45042628c44718085191a36f4040859f1ad61e6430983750ab21a1c3be804680b328f46c082f500b102065208a31148a084c4718dd300ee398439b80070102001451f8a41015e0b12040ca3d1b020bd402c40479462028c006801d0426001405b860f040a29044558bc7148a238c65780771cc22a145ec8a3f0fe60b5c0038039189a1cdc66e8c5f114e222c1aa88951932003c1fd8017008d01de51880a3147e29043f98005001a0b5c4f080070072084c522899b0bc627fc4658b9d027e18b436188e912f60eac580854909ca1e1c43e8293059a218c03b407f97e22f1c22c407d9196266c51e85e514a61434481407790ba21842c386f501e100c61fd803080db25f42cf8b8a80d302dc51e400b9bfe219c1e2800a80b7159445786fb147a128c4d18a1d0a2a0c7c3a0804b99c629e41aa81ce80170ccc4ed800a803b28fc0028a45003a28c4459804513c2173c4bf8cbb1486290408d87f316fa1a74466871d012a1aec13f891706da26a41e3875907760e941db401d800a180c51f8a410fe6016c0068c5f148200140348bc707d20b3c0d4849f1b02011451f87f3000e00743348cdd011a16941828c8d084210bc01d8e4d00da012c64c83d0809701147308a3f0e6a36f46e9804a80db028c64580790a96218c10981410ce900ee66e8669178e0b3c2d28305191a02345218a450932398451f873501460bd46de8dff1ba6156401d8d6b0eee01544ed83a1161e37745338a2919320f42034ca3f14821fcc002860300b633740068c5f148200145e382cf010a323424f8d81000e007417a81a90b5218d44338caf008a398451f8735150a1cdc6de8dff08b22fc41e2854f00d21cdc0068a85195e2f1c22c8bf1093e36044bf8a3f13c21fcc16b80a305ca180c0038a291ad620bc1de85690426153442e885f051a264c5a980fd13c60532034ca6704aa0e845878dd31bb9016e45988af1976017c040405999ba003462f8bd90716021464687030cf618d46578a3f0e6a2a146de80051bfe0dd42ac819318162f1c64c83da80771dcc39d87d10075012e210804a809f03dc024404b9bfe0dd42ac889d11460d2c12384b506ce1dfc27589db0f320f140258d6a808f28fc39a8dbd1bfe049c533825507422c3c411815f098236040168d6a807b028c0148202803b001424f8a3c801f028c10980390f620fec07e83070e79002e44e8346800b291425f800507060e1433e800b146e133a005ca45000a0de45218383070a19f425f800700160fcc4ad84cf00b21074518803d1481002e522800506f228f40f18a40800b001452284bf000e002c01c815d042a011c5208007148a0014005800f02ba084c035840b007210d400c8a31115e12fc37d8565003a0a2c521899b11c2046c41d88cb13fe2d3453c8c350a7100760038a45000a002c007815d042601ac2058039086a00645188a41097e28f400e886b0a5e02cc55d82bd04d9011e51b81b7003a083c23782950eba1d32007c00b000e001452284bf001e28dc0db846f092e124c00e8295097e057410a820f032900760058a45097e06dc23784a1065229045218a3d134a1d2445583a9036e12fc00e82750bbe2d340f0879d0ef215845188add0425003e5228007097e003c52180470515012601a82f304e5011e520800d0c060014005800f0026291451e877d1346086c00385cf06a612fc00682130072102c0ae87e9089e081420e81bf0382149c156874d04c2096c59c8365135a013c29187dd0c3e1962011c40304a61b9c14c84aa801f2914003800b148212fc00781b7065211bc0e881d303c6249451e816f02da0a542788069160e09840f7400f9482001c52284bf19c228c4301800f11960a2c4ff8a45012e016a007ca71133627fc51e83a90e921df45a6828903c1002e5208a45097e001c51f87f300160a5401180070016291425f800f14860a2a011c213081605741688b2b07f2290c2e889a902ce047c011815d000e084c59585d105a2290c4708047041a28c408d88b30c420d7c17e85bc808f0b4452185e313fe) (ReplayFast.packedGroup 6 0xf2401e8b4900522da4073811101a6033c08c84ef0aaa09a413b8291081e107c0be87ab05c6018409b83b2807b337462f82cf0612323464583250e6e291451e8d7f016e06f4307856b045a32bc1738c0b17260d241d1803d016e1df441d85e313fe0e7c0a5813e807b3984029823509d617a41d088a30696091c25a83670efe3934137848506da105409080588077290c0f188e11336178c4ff88cb018228f409f86c3005224740bf84ff02b22f52007ca41005e001c518800b17b22a141558cdd178e31340068c5f059e0c246468737193206245f883750072084c05184df01fa0d4c27b84f3064a00145228dff19e232bc1738c0b06ae00f40368a3d1afe0d243be88ab17260e8c0238e6100760034002802f1462028c5208a4519e2001c0058039042613dc01e806d008e398439b8cdd189a2f1c64c818917e22a145ec8c5f064a32bc1738c0b1afe2e4c1678309191a0d5c155837506920e8c51e83530cea16846458dff1ba601346e9800d000a20ec520860d169a28c4051802f04262914307844519e2001c005803909ee00f403680471cc228f445589a30efa35fc5ec8a85055633745e38c4d18be0b3c1848c8d0e6e32640c48bf106ea137c07e83530cea168464584f3177e37fc007832b0dde1f341268d6b183639340b2404d9b7e07940c18e4d046a3774137848506da105409084d7021900ee0268675079e1cdc5e38c5f064a0b9c6058d7f172628f445582cf061232341ab83491ba6276c01d8ddd03060a0c6df81f30fe6285437740599ba60f944c640539afe1cdc62f832505ce302c5c98a3d03060a0c6df81f3060e014a026ca3d13462f3c56881f4808f178c4ff824b00f900f60518213000e0d4c52181e311c2178c4ff8a3d027e00f4438862c805f2904023800500160114009897f1076001c026811b169a05d462d802f042501360038a45001600140228a430026180c02f8059152a084c0264059800e00140058045002601645218a4500db2d2405a801680bf001424f4059893e28f2023c213000a011c24f8007148a002c0228a43152a28c40098603009b0d4c33a85a1147a2d2401c802909ee137c0888b6901ce034c067811909de02ec2aa40478016001402280131486291400380471692005c0038a45001600140228a43008e28c405a4047800a127c51e403b8b4219d464583cf07ad00be2798038802f084c01c84f70fc1002e0068017001606a46588cdd18be011c51f8a4119ba00145228017001600ec5e3800d0352317c6588a370cd21f5c0178bd7162a2fbc5f681090b5a07ac5f88c991329011e6268325017a32644ca402f946e00340228a43093225fc30180070072084c0398a3d115e1fcc67781a9036e32c466e80a3045a00bc29d817102e6011c45787f300be33bc1c088d511ae1a9c08b8ce309de1e1c02640478b9a1af43c38091008e2fc464c8994809b0d54157403b996233740068c5f14622f64542870300762f643818c5f0cd21f5c5e385a48077313419280bd178e0da2005ca3f14821cd400b8dbd000a33740038dff001a317c00588af0e7616a40d482cf1ad62c143798c8d06ea1e642a78073147a360417a8a2914ce095427585e9007600340028a3f000e1cd44f08dff00ee105451f88af0e7600e410987f3133601144658b9d11f604e402c862d11d225ec483823b10c62174430885f009a1e04036834280ef39841d08b0f1ba6377201dc03b1c9a001451f87351bfe190419e8b0f1ba6377201dce6107422c3c6e98ddc8017001c01c8213147e29043f98735002e28dc6de800519ba29140068c5f14622f64051822d19e219ec381838b0a7612ec25b8b050de6183c64680b706ea28f46c082f5011a0f140058a3f14821cd46de8cdd17b219ec00b800d0e061bcc62f838b160a32341ba80051462028c1098a45146e08b429d860f016e36041e2854f147a023400382f5150a32c46ff803b000e10540e18a3f14821cd46de8cdd17b219ec00b800d0e061bcc62f838b160a32341ba80051462028c1098a45146e08b429d860f016e36041e2854f147a023417a8a85196237fc4cd8045018224746268d6b0c4628a40d38a67178e095438384eb0bd2325c4118b0f09ce0d2c1238dd3030d00ee7308dd313b60e845878bc7007637746268a6714522e4c6b5870705b2014a005ce4d0016153c6ff889d016e28f417a8d810c8203046b58a2914ce0954275833d161e374c6ee400b948639846e9800b1ce201e41e4854b10c605043d84031975e338c1bd835516d200c419d40738fe602bc05b860b17cd01b612881f906c90166611860f0c160bf460e8ce306f60e6c1aa819880971df43ab8afe809306ec4ad4047980a07a428e8048805f1a7c256401d8efa10ea00dccb108a628dc62f81f708cd005e51f800519ba2914003800d18be1cdc00e8c4d042600e421889e11076290416b87f3064a21d400b86fb116632ec5e3805b005e2f5c08d8b7d0d3a037c00088e10e3a006c5f883f7195e12640238c5f10c6217443080830cde149457186aa808f08ec35880a7014a02a433e854b11b22da4196808f0f7a06ea00dca3f14821cd46de8cdd001a317c00e8c4d08620014192887507ce19b400b8bc7148a00bc5eb8461191a10841ba8213000e00e441d801b1b020f142a788b31976046c5be82191cc21fcc02d82f51ba6)) (q (ReplayFast.packedGroup 6 0x1aac64680bd0c0e35ac1ba8a3d1b020bd404680591ce601e447e88630475009e0008013147e066c0298a37146208b40518047011a00d400380ef148600e4109880913a6058c14385410a0e1aac2b5860f12ce26a451f819b146e03bc483823b1086222c1aa8675054e0e24013405998be2f643818155191a1cd46ff877700aa153c44e813b09d60a3c12a888b14ce2f1c44a888f1452169433987d680a700040098213000e00e4026c8af1792202451f854313a6200c46980a117a2141c2da871d0ade211411d4035808e001c20a8039042600040098a3f033628dc404854313a603bc521847b006a290c1b5829510122f244578059080e1dbc2b7828716de089a01aca31011a028c6008035083a288a023c0070072084c0008013147e066c51b89d3101228f4023877d0ae231442538a3106aa08b44fb805306aa28fc51e885318a222ac3be84150072084c21f88b9044e0a4c180820a806b290c1b5842716de009c39680bf135633bc1114013800220240038353009a017c40188d313a2028412e841d0d1a1a442508a37175e084c01a80070072084c00088d310120a54205815d180228c45e488af0d4a15bc2048b2102ae004a01ac6ab13120a9c4bf826904c200d401c8213179222bc53b856f157613dc31d8b690b2631aa01aca31011a028c014803516d201bc03d80650d05017e02f8413146d017e02680010ca61dcc02f878c80c31dcc4578b090ee6202435283fd09a9017e000800706a6084c01c865300be105413780ef1486202414a842706d6063c01389d10942028202fc08d026a2cf202dc9a30efa111c1fe896680b323ac47689630289013602c804d0002011c5188a3d115620243be8881045a084c0294059882628da029c80311a61a343488607052d01360268001008e28c4401841d180101362098a36808f28f43be8bc909461d045e88046809713cc40840479012129c0ce879f11ba29e2021c38703fd00d60d98c808067108c3cb878f185500be27b8526804328f446387cb0ed61f3c5ba401b947e274c03c8c8b0a96218c359803505e6050447740138426004a00bc13306fd004e58c827b0869003e5188a3d0052023411680a309320db46118397004e1f8c28e82f3008603b4119871880170d6c20884b7013500160db80168003003462f8007148a00140058001146e003c5218013005e2f5c0db8a41003602dc51e80370042313405682130a76088451880330ca6393466e838b0e062c146468d811ad61ddc5a4801709760bd433d86f3085e085401c8e61196237fc5e3863b09be0fdc08380bd1452374c09540378072084c0ac815b02210086003800b001e004c01c821306a60fec0008a370016003c0098213148a14ec110800512fe001c5208a43005e28c400d8033036e02dc51e8b49002e12ec10a8047000228dc006800b001e004c1098a450a760884002897f0b9e006c05b8a3d000e2904521802f146200cc3298e4d1ad606dc5a4801709760bd466e8bd70cf61c0c3798c5f07162c14646842f1b02085401c8e6106a637fc08f8021070200dc3d9402183f623a44868303134227844ee85b11b7e0082023c0450f0e1aac003800b000228dc0078a43148a0854002801b016e28f40db8a41002600bc5a48017097628c401980450f0e001446a800d000e29140058001146e003c5218013005e28c446b8a790702006c05b8a3d148200cc3298e4d1ad606dc5a4801709760bd466e8bd70cf61c0c3798c5f07162c14646842f1b0222bc10a8039042639841a98dff01622de46df8567004211fc0858ad7021d011601c835302fe2bcc21482ad06c62b5c0bc817702660542010cc5f07161c0c5828c8d0eee32c45e384df162a008408380bd076100de189832680671dcc21c803311ae00dc53c880b11061e844e3401b99ba00040068c5f000e2914002800b146e003c5218013005e2f5c1c58703160a323433d86f3148228c445782150072084c73081b7196237fc301860f0c1a182c4a68c4d0a762d3425d80ad04422f1c31d84df07ee326408380bd00360dd41ab803b05ea011c3b9897d0089011e6b586530e1a39346e9812a808b1d7c2c08b8a807728f41c6877d0ead00be10981b7045a027c2b580e70c1e2d24034402d842609ea007c00d000e00140058001146e29040168e4d1bfe0d4c522800f146200bc6c0899b124635ac66e8bd70e06011462f8c4d015a32c45e383f7017a28a41c58b05191a1ddc2ee86cf11f60bd43208c990036374c1be402f91f6232c27c804b054e201c38f400f842606dc051822d013e15ac307800f00d100b602282131196266c20a89230ca61b9c51e88fb0f0e04c4518843d0c1e028c5f2400f91960d4c5b4887109510006002883b00162914003800f0df600ec00080a50026266c2f188cb14821594457811b011e27fc5a68b6d0d0e151c0c2873e800300340038a45000a002c41d802f001e00ec01c821306a613cc27b84df07f6290408d8b4d00b6316c016800116d205d44c482a7007b2c64635802b166100ee01c821306a6028c5a284f709be039c29d80fd000209843078a79063a28f45a482a709b9003e0068c5f178e0b3c003800b148a00bc10a80390426313439b8353000a33746ff8a3117b22a1405185a10cea0c2415584f709be326464680fd01f206245f883751482003c54a84bb0076) (ReplayFast.packedGroup 6 0xfdc1b080bd027a28a440a8311113a00141a9835b069e36f4533825509d61dfc6e98ddd161e1adc0088e771ce239cc35a801a800b000c7268dff002e001c01082f500020bc4012877d1b02219c00c800d04be35ac66e8bd70e06317c518802b02aa32343bb800b189a02b46588bc707ee02f451488150622227446987830f0a2f4434582fd11d21ffc16f873500121e1c01c89d11cc200144c4895112f60a9c01382af0b62047c6de82f30a2e299c19b86f904aa19cc27587070efe325c4118b0f0d6e004409785090ce21962002c0031c9a37fc00b800700420bd400082f1004a1df46c088670032003412f8d6b19ba2f5c3818c5f146200ac0aa8c8d0eee002c62680ad19622f1c1fb80bd14522054188889d0f061e145e8868b05fa2ebc1b0813d0b8e0e1c2e0873511a6274420c8a43138628dc00982c90f0e1ffc01c8e61190e30ac48982d50c6e047c0968c7315e60acc3d682ad0e0e0bbc20b8c9705da0954275877f005a00e41098b490cfa00141fd8463126e1a8a016cdbd10462c3c35b80111cee39c400dc01b07a607742c5402594820064000800d0006097c6b5800705e2337462f8bd7071628c40058c4d015a1c0c00b87ff0d4a2f1c2308c8d0d9e00843b788d30d560a9c08f888f12ea25ec01c821313a2393417a8e611bfe002439a81b900e6009c53b8cb11b0236f405283f70eee27dc11d83fb017a0154359886110be0d1403c8a290a9e16c4533889d0e0e095464b8066803f01d40bd40179482001c0098021148628fc5a48353001600e4109800113a2234c5188019101222bc5e481b9146e06dc24c801f0f062f4401380170c1e182c17e8a7906f611042b08b3f0b32116c27985fd153a19f42d688d90fa5005e00380010026290c00c8021001628fc0dc8a37036e007c51888af16920d4c01c821313a2234c3b88017014e0294054867d16d2051c46c86af004a1eba00bc00114622f240038013148600640108003001628fc0dc8a37003e1e0c5e8878716920d4c01c821304be234c01b800517d6114400b811f185629e40258bae802f28fc0bf81b70426290c57982b30662015c1b1806f002e046415f8b38804f000440489d114622f24003801314860064010800b037228dc0db801f0f062f445358787115e2d241a980390426097c4698989054e047c01380a7014a02a433e8b69028e2364357839d004a018a013c039042600dc6358b190059009622085990206076a00fca3114ee007c0528036803f0d4c01c821311a629dc35580a51576262415383fb0079002e52080030002234c4bf87110032180c5cb818d0f062f444e8800b08320bfc518802b146e0b9452189c30026008416481fb134223a45b187f90b9e001c457868b13ca170409e86370c92192c00f84d10b2e029443e855b108e1ae40ec8365044208bc246857707221efc01281f10c5e105c0b983cd043e118c51040258f0e047c3c487f10e01007e2d1801e8017000400580030002234c4e880190c06063412f8b630042047c3c3800700260b245218a3f16920d4c1098039042a0ab40bc81730376012433e84bb08ca114429d805704420112005ca3703722902001ca31004200640008007006600ec520801314860db424c802116de06dc0138001000e006451880330ffe2f844e984150072084c611800b115e2f2409c80030f0e1e0c00e803117a20524476860b08322e441b0802f0d460e54012403b946e22cc1d78a40805722cc65d400380021ffc5f088af02722f2432989d3000e105401c82130ede2c2411389f70f620fec1fe8aa31162306c307811f04d6259c3e283631352000c015852902f617041c9865e806728fc32980611481009e5208a3100022f2445780070032018440486030026290c1b6800b0042234c4e8897f0b9e06e42e686bd146e1e1c3c182c909322dbc5e88a6b005e0d844f28a790d1616644968a3f004e09bc53a803915e6040c17b402f946e290c09e86a307820efc1c783950e020bcc17781dd0c11009e521836d146e12645b782c90f0e002c51f8353090a09bc57982f7039601c42448465065e251402e8051067e077c117840c804300640098001147a008451880a31482084c011c0b70372183c1144021948228f401d805a8033001c521801300320b4200ec04104c6005200cc013097e000451e8019003a05742678591146e11d45204019947a004c25f8a430002001c51f8353042600e4205815d0042234c0fe8a690d5201ac2e880230146214400c8beb038206fc22b857f0a4e047c01f4023800e290c109815d000228f401081fd00d600e435489d111a628fc3be8a3107c622d40198a41000e102c00088090302009c51b402182ba001c2058039042628fc1a9800d147a268c0098379097e0004242826f024200840518cf102a608045f58a37046200bc520802313ea086c22788ab062900be0518a3f04de0d4c61186a9005e00fa010ca3d134628c4021829b004100fe01f82b6808728f43be84bf1462128c28a8a410e8205140218206806b2ef4153401380262902013c15d042631442fd83f504f5004e0008cdd000e0bc40068c5f101203bc7308013147e36f44e9819b0a8628dc6588213007200d400088d3004d00d6726880311a6028415d804d083a1a442838bc713de28c45ec81a90b4a2a14051822d180205541b4856b0f1a))) (q (q (ReplayFast.packedGroup 4 0x1dcc3c3800702e605c4048804f001602341b1400f82b2183c3e087730f0e1ffc532835b082a0074017800f06c200c200ac01506c230ac281827c802b338c5d7808d06f613bc19d82eb0023021c00a400d8002006446986aa801329040068773000e00e400489890f0e00043c2878317a21ccc4a9801300420b2410980030146290c4e881b9138628dc67884630d4e282a006c0070072084c00180a3004200645218013000206e451b81b7093208b4678853b097612dc23186750f620fec30786a707920d8c58082770321002e3be87870d162ebc29f813d0b16038436f40099482003451b800100161e143c18bd108ea0022006ca410006028c009822d042614ec307800119e2118c003803914861264010800b05921df43c3801911a606e43b886a70cea0fec115400b8002006446986aa801300040048a41037228da004c0070042004c001822d0146290c51f8b49013e039a001c003148100165e8803913a2290c00284ef0e02047c32181b50a9216bc4f2890f03b61a8a002ca43026626e400f83b480070064000800d0006097c6b580250efa360466e8bd70e06317c518801700560554646877711a627443c2878317a2290c4e1800700420bd41788867196228dc00982c90f0e1ffc0058c4d015a39347308dff0e6a1a2c5e38baf05fa) (ReplayFast.packedGroup 3 0x1a9c00687870f0a1e0c5e887c1000a28fc311851f120900160078a43146e126451f813d0a06162c19d80110009003e1b08ce3175e02341bd82b5000900361a98a3f0ffe0d6c0518a430ede26ac580808d08da26a41b1822b04ee154c1dd807b07922daa005c001001a1e143c18bd100260084164878700120d542b88003000e00a41098353147e1ffc4e980a30032290c46981b90f82270c51b822d19e214ec23284630c1e05643538771002a290c0108003000e00241a98a3f00020d542b880130592234c0dc80a3042628dc116853b0f0a1e0c5e889d3138633c423186a7001e28dc11680010f0a1e0c5e889d31386)) (q (ReplayFast.packedGroup 2 0x47c01a4009897e08343f48a31014a29da002ca41000228f410989d10006237c009880911f616140c08c511462107451b8c010045000e520800b1312000400483550ae2000c00380210052084c1a98a3f0ffe299405180191486004c469825f037225fc51b81b7093208b4678853b09761194231860f02b2) (ReplayFast.packedGroup 1 0x147228d45178a41000a000400180b913a2237c0098007101216140c0841d0d2228dc5d7800915b61aac5b383d9173a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400082008000000040080001000000000000000044000000010200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400082008000000040080001000000000000000044000000010200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400082008000000040080001000000000000000044000000010200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 86, 90, 156, 175, 186, 219, 229, 235, 250] 0x400082008000000040080001000000000000000044000000010200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j4.mp hpred)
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
    exact (j2.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j3.mp hpred)
