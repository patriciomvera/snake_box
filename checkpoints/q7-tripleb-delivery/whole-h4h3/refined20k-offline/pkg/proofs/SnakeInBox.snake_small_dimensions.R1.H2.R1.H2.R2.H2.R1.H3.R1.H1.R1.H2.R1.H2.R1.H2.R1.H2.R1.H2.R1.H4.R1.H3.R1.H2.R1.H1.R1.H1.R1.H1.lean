import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1141dd)) (.fork (leaf 0xda1ac3284d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1e62dc59893) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16626c49883) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xe3dc024e)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021e43b869) (leaf 0x13466127c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xc8589310)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x12620c09803)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1646c1580))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xffdf83ee)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1da39471865)) (.fork (leaf 0x1e61dc39833) (leaf 0x125643484))) (.fork (.fork (leaf 0xae12423843) (leaf 0xb8569236)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b627c4d88b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xf0dda256)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19224444809) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x124898)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xda19426845)) (.fork (leaf 0x17a2c4568ab) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x10c611266)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 14 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 22 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 2 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 18 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e639c728e3)) (.fork (leaf 0x1021c436851) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee3cc738e3)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x1298a2)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d638c5586b)) (.fork (leaf 0x104a07) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x122894)) (leaf 0x2023045f8bd))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d22a453889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xd619431843) (leaf 0x106605262)) (leaf 0x1ea3746a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1de3a4738a7)) (.fork (leaf 0xf21d439855) (leaf 0x12d653278))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xc157b2f4)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x5702e)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xf8dea25a)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x114a27)) (.fork (leaf 0x19e2444788b) (leaf 0x145683286))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xdd5b3364)) (leaf 0x19e31c61847))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023f44087d)) (.fork (leaf 0x1622b448831) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x11161b268)) (leaf 0x3e86e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 24 5 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 12 7 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(inc h 27 6 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1be36c6789f)) (.fork (leaf 0xe21bc2782f) (leaf 0x1378be))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ba36c668cb)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xe65c5388)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f23a4738a9)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x121812)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16a2b452825) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x10aa13) (leaf 0x102dfe3fa)) (leaf 0x3a43c86b0d41a630849052))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12964b276))) (.fork (.fork (leaf 0xa212423809) (leaf 0xbd5732e4)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023c460881)) (.fork (leaf 0x17e2844f88f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xf4de2258)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e23bc758cf)) (.fork (leaf 0x15626c45883) (leaf 0x14267d284))) (.fork (.fork (leaf 0xae15429813) (leaf 0xdb5af24a)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xee1cc2b853)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x10e615428)) (leaf 0x1be3746d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 15 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 23 5 (by decide))⟩,(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 19 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 12 3 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 26 7 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e63ac738e3)) (.fork (leaf 0xf61d439833) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xca13424845) (leaf 0xb4561234)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1722644a889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xecdd2254)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e23b4758cd)) (.fork (leaf 0x12622c41803) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x123896)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1508f0))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x109e0c264)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1de39c638a7)) (.fork (leaf 0xf21dc39857) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xc4d82302)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x79072)) (.fork (leaf 0x14227c4c821) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xfc5f13e0)) (leaf 0x3a03c0700d119832048050)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ea3cc59873)) (.fork (leaf 0x14224446889) (leaf 0x147e88288))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe0dba24c)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1762d459893) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x113e2043e)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 1 2 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 17 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 25 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 5 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 21 6 (by decide))⟩,(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 13 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfa1b43284d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1da394668c5)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1aa2644a893) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x128820)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d239c72869)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13f84e))) (.fork (.fork (leaf 0x10714b) (leaf 0xca58d240)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1322240c809)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x101dfc260)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1d2394628a5)) (.fork (leaf 0x1e61ec39833) (leaf 0x13b846))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xba56d236)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x12c828)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1da3945686d)) (.fork (leaf 0x11e23445883) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xd95ab248)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xde1ac2784b)) (.fork (leaf 0x1da2f4588ad) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x10d613424)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1d6394718c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb255d2b8)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1422644b889) (leaf 0x1478de))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xeadce252)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x2022043e879) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xde14427847) (leaf 0xd1d9c336)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x14227c1081f)) (.fork (leaf 0x1d22c454889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1328b4)) (leaf 0x1ba3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1de39c718a7)) (.fork (leaf 0x1ea1d439865) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc357f23c)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x6604c)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14b866))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xfb5ef25c)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x12223c46889) (leaf 0x146685286))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xdf5b736c)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x10813d) (leaf 0x1ea3545a895)) (.fork (leaf 0x16e2d459893) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x13583a)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 16 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 9 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 3 (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1de1bc2782f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ba36c6a8d3)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16e27c4c897) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xe75c738c)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1de3b47586b)) (.fork (leaf 0xf61cc3583b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xce595242)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x1318b2)) (leaf 0x1ba3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb212422809) (leaf 0xbf57723a)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x87)) (.fork (leaf 0x13e26c4781f) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x12d8aa)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1de3ac7386f)) (.fork (leaf 0x19a2b44688b) (leaf 0x1438d6))) (.fork (.fork (leaf 0xe615429813) (leaf 0xdc5b1360)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xea1cc32863)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x110619268)) (leaf 0x1be36c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(prev h 15 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 27 4 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1e61d439853) (leaf 0x13a844))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xb6565234)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xeedd63aa)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x18624c41803) (leaf 0x13de74282))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xd5da4246)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d62b45588b) (leaf 0x151872))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10ae0e264)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfe1dc39837) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc6d8623e)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x640a813024043084)) (.fork (leaf 0x15629451883) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xfedf625e)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e638c69873)) (.fork (leaf 0x1a228448889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe2dbe24e)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1e62d459893) (leaf 0x2b3))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x114e22442)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 1 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 17 7 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 61] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 6 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 28 6 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1da1b43584d) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1e62ec59893) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xe45c124e)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021e434859) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x120890)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x18620c21803)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x130830)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xf61cc29833) (leaf 0x126645274))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xb956b236)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xf1ddc256)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1da394668ad)) (.fork (leaf 0x19226444809) (leaf 0x1428d4))) (.fork (.fork (leaf 0xe214426811) (leaf 0xd85a9248)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xbe15c27847)) (.fork (leaf 0x1da2b4558a5) (leaf 0x152874))) (.fork (.fork (leaf 0xe21a432849) (leaf 0x10ce12422)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 14 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 18 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021c434851) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb155b2b4)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3545a875)) (.fork (leaf 0x16e27c4b817) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe9dcc252)) (leaf 0x1da3746688d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xd159b244)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1d22a452889) (leaf 0x14f86e))) (.fork (.fork (leaf 0xe619431843) (leaf 0x107607262)) (leaf 0x1ba35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xfa1d439855) (leaf 0x13d84a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x11e88c)) (leaf 0x17e2f45d8ab))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x5b036)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x12e82c)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2023c4768e9)) (.fork (leaf 0x19e27c4788b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xdedb624c)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1da3345688d)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x185703604))) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0x111e1c268)) (leaf 0x3e86f0dc1b63484d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 0 3 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 16 4 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 9 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 24 7 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 13 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(inc h 27 7 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1be35c6789f)) (.fork (leaf 0xde1ac2782f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1be36c678cb)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x13e2644b893) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xe6dc638a)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d239c64869)) (.fork (leaf 0xfe1ec3583b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xda17426845) (leaf 0xcd593242)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xde13c1780f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x103e003fe)) (leaf 0x1ea354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd212423809) (leaf 0x11d80a)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x85)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xf5de4258)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x15a2444688b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xdbdb035e)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x20238440861)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x154878))) (.fork (.fork (leaf 0x104169) (leaf 0x1348b8)) (leaf 0x1ba36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(prev h 15 5 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 23 7 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(bitC h 51 0 1 (by decide)),(pinD h 27 1 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1d639c718a3)) (.fork (leaf 0xea1cc31833) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xca15426845) (leaf 0xb5563234)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1b22844c889) (leaf 0x148860))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xeddd4254)) (leaf 0x1be344678c7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x18622c41803) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xd4da2246)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x10a60d264)) (leaf 0x1be3646b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xf21dc2b837) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x11f88e)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x610a212422843084)) (.fork (leaf 0x1c22844f891) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x12f8ae)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1a224446889) (leaf 0x148689510))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12789e)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1762d459833) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0x114621440)) (leaf 0x1ba36c6a85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 17 5 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 25 6 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1be36c6b89f)) (.fork (leaf 0xe21bc3584f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1de39c678c7)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xe5dc4250)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e23a473869)) (.fork (leaf 0xfa1ec3983b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xcb58f240)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x19222424809)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x1025fd3f8)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1e61cc31833) (leaf 0x128649276))) (.fork (.fork (leaf 0x109147) (leaf 0xbc5712e0)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227c4d897) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xf3de0258)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1da3345686d)) (.fork (leaf 0x13623c45883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xae15429843) (leaf 0x12581a)) (leaf 0x3883906a0cc19031442044))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xb215c2a853)) (.fork (leaf 0x1da2f45688d) (leaf 0x153876))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x10de14426)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 19 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1398c2))) (.fork (.fork (leaf 0xca15422843) (leaf 0xb355f2bc)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1b22644b889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x12a824)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x2022043c841) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xd2d9e33a)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x10960b264)) (leaf 0x1aa3144a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ce38c638a7)) (.fork (leaf 0xfa1d432855) (leaf 0x13065927a))) (.fork (.fork (leaf 0xd613425843) (leaf 0xc3d802fe)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x72064)) (.fork (leaf 0x1822844f899) (leaf 0x160eba296))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xfbdf025c)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea3cc71873)) (.fork (leaf 0x16224447889) (leaf 0x144858))) (.fork (.fork (leaf 0xb215422815) (leaf 0xe05b924c)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16e2d459833) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x11361f26a)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 0 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 9 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 25 4 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 13 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 28 3 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023846e8d1)) (.fork (leaf 0x1021c437869) (leaf 0x138840))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1d239c728e3)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16e27c4b893) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xe7dc838e)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1da3ac7186b)) (.fork (leaf 0xf61ac2d83b) (leaf 0x140850))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xcf597242)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x13e25c0f817)) (.fork (leaf 0x15229c52889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x105e04262)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d239c718a7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd214424809) (leaf 0xc05792f0)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x4f01e)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xf7de825a)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x19a2b44680d) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xdcdb2362)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023c440871)) (.fork (leaf 0x1822c456831) (leaf 0x15587a))) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x110e1a268)) (leaf 0x1b634c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 15 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 8 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 24 4 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(inc h 27 5 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e63ac718c3)) (.fork (leaf 0xf61dc39853) (leaf 0x124e42274))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x11b806)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1b627c4d893) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x12b8a6)) (leaf 0x1be33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13224444809) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe214427849) (leaf 0xd65a5348)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x20230440841)) (.fork (leaf 0x1d62ec5588b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x133836)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfe1dc2b837) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xc758730c)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1662ac51883) (leaf 0x14c868))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xff5f725e)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e634c59873)) (.fork (leaf 0x13625449883) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe35bf24e)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1762dc59893) (leaf 0x2b7))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x115623444)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 14 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 28 7 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfa1b43584d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1e62ec598a3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1a626c49883) (leaf 0x14585a))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xe3dc037e)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021e43a869) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x120810)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x14620c11803)) (.fork (leaf 0x16a2b4528a3) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1005f93f0)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ea39471865)) (.fork (leaf 0x1e61ec39863) (leaf 0x125e44274))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xb8d6a236)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x110a1f)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x149862))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xf15db256)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x15226444809) (leaf 0x142854))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xd7da8248)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xea1942a845)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x10ce12266)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 14 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 22 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 18 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021c436831) (leaf 0x11e635270))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xb0d5a2b2)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xe95cb252)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xd0d9a244)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1722a452889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xd619431823) (leaf 0x106e06262)) (leaf 0x1ba35462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xfa1d439865) (leaf 0x12de54278))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x11e80c)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x5a034)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf95eb25a)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x2023c4778d1)) (.fork (leaf 0x19e27c4888f) (leaf 0x145683504))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x12689c)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e22c456831) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x11161b434)) (leaf 0x3e86f0dc1b63284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 0 2 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 16 3 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 9 3 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 24 6 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 20 7 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 27 6 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1da3ac668cb)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x10f195) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xe6dc6250)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f23a473869)) (.fork (leaf 0xfe1ec3983b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x121892)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ca2d452825) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1035ff3fc)) (leaf 0x10f1d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb212423809) (leaf 0xbdd742e6)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14a864))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xf55e3258)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xdbdb024a)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xf61cc2d853)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x134838)) (leaf 0x1ba36c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 15 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 23 6 (by decide))⟩,(bitC h 40 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 19 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1d639c718c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12263d272))) (.fork (.fork (leaf 0xca15424845) (leaf 0xb4d62234)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1722844c889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xed5d3254)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14622c41803) (leaf 0x141852))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xd45a1246)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1762b45588b) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x109e0c416)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ee39c638a7)) (.fork (leaf 0xf21dc39837) (leaf 0x13e84c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x11f80e)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x2102202402803004)) (.fork (leaf 0x1822844f891) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xfcdf225c)) (leaf 0x1101d1)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ee3cc71873)) (.fork (leaf 0x16224446889) (leaf 0x148689288))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12781e)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1da394568a5)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x11462126a)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 1 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 17 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 25 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 21 7 (by decide))⟩,(bitC h 39 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1da1b43284d) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ea3946a8c5)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1288a0)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e23a4738c9)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xcad8e240)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x15222414809)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x1025fd260)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ea39462865)) (.fork (leaf 0xe618c29833) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x101147) (leaf 0xbbd702de)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x12c8a8)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13623445883) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xd9dac248)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1a233c2884f)) (.fork (leaf 0x1da2b45288d) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x10de14266)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 11 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d6394718a3)) (.fork (leaf 0xee1d439833) (leaf 0x139842))) (.fork (.fork (leaf 0xca13422843) (leaf 0xb2d5e2ba)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1722644b889) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xeb5cf252)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x2022043c871) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xd259d338)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d22e454889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x108e0a264)) (leaf 0x1ea35462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1ee39c718c7)) (.fork (leaf 0xf21d432855) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xb613425843) (leaf 0xc357f2fc)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x6a054)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1606b9296))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xfb5ef3dc)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ee3d479873)) (.fork (leaf 0x14224447889) (leaf 0x146685508))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xdfdb824c)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x1358ba)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 0 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 16 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(prev h 9 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 25 3 (by decide))⟩,(up h 106 [98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 21 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2023846e8d9)) (.fork (leaf 0x108a0f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ee3cc6b8d3)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xe7dc8250)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1da3ac718cb)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xced96242)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x105603262)) (leaf 0x1ea3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d239c718c7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12be50278))) (.fork (.fork (leaf 0xb214424809) (leaf 0xbfd782ee)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x4e01c)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xf75e725a)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x19a2b44888d) (leaf 0x144681286))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xdcdb224a)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xf61cc35863)) (.fork (leaf 0x1622b454831) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x110619430)) (leaf 0x1be36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 15 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 24 3 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 4 4 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 27 4 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e639c718a3)) (.fork (leaf 0x1e61d439833) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xb6d66234)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17627c4d893) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x12b826)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x18628c41803) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd5da4346)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1518f2))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x10ae0e41a)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xee1cc2b837) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc758723e)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c629451883) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xfedf63ea)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e638c59873)) (.fork (leaf 0x1a22c448889) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe2dbe37a)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1762dc598a3) (leaf 0x2b5))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x11562326a)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 1 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 28 7 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c237c6d89f)) (.fork (leaf 0xe21b43284d) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ba354668c5)) (.fork (leaf 0x1ea2d459895) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16a2644a893) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xe45c1380)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021e434839) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x10114b) (leaf 0xc9d8c240)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x12222408809)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x1308b0)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ea3a472865)) (.fork (leaf 0x1e61ec39853) (leaf 0x126e46274))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0xb9d6c236)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xf25dd256)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1da3946686d)) (.fork (leaf 0x1922a444809) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xd8daa248)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xda1ac2684b)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x10d613266)) (leaf 0x1c23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 14 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 18 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1021c434831) (leaf 0x11f637270))) (.fork (.fork (leaf 0xca12422843) (leaf 0xb1d5c2b6)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13225c4a889) (leaf 0x14785e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xea5cd252)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x2022043f879) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xd1d9c244)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xf616c1d81b)) (.fork (leaf 0x1722c454889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xe619431823) (leaf 0x132834)) (leaf 0x1ea3746a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1d239c638a7)) (.fork (leaf 0xea1cc32855) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc2d7e23c)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x5d03a)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xfadee25c)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19e27c4780f) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xdf5b724c)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x1be33c4f88f)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15687c))) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0x111e1c436)) (leaf 0x3786e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 16 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 9 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 21 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 13 4 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(prev h 27 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe37c6789f)) (.fork (leaf 0xfe1bc2782f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1de3ac678cb)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x16e2644b893) (leaf 0x14685c))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xe75c7250)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d239c54869)) (.fork (leaf 0xf61cc3585b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xcdd94242)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xba1540e815)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x131832)) (leaf 0x1aa34c62895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13c848))) (.fork (.fork (leaf 0xa212422809) (leaf 0x11d88a)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x7)) (.fork (leaf 0x17e27c4d88f) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12d82a)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1de3ac738cf)) (.fork (leaf 0x19a2444688b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe615429843) (leaf 0xdc5b124a)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xda1ac32863)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1548f8))) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x10fe18268)) (leaf 0x1be36c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(inc h 15 6 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(inc h 27 3 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d639c71863)) (.fork (leaf 0xea1cc29833) (leaf 0x12363f272))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xb5d64234)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1b22e44c889) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xee5d53a8)) (leaf 0x1a233c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x14624c41803) (leaf 0x13d673282))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xd55a3246)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xf61cc1d833)) (.fork (leaf 0x1762b45582b) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x10a60d418)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfe1dc39857) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xc658523e)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2402803004003004)) (.fork (leaf 0x14227c48821) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xfe5f525e)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16228448889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe25bd24e)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1e62d4598a3) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x114e2226a)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 17 6 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 25 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 6 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xe21bc3582f) (leaf 0x13783e))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1a233c668cb)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xe65c5250)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f23a4738c9)) (.fork (leaf 0xfa1ec3583b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xcbd9031e)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xba1340e80d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14d86a))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x102dfe260)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1e61cc29833) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xbcd722e2)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023fc60881)) (.fork (leaf 0x14227c4d88f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xf45e1258)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e23bc758e7)) (.fork (leaf 0x15623c45883) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x12589a)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x10e615266)) (leaf 0x1be3746d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 19 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 12 1 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 26 7 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e6394718a3)) (.fork (leaf 0xf61d439853) (leaf 0x12163b272))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x11a804)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1422644a889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x12a8a4)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x20220438841) (leaf 0x13be70280))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x123816)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x102139) (leaf 0xde1ac1782b)) (.fork (leaf 0x1762b4558a3) (leaf 0x150870))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x10960b414)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1ea1d432855) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xc4581300)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x73066)) (.fork (leaf 0x1c22844f899) (leaf 0x160eba572))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xfbdf03de)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1a224447889) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xe05b9370)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1762d4598a3) (leaf 0x15787e))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x113e2026a)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 0 (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 25 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 5 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d639c728e3)) (.fork (leaf 0x1021c437851) (leaf 0x1388c0))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1de3ac738e3)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x129822)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1d638c6586b)) (.fork (leaf 0x102a03) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x122814)) (leaf 0x1101bf))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xee15c1b817)) (.fork (leaf 0x1722a453889) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x105e04406)) (leaf 0x1ea3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xf21d439865) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xd216424809) (leaf 0xc0d7a2f2)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x5602c)) (.fork (leaf 0x17e27c4781f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xf85e925a)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1de39c6786f)) (.fork (leaf 0x13e2444788b) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xdd5b324a)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023e440879)) (.fork (leaf 0x1e22c456891) (leaf 0x1558fa))) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x110e1a432)) (leaf 0x3e86f0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 9 0 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 24 4 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 12 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(prev h 27 5 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x125643274))) (.fork (.fork (leaf 0x102145) (leaf 0xb7d68236)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2023e47a8d9)) (.fork (leaf 0x17627c4d88b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xf05d9256)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1da3ac6686d)) (.fork (leaf 0x15224444809) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x124818)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xba15426845)) (.fork (leaf 0x1d62ec5582b) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1338b6)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc7d8830e)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x11620c05803)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xff5f73ec)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1a625449883) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xe35bf37c)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x2b9))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x13683c)) (leaf 0x3b83f0700dd1a83304e05c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(inc h 2 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 18 3 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 14 5 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x37540ea8dd686d31bec3c686b30d610d96302860303810d7e17288fe86af16644b743478dea0cea0b3c16712c10d0e3a8875312f90cfe36f8874867b1b9c4b7433b8f1220243f4433992ca17fc497863486431e340e0431f8dee229a18ec1d5091109a622a897084c709a413181be863701bc287896a855f09cc157431980d201ac489896a862f244c48043158396160c2d8857e86230cd419881c2861b05844b04305921a232c4a342e98e8a28343a442e79226245c17942e5907220ec0e042df8eaa1d3c0e242c792d2136c3aa872c857f1eec15f42c38fe61fb44be42bf8f7e0712157c26d037d01ae0358612855b03cc07a81c28553259423d807d031d0a9623d8450852b1ddc3bd81c085271144148c2e305c206fa145c2d905ae06fa100c775040109f615982b9038509866fb8e0683db07b461b425f83da30d212ec1ed1865096e0f68c3081c303845aa425981c22d4a12bc0e116a109560708b4e84a703845a6417382e62d1a128c1731689093e0b98b42849705cc5a0424982e62cfa0ecc1d91655091e0ec8b28847b0764593423983b22c92113c1d91645088e0fb8ac8843f07dc563421d83ee2b1210dc1f7158508660ad8aa683e307c454b421783e22a520f9c1f3151107ee0f98a8683c329e40fd81e114d508560fd8a6684272554288421192ae0922107c9530479045e4a98116841b08e4365896c84171f8450a87e48413257403f820787120392102c789040320243ef41fd8392142c3c0850483f303a44ae41f598921b9c62541ed9856000461641eb965a164459741e382ba2582094c957024e04a20efc95d01ca009c07541dd80d2018a0edc9690532011415040838a4a020c4b241d9963e072c590417396762cf4093c961024e25942cd896e81c32d240e78b4a81bb2bcc06e8af48017002c5828af315ea05cc00581e503ee2c140708ab915922b6c0058b0715c62bb20b9cacd134a2b3a070caf515e62abc4ce8ab0801707f407081f71596079455e81f5155a07c454e817303b607740ef81e303b2002c7028e031459002e0058a3a83b3076452441e383d6294a0efc1e314c107760ef8a7083b7076c540417383da2a3a070c1f703ca056c0f881f315be2b845668acf15922ae455d8aaf15622aa454b8a8901c207840ee8a6914d6299452c817314ad038653c8a7314ea03840fc41fd95c62bc20fdc1fb14aa071c52b41fb83ba29620fcc55512b907de55f81cd158107960ad81f51555056e0fb81f903ca07840ee8a7b14fa29d45348a6b14ca29640ad8a5683f307cc54541f783e22a620fac1f503e607b454641f583e22a6a0f9ca8300062a120f8ca9103922a4a0f6c1db03ca29fa0edc1df03b629ba0efc1e303be297a0f1c1eb03c629420f5c1eb03da380c7008a2a83db002c51c41eb83b2291a0f2c1db03c229b20edc1df03b629720efc1e303be293a0f1c1e303ca38046ff8a2883cb002c51b41e383b229120f0c1db03ba296a0edc1df03b629320efc1df03c237fc6fe8a2683c3002c51a41df83b2290a0eec1db149607740ef8dfb1bf2288a0efc00b146107760ec8a3e83b7076c0ee8dfd1bf628920eec00b1465076e52081d992ae28f2005c953145d002600489e30015075e00489e10015075600489df0015074e00489dd0015074600489d50015001e00489bd00150016002898d000d073e002898b000d07360028989000d000e0028987000d000600089850005072e00089830005072600089810005071e000897f000507164ac895512f1070e4ab895312ed07064aa895912e906fe4a9895712e506f64a4800a837724ec00541b991ca002a0dbc6f1000d06d6377800683671abc00141b18d56000a0d7c6a9000506b6351800a834f16a4003419f8b4e001a0c6c59d000d062e2bd8002831314c400341878a5a001a0c0c52b000d05fe293800682fb140c001417b89e6001a0bcc4ef000d05ce265800282b713240014157800e131c0024155800e12fc0024153800612ec0004151800612e4000414f800612dc0004149800612d40004147800612cc0004145800612c40004141801212bc005413f890a002209ec427001104ee21280088273108c0044137883a002209ac39b001104ce1cb800882630e4c004412f84be0012096c25d0009043e12d8004821b0964002410b84ae0012084c2550009041e1298004820b094400240fd849e0012066c21f0001032e10c80008193085c00040c7842a0002062c213000102ee10580088173082400440b7840e0022059c205001102be09f8004815b04f400240ab82760012054c1390009029e09b8004814b04d4002409f8266001204bc131000902560978004812704b40024091821e0002047c10d000102360858000811704240004089820e0002043c1050001021604b800480cf025400240618126001202ec0910009016e047800480b3022c00240578112001202ac0870009014e042800480a30184000404f80ba0012026c05b0009012e02c8004808b015c002404380aa001201fc053000900e602880048053013c0024027809a0012012c04b0009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x14a631c89648a4f185c4b145258c2a258a291c61b12c50bce179896a8a3b0004358451990a225b228ac87f12dd07560ea89408a2321d44b740d581aa256a287c67512cd141e33889668a07073429c45018f6225aa110c001044113fe3d9896a89fb1cc44b444fb8e5e25a21ddc3bb12d913e60e5811085e30bc44b542f585ea25aa17bc2f712d50bee17d896a8853072403140cf819e256a06cc0d912b50346068895a81a7034c4ad40d781ae256a14cc29912d100ae0e3802a82c7058c4b04297852e25a21e1c3c312d90ee61dc896c877f0efc4b643bd877a25b21e0c3c112d9074e0e9842882bf057c4b0405f8006017a27bc1cb0afd064e0c98964832b06544b24191832225920cbc19712c90a861508968853f0a7c4b4429b853625a227ac85512d913ce2ea895e89e317444af44ef90ae25b2276c72912d113ae396896889d324144b844e780122532271c8ff12e1138633b896689bf184c4b144dd909a25b226dc90712e1135e4818970899f24044b840e781ce2572072c0e512b9114e2298970894b0724282427f8ce6259a11ec66f12cd087600484a4806700cc4b484dd12bd07ce11e821d16262c545858b0915c6256c07d895d15e62be457381f3159a1514567421d843a2bcc267895b15c62b9c0f98acd01462b3a13cc27904fe06fa26ac7df14221f92269c95d03fe010407243a3874606fa075c0eb12b9127624e8a76843b087457e437586ea372a268c3751b91133e10e8afe891b1234551416182c22aca266c96500fe07fc0c744c992c6143426444cb9146229c1ed872109a513264b186470c2d131e6d288d91b4d13165e9864b17a906364b189650c8a186c0c6863c898707941c6856101cd130600281c2897f30440f28c0e897b2f845f18bd317aa2f1c4dc8bbe897732743ab8c9e89731f1c4be44b78cfe19c225ac8df12dd12ce4b4829d8542263c14e44b18112021c0f140498092139c4ae44af916e11b2255c96b062212aa256c8050fbd12ae4b582cb06b60bea254c35d06e60c84105416582ca2582253c90d121625f2251c96d1226245c4b582350775087e3de87b912f908664ad80d9131e0352101c96d046a119c1dd41f789b21ca20f2c96703ca080c4b041e58d2e25720ecc5bb0b7a07020b9c96d073e10041dd415b838e134a048c091019a06fa077c9650b2e191431c40e18f021df40e040dd92ba07e44cd80ee81b70ccc197897a817b1f8c50c87de8017128c25380e102e607c459c81d9043e0864005815b03ca07dc58d8b09163a2b3457180db159a2c2454f80bd12b5036e5538abb01ba2b3c5668b0b16122abc55880db0a9a257206ecac9156e2b1c56e8aed01ba2c0210cc21915ae2b8c575421f95c6087c5768b0300162c72253c48916c5128e5b28b72848f12245b041f1848e128c10e8b0303e2087c57744a39632087457e8af315ea2c5c58589a9161108760f88ae315d507ce0f08ad283e3078410c8ad883c3087425184a703e207cc24e81e0894f123455244a382c22ad224ec49d12ba29cc2738a74893b29cc0248a74893730740038c1e8933315c0028c58892b319438a8c668927124c4ae8d29071a349a249cd27103234a221bc95f086e25b46cd88c91b3910de6cd84071b390dd61ba8dc7084637121bac96d06ea371c21b8dc486eb0dd44b8448f9bce075c6f442239bde00246f8421f84322b74111816103ca2ae210cc21f091e123410c448f82c22ada246ca9f12c62a8418d895a89132d5c4b385bf16b107d60fa896e831f063c4b244878642070438287de890b258c48884838b1e184a240c03b061911f619088fe82c32abc0408ab082bb25ac166822905f502564b0815d012a058223ac1c5039a070a239c24504f2088216fc6470c8a0b7a236c8ab142e2292235c61912c511a644a887e88cb1d7c0e24461916e22a222bc127010218cc0c7444b8c22258a0d1c2c90582070a0cec965032e063c03b81c3034606744bd444199da33bc19b87cb12d506660cc8964886f11a4211896c886b115c4b8442d92e224b441888fe88570c94083832a884f20a441581c0884b16dc4b344239246258a210c9690542076c4b683c3077604b405481c2883f243c4b6440387fa100c4bd441d8cfe257a20cc7070e1a0702024c04912c10eae1d583a9037d105e3d7896a8827119c1cf845c8823213c4b6440b9afa22246bf4409914620dc4b7423b88de08ec42583bc880f102c45f896886ef0b3c1bb43218f1e0c821f9c9670b5e180c33843f18df607021f6c78d07d90fbe6e6847f1b9d0fb637d87e086eb37146e38375122a25aa1f5c9670d2217fc33a43e99356058a1bcc96f0db20de41f1c88b111e25f2016c02d12b50f6e41a883303810f665c58b9c87ab20443f540ed81da25721e9c879141a21f21e6c5af079716142bf43c99b5e074c6d843c7873e116a19bcced066e33ba1dbc95d03fe03ba074c0ef12b9020e4ae899901d10206040808312b90ed66608cd483a334d40e88d36873737441cd43b3939e11621d6c39f08a50e764b786df03660e4a1b5c36b1bb50e6e1b58dd885f30be44b54399910622044be43979256249c4be439588ce116a1c9c87b12dd0df611d837c870324ac34a894c86fb1b244b6437992de21dc510887a86ef119c22a42f985ee270c17c43759b8a11bc6e3437192d21ca4507872686d7)) (q (ReplayFast.packedGroup 6 0x88e6f2822283e707cc0f84601848e16740e145fd925e20c448445f7961603ec58445ed808220444ae45e38d76104218ac1c107b6166418a45df904e24222eec58309e100de01680370055176e46385d9880e25b2081c10309f9175e1fd897a8bab36246b48d708a4b1ad428e4177970a05dc5c342f996ea11d2130cccd19c233da0f0c9630a4a27c4293416195c6078206ac91112c50346130803302c101565c285db170d00fe06a80d100aa00fc0e1424792d601b419a82f8842b085412344ff8dce0cb20c3c0f512b905fe0c3817f09fd174e45e88a48ba31ae428e45cf80e602622e6cc3906fa30ea2aacd170aaa34622e4cc39041a30ea2e3cbd30cba2f522dfc6430b7d040e4f284fa81ff2c2c58480ff0206070a2e0c4f7038116fe324897c80cb019421445b9987208dc61d417b89e205ec27945b7916622ec4be45b18dca235c3a545ad8c8e07122d5cbb1178d103620683f888472494211896a8313137c0c4846a8b531d943b0897c8b4f0ba44b745a588a211ec4b24237841a08dc4b5446588ca197433085a488cb196c33086630cba11944be45a58ec607122d1c193135606522a9c1850306154a2d0c8db09cd167e46888b1115915b6233856c8b3b25ac119833105f5166e11e89f90a1d165e1c180a106a90f4e1e9896e8b2b16cc2d781c08b2713640ad458d906e25ba2c5c29b13820a7a1c0c5af0701084e4b5806f042516064118825038115fe35d851c8afb19fc2da86788747208c1d1457b8846119c26b45798086012c06b457582d605c41884573910a221c0e2456f8d76128a037c06f12b512ae4b5896d046a0eec1e180a9095506664b28197133e06621f4c96107d20c322b6c423099d15ae2da88b7115d0e8e35e84a287430e841d1456992de24bc4b24567845208822b2c97108f611442b1c185030606fa2afc22d044111be346867b0a1d108e211846f12d912be2da84ae8ab700bc0a5802a8ab31b7c4b745578a7612922aac3730ffa25aa2a9c281050606fa20bc82d105e07021b7c4170fea0dbc4b544178ff225a2106c20d0d8e25a2182ccfb19fa0cdc6708cc31999075e4b587f1082d03663fb81d70d0e0c12069c95b01b2265c06944b79ab235b212bcd491a3a095a250ccf31a0d127e6648cdc8937328c65c449998f23232125cc791925085e10b824a892b2f645f7448f975a2f0a246cbad1791094e1298b9c89132da45bf4227844e2de223acb6916f110de21b849b17b510de21b8499178910de21b8495175d10de129848f173d094e12984891719094e113825316f507760e4801305160772113c249044e2daa20dc967029a12dc4af43cd85921d743b382c108e90f260e5882f0c060f321c8c68703ae1fec465891f128d0a264a1869e849b0e44126411b8836046a11fc41b051104ae250812a83f7127c11f41e183c22be40fd848d162109260f08249086e2bea1bac3c906e915466bd8d8c8a9f35ec6c5454d9af2362a2a0cd511ac914f6689825c8a7333a4680453799d233fa29accc119ad14ce64d8cae89a3326c65841ed97fa07b212ccbd117c909465e88be68017002c5ca41e184a2078456a425195a22ba2111cddf0445091e6ee8222842b37746f141f183e22e02005c1f100162e0a0f9c21516d907c6268824704b209440f981f1166d134610a8b70897f08545b742239bc2088a1b5cdd306d50dd66e08374893b36f426843c99b320f2212fcd9504bd124e6c9825e84bb349412e425b9a46096a0e8cd2103a2124c69741d183a234f20facc4703e909566228254849f310c127424b987e092a0f6cc0d03d908e660582388437302410d4217980a085a24dcbc109332eac24acb9b091f2e24244cb7704a7089c5b34249961e07ea113c48d0912094c1248b31161a089a244c48916b5123657b843795a22b920b0ca6502c10986531816084470984111848f1bd9088e1118df484c3098421b848f1bd510de1118df287930f246d684371b450f261e48db684bf097c6d584371b41097e1e48db484bb09742498d3284bb07446a0425b84b6124c698425b83a234fa12bc257092634b212bc1d11a7507d612b825b03ea315212dc49918c5095e24a8c7084ab095412b81f518a5095e24c8c6084ab1254637424f849e09540fa8c5084ab126462f424f892a31b2125c24b049e07d4627424f89323172125c49518d507b60f6824b097e306a125c49b185108e612f8239097e306211cc49b184d086e12e821b097e305a10dc49b1849085e12d8217097e305210bc49b1845085610a825703e62cd4127421589122d7a0fdc1fb04aa092c11c8b3283f712245ae416184360584246821703f6085424e45098b26258a282c03312b512e668c8d170972345c1b78d1889731fd44b5438d90320e344ae429392e211ec14941118396050c0928110888333b46778441097111a64b786d908d1128e00087050dbe1ac2239c1c90a12141218fc8bd063d01e6000847280c7072404d807900c50f2e48884a2878f25c423383c686ef0ddc4b8438183960f2a168c1c900d20b44031436980020da2004c009070109d61378275040914c60f2869c83fb151c2f881fc80ab015403383288a5f0cb44cd83288a5b1f844f787e888b3258c30d89e90c3111564b8845913a61152041c08301d902660e680988a5711644b8445188a225c222dc45b12e1) (ReplayFast.packedGroup 6 0x256c03780f5004e012c4ae861107d22592037c05f12be01bc16283110ca613e4175896280df0b140ef83110e2a072c4b383030ad21f7c329838d061e02044b384f908d20f04093895d00fe25942ff806f01b604f44b7833912c20794240430f861e0c9232cc96912ce18540e5895b06da00c432c80f5004e012c4ae861107d2259232cc56f019e15a429e895d12c20f8401d830d098e05d406d465786de1fa439a84fc8ca7259c04389630be6166c0f2864f005212c2187c1cb12ce0c0c2b483070e2a259c29e87150fbe2574187803b12c10c3e4ae89670986166c2f98962860719fc4b141df86221c544b38205061e0c0c2a58543030e077c4ae80ed1322258230ac54b030e02ea20ec82d0271064e4b281971332064a197c96102c626440b242c592c6259c2f9813709f20294327859b0a8625840b181651322257214dc237084208dc35e82f282731bec2bf40bb92b600c41b680d680bf017c4af8967017619fc4b140bb92ce16d428385f312c5017e05d896f12be259c2a481cb0a8e0704388883d0a8625744ad83310b6a04dc18882ad00be04e446b8140817702ec0a18960817713e44af896701760a6c3278653014a036c188817512c10a6e4b385b509c217cc4b14141917a22ba09cc969058a0db4018829a817719fc4b140b78396259c2458491088611241ef83d712be02ec27c83330272050430a86530b36152c2a1895b12ba18e419780a5016e0c4401480dc865f05940f7896082730cbc199896701b6100c1fd813912d225b432b86410a92151c20e81c08caf193c2cd85f312c5194e327857512c1193e0f281648c2b17cc4b145e390422422021c043004a058a2b7c683019e00c44ad43e192ce07940ff86150b3502ee4b1808712be259c2f9867f026e0c442b789670cfe17cc04381cb0bb6256c05d83fb12da24442c783e105d515be4b483fd0176256a2b4c96711fa0c842d9850688d30fac4b2811112c1107620b856f12dd0f862a4854712da070420b85e285d724444b385f30cfe072c283896f12c216cc4108135064224220c6c54b0af104de08f89608243259c2f9891108d224240908310826b021c088856880730f8401c40bb81b6040402f806f12c2257408883eb12c9017e4b3854b0a86017a037c9670b3607944b081710901017e4ae80db00be00ec4b0405f81ba07bc4b0403985da01bc4b3843308860bac327849712ce00e424584910866110c02f81f312bd017e4b382eb05da01bc4af848512da0eec08a8089010e137c47788ed11d6063402f804b030e08fa02fc2ed12be06340378485077625b408a808701120f0c4b3813512ba04dc2a5841d00de0bb44af8485077625b408a8523010e02241e18003026a257405d805f02c51076069852312be000c4b38043004a058c0b3805f03ca25742a1859a826f258403782ed090a0eec4b681150a46021c04483c30006107409b805f02e2036a327c95f03e612144b683bb0786044c31b4121824215a2234c82112dd0da6410892d121108fe28781e502cd061e2a1818712b506364b0803b026a257209dc6d306d104d64b385431022135202fc4b512c625840b381e503fe06344b284690b5900f609f895b12ba03d438a8017001e034c05d805f03ce04d40f4813b007904d638a8017001e079c4bd81e9026a00f202fc0b302c900f611f805f007a0a1205dc13d0176036a20ec06f12ce07cc2cd848503ca0eec258808700520592175c5f312c500e62198443083a0f941fa896905d60bb4037896712b6258c327831100620a5c02780390ca60f2c04381628ca7259c4b185f305da01bc4af867f090a194c26f4655825e0f0c410896e8ca716440b9465181ba02cc06d464f92c617cc32786510cfe257a328c48512bd193e4b6811302e5107617582ed00de259c210895f12c610742f984848c83152419045458c82077c21581c28147028c2a2895c8c9b32246538ca9097631d424c4643925e138a320c95d01e601d4075440d87f61032173c91105ce18fe11a896c8c7b25a411a8401053118ee4b4822f054118e607b80f912f518de09781c285a301f416843ad92e2119c1d6435f92e224bc1af437386ba0db41b987e90dea25a2124c161049217dc57945cd8a7e16cc2728592853f25a414b89c7053d16e64b582f1139a0bca29ec8110a861f7a1a0c36f071a0d043f444c7817602cc18641cf839e071225fc4170afd12e61be85cd0a39095e25c853c84ab16e425c825683a312e40e841eb83d612fa10bc555042d093e2aa824e844f155412a41f183d607c2068c0d103d6089a21bc0d103d610dc5f7424983d60344124416183d603440b04375898e0dd212fc4c704bd124e26384928a8316e42a0425b8972096a12ec4b91a2a097231ac5b91a9918ce2dc8d4e86fb08341be896a8c4712f45d38bb08c37198432e81c48ba31b7c2e8461982be26bc0b343cd993a0f3464f431b8636258a30bc26b04e206fa30ac5ff12c9184e4b1850d0cbe112a130c96b198a0cdc130461192ce17fc4b383eb0d2227e4337425381a207ac5ba82528c1b20243f546098e02181e3f887e084470dac24e839b0445173637986f90381172645a88ac83e719fc4b1400b83d62d940f9800a8b73350c2c68d4483d7257c0f58962898f131c4b740d181a2256a2aac5c912d616e42e689688973256c25c855512d1))) (q (q (ReplayFast.packedGroup 6 0x1c1428e86dd0dc214ba022c5490396151c0e0854312ba256c32081330362047c35e86b50d7225b402f896902260454022840112c6257c28687ab0f460f0c2f9867f08d61fa41c6833b065614bc03f810912ca070c3228026819f033c4ad40d58656271419440cf819e001c24b8433088e035409b896312ce17cc0e5895f0cfe164407784df12d6040425482f6826f035406781cb0642110c224896712de02dc4b2811112c104ce11b837d12d10486382853c823f25ac17d899705e903be4b385f30b2219fc0e5832109be142c0e087110fc21e8c2ac851c81ab125c0678007086610fc224844711e20354489896281ab072c190896b017225a426a838d01de02e44b484d5071a1bec1f6836f05f60df428e80d512dd03be0e084a912ce0bdc08084a501020cac290895f12ca166c0f28961024a063a06ac6e309fd02e64b580b9046a03544b640cf92ce258c2f9808912bd02e64b5836d05f502260a48145019e259a037c36f0fc1012e05c896c804b01fc195400792ce001c2f98962800f256c0258497000e25ac3bf80250fe2082a012c02512ce012c2248443000e01bc044895f0b3625ac3bf80ef041a047c0a18960823f13e409b81c30006258c489867f12c2141c088859512ca142c0fe85170a0218843e4811f0c3903be22484430866001c044896912d61dfc0b980ef02862582077c4f912de20840778962823f16240e24025892e259c0258449087e110c2198007011225a44af859b03ca25ac3bf810d02e6243c01283df09f20bac4b1402592ce0094175896281b3043432a408981b201bc025800712d6125c21f8449024206d41b787f112be256c4b5896d121e021c044877f12ce166c0f2811f004a05fc0e18133041a02e4410896e836b25ac3bf820a82ff021c4b380a712de065c41080b6804b25a4012896f0e2a208405b87df12ca063c408815980fe2572099c96903b600c41f2829f009e193a08fc96d0a12232427a882112dd036624b800712d6012c03780d911f61124221843311da047c090896d11e625ac3bf85de8243259c02289630a16033c4af411f823e050c4b0411f92d61dfc0e584f912de28744b68133080225a430487f10382056410681b5077a04bc44b811f013e04820acc96b03ae142c4b1413392d60eec1e0810d041a027c44b88950386000c0e287cd0a0214344b14121804e070a08fc96b02fe11ca06cc95f000e25ac3bf844308920364077896282030c6c4ad40ef92ce02cc09a896081b3110c22480d909f2050c4b040d992de01bc0258497000e25ac3bf8967087e112406c88f7125e24ac2cd896503ca063c03f895d0d1a082c3f987ed073225b402289630a16033a06cc96b0efe259c0598962819f19fc2ca8506816717cc489890880df001c4b580b300dd02e628c89f309dd02de2ff892f121102ce35e877f0292054420b84a312dd01be0258497000e25ac4b3843300de02cc41c896e8167001c4b5877f094625ba037c96d0efe06c402f87e10f460112025c00712d6259c21f84490a8615242a3896f05ca012c4b1405f8d7208340b98968809725743bf89670be6244c484892f12ca012c2668960809704944b04045822a257c4b1867f0be600f648984de807300ec0e1402780060712012c10d021e0a72003c1cb12ce122c2488433088611242238039016e00941f383e5000e19042a4854712b6070401389670a92072c2a3854312ba1904099402792d218541b68027053625a2013c18d082e1c144b3851d0622258c2f9812105ce13e4484850902261464431896e800f00941f38497091612442218449000e00941f380b70072259c2218449088e009c01280b700720f9c245849108861124223895f12b600c41b681cb12ce258420780db12de15d4080856f019e15a405980b912c617cc17380450c2200f4234404592ba00ec0b38087026a178c1014027808a256c1b681cb0622258c173805f009601bc4af400792d2047c4b18003096a072c4b385f3004e049c4b0840f02b2049409a896f12ca1bd406d800712be256c2cd806f01b21844080869309aa12b44ae83790986020429480ef0b59009e0e5895f12ce17cc2cd806f03ca258426a840f1022257406d803b004d047e0e58967008a258c1888961023e13e4089895f12da01bc488804a831b25a44b68235084105c6371851c8243021c1888121013e0f02099c1cb03821bec4b0840f12de1b7c172841d0ba212e41e182f3077604bc09f8133010e02a44bd81c302e2258401d81ef02cd04f6488890880df259c33f856880bf25b4089820280970c444b3812109f2029c4af859b03ca06644b7892f0bc501162f9896280870814404803f8e16121a01ec0870331009e2ba8166804b02dc01c8497091612442198443087e1124223805f0e2a0fd44af82c5062219644af82c50622017c38a8967004a0a3c14685b90efe1fc430a87e0804b017c4af82c503be0c4419887150396259c01386410a9615242a3818703820c0c025803d0a86256c18881870a8e15242a58331118a1aec25f833d0cae063401f80d70066009402284ed0ca21fc40e983af0b7100f601e837d0a8e15244b782e5094500f64b385430a960eec1e18087008600f2025c1cb0382256c38a8017001e25b446286bb097e195c06b803309d613b43f885b9041e07ec14387370509009e4af82c50622) (ReplayFast.packedGroup 6 0xe6e0a3839a8817259c2da85f30a0d08566b48d5f081635c410a46878daa14922cbc2dd06c2165a0a0c6f7028108566c482148cbf0f0c1df83030d2d191e0f28196854b0b74152464592ce16d4283456b903e15aa2a6c63901b914d629f850682eb15340bf817484bf097c11145118352070a0bacd751aba361c6b88175044507360e681c4893b00b434c449b911a224c4be439b92de14440e043758eba07121b5c6470c8a16fc3ad81c4842b097c1ba849d06d60e6c10a4079852201e2205c96f1ad235c4205446388be118c4bd42538d0e197c12942d385a6126a21bc2d30a690ed616983b481a3197c06843ef8cbe1a1c21b41618cbe05821ecc68707b1002e343800b174a2eea1b5c3ef06d50e6e1f7839a8d4f0b4c65e46a58d0e2e8a351c68717411a861698cbe8a230f6c2cc85108d3f205427287408d3b25c422f847108b51a6e37285148d3300d4015445392e2116c4da84528b5b19142d6469783ae137a225c1d70895088e1f7837504451a3e48889628d13204425b4199814e06622bec4b712d10e1e09780af0385019e34885e50af90136033804d05d508761c3821c841b08344b444ff92e21dfc27f457587da32221f7c3ef12de373449c8dce87df0fbc4b24285979a0a120b6c57502da036a2b6c46712e20c0c2b68a2109ad06a632581a912c91a1e5cb853f1731188e4b28bbf1796188a342c97108ce0b54229468392e20b7423d865592e2195422846818e0a1c2c0e0467d92e20e7c33bc97108f60dda146c36d051919b61b6866c8ceb25b411a81728ce7126424ac495042d19c64b6823508ce0f0a337c09f015e0662150c235054119b601882a28cd70c4416782fc8cc72f4c0d28bd48cc311ec26642498492197e56680a3159d176e5d98bc70bb514fe29f89668cbb1fc4070852c8cb315a464a465788ce0e7c1d689b508b519564ec84348ca717bc2f881c08ca316ec27b464f84362f745f9434581460dbc1a2820a84c309840e842ab80920aac3a045a385e6017417d421b8b46086a10bc5a3042d08e62d1823883db168c0f645f9820212942fc89628c9309041104635874210041fc40b5816a010401546338b3225ba18bc9710efe0c5a30cc9710f12138a308c82b09850d5e23d835712c9101e20388410b1a0eea2f0cb850bc22e1a2e3c5c712c5182664e8767193d176e5ef8ba7091d069e0bd81a709e5101620285db12d112de3f886f50fd1102e6c18d850816355425b41d783ae258a303c9630a1617e426f45fd8cfa1a044be45f592da05cc20085e981520f0a2f1c1270791177e03984808bbb166427b45d78bd617f22e8c7090401173e203896d116e257a2e0c07f07060c922d2c9651252192429445a39802156c5ff41f183e22dd45be42d3996a32cc169878312d5166e46b896e8b23105c2e0457792da163c36284dd89ba287420845718ae215dc0e2436386ba01ba1aac35506c60d644bd400d836a003229fc5f512c514ee29d853f0381162e45689fb1145139e49984e68aab028c19087de84b30b4c3bf896a82eb360c12f416d82da05d4188425184b209445e98bd517962efc4dc8bbc8a8325b4488841084bb028c283424f92be071c01581c100661772113c25d0a81086e10d824e83e307c45c941f5844e15540fa8c868adf089c6414569844e320212dcd1104b5156e4af868912c50a762fa85b50cfe141a010c0210539035e4ad80f5036a035a107c279037e0e84107439d83661b7c1ce89f70a2906c63bf80b281730c0c05c405f8d7a017a09ac3030361023604681348ab31bcc2e8446d8802101c4af85b508d9155e2f989710bea17942d2446f88de259a2a5c5f10a16155a1cac2730ab507764188971103e20dc1ca896c801b00340ee44ad82a612b20e7c75d03461d9c0e7441d8f1a1072013c3d1004d14ae30c89608a43166c4b345198bde160c2d784f68a2f162c4b443a38efa0e8a244c1eb091114264ae807301d512f62f484bc8a031c4c38881c089b724b426d44ff9226135a27acd0f04b513be2c6883108a513ae4ad802f01ad130e2c384f6897f12b40e043a5874a0e9c0df44bd8a160a3a25ac38506a912b60a781470bce0c52250c50509d9028e051895a890f2574075899101d9095e12b854089032574075899301d111ce40f88d70ad511a667b81d18c6a342c0e844438b462592211c7a50f4e10420d3c1a703890df61d7820b0fe20df21f8c27f1406141a1f6cc9d1396327a12ac4a104a90ebe3c183ae87d302f41d7c2cf12d50e664b3827f0a0e0794501819486fb0b3c4b543798e020fc219cc97108a62744295431b8a92151c1ed430f8b7620d445143038846258a175c10f03850b364b28bbd098a2f1c5ee424992b62b8c12442c58fe225a214ec2ad0b9d0a6e3c3878b03810a3e3c5852109490a360178298850f0ffc2eb428597c612f45de8bc6846f0b3c23d8412841f0914166855e841b1dfc30341fb97a6186c5ea403f807e1f7a0efc3df07ae0c320ebc59112bd074e03d8428836b026c04e81be804f0f3c4b781c3112a009a0d8c913017105fe3198d60826f26fc17b41158a92151c0e040e792d608cc08f40cf81ca2684073408986de1fc417b404592ce15240444007800e20c44b74007800e072c24b89670866110c21f8447019e19042a185490a8e25740e0804501dd044e19e852e81df)) (q (ReplayFast.packedGroup 6 0x2d64b1867f0162031c133896912b625942f284150e2a02d44ae80470712031409987f102060e444ae838912ca179433f84e103ca1a2c34980c103c60204093896f0b4a0d0a062c95d09c21c840f2807b018102d62f285430d2219e2058c5b5082a02c44ae8047071202d4062810b12c607d42f289650e46256a0fac95d0712011c33f841509c209744ad81e5018201ec39086f0818b04cc062822b03ed02d64b685b50162258c05a85e512ca1c8c4ad40b58162257402389630cfe141c12e820912ca25bc1df81f4816316d42a180b1092e258c33f87190bde17c405a42a9916622ba03ec96508f601f41548399024603540e140c986f202f432e855d0b2502d64088681017902c64b18133016216341cf896d1242163c45b8410816302c44b18133016a10544b1813312de13741ac853f0be6155c19c80c905c60ec439083f886b3150c33f8644816b02d44b783590296050c1ff82910aad0ffe4ae8389008e16d433f84e103ca0ffc03d80c112b50ffe0a58133082a1c8431a80c503ed0d66099841507f210144e089690fe2256c380872312ca12b435a41f792d21fc439940b592c613744b740b192c604cc058858d073e25b4490858f116e1042058c37f05ba258c09984150162258c33f82dd0aae150c32240b192ba011c369896f03ee0b742ab867f0c8a050c4ae80470b6a0dfc3ea84e112b607942cb80b1016907de20683f9080a0ffc4e083b112b61c8c25a80a112ca0d6425681f70d6e1a7422d847701fd1b4e4b1896f09bb25b445b89210b1e137225ec5470979152e40685430e3202f42f78500852b0a542a546b583ee1b4c35a872e8e43052c390473392d20ac437a875702051cc604f80ad065d040e08189688e3f049c0f144fb8cfe258a250c67f09c10dc64ae863912f607bc24040b592d2011c0998415070a02d4062872b13ca0dc205ac969037e1bfc45e814b094202d21b8c969082a1c7c1b88a1309f51cbe2a48547022a0384280851c8e47257402381ff0e451cae39589688e5b1a2c270472b85621bd43ab84fc8e531c2423941f792d228643c080e106f207da10ec47704391c9e33f86530a0d0be624482f90cc11bc64ae80950de11c963f883790d9d042e07e810b0561177e4ae80f30bbd1c8e4ae8389064d18d611586350e43050c0df471f808e0e143ab82b08e3b17cc33f8718891b2e9c5d8848d12c5135e41c8558899f135c51084ce8a13257407985088e372574050895d03fe01fc1c185448e33141c4f684e08e2f2f7411c470f8b1a228a386ccab086d12ee25d8c748d931b24451470384ee0912380c9690dea1cdc27e44078116101a1b5c75906d51be613785968d5b150c35646f785ca02da169c3cd05a51bce29f85f308a107b611c81ec87ab150c1ea4025871a009225ac0a109691bae2b78c9480c7061403146e3921e1a82012c47b00491b364b2847b03061b322b8c5e50b5a1162246c48d0ae11af62f285ad0c391a6e4b7892d0d350b4e1ec848f05a50b36166821a8a07143428d85028d4f058423a460999561a8a24cc69f0d4e182424c81fb09291a8641080b68b43202425b41f58746045200ac07f090d004e49a85a0801b004c00a800c83db07b40fa44378d4210da352c6a119a51a8e3508cd083e307c4352423997f208e2330cb910d4511fe4b7893908fe2592082c8110209195e3758970816302c44ae414191ae05022e6c66112c90a3614689688973195c4b84021803e00820a8c15102a612e21cec39d12dd079e2ad81e6877f20941df408f8df21732046c08f011917ee2fd88250b320e0208bc1d7022d0e1e0428386842f1b8c10b43b9877225b2306c7f10c1903fe4ae86390d7a25ea002cb0b1612001407f449b893635fa378c2ad03f10fbe1f782168ddf259423d81948d971b2c6be46ed8e12228a0cbc18f00ae065a2b8c5710bb51bae233828b08a51ba640485b08d331b9434c46e788ce0ce2356c80d0d591b8e5d383ee8dc31fc437f87e88db7207c4b646a799521a9a36cc1e509c11b5e2a385008ae315c45ee46d58fda20143f4465592e20b7432a4209841225722b8c4c5177d001600285708c9b033c4ae4327864e25722f3cbd317aa14460d28510898725c416e8683012315940c28090819f01fc0ff80ce877f179c26143b9877e27641dc4375993a327c3048374804f225c01343ed8d4e0fb4326454d8a9a2572369c7f10dfe1f82368cbf7047118ee159863a8d3f329c353420983fe082214cc7f1022a082a037c69f00de0a6206ac057010a0352367c38d06961fa22e4c6f70b911b3609284cc8d971b1c6bf432588560c94108c33d04211b2620388a68ce70f6424742d38ce60b4a1cbc3971211086e5f9821a89a701fc2694245848a0882058c0b100f60392363c3cf07a2070a2e4c81f11ae1722360c1150ba11afe2a188110d59130e2cc84c28a7701d42434395808202741ca415b8a760704272815a828320c42da81408d7b07bc0fc407980f206fa35bc9130bad0c9e03f80ce820b25741c6880901d60ab40268105064d1ad644f831b0fc11ace08a87e08d63202438487e88d5f19fc4b146ad8fe21bfc3f546ab923e246c4be454b8382147e28f854a816720c449680b28d531ae40b8469f92d20d8414c40c1819e257205fc0c1017e0a6234cc4190d3d120e4b1892109051a5e5e981a917a9) (q (ReplayFast.packedGroup 6 0x93e4888417121101ee03a807b049d0ad62f9867f0909003603d800c856301ec21442a7889209f419a824e84fb01ec006427b8b461082127c007037d0916488878906d1090e4ae896500fe07fc09c8544841b1c54136820c804306a40104223943e229209bc96b026e0bd20fac01f003201d4188832a834f202438486e50e8105be0b7896081330cd403a80f30131067e11a82fc82b710640ad419d9b0e124c111417b8be212920bbc95d01e614ea0b5c49b1af905a602081be81a3257457a85f701a1057e36f857e818f2e145c3896102ee031a09cc96502461332096c9710bfe190a087c093014a0cba06fc07f085503564b88789085903264b8892d0c310316188811e80fb082c3f480798e0a0452029c05304ce258c13d896912b61c543f8807d0a5a1c8c4b287e10cfe0b142f280790d721cec08140b592261bda058c5c50b8613b203ec05304f6099c4b4896312b619fc3be87810b2a01f402987810efa16544b1867f0bca01e41f8407d92ca1c8c2a1827f0e4e051c06440798a8601f42a1895d008e151c0518595022a02d40e5807880fb0e244ae407980f609e2029c05312e2258c4b7877f021501be37a860c80a7256c029806f12c61794391896480df01e4029853f077e0e7c058841500fa1e0c2a182dd12c619fc2f285ef0be225940628969056e10042da84b307f2140415a82b905661244245843d00de09fc01781e5052204940ce40c58fe20de4296407d80a614fc1df839f0162258c33f85e50bde17c408789650a86155c24b848b00fa0de432e85b301bd01f64b482b7080216d4259854b04fe0ad415c82b303ca11ec0ce812304fa01dc06a819480f3050c0a5829100a604b4062896901620efc20084b305660ae421281430296014c29f839f0a86258c33f85e504fe079403c8053084a258c2f8807d077e014c4b1839f092e155a03ec67f0a9501e603e8078825b258c2f2872312c9043e2f28965092211e437940c58286052c148842500a60efc06280df12c61794391896481bf0e7c2a1827f12c617bc2f880c9092e155a062c67f12c5014e4ad89630cfe014c051864480a716d4062805312c619fc0d38139077e0e7c0588415025a031402989630cfe07d40d3895d008e22f406f81a70712257206fc0b5033e037c0878426825b25a420084b307f20acc15c842f008a141c27085f50a8e07940e182430bbe00044b2831512dd043e04081fd0fe2011c20a837d06260ac415983910d72045412781cb05210316029814b02860a42029c9630cfe014c051864480a7043c4b480b1077e100425982b9056610541cf85b5056e258c33f81a712ba011c09c8053021e25a405883bf080212cc1cf85b5056e258c33f81a7027213840f280c5056a0ae4159840112ba011c1cf8415071e0a9c1108721025a17d4231816b02f6057a029c3f90922122c27081e500a6091412182ad04420a9c0cf4053856a2574023845f08c60dc431c805304fa0b6c0b581690771014e02984c70431090e4ae8395008e10541228173025a12c40df417b813e024c1dc412d92ba0ab40e180710901043e4b1867f03ea043c051804502f5043e4b1867f03ea069c4ae804702720efc0588415081a043c20689630cfe069c1df839f01621094062410f8b6a02d40cf812d01ee03e406f841b084e090c158810f057a0cb423b8462825b2574023839f082a02d40cf80f701f2037c12282ad06aa090c158810f025a0cb41e1847108ee0a1a213c95d008e1054378441b8eea1682122c2db077a02940b4c09302d103164ae8047048a0312206c1a7071225721c2c5e9077505ee28385af01c205ea1aac7750b410b6e056809f02d1087617285dc83eb069c4ae80470b6a0e1405089630cfe067c0fa81a712ba0efc2da838512c619fc1cf804701620b6c06241f5816a037c16e83bf073e125c20a83f9080225a4206895d01ee02841c2821d06aa25bc0a0869c836f162435e41a78b6a258c33f8718833f257402386d903f104e62da813882f71fc41054139877e02c420a89630cfe138438c850712ba256c023817b08b6069c20a89630cfe067c38c895d008e13840bd845b092e141c2a38045084e04e20d3c969080212cc30882b3022a00040fa41398a8e0e040708139022905ee4b1867f0a0e151c022817b0b0225ba0bdc19f07be258c33f871912b60efc1cf80b102f625a425982b30286052c148824503e905ee4b1867f1242163c36288c510b205ec2ae419f92b6258c2c78415077e0e7c45b867f09e2248425a81a712c6106c0228547084e22dc4b1858f0cfe05ec4908189033e071436184dd10b1069e1fc840112d21b143f884d90dfe13f42b5817b036e069c28686bd0e4625922b5c859084e142c241455d831213762b9896e896b258c33f85430c8904e63f8837902721cfc3f4445b83ca1c7a1ffc09d00550ff64628968877f25bc394896c80cf150c03342db85b61c0a1d8c77f0dc50ade1fe82b70965012e3d387a500950e6609181c28723011c1c4872a86b3142c24142c58e2a099c16287e8833f258c2c484f3033e11621a1c5890ae10ce62cc8518862f25c42f98316841325b4462857683ef10642b540b1816225c44b7877f12c6042e4b885f31226133a063c16f038502d636c80e4816316d4058826704f6258c4b4895b0cfe02d439185430e3217bc2f880c904fd) (ReplayFast.packedGroup 6 0x1c020852b0626027c15640ab89520bca052c7f10415025e05780ab012e0af41e0409392da0f7c196872080c304cc02f811e801b256c4b3800d0132258c2f981a9122211aa006c00712ce257c03085af005e25a4462896112b60c5422384330892125c05289631222003406980d7012607fc4b286a112dd024e049891101b6045435d841d10b2218c4b740db922213541c6832712ca1a844b740d792ce150c26a85610a41034e2d785b3008206fc0008371022a0a6425482f2817700040208180814b17cc4b1406192ce01842f9896280c313844b38507005e25a418a843f0892257c46284f109b201842a381150b22029409389610c5a1332052c63312c901864b786fb02bd00d61b182f2805b00b401a83df07ba0ffa017c95f087e11244b380a511d623dc026802f01a6258402dc96500fe110a026c10103e6137a017c44912b6029400688f711d60db44af84470866259c24889db12c619fc23581a90c96001c4b282af034a06ac0d080610c0e02ec17e802f000208842ca810700b6141a017c95b06da06d40df802f009a13aa05dc95b045208bc0da81c3055a02ea017c2af12b60db40da81bf09d600bc07c82ad080608bc15140d3925e25ba052c433009619d418a896712c6024e2f9813c80c3256c1b682f30452018202dc6150385012e4ad895f089210cc223804b01b6029402d809312c6043c05381c3055a001c0da8117023607a4245827d12c206fc3908041005a034c26381e6814f0474198811e80c3018c17b82f3037e04340e1802d01ad016e24b8433088e257c18a80db014a029c08c808500ae018402d82f7026e25a41b789610416028c24386ff068104664ad806d0131043e06d81190256259c087895b01460f5c1f283e7014a024c4b1895f01b6012c2238433087e11244ed800701fa04a40e1849d04fa06fa095c95b00da0c54223843306e60cd417b41298be6047408f812f078609144b7411d826608bc11983690a8103f613e80fc8233043c4ad80a307ca0f9c224843f0866111c02580db014a024c1c6880903ea09f400380fd837e127418881c301fa047a087c3e7014a024c4af896712c617cc06d804b062a111c219843f092e122c248852103ca258420a896f04160dbc087838d101207d40038117023a0464126812b064a01fc03d89650252010405b8167122205b44b6852f0b3a0842087c497062a259c4b1895f0cfe2584105836f12de0fcc05280db0096111c21984d5007e25a40e4895b072a06fc00385a300da08d417382f712da1a840d740a792ce258c33f85f30a861912052c95f12ce258c33f895d0a8617cc322409392be259c4b1867f0be610fc2248093014e06f421f89db012602a44af89630892029c4b385f312c225bc00f8007014a19fc022804b062a10cc0c980b7067224440b483df07ae043a0b4c3c3026605a44b0872104fa256a0b4c2b7058a07240b441bd92ba150c29083eb0c8d05a60b4823e837725b411a85f4835f10fc2248007010e02140c940db92ce036c2f9896281b7012c4ad80db035e00f44b38315092e04844ae870502a6257c3d487ad00fa0cec28e8735054e040c1ca89608373040401ec03d12c506be4b381f312bd06064b38315092e04844ae870502a606bc36e82a681b7257c06d8521062a259c24b81810a0e19fc4b141818cca082c3d487a709bd036e4af843f0892259c2a18547022a25742ca84f7024e258c33f81b109c218ac0f2896500fe063a025c95f12ce000402580db12ce17cc4b140db8a42151c2ca84e10cfe258a025c1e501b6000418a843f0892259c24b837d0096276c24b896708660c5406d895f030206e44b38449087e0c5406d837d03ca00042a181150cce19a44ae84f71212049c315896500fe063a0dcc20d04160dbc3f889690802256c31e80310f520efc1c8404b92da012c2a485430a8e199c334895d0b222424093862b031e01fc4b2404b92ce257c10587ed0f52108c02581b9071e24240de81bb0bfa137a1dfc2b512c50e464b485f5031a01b4335437d9226258a0c0c22d083e0dc206dc37d01b608b44b6891112c5036e4b0837d11e2000418a895f088e10cc21f844912ce125c245849113b6036c1be88f10002257c2238433087e11244b380a30a86151c08a895b12ba165427b8127030213dc18a8447087e112424b83be83030bcc08081f309c2148c30f84cc81b71484105836f05f60bcc2d1810103e6141c2ca84a5004f020408081e511e223ac347852312da18840c089650886115c0d0896f07a6009c32f83fb01b50df64af896706fa19fc4b1437d92c2257c1b88001062a111c219843f0892259c4ad837d12120e442a18547022a25742ca84f709c2049c31584cc8723259c1f985070b660e4425482f2877f0db44b4836f06e60d1c1c6863304850c1e18384868723040426f438f8be6258a1bec5f312c50dc6099822d045210441b4c3fd12d90cb611683ba862b25844b3895f0f1a1e3c2ca88ef11fa23e421f844912c6011433f871d064213844ae85830a3211ac093861f09990c4e4ae81b5037e010406e42bd87ae0cba153c447087e259c15e82a701de045216dc0490e810b162a48547056d0af603d8447086610fc224849704fa0a9c0df832b000e0e3403687e3017a0dbc17b42b785ca070419084a281fb03f4297407180e6063a032c07100c9))))) (q (q (q (ReplayFast.packedGroup 6 0x62c0eb809312da259c0f9895b00da258c02280890056000411681150382047c1de83bb0bf204bc1eb80810e6200e40604097812e25b401a8966812f06fc020880903ea256c27d81b50112034c06e8233055a025c1eb83c1013e14ac08181f8812f259c27d8089010500ae049896d037e06d402081f9018600ac1ee83e5077608cc04140898316259c0f283e109c21f443ec8115036602c2030c31512ce125c26a85490a8e018400882e512dd01864af858f12c500de18a895f092e0e3401b84b712d6018441f803680c3009c2c28010806f259c24b8315071a135408a8037107225ba01bc49712ce0c541c684d50a8e1c944b5802d804e257c008858f12c50046013895f0022160c4b14011862a125c4b3802f12d2256c219802703ae25b401b8447087e00d40df809700c20cd424b89670866111c18a802f12d200dc4b68035037e276c01381d70126004437a895b040a02ec08a401192ce256c04e80110be6258a008c315092e259c017896912b6009c0eb8447086610fc4ed801101120eec1de80d307ae00b4398829900be0c44077406180c203ba04bc1c712ce10cc01b8315092e00bc4b4895b088e045414c8365011202aa01ac6f512b600041168115053200d2044c02f12d2125c37a8037062a111c219843f12ce04cc044896d046604cc0208011062a125c4b3802f12d2256c01b802703ae257c219848b0922276c0b680970266128c4b74097822a082c1f080af03be0f02044c08901de1aca01bc02f12d2009c0eb831512be111c219843f12ce125c4ed810112b601a40368963056a001c2f98583008a1bd40538037071a13542aa81150002258404980bb015a034a01bc96113b610cc01381d712be259c0178969092e04044ad806912c60ad404985f3008a160c0368007062a111c21f80db07ca00dc08083d7077625bc09982ed058a0adc04b832a81b7276c219802703ae257c4b3802f12d2125c080895b00d2258c15a8093062a17cc06b896d0b0601b40038447087e036c1ee83bb026608cc176822d01de020c08a83e081b7276c219802703ae257c4b3802f12d2125c080895b00d2258c15a8093087e111c18a8583014e17cc06b806d000e07cc224803712da259c20580a3022a090c00080fd12de1cc4162823b016d034e0038447086610fc22489db07760ef41ee83d70e6203f205dc961006e1b741ee81510775029e177829900be03ba04bc08102f5020e0da81bf00821bc201bc6f5040a0d54051811500021b740df8151006e0eec1de811f07ae1cc431b402f804e075c4af84330cea163c4b1402792be259c2da896712be00344ae871d12c500364b0896712be00344ad89630be601344758101056a01b4003806900960c542238433087e1124245849113b600bc4b381f312c617cc0dc8045009a040415a896d00da028c0da83f30a42000411681c1023e009c2fc402f805e024c4b6859b07ca0f5c1dd83c105da08b40df849d0d8e1a6c0898514805f00bc4b484970dea276c219804b12b60034034896712c6257c08082b5012607cc2f98523062a035c026896d00da001c21f848b0922029c04b808313b610cc025896712b600344b1895f02020ad40348093012e00bc4b486f503e617cc291843f08920e340698049008e038c22182df0175034e0178969062a125c1c684d50dea276c219804b12b60034034896712c6257c08082b5012617cc026896d03e6111c24880db012a04540f780d30dbe25ba069c51d02a2018411d83bb026204fc14340838e620ef41e0823b05da08b420283fb058e0c740df86390082036c04140a793b6125c21f8433088e257c18a895b001a259c0f989630be606e4053804b00d2040415a80930a4600bc4b480d700da001c15681c3000600ec06d8083071a135408a8001037e00b405683ba81770ba44b740ad82660bb4077408383f2020c1f08965022a04ec2d6400d805e25a44ad831512be111c21f844912ce125c4b089630be6035c06980a30dea00340d887f106aa1b3c121892f12dd00360178969092e1bd44b3843312be012c4ad84fb001a25b405683fb07ae0f7c06980a3062a258c2f980d712c2111c245849113b603fc24b8433088e257c18a80ad07ae258c4b385f312b6029c01789690dea10141ef80d30a8e028c06b844909f600344b68961045a02ec099896712be264406d82c512dd02ee087803b008202ec2ca811509e6072c27b81bf024e0194083832e821f0f5c1ef80a30866258418a844709161244378830d068205b417b40ff877a047c179813f06ce0d0407f803b02da0c4404f832e820f05bc0e140bb862a02ec0a840db92ce16bc27b845b09c102b6219896712be012c27d800d13b60eec09980d3020e00bc4b484470866036c04480d30fa21fc41b789670892257c02584fb001a25b44ed83bb04660f0405189630be6258421f85af09ee138409381e5015a00ec1c38193067225ba056c52b015a15e409581c2820f0b144b74103815a0ab206dc967089210cc4af804b12b613ec00689db077604cc24b80d30a8e028c18a802f12d2258c2f980d712c2111c21f86f5068e1b3c3f481030e6a090c28e8595022a17744b740d392c6257c4b385f309f616d428340af862a125c26a838d12be035c2238433011228444af896107c20c54223843f0892122c2488497040a07d4153827d02da) (ReplayFast.packedGroup 6 0x1be3ba806e815b1ddc35440ab8ef202ca04dc97107661142020c04112cd00be16c802e80cb026c032409980da0262054c3f112cd029e38c896681231dec28f401f89b625c200cc01d0032031a00bc023003e031a004c96f12ce0d3c00b80090d0625b438a847312bd005e053895f004a25ba004c0a712c20d241a7834d06a21c5400b81c704e225a4052896f12ce235c004858d0b16257a004c9630b9225b40048971004a257a00bc0a712c20d241a7834d06a21c540488001002e09dc065826b019a25a405580ad014e02ac38a80a90b16257a056c97108f6259c05688110a8625bc2e4830f12da195c4b586bf0f0203840ec84e5015d0296269895c8013235c18780b112d6150c408853f08f611bc23381dd08a6167c4568321001222e41ea87ef014902c607086be815f132c2d340ad8156257403f81ff0b82039402481a712dd02ae46b896e802b00544ae40a9906225ba048c0a7069e0d34048895f004a25ba048c09112e1029e4b3826f12d20a0c140834f069a0d4405389710aca130c2a983ab12e211ec21a896301520c0c4b7820912bd02a64b582d112b5029e4af826f12de05044b440a5894e0e5a04fc40103b502764b3867f0aae141a04bc9670b6a1c9a049c72712cd023626789708113259c041c5950e4d02062f9891109d101ee4b5835d00d20bca038c8d70d3101863ba86ac80bb00c414b402590620092014c1650052078a025c543102202f2021c8d706361bb2020c27f13fe08f201fc223114d00de45b895e806b259c2f980450e4d00be0348062805b25a420082a0805716d42e9402786b2258a012c8d70e12162a010c8c90bb1004619e86e5065100364ae80f906f603aa003c95f12ce001c4ae854312c619fc205400792c2125c224843f088e257c18a800d12d6001c4b38969014a028c1aa868912b612dc1c682430a8e15244b784d7022a0b9419c8962800f00344b5895f000e10cc017800d12d6125c003801112b60e54223843f00f6008438480bc80430e34404832a800f009c080849712ce00344b5895f0146256c00380210a8e150c2a48395062a111c219844902ee00941c681cb00fa1e8c15b896e800f0084013800d12d6257c22384330892001c4b3895b02020e54012c5ff0a8e028c2a481d3037e000408a859512de0ec4016821c8043125c4b3802702020044006896b13b6257c4ad8395062a111c219843f089225940318035037e000401281150056259c4af8115039600841e48127099900864ad896500c60abc1ca81bf03ae07fc4b38543014625b4200822b078608842fa8109055a08642ad896308b200840e1803b01b900ae01583c9024e133201ac96503fe10fc2248007024a01c2013c00d12d6257c2198037004d009630286030bfe0454021803f004a2592013c95f12ce0efc4b3800d12d6257c0138433009625bc4ad8011088e00d409a8962806b00344b5895f008204cc013843f0892259c4b181e10cfe01140d484df0b060adc16281fd0a42020401a404b82e6075c01ec9630cfe00f2020c13312ce257c4ad8395004e00442238007037e07244b7804112b604d44b1404192c619fc02284df0b060ada008c96712be256c1ca84330022040402e800700820044080800d12d6257c21980368083009c0df81c912c60ad433f8319008a075c2c1817302660adc4b740378002259c4b1802f0be619fc08a8583007900464af801112ce258c33f840a806b1884221402f8002259c4b185f30cfe011448983f30382142c3038483005b075c015c96d045605ca013c9670be6258a008c967002217cc4b14011801a25ac008891312c500462248447062a276c4af89670146074c4ad8395087e00444b385470a92021402c84430dee25ba008c007037e0abc2a38543014615240138001022a08ac008896d0bc61332013c22105fe0c244b786f704850046000822b022a25b4319882f070100360138007001a25a44ad836d005e10cc4ed802b03920abc008896d104225ba015c00d12d200bc015800d12d200bc47d895f008a258a015c2e512dd009e4ad806d001a25a41b6802f088e10cc19a819f12da20844b7401192d210040c6882112dd00364ad800d089209f2006c31512be111c21f8967092e0034003895b01e600ac2a480a30a86151c016896312ce001c4af895b002217cc33f802703ae012c476846b03520262013c9670a8e152418a844913b604444b2896f05ca1bdc3078026805b258c2f9867f005a075c02588ed09bd00b64b385f3000e050c18a844913b6044427c896512de049c04682e50dee009c0d8860b0a520204243838d025500ae26a838d101207d2008c06d12b5003618a8967092e0034052802d0a8e1524172896e801b256c24b8491091610cc22383150022003447688fb005625b44b3895f009a035c37a8037081e25bc41c883b006a04540df81b507c20d8c02082f70666153201bc4970dea276c4b38433088e257c18a80370022003447d80d711da0134015806112da16d447d831512be111c219896701120bcc2ce822d0106079427d84e081130d8c2a4854705ca25ba030c96d07be0fd439080930abe08b417a82f3078601842c680d880c302a41568345060d00ae410896e8023257c008858f12c5004603081d7006e0c544af8447086610fc4b3849713b625b40088675012623ec0c580d7012e)) (q (ReplayFast.packedGroup 6 0x2eda097c253091d04ae1298bb2823f09240f5411382c2122200fc01f12e103fe07f8966807b20cc01e40f7835619f2076c16912e10206040897081cf244c09540cf8c7625a202dc05b12cd02be0578966819b25c423d818505c60592059c16512e102b637e80ac80172b8c12481eb03e22d9417c800b019a257457a85f704a602cc24681ec819b09240f581f116ca0be45db800b12be2dd423a80cd00ce257a066c965177e188c0f685db07b200645ee8bc7174e2ec2065c6f50fe203841ea40b9892e1be205bc383019d02d60b081ea81672edc5d98284816325945de84c502bd006634b80190bc204fa052c5e5029e16bc2c180b280fb08c4259400b80162edc128407180e2106446b83db1145017e6448c91035d016e33f840a807b1c1c0b840378a8e04542808170805f099c3908136805725b44b4896b046a0b5413d40238e2a098c0158968800f001c2a1895c802300444b54007800e1c2441888d70b16257a003c00712b5004619880e6800f001c4b4814112bd001e4b1895f12c20e54011896b0a8e1524172854306da0b3c00380110bfe00f40518339022a190400080b7049e0c0c05c82e712da167433a806905da0e7c20081bf070a022c06282ad08ba00ec180830b01d9008e00889631226008c0be85d6804700444b18549016900464b0803d0a8e1524172805f007a016c2a4854705ca008c01b896508f61334093812f00fe04e40ff854312b60b3c01780cb062606fc4b68187072a0c444b48011083a04541e4895e80bf25ac0d88962806f259423d84cd024e1524003800105c20ea408a836508ba0c0c484877f12d6032c4b689630b0e1942011c96500b6017c01e85490a8e0b944b181b1089e10ec226895b0a86028c46b870903b222bc03e840512d601fc011803712da08b408f838506220ab403c407d80b625944ad8563072a25a40a0895e80f300ec1db405f830a060c227843b089a256c2a4854705ca150c0a980010f1a02942b1405b804a257a01ec95b019a045401e80f7028e150c051807900be016c4b4405f925e259447a8a210162044a02dc92d125e11fc02d88f5125e25944ae805f00fa04bc4b0407d800e25740ce82910372258202fc92f125a11fc121896080b725ac167824312c100f60a380cd0a86257447a88f7071a0e0c08a82c500fa016c167843912d6017c3d181d7007a257a02dc54312ba0e0c066838911ea01e41c6807d022a1b7c07b8963125e259447b88eb144224ac493847f0146016c497812f12c1016e098802f056225ac08086870fe6258402d815112c611940f0895e82a31d2c4698189058504c62a1895d070623d406680790682045400080f7028e24bc4b2847f014606fc4b081ff02720c4c1ca81b9030e25a40988150831319ec32d852682a302c44b640f7925e25940c28183089e10ec2268147019a150c47a8a21022a00042b18961014b0454000895d00fe028c0ff8313014a0e54006818701ee0e0c1c5896900f21b7c0dc80b102a225ac062811f12da0e141998286828f00944af41138ab225b40d5896a819b028c2a1895d12be16ec0c48113089e258c510892f0a3203344b0411391ea23dc47589610e1224b449789650e4625740ff807f144224ac493847f12c6160c28c867f028e049c43788730322044c32d871b0a8a0e343f4874b0fe60b0c3ad84648313053c49788f711d624ac4b185830cfe137c0c4814709c2084c0d68513051214c20dcc95d014a0e541c6857c81e3259403f81ff0272060415680f1038506ce4ae8383048502be2da80ae818b25ac16780c4800b12541f785c70009056e2f2867b02b505260a48740835f0fb434f41ab800e08da0d4c3af04b225c20d2c81f08c102d63bf80b4833f25c418b8a2109fd04760bf811c81e300ec078419d8012165a0b2c43513b609a2009c5bf02ca004a0ccc92f0bd620c4256847c83170e3440880c0827704ec4b2418192ca01dc02b819482f7134429985751929008e4b58225004504361208649021a14ba0bbc24908e905ce29f850e80eb03cc03a80f08047008c00e80c512d505be07084b682db09b41104169892e0a920b3c96904e60a320b2c6930b7d027e04f896882bf2f2c5f0405780ae0214195415b8d1619e207cc5e101f1026e04d845112d61e0c25b414982f21d2a0a3c9630be611aa0a2c8d70dd9036e38480da800b198c002413f8cc613040fd413d8dce25c2084c8bd021104ee0918198826f100420a83f8803f0b9400f41358e12012a098c96b08ce180201ac78d0f1e259c2ca8034825f259409285cc825725ac18189110c7e16e2064c0c912dd0366648869f01b2327a001c697000504a638a826f0a7904766ba854f0339046e4b385430a41046605080a30fbd045e07082988227069422c4003898a07ec4b280030cc6070a087c5ad057e140c0e240ad906602b2084c6ff0205041e28d87bf0f6d024e4b385b50206150c38887130125040e2da803e81ff179425040fd92ce14fc35780a681f301540e680c681df20243ba86e081d700ec06e40e58b9e00fc45784010db5038e029895e802f005c1e640db9062235c451401f925a007c50084e281b31a7c24c875d1939035e4b385490b7a258c0a4895f0069034e0f28040819b049c2e640cb800e104a05dc1d902b502ce0a3821c80e3051403840b19046057a057c71d12cd) (ReplayFast.packedGroup 6 0x14fc022895d00fe07fc23d867f12b6116408181170b5e09740758511032202641cc404d82ba06ac0e482ff02020134326852300761804288817b0246211c42181910c4e18a41e9409b92de257c33f89650bca011403e404192de257c020872912d9010604d804101f225a44af800512e211ec063896b073e19fc37a85430fe220440e985570c89023e3f885430dea20440e9808f013a16bc065409b92de257c04d80f912b601044b88969000a0e7c025895f12de25a433f804500f9026e394896c8097257403f81ff12e211ec002853f0bca155c076809b0d9a0a442f6818a801f158c1488125001e066c0eb8078808303e44b4896f12be25c40028041023a125c2a186f5009625ac14e80f6823b1ca44b6404192de257c08e804112d625a400280f912e2257c33f896f01ee14fc022807c823b1ca44b6404181f2257403f81ff12e2001424b89690dea11ec4ad811d0a7e17bc2f2813902de1b341c6818b0bda00ec1488111008104764b4895f008a19fc03e896e8207257c4b88005092e011403f81ff0dea19fc4ad80f7023a01fc0ff86f50cfe0014312862f08b207f42c18102823b05cc27085470b5e040e0e0816f0002062c2f680bc81e3179407840f992de25942f2896912be19fc022807c81e31a4408d407d8dea19142a3807c81bf2bd45ba86a681b7125c37a804a81b311a40ba40c792e20b3c1e340bd8ac603da02fcc7f00be098203ec5b5117a07aa02ac6210a45010602b81c28013060c4ae400592de01544af80bd12b61c8c0ce80db00aa02f44ad872312be150c020868d0d2a07940848969001606746aa896d012622cc45d85cf18ea07bc4b885b501fa019c5df847b17d22dd46dd8d8f19b20dfc16e80090d0603e402b807d06a61b2c0e180f1018e179c08f8ba7027619bc57981370772044c0af823517621b444b58cc3178e053c220864f076a2d9429b8c7d01b200146728d69049633ec0d78227199a047206dc95f00aa1c8c06f896d0b6a150c33f80da81bf04d44b540bd92be25942f2867f03e101de66c80bc80af01dc02b8442817b0c1405e8ce4818b336429c853719ca0cdc66180d8817b05840d88168814f0b74167813512d501564af805512d204244b7405592be19fc0ab81ef017a25ac4b780c50b6a19fc05380fd0bde17c40a8805512da163433b40c592b6235c4b8896b0b6a11ec4ae81ff0e12069407288a312da1634233823506ee0e14062853f04ba03aa05ec0bd12da257c257881f12dd02f64ad896f12be16d40f7897103ea235c18f867f02ae11ec38481f102060514021840903e6076429f85f10bca20cc13f83db03ca071c05e82dd00120d841a9834b08aa06cc0c08303102202ec34a868d09ca0ba428285cb0a2e073c30985a8817b11ec09a80bd12ba0e3403f86cd027219340ca82910076015c06f81c283eb257c0fa896d0e5225ba0fac95f0cfe07bc4b8815708f625bc0fa895d026a195429f81f083eb235c2da867f0e1207c40a284090be217942ab83db0d9a071c148416f817a15240b740db8a6a036a0f9c5b5117600fa0f8c5b5008619120abc96f12ca17944af867f0b6a010c32241558cfe05540ab834283a3322437581d083df25bc012895e83db19ec39641d18c1212ec06c408192e224bc04041b78a7e028c32241778c421872002cae302ee256c3398004833b22dc049406f822a01ba04bc045012d05fe0aa8157036d02de05b895c828f14fc2f9868482572d9409540f992d2099415c819c808316d402040db8e12235c06d84090ced000e63a89691ad225bc5df8ba7027e31f40a3801719ca333467d8ce109ea33dc0bf81d11aea35742a885d51ae2085412f82551b06127c6be8d7f112a225c1e783d1000603e416941eb91ae0f6c45740f384de03ca0f4c5b5055104766708cf7023906ae11a84670b4505c64b5836d00d2072209fcbbf027e259200bcc75002d036663e814680ab235c0d54017802e036402a8672802f31d44b48c9101b21a7c00b8672813f139414a402b92da0e7c4b48401005500f63bb803c805709bc015402d92d625a411a81cd005a027c2d182ea82a3235c0fb414782a205c209fcba70b5604fa00ccbbf178e259438b814700322e9c339413f827e006432741e7974e2ec20f1c8d11166229a0efc3c512f50776288819083b3235c18741d383521faa0cbc691032d02064b88821010107364b5823508ce0bea0e4c96b046a119c17940f38e2a235c45140a181461912039c95d00e603cc074407992c617943258458803b0dbc1ae87e88037007400d895d055a028403c411d84b604720d3c2bb0a2d03262c680c882b3235c0d34111871a204440481590855037e09a86c1017a25741c680de805725a44b6896b08ce0d6c015400f801e158c08841bd892a006410b40e786da039a0dcc4970fbd05360a6896082cb1c340d88164833b0d840ce41718c1205c40d8c575192101f64b482b300f906b60eb858f12da119c33a40eb92ba03d407541ab8832162a09fcba712c6193c09f84c5177e19ca0cec0310a2d044e5b28112831304c43114185892e02f20c1c047040d05f61b585ac82f719c41c286368227044c3308b750d4d05c665686a282d332b43524165995a10da0b0ccab0d49054e2b7817a82a315bc64b414f8ad205ea0a3cbdf047104fe5ef821a826f07c45da413183e2))) (q (q (ReplayFast.packedGroup 6 0xde2848073071a0b6a019c8330122106440a89690176027c01981a70e9900d64ae80f500760372013c4bd0a01006e0f281968033166c3a54017808a020a007c00f12dd00562a4829b006d003e394895e801b049c4ae8395039625941ab85cd052203ac03f856308b20644136822b0c921442005c969046a059a002c389008e01d2001c00d000602bc4af400392be25bc394895f001a17cc4b7804b12da001401c840112b6002c6aa8af5001a044c4af85f3016a005c4ae81ff0bee1c8c6b4896f17d2336419b836d16ca037c0138db9033e003c66281e7177e06245d3813f0032054c0e883b519ca14dc67d82270036340c27a800304b200d412380a301d62b8c5ba86cb025e06f400a4003866e336400685f316ca037c4af8af5016a256c089896d000a00e4200896f004e003c0c4895d033e079c00c80170e4633145f4813f03a2339467d801b1a06002c0a983b50a6e35541138db906da0e54644808d0ada039c034806d0742010400183f70319012e4b5819f000e016a020c14112dd006e165801a804f0104006401b92da08d4200895d072a01fc00d80270ada12ac03d83a08083001c02d4039801a257c4b7814112d1009e3ee8034802f2594006896f12be17cc0228199001a25bc4af800700b5005602f8174801f029433f808112da24bc2f984ff008a25ac190836d046a04b4046857b06be16e42c683cb0a8e04042fc81d700aa1482006c96f001a25b4394895e801b25c4002839f001e003400a80a70aad0056006854312be19fc322400f801a00144b8895f01e22594007800512e2003424b8134801f25ac07b85b501f900360258971000a0e7c020896f12be19fc4ad895d072a003400b847b03fe01fc00a8027000a256c4b880410096005c00a895d00fe07fc1cf847b001a0e544af867f001e17944b7895f0cfe000404d400f801e1592013c6cd05220a4c2da81b70aae159429a80eb000209b4086831b022a160c3288459024e077200bc96f12be1ca4006804b008200142008971073e256c013804b18ea2fa457a80b5000a01044b8895b12ba02e44af896502262e9c5d882cd18fa3554005813101621b440a78d031b76038c64487090cb232440b280c504ae005c0aa8c7d0bca340c6b4896f0cfe336418184670992330c1ba869f00ee333427a8ce10b6a235c2568645063613840f6804501c222bc0f486930daa01e2013c96b059e0db411a813d08ce080c0b8827b01160aba00bc95b008200144b8895d0172257c4b2839f0e121794200896f0cfe01142da88d7095a191418d84e103da038408a88af09461a4c36a8133073a16dc44983c2801b0014020897112b625741ca804b073e25bc00b847b03fe01fc00a804d0d9a0a44013897112b60104002895d072a012c00b8015009a1b34148872300fe07fc23d839f12de003429f85ef0be204e43408057000209b40868115030a0e3401c405792ba04e44b883950d9a0a4420081bf036a019412180eb071a070c0c28231022a1b7c1fb88d709660b043a5400d92e2256c020800512ba0e540258017002a01343668291073e01fc0ff847b0916124405c840112be19fc02280890606117c2188139032a0034000826d021a08ac02b85af0b06097422c80eb0a21015e07081c1022a142c10581e106de015a006c29112ba01fc0ff81bf036a018c03280eb001a040403581c303c2075c11881a103be0ee2044c00512b625c44af867f0082012c4ae8017072a0e7c02686cd052201fc0ff847b080225bc06682af037e0434115816d0bea12cc19e82ad11ae1c24050810505560372013c3a3004e14fc2f785f102721a0408a8185071a044401c4027800a01044b8895b12ba257c4b783a30b1e0e54366829100fe07fc23d867f008a120c0138459011204042c081c10146018c1c080eb055e06fc093810d03b900e601c818a80af076c288401592ba0e54200839f12d60b3c1b68235017a07340e4826d0ace0bfc05f863d01860052026c95f002e17944b7867f0b6a235c256864501fe0c6c08a862d0c620cfa00bc971000a01044ad804b12de257c047895b0082002c0258c7517d22bd405a800512e2257405c895f12ca2dd4089813101621b440a785e5008a2ef468185f71ad225bc33f8dbb19b2014c6448ae30cb2034409582cd18fa05940628057198601346aa8257174e005c03b8ccd09ea33842da88d7095a1c2432280ff03da038436a831b0d2622bc0f48078811f25ac167872912e225ac1b68467046a10041cf83f704f501e645d844102d60362026c58f0099015e4af8005008225c44ad804b073e25bc0d68467009a0db4200867f00f202641fb818c809b1794022867f12420e8c2fd811501121484285817703f9012e4b88005009a015c23d80c712d6012c4b88005073e023c4af404b92e200141cf804d00ae25bc4af867f12b6012c03ec04500f9026e25681150c89015e4b2895f0bca25bc33f804500f90136002897112be026c02680db12d603dc2da80fc809b25c4002849712b6010404d86f508f625740ff807f072a01344b580570a7e17bc2f2813902de1b341c6818b052210ac01c405792be25bc33f804500f900e602b8038809b026c0028971073e256c020895d072a01fc0ff895f08f6100433f82cf06da08d40d6846701ee02f40b6853f000209b4086804d12be25c4002849701ee) (ReplayFast.packedGroup 5 0x20342a180210056003c4b6896b12e2002426a878b0f0e005c29f80f6801300140338964800b25c4007896d00420e7c4b584670cfe257400c8047000a25a41b68401046a19d40dd839504ce033c016818d055a0b6416b828b00da00bc043808b05e210f4042805900ae17940c9400580321c8c001880912ca000c2f28971001e25b44b5867f001200140f284e10a4201142d7854706f20a6c00e82cf048d00164b280090cfe00642f2895d01420012004c97112d60b3c4b285e50cfe00240f285b509c100264b280090bca19fc0508034801300844b8895d0032011c20a800f12da25ac2338011001e25ac4b6897108ce008400c895d008e000c011802112ca179433f814d04ba050c0a5800f12da00644b5820f00a20022011c0230165004604a80110385008e4ae83890646030200cc96b12e20b3c4b8896b000620244b786e5001e25b4010839f08ce008c4b4836d080208d40dd81cd00aa09ec0bd871500620a7c0d1801880470084011800f12da25ac4b7867d0a7e00fa011c97112d60b3c4ae8971001e25b4010839f12d6119c011803b12ca179401f896e807725a41b68401046a19d40e6817100aa09ec0bd83e5055e0fd401d8031010e0a7c02781628047000c404896f12e2003c4b6802112d6119c1d6870900b625a41b682350b46008a02dc96f12ca179401f402392da25ac23386750116008a01fc67f00f9008e4b6839f12d6119c1b68401046a07340b882af02f616c4164866c804325ac4b882cf001e25b44b5802112de04244b4836d0b6a25c400181cd00aa05c401f80230b9e024a010c5b50056003c4b6896b12e2000c4b7810912d20db4010805f00a900864b785b5005625c4001805f004225944b8896b12de04244b4836d0b6a003c4b68003039a1c8c01f40578b6a028402b80e8804725b44b4823506da119c011403f92da25a411a836d08ce1b9446b870910121d2c38780e5070a05ec0d1805c8043003c4b785b5005625c4001805f095a17944b6896b021225a411a836d0b6a119c0e481cd02e20404031805b007e008401140638bca16d433f86e511ae1c24404804b0d9205243a581f303ae05f4291405f8e12202402183e88047008c0bd803105720a5a011c969046a16341d383a500460a3202dc6d7051e1402015c96f12d625c4007896d0b6a016c1cf84970056051c45e86ff11ae22bc419831b012d016e2da896b05aa0d74007896d08ce04244b4823500aa05c402d896911ae1c24072870f0319016e38a834f01e6185c01f840709dd015e0f284e0806f177c01b402384f2008a02ac1ab12d5013633f817e80971a4c2734041873e032201cc15512c5)) (q (ReplayFast.packedGroup 4 0x1b943588179007a20cc29281070f421e8c02681c4801725bc0018965126e001425e86e511ae002c004800312de001c05c895c801725a4056839b001500260028009026a004c007896d000a000c004806112d209944af896f06c216d403087090dca235c0ec80330289004e4af85b5000a000c00480910e1225bc0ec8070801702b4037400980121c8c00540118e261c4425e84be801725944af896f0006001425680270cfe16d405488d70636162a004c95f0b6a000c00288090e12078c4b781f302b21b9446b8043009205241008009016e2592004c00500061dd440487090fd61fb42da895d01a6235c08c89370026012c0ad80dd05861aac10f80fb03aa00e41f1810e800b00144af400792e217cc06a4005800a000c007800912de1e244b5896d0be615b44b4823506da009406b80410802001c13a818d00da16e2004c005028225ba003c7890a8e001c00f4005801e25b44b58021000a00244b48401001600444b8839f08ce06ec11a836d0a8600ac33f80030032006c0d4878b0f0e00b40b88055039a165413683f507ca06fc0bd827f024a005a00dc96b12da0e7c233896903761004001880d0a8604a40dc8121005a06343858653088a10f4145811b024a006a00cc97112d625b416784b8802f0794014401180ce2592004c003000a) (q (ReplayFast.packedGroup 3 0x1c000895e800f042c4b74001800a000409a8001000625bc007896d00120e7c00280070a8602ac14e80ec800f019c4b2400192be00244ae80050026000c0778969072a1dd44b785d1063620243848119001607fc37288d7006e003c4b68007073e19fc029801102b2052402480010bde160c00685188003000c077896912da174418d846d0eea1ac446b86e50e1225740ff80070d820054000852502661e843d1856308f601fc377818f076e186c093818707261b1c22583b8802700240058003000a25bc4af805302b2012405b400b801200144b789650016257c008c003126e1dd40298011095a1ba40ac86c11012) (ReplayFast.packedGroup 0 0x4b1895b12c2259c00280030eea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080008008000000040001000000000000040008000000410100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080008008000000040001000000000000040008000000410100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080008008000000040001000000000000040008000000410100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 52, 58, 87, 102, 156, 174, 207, 219, 235, 250] 0x400080008008000000040001000000000000040008000000410100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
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
    exact (j3.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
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
    exact (j6.mp hpred)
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
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j8.mp hpred)
