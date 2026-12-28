import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0xf21dc3a869) (leaf 0x145e84286))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1288a0)) (leaf 0x2023045f841))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xb7d68236)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x110619268)) (leaf 0x1ca38c51863)))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1a62cc4a893) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xc214426849) (leaf 0x12e8ac)) (leaf 0x1ba3646a8d3))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0xd159b244)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x128e4a276)) (leaf 0x1e23bc748d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x64048)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x14a864))) (.fork (.fork (leaf 0xca13424845) (leaf 0xf0dda256)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xc357f2fc)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x138840)) (leaf 0x1f23a4648a9)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1722dc548a7)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x105e04262)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x12589a)) (leaf 0x1f23045c899)) (.fork (.fork (leaf 0x1e21c437831) (leaf 0x13365f27c)) (leaf 0x1f23a46c879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 2 2 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 27 4 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 34 4 (by decide))⟩,(up h 120 [119, 116, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(filled h 35 (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(prev h 5 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 24 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨⟨(up h 56 [55, 24, 120] (by decide)),(inc h 37 4 (by decide))⟩,(up h 124 [116, 108, 60] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xeadce252)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xbd5732e4)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x115623444)) (leaf 0x1ee39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1aa2d44e895) (leaf 0x2b3))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xfedf625e)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xd5da4246)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0x12d6534a4)) (leaf 0x1f23dc5b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x11e21c07807)) (.fork (leaf 0x19226444885) (leaf 0x14e86c))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xf55e33c4)) (leaf 0x1e2384688cf))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xca58d240)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x12263d272)) (leaf 0x1fa3b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xb255d2b8)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x133836)) (leaf 0x1fe37c6b85f))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xdf5b724c)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x13a66d280)) (leaf 0x1fe3ec758bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 3 6 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(prev h 28 7 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 22 4 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(inc h 10 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(prev h 35 6 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(prev h 19 6 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 32 5 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(prev h 0 5 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 39 4 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03404805) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x1458da))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0xe7dc8250)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x11c888)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x11361f43c)) (leaf 0x1ca38c628a5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x16a2cc1a833)) (.fork (leaf 0x16a2744a893) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xe214424811) (leaf 0xfc5f125c)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x123896)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0xfa1c43682d) (leaf 0x13c848)) (leaf 0x1f23d4728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x790da1ac35061092)) (.fork (leaf 0x3105209411821441004) (leaf 0x14c868))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xf35df258)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0xc6d8630a)) (leaf 0x1762ac4582b)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11f637270)) (leaf 0x1de3ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x2023f47c8f5)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0xf21842c849) (leaf 0x10960b264)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xdcdb224a)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13f84e)) (leaf 0x1fe3f47d8eb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 34] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 15 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 28 3 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(cycle h [25, 26, 89, 90] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(inc h 21 6 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 54 [56, 62, 22] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 19 2 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(prev h 6 4 (by decide))⟩,(up h 85 [93, 69, 21] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 31 6 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 25 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x2023e4708c1)) (.fork (leaf 0xfe1ec3783f) (leaf 0x1488e0))) (.fork (.fork (leaf 0x18210418821) (leaf 0xeddd4254)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0xc057923a)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x13783e)) (leaf 0x1e23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x15229444885)) (leaf 0x1b22844c819)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x102dfe260)) (leaf 0x1ba36c698cb))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xd85a9350)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0xfe1c43784f) (leaf 0x13065927a)) (leaf 0x1f23dc74879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x19e23c2780f)) (.fork (leaf 0x19a2744888d) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xf7de825a)) (leaf 0x1e234464851))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xcdd94242)) (leaf 0x16e2cc51893)) (.fork (.fork (leaf 0xf21c434829) (leaf 0x125643274)) (leaf 0x1fa3b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0xb4d622c2)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x10d613424)) (leaf 0x1c236468861))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x12789e)) (leaf 0x17e2ec5b83f)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x142854)) (leaf 0x1fa3d47687d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(inc h 4 5 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,(up h 76 [80, 108, 12] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 23 5 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 11 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 55 [56, 63, 39] (by decide)),(inc h 36 5 (by decide))⟩,(up h 124 [123, 116, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(inc h 33 4 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(prev h 1 3 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(prev h 26 5 (by decide))⟩,(up h 112 [108, 104, 48] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 126 [122, 118, 62] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x1f21e43b859) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xe65c5250)) (leaf 0x400608be1702c050040))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0xb956b2d4)) (leaf 0x16a29451885)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x13583a)) (leaf 0x1da3a4728e3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xe21a418829)) (.fork (leaf 0x1a62cc4d893) (leaf 0x154878))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xfb5ef25c)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xd259d338)) (leaf 0x1ee2fc5b8b3)) (.fork (.fork (leaf 0xfa1c436865) (leaf 0x129e4c276)) (leaf 0x1fa3e47a8e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002403004) (leaf 0x7f07e)) (.fork (leaf 0x14624c42883) (leaf 0x14b866))) (.fork (.fork (leaf 0xaa12422805) (leaf 0xf1ddc256)) (leaf 0x19a32c4584b))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0xc4581300)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xd219431845) (leaf 0x11e635270)) (leaf 0x1f63b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a2334648c5)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0xf21842c855) (leaf 0x1328b4)) (leaf 0x1fa3846e8cd))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xdbdb024a)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x1e21c428831) (leaf 0x13466127c)) (leaf 0x4007c8f61e83605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 15 4 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(prev h 2 5 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 21 4 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 9 6 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨⟨(up h 54 [56, 50, 62] (by decide)),(inc h 34 6 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 20, 36, 68] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(prev h 5 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 31 4 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 56 [40, 24, 120] (by decide)),(inc h 37 6 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x2023f47c8c1)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x10ca17) (leaf 0xec5d1254)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xbe57523a)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xc217c2e859) (leaf 0x11762726c)) (leaf 0x1f23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ca38c32863)) (.fork (leaf 0x16e25c43817) (leaf 0x2bb))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1308b0)) (leaf 0x1f236464899))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x124898)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xfe1c437867) (leaf 0x13d8ca)) (leaf 0x1f23dc7a8d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0xda1341680d)) (.fork (leaf 0x1922a444809) (leaf 0x14f86e))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x12d8aa)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x121812)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x13a8c4)) (leaf 0x1fa3c47686d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x11a884)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x10c611420)) (leaf 0x1c237c68861))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xe05b9370)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x13be704de)) (leaf 0x1fa3ec7a87d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 17 2 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(inc h 4 1 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(inc h 29 4 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 26 3 (by decide))⟩,(up h 112 [111, 104, 48] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(prev h 39 7 (by decide))⟩,(up h 126 [125, 122, 62] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x1f61fc3e87b) (leaf 0x14685c))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xe8dca252)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0xbbd702de)) (leaf 0x1ca2a452885)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x114621440)) (leaf 0x1d239c718a7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xe21a428849)) (.fork (leaf 0x1aa2644a885) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x12f82e)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xd4da2246)) (leaf 0x1ee2dc53837)) (.fork (.fork (leaf 0x1da1c43682d) (leaf 0x12c6514a0)) (leaf 0x1fe3e47b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3205404805)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x14d86a))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0xf45e13c0)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1521a414809) (leaf 0x120810)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x139842)) (leaf 0x1d638c658ab)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0xb0559232)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xf216424819) (leaf 0x10a60d264)) (leaf 0x1fe3846f8db))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x12681c)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x137e6827e)) (leaf 0x1fa3ec758db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 16 2 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(prev h 3 3 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 28 5 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨⟨(up h 54 [56, 22, 118] (by decide)),(prev h 35 4 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(prev h 19 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [4, 52, 84] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(inc h 0 1 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 25 6 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 38 6 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x5d03a)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x12b8a6)) (leaf 0x3a06c0c918c31044048))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x11e88c)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x11ae2e26e)) (leaf 0x1d2394648a9)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x1d232454889)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x1318b2)) (leaf 0x1b634c6589b))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xd95ab354)) (leaf 0x1722d454899)) (.fork (.fork (leaf 0xe21bc36851) (leaf 0x13165b27a)) (leaf 0x1f23d4748d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20840880f) (leaf 0x13a2540e815)) (.fork (leaf 0x19a2b44e88d) (leaf 0x151872))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf8dea25a)) (leaf 0x1aa34c49853))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x122814)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x13b846)) (leaf 0x1fe3c4778e7)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xb6d662ca)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x10e615428)) (leaf 0x1c234450861))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xe35bf24e)) (leaf 0x1171bf)) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x142e7e284)) (leaf 0x4007e8fa1e83705e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 30 4 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(prev h 11 6 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩,⟨⟨(up h 56 [55, 54, 40] (by decide)),(inc h 36 7 (by decide))⟩,(up h 124 [122, 116, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 40] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(prev h 1 7 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 26 7 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 14 5 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 41 7 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x1f21e43b875) (leaf 0x144858))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xe5dc4250)) (leaf 0x20230450841))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xb85692d0)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x11161b268)) (leaf 0x1ce38c51863)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1c628c31823)) (.fork (leaf 0x1a62cc4b893) (leaf 0x1538f6))) (.fork (.fork (leaf 0xe21842884d) (leaf 0xfadee25c)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xd1d9c336)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x12964b276)) (leaf 0x1e23b474871))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x73)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xf15db256)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0xc3d802fe)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x11de34270)) (leaf 0x1f23a454869)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1822fc5c8b7)) (leaf 0x1422744d81d)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x106e06262)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xdb5af24a)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0x1e21c436851) (leaf 0x133e6027c)) (leaf 0x4007c8f61d03605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 15 3 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(prev h 2 3 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 27 6 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(inc h 21 3 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(prev h 9 5 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 34 5 (by decide))⟩,(up h 120 [118, 116, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(forced h 56 0 (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(prev h 5 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 31 3 (by decide))⟩,(up h 116 [124, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩,(up h 78 [77, 80, 14] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 24 6 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(inc h 12 3 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(up h 56 [54, 40, 120] (by decide)),(inc h 37 5 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x2023f47c8f1)) (.fork (leaf 0x1fa1f43d85d) (leaf 0x1478de))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x12a824)) (leaf 0x1ca33462885))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x11d80a)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x11662526c)) (leaf 0x1f23c4748e7)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b634c2d853)) (.fork (leaf 0x16e25c49817) (leaf 0x2b7))) (.fork (.fork (leaf 0xb215429815) (leaf 0xffdf825e)) (leaf 0x1f23846c899))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xd65a5246)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x12de544a6)) (leaf 0x1181f7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1322240c809)) (.fork (leaf 0x15222442809) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xf5de43c6)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xcb58f240)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x12363f272)) (leaf 0x1fa3c4768cd)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xb355f2bc)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x10be10266)) (leaf 0x1c237c6c8a1))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xdfdb836e)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x13b66f280)) (leaf 0x1fe3ec5d87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 29 2 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 22 6 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 10 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 35 7 (by decide))⟩,(bitC h 58 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(prev h 19 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 32 7 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(prev h 0 7 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 26 2 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(inc h 39 6 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0xfe1f43d85b) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x129822)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xbb56f238)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x113e2043e)) (leaf 0x1de3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0xfe1dc1f837)) (.fork (leaf 0x13a2644a885) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xe218428811) (leaf 0xfcdf225c)) (leaf 0x1f23846c8d7))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xd45a1246)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x12be50278)) (leaf 0x1fe3e47b8e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x3105208c11021441004) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x10c145) (leaf 0xf3de03be)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0xc7d8830e)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x11fe38270)) (leaf 0x1f63ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x119802)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x109e0c264)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xdd5b324a)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x136e6627e)) (leaf 0x1fe3f47d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 3 2 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 28 4 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(inc h 21 7 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(inc h 10 3 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 35 3 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(prev h 19 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(prev h 6 6 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 31 7 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(pinD h 0 0 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 25 5 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 12 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 38 4 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x42004)) (.fork (leaf 0xfe1dc3783f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0xeedd63aa)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0xc157b2f4)) (leaf 0x15229c52829)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x119e2c26e)) (leaf 0x1f23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x13a25446885)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x103e00260)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xd8daa352)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0x130e5a27a)) (leaf 0x1f23dc6c879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a624c29813)) (.fork (leaf 0x19a27446885) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xf85e925a)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x1560ac1180b) (leaf 0xced96242)) (leaf 0x1762cc51893)) (.fork (.fork (leaf 0x1d21c434849) (leaf 0x126645274)) (leaf 0x1fa3b45686d)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0xb5d642c6)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x10de14426)) (leaf 0x1c236450861))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xe25bd24e)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x141e7c284)) (leaf 0x3f47d0f41d83705e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(prev h 17 7 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(prev h 4 7 (by decide))⟩,(up h 84 [83, 82, 20] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 30 2 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 23 7 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 11 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(inc h 36 6 (by decide))⟩,(up h 124 [123, 108, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 5, 85] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(inc h 33 6 (by decide))⟩,(up h 118 [126, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(prev h 1 5 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 26 6 (by decide))⟩,(up h 112 [108, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 41 5 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x1f21e43a859) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xe75c7250)) (leaf 0x400608be1782e050040))) (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0xba56d2d8)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x112e1e26a)) (leaf 0x1da394718c5)))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1762ac1d82b)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x15587a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xfbdf025c)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xd2d9e33a)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x12a64d276)) (leaf 0x1fa3e47a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b109) (leaf 0x670ae13c24045086)) (.fork (leaf 0x14621441803) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xf25dd3b8)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xc5d84306)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xea19431825) (leaf 0x11ee36270)) (leaf 0x1da3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1fa3b46e8cd)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0xb215424819) (leaf 0x108e0a264)) (leaf 0x1fa3846e89d))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xdc5b124a)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x134e6227c)) (leaf 0x4007c8f61e83a06c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 15 6 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(prev h 2 7 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 28 2 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(cycle h [21, 29, 85, 93] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 21 5 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 34 7 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 5 (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(prev h 18 7 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(prev h 6 2 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 31 5 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 25 3 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 37 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x2023f4708c1)) (.fork (leaf 0x1fa1f43685d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1821041f831) (leaf 0xecdd23a2)) (leaf 0x1ce32463847))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xbf57723a)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0xc217c2c851) (leaf 0x11862926c)) (leaf 0x1d239c648a9)))) (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0x1d638c35863)) (.fork (leaf 0x1b22844c889) (leaf 0x2bf))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x101dfc260)) (leaf 0x1f23644c859))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xd7da8248)) (leaf 0x1f23045c8b7)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x12fe5827a)) (leaf 0x1f23dc7a879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x13e23c0f80f)) (.fork (leaf 0x13a23445885) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf75e725a)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xccd92242)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x124e42274)) (leaf 0x1fa3b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0xb4561234)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x10ce12422)) (leaf 0x1c237468861))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xe0dba372)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x13ee764ea)) (leaf 0x1fa3ec7687d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(prev h 17 3 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 4 3 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(inc h 29 6 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 23 3 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 36 4 (by decide))⟩,(up h 124 [123, 122, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 8 2 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 33 3 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(inc h 1 2 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 26 4 (by decide))⟩,(up h 112 [110, 104, 48] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(prev h 40 6 (by decide))⟩,(up h 126 [125, 118, 62] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e02403803) (leaf 0x2023fc7e8c1)) (.fork (leaf 0xfe1ec3583b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xe9dcc252)) (leaf 0x1aa32462885))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xbc5712e0)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x114e22442)) (leaf 0x1de39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xc21742884d)) (.fork (leaf 0x1aa2744a885) (leaf 0x158880))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xfddf425e)) (leaf 0x1f23846c8d5))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xd55a3246)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x12ce524a2)) (leaf 0x1f23dc738b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x5a09406805)) (.fork (leaf 0x14e23c43883) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xa212422809) (leaf 0xf4de23c2)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xc958b240)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12163b272)) (leaf 0x1e23b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xb155b2b4)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x10ae0e264)) (leaf 0x1fe3846f85f))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0xdedb624c)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x140850)) (leaf 0x1fa3ec6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 1, 7] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(prev h 3 4 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 28 6 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 22 2 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 10 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 35 5 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 19 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 7 2 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 32 3 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(prev h 0 3 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 25 7 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(inc h 13 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x43)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xf05d9256)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xc257d23c)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x11be3026e)) (leaf 0x1f23c4748a9)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1422744c895)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x105603262)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0xd9dac356)) (leaf 0x1822e454899)) (.fork (.fork (leaf 0xe21bc34831) (leaf 0x13e84c)) (leaf 0x1f23d46c879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xc216410819)) (.fork (leaf 0x1a625c4a893) (leaf 0x152874))) (.fork (.fork (leaf 0xe214427849) (leaf 0xf95eb25a)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0xd0599244)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x128649276)) (leaf 0x1fe3bc7386f)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x11b886)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x10f617268)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xe45c124e)) (leaf 0x2023045f8a1)) (.fork (.fork (leaf 0x106a0b) (leaf 0x1438d6)) (leaf 0x4007e8fa1e83b06e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(forced h 32 0 (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 18 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 5 2 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 30 6 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 24 3 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(prev h 11 7 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩,⟨⟨(up h 56 [55, 52, 24] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 20 7 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(inc h 9 2 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 34 3 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 27 2 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 14 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(pinD h 42 1 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1fe3ec7b87f)) (.fork (leaf 0xf21dc3a859) (leaf 0x146685286))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xe55c3250)) (leaf 0x1822e450841))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xb8569236)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x1ba1842e84d) (leaf 0x110e1a268)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1422741081d)) (.fork (leaf 0x1a626c4b893) (leaf 0x153876))) (.fork (.fork (leaf 0xe214426849) (leaf 0xfa5ed25c)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xd1d9c244)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x128e4a492)) (leaf 0x1e23bc68871))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x6604c)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xf0dda3b2)) (leaf 0x1b63346584b))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0xc3d8023c)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x11d633270)) (leaf 0x1f23a464869)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0x1f23a45c8a9)) (leaf 0x1ba2844e89b)) (.fork (.fork (leaf 0xb215c24819) (leaf 0x106605262)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xdadae24a)) (leaf 0x1f22e454899)) (.fork (.fork (leaf 0xe21b434851) (leaf 0x13365f4bc)) (leaf 0x4007c8f41d03605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 127 [125, 123, 63] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 15 2 (by decide))⟩,(up h 96 [92, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(inc h 2 3 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 46 [48, 38, 110] (by decide)),(inc h 27 5 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 21 2 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(inc h 9 5 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 34 4 (by decide))⟩,(up h 120 [119, 104, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(prev h 18 4 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(inc h 5 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 31 2 (by decide))⟩,(up h 116 [124, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩,(up h 78 [77, 80, 110] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 24 5 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(inc h 12 2 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩,⟨⟨(up h 56 [54, 52, 40] (by decide)),(prev h 37 4 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x1fa1f43d875) (leaf 0x14785e))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xeb5cf252)) (leaf 0x1aa33462885))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0xbdd742e6)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x13683c)) (leaf 0x1ce38c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x1ae34c2b853)) (.fork (leaf 0x16e2644b893) (leaf 0x2b5))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xff5f725e)) (leaf 0x1f23846c8c9))) (.fork (.fork (.fork (leaf 0xe21041882d) (leaf 0xd5da4346)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x12de54278)) (leaf 0x3ec3f87b8f21cc3585b076))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0xb21240c809)) (.fork (leaf 0x1922a444885) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xf5de4258)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xcad8e240)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x122e3e272)) (leaf 0x1fa3c4768e5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xb2d5e2ba)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1338b6)) (leaf 0x1fe37c6785f))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xdfdb824c)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x13ae6e280)) (leaf 0x1fe3ec6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(prev h 3 7 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 22 5 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 56] (by decide)),(prev h 10 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 35 7 (by decide))⟩,(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 32 6 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 0 6 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 111 [103, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 39 5 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11404805) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0xfe1f43d86b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0xe7dc838e)) (leaf 0x400608be1782e0580a0))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xbad6e238)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x113e2026a)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16a25449885) (leaf 0x15687c))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0xfc5f13e0)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xd3da0246)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0x1da1f43886d) (leaf 0x13c8c8)) (leaf 0x1fa3d4728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x3105209411021441004) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xf3de0258)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xc758730c)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x11f63746c)) (leaf 0x1de3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2023fc7c8f7)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0xc216424819) (leaf 0x10960b414)) (leaf 0x1fa3746a89d))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xdcdb2362)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x13f8ce)) (leaf 0x1fe3f47d8db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 34, 66] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(prev h 15 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 3 1 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 28 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(prev h 21 6 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(inc h 10 2 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 54 [56, 62, 118] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 6 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 31 6 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(prev h 25 4 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 12 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x2023c4708c1)) (.fork (leaf 0xfe1dc3785f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0xee5d5254)) (leaf 0x1b232462849))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0xc0d7a2f2)) (leaf 0x1d22a4538a5)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x1378be)) (leaf 0x1e23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x19231444885)) (leaf 0x1b226444819)) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x1035ff260)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xd8daa248)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0xfe1c43782f) (leaf 0x1306594b0)) (leaf 0x1f23dc6c8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x3205c0a813)) (.fork (leaf 0x15a27446885) (leaf 0x1508f0))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xf7de83ce)) (leaf 0x1e238468851))) (.fork (.fork (.fork (leaf 0x760ac1180b) (leaf 0xce595242)) (leaf 0x16e2cc49833)) (.fork (.fork (leaf 0xe21a424829) (leaf 0x125e44274)) (leaf 0x1fa3b46686d)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0xb55632c4)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x10de14266)) (leaf 0x2023846c861))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xe1dbc24e)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x1428d4)) (leaf 0x4007e8f41d83705e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(inc h 17 6 (by decide))⟩,(up h 100 [98, 108, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(prev h 4 6 (by decide))⟩,(up h 84 [83, 82, 116] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,(up h 76 [68, 108, 12] (by decide))⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 23 6 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 55 [56, 63, 23] (by decide)),(prev h 36 5 (by decide))⟩,(up h 124 [123, 108, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 20 4 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 5] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [91, 73, 25] (by decide))⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(inc h 33 5 (by decide))⟩,(up h 118 [126, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(prev h 1 4 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 26 6 (by decide))⟩,(up h 112 [108, 128, 48] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(inc h 14 2 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x1f21e43a869) (leaf 0x14968b288))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xe6dc6250)) (leaf 0x400608be1782c050040))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xb9d6c2d6)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1358ba)) (leaf 0x1ea3b4728e3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x15a2ac1682b)) (.fork (leaf 0x1a62cc49883) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xe214426811) (leaf 0xfb5ef3dc)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xd2d9e244)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x129e4c496)) (leaf 0x1fa3e47a8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x107109) (leaf 0x2702e03c04005006)) (.fork (leaf 0x12621441803) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xca12422805) (leaf 0xf1ddc3b6)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0xc4d82302)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xd219431825) (leaf 0x11e635468)) (leaf 0x1da3ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f23a46c8c9)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x108609264)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xdbdb035e)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0x1346614c0)) (leaf 0x4007c8f61e83a05c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 15 5 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(prev h 2 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 21 4 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 9 7 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(prev h 34 6 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 3 (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(prev h 18 6 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(prev h 5 7 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 31 4 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 25 2 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(prev h 37 6 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x2023f4788c1)) (.fork (leaf 0x1fa1f43a85d) (leaf 0x153ea053e))) (.fork (.fork (leaf 0x820fc18821) (leaf 0xecdd2254)) (leaf 0x19e32463847))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xbed7623a)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xc217c2e851) (leaf 0x117e2826c)) (leaf 0x1f23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ce38c33863)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x2bd))) (.fork (.fork (leaf 0xba15429815) (leaf 0x1015fb260)) (leaf 0x1f236464859))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xd75a7248)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x12f65727a)) (leaf 0x1f23dc7a8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0880f) (leaf 0x12223c0880f)) (.fork (leaf 0x15623c45883) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xf6de625a)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x121892)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x124641274)) (leaf 0x1fa3b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xb3d60234)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x10ce12266)) (leaf 0x1c2374688a1))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xe0dba24c)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x13e6754e8)) (leaf 0x1fa3ec768dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 4 2 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(inc h 29 5 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 23 2 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 11 2 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 36 3 (by decide))⟩,(up h 124 [123, 122, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 39, 71] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 20 2 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 33 2 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 1 1 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 26 4 (by decide))⟩,(up h 112 [110, 104, 80] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(prev h 40 5 (by decide))⟩,(up h 126 [125, 118, 110] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x2023fc7e8f1)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1468dc))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xe95cb252)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xbc571238)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x114e2226a)) (leaf 0x1ee3bc738e3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x19a32c2684b)) (.fork (leaf 0x16a2744a885) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x12f8ae)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xd4da2342)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x12ce52278)) (leaf 0x1fe3e47b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x11221404805)) (.fork (leaf 0x12e23c44887) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0xf4de2258)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x120890)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x120e3a272)) (leaf 0x1fa3c4768eb)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xb0d5a2b2)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x10a60d418)) (leaf 0x1fe3846f8d7))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xde5b524c)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x13866927e)) (leaf 0x1fa3ec758bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 3 4 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 28 6 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 10 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 35 5 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 19 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 32 2 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(prev h 0 2 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(prev h 25 6 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(inc h 13 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 38 7 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x60040)) (.fork (leaf 0x1fe1fc3785f) (leaf 0x157ea854e))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xefdd8256)) (leaf 0x3a0680c918c31044048))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0xc1d7c23c)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x11b62f26e)) (leaf 0x1f23c4748c9)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x1ba3344e88d)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x104e02262)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xd9dac248)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0xe21bc34851) (leaf 0x13165b4b4)) (leaf 0x1f23d474879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x13225c0c817)) (.fork (leaf 0x1a22444788d) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf8dea3d2)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x122894)) (leaf 0x16a2cc4a835)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x13b8c6)) (leaf 0x1fe3bc7586f)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x11b806)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x134838)) (leaf 0x400708de1b8360680a0))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xe3dc024e)) (leaf 0x118a2f)) (.fork (.fork (leaf 0x105177) (leaf 0x143856)) (leaf 0x4007e8fa1e83b05e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 18 2 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(inc h 5 1 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 30 5 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 24 2 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 56 [55, 52, 40] (by decide)),(prev h 36 7 (by decide))⟩,(up h 124 [122, 116, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 20 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 14 6 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(bitC h 58 0 2 (by decide)),(pinD h 42 0 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0xf21dc34859) (leaf 0x1448d8))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xe5dc4386)) (leaf 0x400608bc1702c050040))) (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0xb8d6a2d2)) (leaf 0x15229451885)) (.fork (.fork (leaf 0x1ba1f43085d) (leaf 0x111e1c268)) (leaf 0x1d638c51863)))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x15229c14827)) (.fork (leaf 0x1a626c49883) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xc214426811) (leaf 0xfadee3da)) (leaf 0x1b235c698c7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xd259d244)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x12964b494)) (leaf 0x400788ee1d83a0680b0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xf3)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xca15424845) (leaf 0xf15db3b4)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xc458123c)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x11de34466)) (leaf 0x1de3b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x1f23dc5c8b7)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x107607262)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xdb5af35c)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0xe21a428831) (leaf 0x133e604be)) (leaf 0x3e47b0f41d03605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 15 3 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(prev h 2 4 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(up h 46 [48, 62, 110] (by decide)),(inc h 27 7 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 21 3 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 9 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 34 5 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(forced h 56 1 (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 18 5 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 5 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(prev h 31 3 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 24 7 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(prev h 12 3 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 56 [52, 40, 24] (by decide)),(prev h 37 5 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x2023f47c8e1)) (.fork (leaf 0xfa1d43685d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x10613f) (leaf 0x12a8a4)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x11d88a)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x116e2626c)) (leaf 0x1e23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1f23643c859)) (.fork (leaf 0x16e27c4b817) (leaf 0x2b9))) (.fork (.fork (leaf 0xba15429845) (leaf 0x1005f925e)) (leaf 0x1f23846c859))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0xd65a5348)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x13d84a)) (leaf 0x1f23dc7a8e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x11e22c0780b)) (.fork (leaf 0x1922a44c889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x12d82a)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0xcbd90240)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xf21c434865) (leaf 0x13a844)) (leaf 0x1fa3c4768ad)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x11a804)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x10c611266)) (leaf 0x1c237c6c861))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xe05b924c)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x13be70280)) (leaf 0x1fa3ec7a8ed))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 29 3 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 22 7 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 124 [123, 122, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(inc h 7 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 26 3 (by decide))⟩,(up h 112 [111, 108, 48] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 39 7 (by decide))⟩,(up h 126 [125, 122, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0xfe1f43d83b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x1298a2)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xbbd70238)) (leaf 0x16a2a452825)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x11462126a)) (leaf 0x1ee3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x19231c24847)) (.fork (leaf 0x16a2744c895) (leaf 0x15787e))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0xfcdf23e2)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0xd45a1340)) (leaf 0x1ee2dc53897)) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0x12c651278)) (leaf 0x1fe3e47b8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x10a20c02803)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xf45e1258)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0xc8589310)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x11fe3846e)) (leaf 0x1f63ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x119882)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x109e0c416)) (leaf 0x1fa3744e85d))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xdd5b3364)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x13766727e)) (leaf 0x1fe3f47d87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 3 3 (by decide))⟩,(up h 82 [84, 90, 18] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 28 5 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(prev h 21 7 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(prev h 10 3 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(inc h 35 4 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 19 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(prev h 6 7 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(prev h 31 7 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(pinD h 0 1 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(prev h 25 5 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(prev h 12 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 38 5 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x5b036)) (.fork (leaf 0xfe1dc2f83f) (leaf 0x1576a754c))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x12b826)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x11e80c)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x11a62d26e)) (leaf 0x1f23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x19a31446885)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x131832)) (leaf 0x1f636c698cb))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xd95ab248)) (leaf 0x1f23045c8b5)) (.fork (.fork (leaf 0x108a0f) (leaf 0x130e5a4b2)) (leaf 0x1f23dc5c879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1322540c815)) (.fork (leaf 0x13a2344280d) (leaf 0x173ee05be))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xf85e93d0)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xcf597242)) (leaf 0x16a2cc52835)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x126e46274)) (leaf 0x1fe3c4778eb)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0xb65652c8)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x10e615266)) (leaf 0x20238468861))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xe2dbe24e)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x14267d284)) (leaf 0x4007e8fa1d83705e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 30 3 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(prev h 36 6 (by decide))⟩,(up h 124 [123, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(prev h 55 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(prev h 20 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 33 7 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(prev h 1 6 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 26 7 (by decide))⟩,(up h 112 [104, 128, 48] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 14 4 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 41 6 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1f21e434859) (leaf 0x14585a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xe75c738c)) (leaf 0x400608be1782e058040))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x11c808)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x11361f26a)) (leaf 0x1da394718a5)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0xe21b41882d)) (.fork (leaf 0x13a25449885) (leaf 0x1558fa))) (.fork (.fork (leaf 0xe218428849) (leaf 0xfbdf03de)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x123816)) (leaf 0x1ee2dc59837)) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0x12a64d498)) (leaf 0x1fa3e47a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x3105209411822042804) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x12c828)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0xc6585308)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x11ee3646a)) (leaf 0x1f63bc758e3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x2023f4788ed)) (leaf 0x13a2544681d)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x108e0a412)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xdc5b1360)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x134e624c2)) (leaf 0x4007c8f61e83a06c0b8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 15 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 28 3 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(prev h 21 5 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(prev h 34 7 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(prev h 6 3 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 31 5 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 25 3 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(prev h 37 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x2023e4788c1)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x1546a1540))) (.fork (.fork (leaf 0x1821041f821) (leaf 0xed5d3254)) (leaf 0x19231c43847))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0xbfd7823a)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xc21742c851) (leaf 0x118e2a26c)) (leaf 0x1f23c4748e5)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1f23a43c869)) (.fork (leaf 0x14226444819) (leaf 0x63e))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1025fd260)) (leaf 0x1be3746d8d3))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xd85a9248)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x12fe584ae)) (leaf 0x1f23dc748d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x15e23c1780f)) (.fork (leaf 0x19a2744688b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xf75e73cc)) (leaf 0x1c234464851))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xcd593242)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xf21c434849) (leaf 0x124e42482)) (leaf 0x1fa3b47286d)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xb45612c0)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x10d613266)) (leaf 0x1c2364688a1))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x12781e)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x13f6774ec)) (leaf 0x1fa3d4768dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(inc h 4 4 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 48 [46, 44, 40] (by decide)),(inc h 29 7 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(cycle h [52, 60, 116, 124] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(finish h)⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 23 4 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(prev h 36 4 (by decide))⟩,(up h 124 [123, 116, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 20 3 (by decide))⟩,(up h 104 [100, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(prev h 33 3 (by decide))⟩,(up h 118 [114, 126, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(prev h 1 2 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 26 5 (by decide))⟩,(up h 112 [108, 104, 80] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(prev h 40 7 (by decide))⟩,(up h 126 [122, 118, 110] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x2023fc7c8f1)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x15069928c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xea5cd252)) (leaf 0x1ca32462885))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0xbcd722e2)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x11562326a)) (leaf 0x1ee39c718c7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0xe21b42884d)) (.fork (leaf 0x13a25442815) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xfe5f525e)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0x620b414811) (leaf 0xd55a3344)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x12d653278)) (leaf 0x1f23dc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x9a11406805)) (.fork (leaf 0x15226444885) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xf55e3258)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xc9d8c240)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0xf21c434867) (leaf 0x121e3c272)) (leaf 0x1fa3b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xb1d5c2b6)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x10ae0e41a)) (leaf 0x1fe37c6d85f))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xdedb636a)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x1408d0)) (leaf 0x1fa3ec5d87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(prev h 3 5 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 28 7 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 22 3 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 8] (by decide)),(prev h 10 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(inc h 35 6 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 7 3 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(inc h 32 4 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(prev h 0 4 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 25 7 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(prev h 13 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0xc3)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xf05d93b0)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xc2d7e23c)) (leaf 0x3a0580a914c29044028)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x11c63126e)) (leaf 0x1e23a4648a9)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x1822e450899)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xf21842c857) (leaf 0x105603404)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x12581a)) (leaf 0x1f23045c8a9)) (.fork (.fork (leaf 0xe21bc28831) (leaf 0x13e8cc)) (leaf 0x1f23d45c879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x14226410819)) (.fork (leaf 0x1a625449883) (leaf 0x1528f4))) (.fork (.fork (leaf 0xe21842884f) (leaf 0xf95eb3d4)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0xd0d9a244)) (leaf 0x1722d452835)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x128649490)) (leaf 0x1e23bc768e9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xb7567236)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x10fe18268)) (leaf 0x1d639471863))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x128820)) (leaf 0x1822fc50841)) (.fork (.fork (leaf 0x108177) (leaf 0x145683286)) (leaf 0x4007e8fa1e83b06e0bc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(forced h 32 1 (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 18 3 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 5 3 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 30 7 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(prev h 24 3 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩,⟨⟨(up h 56 [55, 40, 24] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 124 [122, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(prev h 20 7 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(prev h 34 3 (by decide))⟩,(up h 120 [119, 118, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 2 1 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 27 3 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨⟨(bitC h 58 0 3 (by decide)),(inc h 42 5 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x330c7178a0113a2274c4e089b3133e38dc49f895112c225c44c084bf12f538de4e08a01098224e271fce091c7e27f2704c9ef1c1227c271fce3f1c7238f44f589ed13b238dc4c189a3197a274471dc9bf1102270265eccbd136d38de4ec897910f225ea71ece391c7a262271cce391c5e25ca71cce391986258a71cce351c72254a71fce311c7d38d67188e35128138c67188e05125938c67188e031c5a245c48c890f1222240447688e710b623a271fce3f1c6a38e471e8e2f1986275c65e89b713aa27044a0895312c625cc4c489a3130626144bd897112c2254449f84c7127132f671e8e311c0a38d471c8cc31c5e358c65e8e33130e245c4d0892d137225044ce89531306258c4b94e3d9c7a38bc4ba4e3d9c7a330c4b24e3d9c7238f44aa4e399c6a38e44a24e359c6a38144974e359c6238d448e4e319c0638c44814e0391f6380c47e4e339c6626a271fce3f1c5e330c71e8e391c0a38d44dd89bd1352358c4d08cbd130e25d44b28955128a24bc48d8e33921e21944884cbd935225e443b897a9ac726a44c7887b132138fe71f8e391c7a38bc6618e051c6226944d3898f1322358c497894512aa25944ba8987131225e44b9896312a625044968cbd1206245c060890e997b23ec65e88fc9ac738d4718891b123a24444818d6311f938fe71f8e2f198638f471c8e051c6a38c4716898b131a25e44ba896512aa250c4a28937125e246c48e890f120a003c47388ec9c73381471c89309c0b249470289269c7f38bc71f89769c5f25a4707896a9c7f330c71f896699872564703895a9c7f38f471f89569c7b38f471c8947129224dc49889251986249a71fce3f1c7a252a71fce3f1c5e24d271fce3f1c66248a71fce3f1c6e243271fce3f1c7623e271fccad1956239271ece2f1c7224ca717ce331c5e2482719ce371c66242a71bce3b1c6e23da71dccab1952238a71cce2f1c6a247a717ce331c5e2422719ce371c6623d271bcca9194e238271ace2f1c62241a717ce331c5e23ca719cca7194a237a718ce2f1c5a23c2717cca519462372716cca31942236a715cc7b108a31e270fce1f16c938a670f8b629c4f387c5b04e259c3e2d7a711ce1f16b938865ad8e1f907a2d6270ec009115a002a70dc0091156002a70cc0091152002a70bc005114a001a70ac0051146001a709c0051142001a708c009110a002a707c00510ea001a706c00110e2000a705c00110de000a704c00110da000a703c00110d6000a702c00110ce000a701c00110c2000a700c847107e21526ffc845107a214a6fec83f108e21426fdc83d108a213a6fcc759001537de3ab800a9beb1d540054df38ea6002a6f8c751001537be3a7800a9bdb1d340054deb8e96002a6f4c7490015379e3a3800a9bcb1c8c0054de38e42002a6f0c71f0015377e38e800a9bbb1c6c0054ddb8e32002a6ecc7170015375e38a800a9bab1c440054dd38e1e002a6e8c70d0015373e385800a9b9b1c240054dcb80161c1c0044dc980161c140044dc780161c0c0044dc580161c040044dc380161bfc0044dc180161bf40044dbf8d76001a6dec6b9000d36ee35b80069b731ad40034db78d66001a6dac6b1000d36ce35780069b631a4c0034daf8d22001a6d6c68f000d36ae34680069b531a2c0034da78d12001a6d2c687000d368e34280069b431a040034d9f800e19fc0024d9d800e19f40024d9b800e19ec0024d99800e19e40024d97800e19dc0024d95800e19d40024d938cbe000a6c8c55f0005363e2ae80029b1b14040054d8b89fe002a6c4c4fd0015361e27d800a9b0b13e40054d8389ee002a6c0c4f5001535fe279800a9afb13c40054d7b89de002a6bcc48b000d35de24480069aeb121c0034d73890a001a6b8c483000d35be24080069adb11fc0034d6b88fa001a6b4c47b0005359e23580029acb11740014d6388b6000a6b0c3810011357e1bf80089abb0df40044d5b86f600226acc3790011355e1ad80089aab0d640044d5386ae00226a8c3550011353e1a980089a9b0d3c0044d4b869a00226a4c34b0011351e1a480089a8b0d1c0044d4380120d140054d4180120d0c0054d3f80120d040054d3d80120cfc0054d3b85d6001269cc2e9000934de17380049a6b0b940024d3385c60012698c2e1000934be16f80049a5b0b740024d2b85720012694c2b70009349e15a80049a4b0acc0024d2385620012690c2af0009347e15580049a3b0aa40024d1b854e001268cc2a50009345e00282a3000d345600282a1000d344e002829f000d3446002829d000d343e002829b000d34360028299000d342e13b80009a1309d40004d0784e60002682c2710001340e0cc80009a03065c0004cff832a000267ec193000133ee0c8800099f3045c0044cf7822a002267ac113001133ce088800899e3043c0044cef81ee0002676c0f5000133ae079800099d303c40004ce781de0002672c0ed0001338e042800499c3020c0024cdf8102001266ec07f0009336e03e800499b301e40004cd780ee000266ac0750001334e00080730005334600080710005333e000806f00053336000806d0005332e000806b0005332600080690005331e0008067000533160298000998701440004cc1809e000265fc02b000132f601480009977009c0004cb9804a000265bc023000132d601080009967007c0004cb1803a) (q (ReplayFast.packedGroup 6 0x20643c687cb0f9e229c77f85151e1a3bb47848ef71d723be429c4eb98a2a033475c85389dfb11d43294eff8466212440c878d106e1e643e78eff0dea184a77fc5151dfd3c2642487d31e12204c36f83329d8f1a7c34b8dfc9dff212441b879910321e343e587cf1e1a3bfa784c8490fa6204c36f8db3066e1ffc44e876b10853bfe77f88a7109220647848337051e3b1a784ce19113a210c3b587130c2e0a3c4204eff914e212440c833306623bfc763c8410d3e1a5c6fe87d30dbe204a77fce1906ee3c6c38986331dfd3c6e3b1876f07953bfe70c87131dfe210c3128627106a00ec12f4eff86060bfc3f94ef18456069c42488370f3220643c687370f961f3c45385151de23bb428a85391df212cc75c80cc9df300e423288349d73024c0448099106a118c420828f08ca3c2c0674eed8d2a3bb2785c333066234a46968dfa9de31e3441b85651de2167a786c8370aca3c342cf4efb9dd20834102820b1092206441b8799040e3bec0d18f0b1d7222bc3a08ef910821f4477f88149d73212441b87991d7220643c687cf1e3638044248819106e1e643e888151bce204c453878d0dce04241198ec70ffe0c1c19882850daa210a78dc84910321e3441b87990f9e229c70d85291e3616842b28f090ef21df47768efd10823c7434f8dd69e3b042442487d3102636cc36f8333066e0a143fc87ff108610b43b883d306ce3b3428b85409dfb0dbc77e4eed9092206434e8eec9e1320dc42487990a5216842b2859b10321e343e788a7101e20546db8f091dee1a7434f884102123c7429d8047019a3c0c0674f11851e0f2c198842d0fe63c3e3b9839710853c2e1b88f0b10923c3c3e98f111c0220dc78a85651e2e375a78ec849101e0c5c14783329baf212440c878d106e1e646fe8f1b0f9e375c6ed8f09101d3c6e42488371b52368c2cd8ddf101d3c5e78588491e22380441b87991e2e14a42cd4f17906e212478787d31e163c447008f150ace159470d87d70faa20643c687990b163c5c39587ce9e33356c6af83d29e2f212441b8799114e3bdc34e869f1082042402180cf019a336c72480b9016607140e4815b082239d41ff800d0296052467a81fb1a6234dc19b4f15909220dc3cc85290b413c4642488370f323ae2787cf0b1092206441b8799102a3c3c4218f111d723802789c337113a0cca788c7790efa0dc476dc3d3113e0f32787c819106e1e6478785a10ac638043bc877d06e20f4c3b983911db53c3e41b87991bbe3ae47004f0d9ad6161a785c849103220dc3cc87d1102a1ddc6f3877b06e20f4c1c88eda9e1320dc2d0859b0aca3c1e6d68dfc9e0b1f443bb88149e07336c7244efb909220643c688370f321f243e58efb0346212440c88370f32205446588410e8a3bfc77c4f018db237f277fc7770ef63bf614783cc9df720dc3cc878d10321f2c3e88ef99d721cac7004ef7906e1a8434c8dfd0aca128c2cf4ef59d723bce2948e009de335ac2c34eef894a167a776cdfd0db21f4c4094eeb8e561cdc7004ee98b6e16a441d8205106d3b9e102821f1cdd3b961c88ee383420f2a770c45710693b7e3d0879b106e0fdc4244edd8122072a76dc78d0ff53b6601a8ed78126033276ac3d707ba1fea769c50f0a063802768c131030d3b3e20c87e510913b360c68ecb82ca3b260b68dfe9d8f21243e8881d102a379c3fd4ec58d4e1a9435180cd00862102761c06510853b0622188489d7f154c0b48e011c3637fa75ec2c9057e37ea75dc44110913ae641b85210ac6168275bc83b0202181a75ac103020a3ace303883a9d63098c4204eaf993e32ba65eccbd17b53ab665e8bd89d5732f45eb4ea9997a2f52705ce0b154d3a9e7058aa49d4b382c5514ea39c162a82750ce0b153d3a7e7058a9c9c7f38fc51a4e379c6e288274ece37143d3a6e71b8a1c9d3338dc50d4e979c6e2862704ce0913f53a5670489f89d2738244fb4e919c1227d2747ce0913e538f671e89e89d1b38f44f34e399c72273a745ce39139938d671a899a9d1338d44cc4e4d9c9a25fa743ce4d12f938be717896e9d0b38bc4b64cc39986257a741ccc312b938c6718894e9c8f391c49e4e819c8e24ea702ce05125539fe70289289c07380c4804e7d9c0623fa716ce2d11dd39ee71688ec9cf3328446c4e77908e1e8a73ac84507f139ce41e82529ce30ee4219833a9cdf183c41d4e6d803620d2735c1ef106d39a6147839103460f2a733c20503dd39962db8e638f1a1f2a730c78d0f85397e2d88e5d8f321f1272dc0b501220b140694e598a4614b47004e579082090c140825e9cab1e343c781ce9ca71f543fb4e51874e0ebc6ff4e4f8122073a65ecbd11c1a2f4a705ca991c162a6a71ece3913a638f465e4e49816e02e441b8dfb0956384c6fe4e399c6a38e47244e3d9c7238f44d14e359c9a38d44c04e399c6a38e44c24e4d92f225ec725c49f012e20d2724c99f136626d46b189989c6b38d471789709c6b38d466189609c6b38c471a89509c63391c718893e9c8f24dc49c8e4188ee018c41a4e3f9c6e38fc5114e37942a384450b4e3f9c7e38f471c8a1113fe391471b89b71342268c4c78983017e25e271bce091c7e38c471a8cc31c7238bc5088e45142627ec72189e713a238dc49f89511c8225844b889849c8b28044ff887f1351390e50089ff11062762720ce311c6a) (ReplayFast.packedGroup 6 0x26ba71fce3f1c6f38dc7218e351c9a38bc6618e311c8e38147018915121e382450689ff1d1203144c74e439c8638e47048a0d1c8a26ba721ce09141e3a545068e4313c538ce7198d631d1226c2719ce331c0624547028e471c62330c7178e4d1ac62652701ce031c5a39e446b88d51cf6239c42b88e89c13382471e8e8b138226fc746888113b1426684c8839213620ec599820d1661426684c8849166617cc598509b96663fdc598509996663fd4598509797e2384c5f9509598361b5c60c509398823864621509198a6413c628508f98b2387462d508b991a323c845908d8fbe20e2845cc8f1faa3232844cc7d0f1e31fa843cc831dbe3212842c1a9039d406e3a0901a9b5f1f146d78638a10717047f54d659eaa3b026b3cd671aca213280bc3cb031a0f3c6a4811d202d420669b8dfaa0ff3b7c3cc8ebaa0fb2d9c30d8b68a0f72de45bd862f0c56213283cc0a9015e212a83ad00d1f8137e62858538a0ef41dc1428843052e37b46fc8df7203a40843fb8e41106a11e483a5077850a1b544215075a03e0e440948188a0e7167c41b5071846e20ea837c84308ea186432c506d9c2e37f2835c567036e20da834cc991935419e4248fb9207e20ec2fa8236a0cb1b543fb5063840220e2830c56b0aca418441b504581224112830c839043a06dc1004fc585123f1282fc1cb03a60f8c0d68dfaa0bb1d0480c505b834204840c6505983460e440c6503fa07e212282bc12900be063a6a7c3cf1a9e0f2a82ac18f10d20632829ca370a5628e2828c52710994046808818ca0630194818504f86ea1d0c420504d9086195c4648654a0970bcc17e8dfaa0930c7c815504785a6411602180cca087113c41a5041841608141068849106e40fe3cc903aa07b3814723503b902a212281cc2d10661375e3118dd6a06f06a47f2503582420742819cb670c522da2818c8431c82017c32c902f8c3220d2816c1a903a540a681482f105f6401c6fd902b857a0cca814c33506620b1c8035021a0424072813c08b013a401a812c189111e063a811c8171091408642188b70cb9407e2a9816f1071407632b88429fe720444244ff79fee3fca80dc50d2033118c29c4d5d879e0f2c6ae90179a9e37fa80ac3dd07ae1fe2809c84304da217c137501190ba062a807c7450e7a0f4a806c5e50bd620e4805c1a9106d402604f808d200f0c4c18d8dfaa00b153c2a3819d03193fbe7f78f3b1faf3f5c05a80cea00702240e750018e8214e27ffc0df01c637ea671c83903fa338c1004ffd827a04dc6ff4fd79f8603344398fd69ff706a40e84ff98c7e19144264ff7843e179c41c4ff58432088c41d8ff38bda20da7f8c8490b9a15242e288150f2a38027f7c0a5010e035a7f6c83b042208d27f5c83b020608ca7f4c82b0ece1fca7f3c0e51e9237ea7f2c12103a53f8e09c813b10953f862f2860c9fbf20d422c88b308a13f7633386731fb709ac4214fd9828e37fa7ebc0951bf53f563eb842110913f4e3e8875b0ff53f4639e8edf0f953f3e27383369f9b119c29d4fcb909217943f088149f933b7c1f687ca9f8f1aac7d74fc58cd6210a7e1c0cf10b2034a7e0c1ed106d3efe0ff88389f7b048c0c34fbb825204b441a845f0a713ee642488230f3217ac40a4fb790860a04121826a9f6b212410883ed1d753ece26d88b509b13ec60c3818f19ea356c6ff4faf8e761f0a7d6c395030d3eae421875f1bea19727d4c8370ac217c42d04fa784220814109884910721f5440a4e638b76398a7d2c8490faa179440e88149f47097c4204fa189b622ec26e4f9f841608f27cec7790eee38027cdc1eb106d3e663bd877d1c013bce2908ef29f2f19b433783ca9f2b20d423a8f938c32113a7c8c28307953e3e0d1839107953e367aa83d29deb20dc77a85a09f17068c7c4c391030d3e1e35582db10813e160f488369cbb208472e4f839082186423187410cc618d27c0c78d1eff1b5478a4f7d8d96139c26a4f739ee62ffa7b8cf7118993dee7b98c009ef33dcc6014f779ee2313a7bac6bf097213627b9cbfb1c2a2ff27b8cc491c36312a75cc5491d713dbe18982f1066d3cb67968c129edb3cb460a4f6b9e5a305a7b4cc23064a30927b3cc69076a31aa7b2c5df0bca179c41b884907da07a27b1c8291ebe1f0a7b0c2fb05593d7e3c6878f03953d760d1823a9e8b3b7c3cc8f4510913d6e1ea8f551eb338641a84f57897a1b0c26c4f5587520e846ff4f538bca183a7a8c5d710713d3e24884a11bf93d360f888369e970f5c0e54f459c2a3d12790c849087a3c841d48dfe9e9312ec07388389e8f20ec27086069e8b0c6c15d4f4387aa22241e74f419076139c41886069e7f0b341618dfa9e7b0b4c4204f3b85960b046fd4f399076208c79bc5eb0c1d39864148e609e6b14ac0a088369e6713843034f3182da0e1c0c44f2f8352074a796cc0f1c2e3042795c45f1e53141c2a14f2789da16f43034ebf8a9e3afa792c21104793c8e41d8109046535666ac8d6103193c8621e8d5d08813c7e0d481d49e2f20d4049812900293c563b887f29e071b0c3688dfc9baf1e2c36786829e3b204c4244eb98a8e380277bc6a51de13c2602f88349dff1f1c46987c29de31aa435688411df70a3c1984d1f99b63c2c68f83309dd3082c102820d1dd23bec77887371dfd3c366ab8dfe9dff042442488370f32))) (q (q (ReplayFast.packedGroup 6 0x2be488d4f7b95ee446a88ecaf522393de6579911ca23f2bc488f4f2d95de447a898caed226144ce57591309edb3db4899512f95ce44ca741ce83225d3db65748e839d062b2a7b5cacf1d073a0c55d50959d062afa705ca951c15442e54b8e0a9d4f2a4c753510995223a9a752ca8f1d493dc65468ea49d472a2c7514ea195123a8a7bbcf771d4144e65428ea09d073a0c89c4f77950e3a0e7418a6aa12329bc741ce8314a1441652a8e839d0628ea847ca3f1d073a0c5144e999d0628b274eca0b1d393a6e5048e9aa207440c74c4e97940a3a62741ce831d2d440e7418a069d2b279474a4e9193c63a52749c9e11d2542268448e909d1f27747484e839d063a3a844c9df1d073a0c4e14e339d06271a71ace351c653a267448e329d0726ac7418992a07b3a0c4cb4e039c0640f2757cc9d1d5d39f646a8e7c9c57235c73e5087a10e38ac8445107a20e440a849d093211d441e8839104a127424c8485107a20e3dda849d0931ee1441e61f9106a12730f4849510da21a4422887d10f2215425e84b9094a21b44347b5510fa21e3db284bd0971e5944368868c0ca21f443c6055097a12e3022886d10d1ef1443e8878f7aa12f425c7b9510d97de4432887cbed221d425e5f590969c432d0c7105115a22a43fa88bd1172221446688c9112a25744ac893512da25a4262892d125161a44a2897cae5225d382e70591009d4f3a9c8904ea59d4a448a751cea322693a867509136a27344e45418e9e9d2f280c74b4e8f93b63a3a718ce311c993a0e7418e869c6338c47174e839d063a12718ce3119853a0e741894d1d02244c73f4e7d9cfa39e44754fd59faa4232862c065218943b60ec90ec9fe3151c7f84f2980863ca28aac38f22a9437628590dca19f125c86750e7892e439a85cc20b217143ce3b390f2a1b7119c86d4fbb82423eea7f0cfe11075375e7098dd69e4f3c9c41d4f619c263d826c7cd8f1acd46d6307883aa367385c17651b1840620e28d7ce11023146b621e8848a357176c41c51a98c1a20ea8d3c61110754696305883aa347182441d51a18ba620e28cfc5d5107146761308840a337203c42451998b3620da8cbc5d9107146562d18836a327168441b51918b3a20da73acedf1ce9463e32d8842a31b385c35e518b9c1e1232724c0a71c91462631c8840a30f10fc424518583f620e28c1c4451091460632c8842a2ff18f4420517d9c321c4a8bdc451106939de76f8e769c0f381c03d5179847620ea8bbc233107545d611c883aa2e7116441a517188aa20d28b7c26d108545b670982aca2d709bc4215169803220d28b3c6371081459631d88409bbf18d44204df39be6377a8b1c6cd22c3139c26d4ebf82e23afa8afc1af0ade20da8aec8391b0636142ec515b8252061a6a4c18b030e05b40b28d491bfd45661418840a2af20ec4189152a2ab0bfc21751539076139c3065151850a0f2a8a7c72f0f954536053808901a5452e3298842a293024c01b80cc9d9f3f547678838a28f1ce43968e00a28b029405a8dfaa287384c3415141840a084485bc8390faa21226efcddf216d44fe70d835ca27b0bfc89dc2850661380e7018914a2732aa4555513795522ab289acaa9155d44ce57d8afea2632bec580512f95f62bf2896cb23164d44ae5918b28a2532c8c5925099a1322cda893d0991671449684c8b34a12f425c5fa5095a12a3072849d093188942468488c54a11f423c62e512395522ac2890caa91565447e57d8b02a23b2bec582511b95f62c1a88ccb231655445e5918b2ca22b2c8c5975113a1322cea888d0991679443e84b8bf6a21b425c5fc510ba12a307a884d0951841441e8498c46a20b424462b5103a11e317a880caa9156943fe84c8b3ea117422c6484e379c6e28ca844d0891901421e8438c869c7f38fc52650fd8ed63b0a87dc285067943e61e583d304f6340c4254d219a56348406950f782d6015c8124f29806e011c7948834a1eb3904032805f108620d430c86c90ca543ce3b487651d86061a878c043008a18d2877c065073a061a876c839016a077c7ff81fea1d70f941eb87c2a1d3072c7a583e50f85439e725849b019a00d441a50e58a26142c41a805f1da1438e28988349b4721246d18da71025438628f85091c01437e727809103ae034a86ec5170a263c247c550db88c611a441a90d9811e033286bc53b1af614e286ac73d0a71434e3cc87caa1a31f2c2c68836a19f392c24a90a10395431672090cb09ba1b1486250238dc6408a85ec6d5217943367798e010a0e14f2865ce4100ca1352864cddf1c01431e04c8dfa9ccf399c41b50c59aee37f2861c2050475430639e8745079542fe3bd83cea17b1d943ff50bb81f2034c675823ca17308141068849106e1e6440950b79b06380285ac765108542ce08483309df7040c77d50b18a26142c28b883500be0622857cef30a8542b625c8f50a15737cc70050a99092105c41c50a781fa429604880cca14712d425c8dfc99f3047c0c48cf9002d427e0d8909ea14304a441a509f823a074284ec45310693ede7db8834a137084c2fa88369d1b20dc7008ef30ae2168271ec5110a16072a73dc415088138b627384eb0465358e33486671f1d391622f846508c6210404880ff05a60332704c1a9036a20dc2d787991c0b3bcc2d04e4783960744044900d1c87401c4244e339c66) (ReplayFast.packedGroup 6 0x35cc6d48dfca5234a447004eed909220dc3cc87c90f963bb4372872b0e6e3c743e88e8c9e0f36e478352ab98463094954c317063e37ea953c52f1c014a9630c914aa5471b5442152a185a6411294fc61921e14a767208186a53720ec084927ea5331f543fc52978d2a1a748515295835e06a48d05293835e06a47a85291a33e36247a8528f893620d2946c8490f2e368c3e4528b9bfa428c24784dca51315cc7775287a2821fe2942cee903e63f92941c849041620e2940ce4108ea3eb4421527f9076068c8bb527d87560e8c6ff527b81a6218c06b5279812649de09481d2a4eb081441c5273817e3f02938c1a91ca949be25e84b71bf949b66f3903ea4d700c442552698a8222c429d4f17906a00dc12180611e2d499e41c81b102ca418a932c75b0ec63bca931d1991ae6464a92cc09324b1497692e883a9d9320e40e89063023a04ac764526196ce09145b4525f94d205bc533525d834645e292dc7db0ebe1fea8f7c74123dd49660948f5ea4af024c41a52559b7237f2828c52520a1494e41d810924a53e5e8278f97218136b641b879f1b5a4662929c83b034645da928c2972409493e2f2900d1072087c735524d9eaa39447dc524b84823d62924c1a70479491e2a9854f1c0149160d1823ca487373c3e1524186c20a0c1e8523f90923fd48d6523d9fea212291dc80b076a212266dccdb1a5637ea91cc373108148de1188eb2a46b428c26e5233a1463e82918c373051e3b92917cc6b1ca231a290ccba9174e4864320884ca45b28e409f8a36a4570f7c1238f58a42305ac908522980ae212a780c6db1e01489e79a8fd8a44b38447cc521f823a487c911cd551bfd4826094811d025620d46ae828f241148863a091ef2181487e08e8f0d1cd548760638fc0a4371cac3e28de30a8148665d48649174d485e5bd825b16f135f66bf8d7d232d35ee6bf8d7b232548566c08ee09e0f35c478352139b0a4662908c0570311483e41a909d116e45ca906c79920e5482e779853aa4130a5c14292051085472e72091caa40f20e475f919ea40b210423092038c32377a900c7c30f8a1e2c3cf8dfca3fb1ca48fe51ff8356074a8fec7351c0147ee8548e6ea3f31e4439a861722f947de1af83671bfd47d661191e1184947ce720806500be47ca7c9cf93106937663e18dd90f9147ce8218619108547b67008f9d23d947c63548faea3df0a3c42051ed8f2a40ea7c9c4611f25478637091e0a3d7117c86a51e9824207528f3c24b1eb1471e67480db238d47964118e6ea3c71e5439487c4a3c31b7c6fe51df833a08f28eec8391d7e465a8edcd351bf5474e5d48643174d46e65c58b872372474a8ecc72523af1e543e551d5851e0dcc1e551d3973e2e6c5da8bb1226e46f689a8be517c646f46618c351d0d42a62ef85eb215147460ae8dfea39f21248e6c5e51071472e2ab81869b4333d46ff83631aae0f4a81cc28f207146068a591811b4236d46fe51c9a00e471e75e8336a38b463c6f5914a9f2f3e5c14988409c63210c364866922953c6678c83850319440e238884ca1132e545d74e99972a2eaa710cb6d16f93a0e7418b829c4b2db45c15125a24a38927b9cf731c4142468928e20a2632b34898512f959a44ba89cd139157944168828a6c9eef294c536509594a629ca7b5ca2b14793a5e5158a429d1f3a3c74b5121a2423a0e7419127a24e3dce7b98f6d9eda3dac84a8f7721224416882908fa11e3a6484491029de31a9477850899c664222861d0c31075380e7018e309d13380c7444e359c0638d2740ce031d01448670191209d07380c74151279c06449a7b9ce031ee53db67018f6c9ed7380c7b550959c0642527bbce031eed42467019090a20b380c882508f9c06423a74cce031d31440e7019102a113380c844503d9c0640f2719ce031c65470e2fd87a4a38308a412a51bf876e012a71cc3fd07f538d671a8e389d0338d44e44e899d123a0281ed03d138938c671889c49d0338c44e54e339c6238ca845d08b1929421e63890869c5f31bc7175107a20e319a743ce8718cd44368868e809c9b393474051bda21a30b28ddce4d185932f65dd8cbc9d3f2eec74f51b997723a7a8dbcb8f1745359e5c68ba2a22b2e3c5d24e1f9c3e2dda880d10116ed446e88d9114a227446c8894f7b9ef6444a846cac715b939e65638ade9c1729f47054e9194fe382a885ca7f221538fe71f8a649d2b38fc5314e8b9d163a5271cce391d2140f681e89ac9c6338c44d64e7f992e326a73ec8e71cf938ae4738e2a9d0b23a47155093a1263192887d10f1d093a068878c2e9987443c6145097a12e309a742d097185538c671889949c6b38c471a503d9c6240f2845cc8b2115421e63b90869c5f31d484351079876441a743cc39220d44365f4910c9c9b2f9c8864cbd979e32f274fcbcd19793ab65e58eaca26f2f247564eab978e3aaa89acbc51d553aa65e18ea8a2472f047545121a2422dfa741ce8316dd44867418b6a9c3f2d5c70f510196aa387a714cb531c5144a65a88e289c4f2d3c7135099969a389a712cb4b1c49388e5a48e24a24f449c7114e21968a388a741ce831c41449e7418b46a22b2c8488a5113963e445288bcb1d222d444658d9116a2332c6488c50ff962e4462895cb15225544b6589912a9ee73dcc8965125961e44b2741ce8322493dce7418b10a237)) (q (ReplayFast.packedGroup 6 0x395498d92b0a75f45dc0488f0f275e1d843b6877110864eb479288371de64b042df854126163b5c2888f871ec54eb611e909b0b7e21249d682051dd2382441b81d31de604b499291590a814eb6424909b0b7e20e49d687d50ff2405472a87bb1c7a457c2a09353258d4ebe11e909b1e1e45dc2df8091275e08241028ee9041620dc9d1884924da0474096812b21f24abc6e69374a55f08f41028837041621243cc909b0b7e382472a92210f9d43e641b88490f3249b47878f8701a6033477c8cb327723bcc6e68dcf21fa1dac3e5818b108607cc0b6816b039e37fc2058d4f051643e29dcd2210a79426e7fa909aa75f3c3c8ad8835047a45dc2df8091275e3c9410a821727724abc98992fd1c32373487e876b1ba2061c421811d1eaa0f3c141828d1bbd4bf641b883925fa1f9c72a915f232e4ecc9c052fd906e1fe46f48ef325fa1ec49db8eeaa5fb3bcc3e7853d0f3a4bf2957c5bf255e490e6e69242a55f20dc41c8f0f0b7e02449da87e71caa3d7c679915f025a04ac8cb924d1bda0f3c1e9900f1de62264957853ca76b20dc78780910ff237643e18de91c021d0480790c11de638442b6884107620a447aa919524f604ac0599229a452061a9dcc837107202447c380cd1df24ee49da93b10ff21f043da8de91de614f47d49193025a457c0e953b99e1e386487e876b030e210c08e8f55050a0f3a9d8c83710724ed43fc93b11bd21ebc7758ef3276f15b48c953b5906e20e43f38e550f52457c8cb9193276737b477953b18ff21f2c6f4879d21994ebe41c88490faa1fe46e78e551ebe457c09692c7232e075c6f6927b01ae4d4c4208ef90e8214f29d6c8490b7e20e42f287d50ff21e3c72a8e3d22be4eb48cb921b1d714eb642488390faa17942df8f870f721ea40668fa51df2432429e53ab88c6377a9d4c24510814e9e17b830d22894e96032931aa747074c0f9818ca74314e46e992b2a73f06ac0e6539d9f0e1a8c1994ff1909220e48cf8f511d721df47f8539b870e05b40c553999aea3b82969c3cd079e0d7c9695397879e4e560959393823a3d529afc8351c964d7a9c8c3851bfd4e3e0b2811d031d4c969928540a71b21241f681ab1ac94e2e82783d4a713353c1e7836726394e1e08e931ca70b1e249778e54a4470f2c1e6838d070a488a77ac5190c4a45f2997d32f1de933e667c8834a707169c2b08ef49ebb3d7441d5381906e16bc3d69192a6ff0a0c1ca83caa6fb38bc9bdcc6b244a31a29bcc0a31bf54d4e8a0820526a54dde5ef829717b9394668f80cea44b489472852f785f24bda9abc6d526ae210a9bac5af0f321e243e753739e923efa9b8c17b1501492e1cd924aa6df2dec44b8b78a6db2d9c1288b68a6d705ac4255369913a0cda9b3c08903a64d9667080d2a6c7428c26b536181264d7e09481caa4af3be4231925701994d761029174a6b7270425d89bea6b328e49768a36a6af0a049a753558a2642ba9a9d0c922ba3e9c9a8cde31c014d3e36b86cd0661492e1b683d90256492a9a6c98f016e26429a2d31326894d2e5689132a69300c405880cea68f2ea444d8ba6a68b144c29e534382d601640c54e2b9c56112c73e5341824a072a99fcb670c422da299ec7312677187c8be53398242072a988c043262137767f98ddd1e394cde1f88fc0a66b1c9c3998e00a66728e472c8a36a6632dec12c8b78a65f169c41b532d9076068c8bb532b8b061fca994cef3106d4c9e8a48840a64b22e42a150af8b4e42ba991c4a51c914c86715844d1cf94c7e29f88c10a714c766af8dfea63722040755319894a37f298bc5430a721ccc77953159bf606cc0e7531388c63be4420931185b20332987c2f5061637ea941c7db0fa24a0a986c20b10914c2e76b8541081a4b62984d14104264a4a864d15d21914c1e16a83309d6314542828e009a9b029c6fd526b808249aa684c84104fa0f4493e8d091a9a3ac2871cef9006e438c29c5305a28a034a981c36107a14c0672584d6a5ff263c2528990a52f4a5c7d952fd8a0e3802973c4bd25cd4bee66e8d311bf54be63ea87f8a5ef0bbc6fd52a59086198c95252f5a50a416a979c30110854bc60d69002a4db21243e8926ca5df1f543e88e0910714a269448836a2b7017c8ad52ed9cb2387491351bd9c4a2e745db91371c422e645d991bca5d73e1c34e80d31bfa385c8a252e98a3620d2973cfe7096e38546fe52e58f3a1f2a971c7c3118e1f327c8c3731f214b8630e9142a5bf016402e884aa5bb1f543fd52db98461b7461252d98a1a495c71e52d79f6620d296ac0b91bf54b4e1c18dfea5a33d548c352cf9c96024c26a847310694b362b69196a597428c8cf52c99f0e0b4c95c87c4a58f20dc41c88490faa1e6481f91971be6464a86fc78d0122395441c915f01fa1e243c791410426084486f81d7232e21247c3927b1d72478c42052c59fce3efa961c7c911861f32960c74122b3456486052bf850a210a95ec7610eda38026c4cd8923254aee779879d23254ae63a08840a137426c42452b7895641b46fd52a78a624a9a90ac8350c3248547ca52b59f0e1f0a959c5af1de649a2958cd8325294abe23188409cef1cf42d7926524d1470e2fc91c31ced4ab6247849d1bf93a362248fde9b53349c7e051ed90923d448cf8d8923d93b5e934853b106a3be476b4d738fa61f4477991932332) (ReplayFast.packedGroup 6 0x1f9c3c593751f220dac8bb88411fe220dc3ce924d1c224af27f8c23d21363c94102884910723fc48f18797244a3ae47f992f524a94dd69a287c526ea0cd411e8761208210e42a088490f2a3b4a9bad34522ee13b4309909b04794ee616b917ea40b1a94356917ea58f4b1c11e52b5860a3bc2833c11d263b353c98e83cea58f4ebc1cc915b106a4b1c9889067256a04841b881870796019414b88432442481295ad2b5106e4ebc1cc915b106a4b1c988884108c2419c91093b91ba24dd46ef93b510914ee61cc9221256a20dc9d7915b106a4cb42de93b8a56b0e64963931120ce456c41a93af256a04841b881870796019414b88432442481295ad2c7073245049969015275e456c41a9311108211842de906724424ad46e790fd0ed61fe40c388432412455295ad141202a3c9404882051072450484d92b50a7a4d4c6f3921b1f961eb43fc5017879e0e8480b52c7a58e20dc9d7908320ce426c1cc91771cbe082c9d9905b0242061c03288430ebe488441c92430f8a1f0c3ce87e7248e4b3470053b3a1060e648ad93b31069397e41b83991092488472f52c7a2ee419c9d7908307324b1c910812101223d8a963c2052282490c84d839922b620d422f922101221f0c7b1878f025a49b429e91971bda4d4a833c399275e419c98886a9108145fe180913aa77349a47dd8ef3030e1d7c7614deba27a210a988c36f250b0a3c1e5506785ae4ebc77b90830d4a1aa418283011082210c147922b0ed60f2c199904f06d210e4424922520ce4a1441b506790921e6483387e70f954a168a08fa70f521fe29dac3991c3243f43b58187108604741468f55079d48ae1e7889907a54ece41c924308be488404887c31caa3d8c3f3915f025a465c9d9853ca68b17048bb52f5a33e35dc8cb53afa75e437c9d792f507264d1491583710ee24544421522ba68a1d9c9a292f524564ebc04883930fe21dc44218f91276a21043a087c2a68b4ebc86f92f507264ebc090818700ae016c720818d22b620d49a28843047a48ac048928526220f5c7a58371108207541e58619112207cc14b918f1bd608f467e909b277220e442083930fda1fc43b59197200a491c8fe87cf1bc245fa958ce111ea94ee67c38ec52176033401783052772212a942c23d072604840c68cfd030e015c02d93451086426c04887ed0fe21dac3af928510724ac441b93a3258e465c10b91591bb2491a9d1d15f0ac2074a958c839047a04840c68cfd030e016c84d8091256237647009247232e06bc2b481d2a56308f41078f871d8a034c9588305277309fc8594f4390723ae48cb50df824243ca97ad3af25ea1d9c3ba87711086437c1b882850795437e04893af25ea1d9c3b88843276a1dd47c888410eda08f484d922b22ee437c41b8f4304164ee43f387410f854ed67c38ec506020a1485953b990721fe472a8f5f22be046c09391971eaa3ae41e987290f3a054c9dc4f439f22210442487991e864ed43f38d078f96232c3e453b590921fe47dc8f5f024e48927a1c2851e85437e102914121be1fe297ac23d275e024409090f31ebe1fe41cc905b25ea061c67e883900b6015c3ea8849042e45649da837107960f4c683884b005e035c65d815aa2b302447c380cd208a00bc420884b064209fc9ce53b5847a02449d781211ebe1fe41cc92f510721f544248217030e43f482d8cfd2282426c91593b4a617046c8ff52c18aaa019498d919ea45716fc8bb5345824243ba9d2cd551cd541063b6876120824ca295ac12d21ca072a73bc12d039549b60d7857d039d4ebe8bb93af24da16fc1c992210eda08f40488e77106e4ad48758e3d0a821d84779530f861e210a95acf871dae1d847794e77812239dc7c390eb1c7a1504820d09b0ec24d4a73bc0d3019a075c77c8e770a7149b69d791770b7e02441cf915b106a49b439e90411b9e374c95a90d4a08302449d7926d047a410439e839f22b620d498792b3106d410684d8de71bda37a43ae904127494c3e8bb93af24da16fc39e839f22b64c3c41a526da75e02449369245073e43f43b593450316210c0fa830f01d54d1670c924521360e7c3f690fd0ed63e2c0c58843023a0c3c98d919f02e237fc1428d4ea4db4ebc922909b073e45dc2df809124da3c941058839268a1d0480790c1108210c41d483a124f60a0c421875f24554eb608e81d2a4571d04420904f106e3bcc7758e110ada37fc8ca83e1025602e4053842f24560bdc6fd5345812245dc2df93af073e456c41a924524da082c7928837248a426c3f8921b1de64d1429e92b59df24c4c95a80cca68b437409685071e964b94700526da48a426c1cf8091109249b43a0900f218221046818d0724f60a4467592b1106e1e649a28ef31dd646648c980b30ada212c41c805702d6062a958c0af1096015c0c58cc5274e03aa936d24521360e7c8ad883501224c3c93653b9819a3e1c3e253459bce37a4833526d909220dc3cc87f124da1f2c7799313268a3d2c09693b8a61f0244922820521361fc490d9353261e3e1c3e19313268a3d2c096853ca61f034c06681d71df239dc29e521b8fda37b43af93a5a33e210c18793a49cef437409681d2a75f45dc2df8091275e1cf43b387690eca1d8c3ad90f322b6210c0968065106a43542a08e7726263be441b80cd01ae3e1c05280b524361f0c9878e010fce)))) (q (q (ReplayFast.packedGroup 6 0x46a2a2cd097186d515e3a085bf0f85513e76f944ea8ab3f543fc54538eb63e3aa28c7750ece0f2aa27cfd5100251364248ff51d75512e55b915f1571348e0668d2301ad3c8641b81a91e41512616783db22d9511e16b82d50f85511614b86eb0661510e76f84090f914dde5c8936f1c4150ce5d98ead28664ddaa20c27f10953af6190884aa7d74fac8258331066a0c4c75e543f8766212a8c4d1891192459aa1ec3f51d754dde9fa937717c64432a1dc77128731b043fb5213906e1e64909920ca86f20043e454359d5a44345f19433a26a3aac9a38baca8630fb4208542f835a0732a16c28f066550ae445855aa84f0c7ca1354299b0a3802906d20d106d509e18b91e11c1e37eaa12c8390faa465aa11cfd520c536a66948da8a8434af470087d10ff5507e1ca8ee29dfb210c30c8efc9c7f1e3c71f541d99ba37eaa0dc28f05a60cc28f6d1ed103e2122a0cc19d22ed504e2739412a82f0a5c19854159df2033aa09c6cd09a950464e089bf26b63f9c41c540fa12631b2a06c98f014e2642a05ce9b2795502607e810b09b13c868a28fc0a71b06ac42483ed271a34d4790540784a220d2855ca690a96299a886cbe5221a330c85553fba7f62deaa02c3db1bf5500e21c8332a8034fdc9308f3b27d14ffe77c846310820b4c9fece5101994fee3168b78a7f31a5434e8dfca7ef0bbc1898334a4c337ec79d82f906614d8e9569362a6db4db49308834a15730d474352a794724a9c51b50d9806a43626eecddd21563fca7fcc5250a4e3fe477953f598e63d9c717517d8e721e4c8be53f3906e15848ca5227a44e28da9f8cdf3233d4fbe102823ca7db1dc442151f380be20d428991f2a7d70afc9f4c31b06654f9e8038332a7cb3bcc29e53e38f1a4f729f0c78f07ae1fca9efc38f10854f763a086a90f854f6e9e18330a7b320e49ebc5df0bca20dc1f68848a0eb3d2c0e5878f0daa1fca9b5c38b06ce0f2a9c4cfad031633c49c45067831604ac83353d39e1e0f2a945cf0309b13c3667a8f0c9eeb3dd4956928b0d8e13527b0c3e31ec14f56086884105a60a3c198833305e20bec9ea804100624f4c9b580d3011237ec8038d2720ea21229b5c5eb2152177c424883906460c848038ce302be4daa9e9c33105f60bc48a293d31e154f56086919d1a4a37ec04480cca7a7338466e88372152177c7df53d1871e45429e7d04f08161f0a7ebc0371fad4f3641d85bf1d653a767fa82112351382e338866d0661448642487970dc24cfe3ea8f1c9ab7063c6ad8186a37b0c4c19b52f5819a3be486a52c782524b1a903d20725ea46f28dcd20725ea46e2887d2f5221d43ce879933f2241449e879933f224d3db6879933f1ed9423e879933f211d3a5674a8e0a9d233a54748510b9d2a442a701d33f1c053a2699f8e88a07b4cfc81e4e33a67e38ca74bd0f31d2d38d671a8e9c9d034cfc7404e4da5ea3932741d0f3267e3a0a886d2f52219441e90391069ed743cc7b54e87a40e3a1a849d207212546ee97a91ba99874bd46615097a5ea425a882d33f21e644127b9d33f21e63dca9e5d0f3145d4f268798a309c6f38dc52550b5860242d49e14d5b9ab633dc6ff52f38cda4bca7c1c6a31f054f1e84d8ef326a620da73bc5131ced4f162df90d4a7870c2418287f2a783144c86a52f38ce219949798330a77f16cc94d5389a7120f2a9dec7670ed2061a9ddce4b0936072a7d4cff5109217ac2f288371dce20e29d8ceb30c26426c92253b783ba034a777ceef106d4e0617d8dfaa757210430c93aaa5fb061c0c68cc119fa212a957cef9006a14ea87cd0a309b53a2e0d382851d15456676f87991d814b367758538a76721243cc919a9e1b357c7864e5f87ae0742841cf5524553f2e2858ed0a437126c28985869ac7390423c8186a473198c91c8d62a4130ea41b183d2a1fb093430d8840a3a305848e853b59752191c5d34ed387c2479a92ac83b01fa45da8f3c36923cd3a669a38e989d170dc41e54e3b8d8a1f743fb4e3f9c96161499c515f836a457c41c4e959c6e3a545278e3f146e221c51c4e35a67e38d44ec8e3b1d154d1e5de9347177d4bd660282d7180d481e6318f0f18c138de71b90f3944a04b4513533f92224cfc4208469121d4cfe4888047121d38fe5248e3e9d173a047455261a4c24cfc420531b85aa45fa960c0911a8e4ebc3b888430fd61b5c0d186cd00ca08f4075909b22fe0b0496082cb1ffd4d462e190d70a764d443e54d479a8e4ebc3f580910dae1d944218065263603ac0d18765108601943b1876921e608f40c5812b213607d4903538788c6410a6a3c1a3275e0e6436b88cd10860a1403283cb1a9e0f3c7ed81870316351c9c34fcd835a3f32902c6a50d5a4812926c507106939167228834a75f068c9d74ff196ce09345b44f918b324bb47355375837a0f640e081bb1faa3cbc0e988390faa4e327e6c0a51f8141063c790d71df203347c39345881a1f0a8adc0cd01ae348c6708dfa9acb359442452c78136072a8ffc11d23fd35b672c8540a2e345c46b69042a75f4ebc96387690ece43cc86f915b025a20d49a291eaa40b0a041808330a58f4b1c9d787750ee2210c9029177047a41041b88285079541063b888430eea16f4820828526220f2c420904f1f9948169d792c70eea1dc442192050eda4d14180828507960f3c82787c50f86) (q (ReplayFast.packedGroup 6 0x71c1f181c907c20f94a6b884129c222547e483f31e9a413c66f8f87228a33647b7914925d620d428984930b0e41842b58ecb1071336641b88951e9a02a405785b71f9248dca6985b7246e487c70b8f87209e0ecc7aa83b1086639c434a869d1bfa33648308eb320b24b4c7a7858699b3059c4258cd907220f2a738c28f05e20cea66fc2d70d4a0a3c66f9237250a0f342138e7099bf1a9416b8ef10666109ca6ec43307a9538641b85b71cd63fd41088e6ea9af20dc2db8d0705ae1a8c76f8e6b1f3652ec7b79144a99f108c1eb85b703820f8c0e483e5299e535c4208d071dbe1e64a7094dd28ae1aa416b80d2a9c30f5c1f294d71082538416b9456a9c30f5c1f285b729ae210468393dd0f323b7c0e494cf01a6108c0e083e329c2337ca6d8eba99bf538441c8799109216dc10591b4a9c30f5c3cc88490f3e3b7c0e494cf01a6033465994d71082108c2db81c1038e0f8c1f083e50ac2538475d91591aca33b4189900706420ecc8a28cdf014e4fcc29591af0b6e515c90d869f106a428c019884b02ea05cc8d554e18ac20f5c3cc88490f3e1e740e494cf01a6033465994d7108216dc0e383e307ca3ea467581e529c21d043e1869f0d463dbc89e84e509be428c42194df106a3b64019906f2356511492385510a9614548fc8d231e1e414470692fca88b16dc8da94bf20b141be10591b4a9bf126ca6f92810b0e146c83783911ea21774446818ca0df37a46fa904d20de1b5ca2254e18b6e184aa6fc49b21c2161aa6ec8490bbe3fd4a2694dba83a3efaa68c47509ad4f067c393c0a9af535ca6894cf084616dc0e083e303920f841f284e109ce49ec14782d31e160cc49e0914919ba109c41a921b0ac220e47df8fa91a9e3b2a972c72b25c9535ea6894cf084616dc0e083e303920f94a6b54d9851e0b4c1828330a9af1384273927b051e0b4c1999149283a20d48c285612435535639e87caa9a316dc30994d121365302a31c6d7060a518aa69c391245553462db8eb2a83b34dc694941ca99f487c2db81091d6548f667f884aa46f487c91b54bb8b6e52d4a5d923ca99b15ac2c353c1819a45240218ef9278220d2a65c281066153062db94c0a90b0c6c19b5481a28a5204a4254c98f32208c3e454c7843e3fd441b85f51091531641c8849082e530e9338d64a9833acc0849244a97f142ca3f50d985aa4362a5ec03501993c5636b8301060a3c544214eb781fa3ada958d04f1dd64ac41ea52d3a5a6142c0e954bb845e487c2db88231fc252d441c85f5043e20da7d4c22d1f5239baa5cc49b006a20d2a5bc6970d361a648228840a96b487c11791a8a51f39040328061251e504a9d2cf0d27494f567c78eb31cde3d047a38fa927a952ce7208065092a1352a58c5ad0f3e1f1298cc2d701fe0cc26d8c0b71b624c6441b5189a312210285bc3ed035242daa18c2d5286150fe1d8943ea7d303fca56904b05824fa2a57c2cb22d952b619a83310596401aa55cf8701a552a62df8e6ea94f01947d654a589c2184aa51c04301a138e67aa8d651a4e461a73ac43719de39d41128e39044d440e2379102a833506441d54a1882a2122a4fc1a31f59476e69391daa93b1b1487c4d61a36235847df549b9d9652668318d3b2361525e5c9936f172152567d28dab1fe5522ea458838a927438c4204f439072371c3ed8f42a923487c2ff948fa13645d2856c8390fba42b2a46d04f06e20dbc29c884105aa495aa45c7d50bca3d426a6c3150622212a691d1950a7a3be46918d4d01ad4cbe3ce932e9e0f212441b920d0f323c1c78e5489a90e026404491451e76033a8e7c4150836473aa43c0cd01ae029479d52f588c643528f5d1eb25e937be6f78f1ca90b37ec8a280b9241943c601a902fa05e43c2a41c1a722ed5206053920ca8ff00dc95c9387806a471e77c8538a10f1b5c87c53919eaa0f3491583612721424e84990869c6f38dc53053c99c6e297a71ace3527914b4e28e81351069487e274810b10754bae34a92ea9b5f1a5c6d74f919dbe3e429a9d09b26a5352e6a5921ea7ff117c9ff536ba6d64b4a927c5eb249d339667291c69b2b18546ca5471806a51c29f1c5b927c549b63c7926c9da70e2476953c18b6e4f0292bc46724ad4b3e04892cea1c7010c871531388be4c4a940c473250147ae2e091eaa2fb14548be5449813251229e7c78f279d472e09691caa6434c8441a508383460e448414d959b2e365441a8475255a4e1aa3ec83508ea410aa3dc8270f8539a6827873d1cd151e63b287f2a6ef2e5c5cc937717253bfe16a82d71dfd51de17882fb228951d62f2944ca8e720ec41791b4a8e33be40218f95108151be3b286651df951b676387cea20b1d9440d87f69b4f369c3e54da5a2ca36946ef5383a70620da81ec83509364f2e2318f949d37461c44a91829d2b3a548468e35279238dc52f8a7922122b1456c911322023a047498e9b2796291c52d8a751ee22b0c56a911d222244a45ba91b7207a3a3c74b8a5714e23a845608ad1223e43fc84c8b7323722dc4711912d226644c45718ae12272414c9a69104a8d710048c1517d8ed6185c8be5433970a2e045cd8b97176e50caa34c49b28cf11d426a5465824620d283ed36d20fa210aa31c4e1092e1352a30c8291f0137466e98dd12085517e7258091282551763c784231faa1feaa2dc83b0bbe) (ReplayFast.packedGroup 6 0x426c30951759dbe1f128a1d1430b5e45d408492c31072082c0d1823ca587450c94d85df2585450e0849175106e08440d1823c9ad30754a6081d2a0cf0bbc189833ca70b495c98f521da00e461a96fd2df22dd4cfe09681caa2eb068c8ba53ad83624eb2931d4a7108545d60849175047a498c41c8205106e45dc2d692c2a4c721243ea92630dee1ba48ba810922ee1be478e87b70c2545d6084909b034608f2931d26322ea042441b81a327dd45d641c929b10921bdc37c85e50b7e184a961c6f70df2184a931c8490f32498c37486f10dee04249619175107217bc99f5175909245d490e9384a2eb21243cc90b922ea3c7290ed09b22eb17ac8ba5263811202649318dfb1c2a024404988351c961bc437b86f90dda4b3c90e883909aa43e472084751086419c33688411ad220dc3c59143048a3f7494c92870ff221247ea900728793f761ce82ff1fb935a637686f901224b3c72584d51c82024c41a84751086419c330846d1ad21bdc0848e7120a2068c8bb521d8122392c90e94132535487637686f9259e022493180991bf6024c41a86f10dee042472084751086419c90e883726ba0814790873d1dbe0fc42df87c4a43b1bb437c92cf012620d423a88431c82419c330846d1ad21bdc0848e7120a2068c8bb50518b563f142f490510e7a49a2738c1091ce2067411e909b1f8b16ac30952638122024c41a80890132392c37c86ed0212344c9318837259e135472084751086419c177866d1f8a487442093df05a634d419e5067852e068c1ca9067293d487642186f70dda19b47e2884105a60cf48038d33109245bc787839d1ca54f7e41c820503523efc7f38fb2a4c7498c17886f10dee04249ef866d1f8a199c420884305a60e7419e8d35085e1e3c1eb873d25c54f7e37686f9259e024c41a8109052e068c93f839128be39048339280a4c7024c41a86f90dda04249679263052e068c93f945f1c8211d49408843025604741ca931d0315498e37686f90112026472586e90dee04243368fc50cce210442182d305de0cf48038d3324c61e0c9ef8f0f219645ba9efc109265a21246c085eb0f5a466a931c8490dd21bc437b926327661e0472e85ad24a5498e2f592529b5b36b49318dfca99316b4a64518980863be48c44fa18fe637a43fc54cd8a26124ca6654418ff223343fd52a181fe4a82738c83b033a3c8a8f5c5bf23d54d060499340a2a72e0489a8b9d176151160d083a107a54d769ae883a9b0320b43f94cdb819a336c0674e679b76463a975c40303c6034a8f8c73510814cbe41b8dc7265d5306a6091f11fc153068f8810910753f8641d81a322ed434e40f90d2a03f209ca31c6a50f85435672084791f15458e77c8035297220d428d8f94a99f20dc7a688951f354f0616b80ff066d3e1e66e8fbe9a8721246a184131ac9535e6fb91aaa3e320a48f853d585a645228f8c3d70b6e0f948f887c3279e515c8f7873d0b6e4f528f8d1f129ae16dc0e48f870d46210477b93c09f0f47c41eb8f8729ae533c41b85b70382071c1f181c907c20f947e8873d1dee1f2c06980cd228a3be47b7884922c61cf441b85b71cd6054486a853b0a2a3e4277bd21f02123aca8f8d4cf106e0f8c8f89145018e0bc477b54bb99de4bf28f8c3d70b6e535c1f294cf038247c47e88fc0a3e30f5c2db94d707ca47c442086a5051e0b5c0e38fa929760cc489e842728c6358c42154d7a9ae533c1eb85b70382071c0e483e5203e3f0476f87cb1fc248dca5594c09fc30e44910501f9f0e16dc7d494bb01a603643548841006e3bdc41a928128c5535ea6b8849299e20dc1eb85b70382071c1f181c907ca407c7d494bb03be078c9278fe125d6458e8a28e1729763e1c06680b70b6e458c4208d070d3e1a5c76387951e9e399c2b590a32316161c6c094449ccf3b9c41c52eb9f0e20dc97588391cce454a7f0c1c705ae1a9477b913d084e518c6b18842a03f535c42494cf08460f5c2db81c107c607241f2901f1dbe341c4208837228a3f8435280c722c53f8641b8fe1228a3e1c2db916325d639c28b1c2f128353f8641b91451f0e16dc90f8fe11ce3385c41c8fbf283a039c0718e710d2a458a80fc1c1299e39ac65d94d7109220dc21183d7038e0f8c0e483e107ca407c41c90631f7e3c3467d941d198a339c7c3914521da385c0738d3128820cdc34a91639e9e458aa20cf870b6e487c91b94410d461a544208f4f24563e849ef54418676041ca20501f906e407c90e8cd8a03f16dc80f921f1fc304247f0501fa28a385c05b80a51f0e16dc06692eb1e160a3c4208d070d3e1a5c763879521463d3c2b5918b0b0e3604a22c5e50b6e486c28a88351c02511480f87e10bb9535ea678837084616dc0e081c707c607241f083e529ae337ca7081df20c2421c7c3914524663dbc975c6a325d621042b59149106a144c2498586a46716dc90f8313021251d48d4508783be41842db86a90d321a844208cd9243e48dc75a8497210e48cc91a88431c824a041c78fb6a0c3418c7df8f0d283a111a66cc6a910821a9414786a105ae1a6495a8ef11e161b5c270849719ba43e47df54e1906e16dc7e094bb1d3a52ae25894aa99bf535ca67883707ae16dc0e483e107ca3b7c0f38fc91a0e413c4208cdf1f0e528c06880371df21cdc41a92ed0a26150aa6bd4cf106e108c1eb85b70382))) (q (q (ReplayFast.packedGroup 6 0x4c62a54d4a910753d0e6e18f42a9eb1264a7a552faa5e20da8f3c38d23cd5506aa0883aa67b1d8c99e4e9b9d362122a5acff72969520ea41883a9da704cc769556fa56e2122ab6cf3b260951e636a94789ddb212441b85eb0b7e3bb48d1556b94d205c453350ed9fee493c8768fc0aad3177c7374dab90822e4c9988daa9f732b4452b8fb8aabf1f4caaf55679bc6470aab2c7330a3214e2907c5070892483aab1cc23284e3092ab0c3a51bfd557e36087fca9eb1a846eb52dda06e4b7441c501f8b86407a9b7cb9f26de2e4a751cea329e955760bb91b0aab7403472755599926422a6f7c8490f3237bc9d9520da2be40349065557825a048429e55558252026c0e554398fa650e289bd13729c544a689494e6a86b2e5ca1a4e2b9c5620d26d9c7d30fee36cc85c55538bd6184aaa8d5211eed4d1e42485ef207d4cde05a9336997b046c0d881d29d3f3a7c65e934717693c1e3ea8fa51e0e37cc2ee4e8d9d1a20d2aa7d3f90f915536676884a9e6f3cdc41d4fb994e2540aa8cc5eb2a3220da79bc5ab1e6d54661f7813d249d388e5c58e23222a54626f4cde71bd23ee2aa5c7371b9e1f2a90cc8c523493dae1689148a64f0b5c35193269d43465c8ae8ddcaa1f20e458492d3225a543a77ac7891de9541641d85bd2a0942660908edca8171f443fb4e939c6e4424a758ad922163de488d91011c1a3a04749940b1482297453a8f7129da2b5479690ff213253a45c5911514ae29c475094f515a244cc8968e2329e62e1c8868ba12a16424489791391eee3dac7478e03131e264425384a9243155263af876b1c01475e7008eeb23ad36b67798dacaa8f04ac1f081caaa8b20ec2df951aa3cf04bc8f3536d8ff24db43fb55439d96550c6ff4ef58e6e1dac77a5543883a418a7b3c1291ecd35ae6b58d6f232154967479524a387470c2fb4fcd9f9a20daaa0ce6f117e4692a9fc83925ba1554a12553d9d26502a99dc73526754ade2d692b6aa773fdc7df5539a2be4034a125537a40620d2a2dc5ad28b5480e0218ef90e7a480c420553594e2540c5685533907616dc7595531907616dc73752ff931e264405c92feaa5f3e144498f9a9a87099c8b652b78f32341a681cd031aaa39d297fc98f13224bfca0692b69a7f34fc6a1552d835a533aa95c2f3237954a67fb91b0aa4f03fc19180a120960cda83ed07d212154967b5907da0fa44baa91d35b1c0540bea5e902f019944d689a94e4aa433a3c7b553df9092105c9ef551f8fa61fe2a8dd51b10755476534816914cd546e40e8f52aa1f3ddc711913929e644bc5c390912a1d5466a798b872a1d545e05180d8aa2b388ca798b872a15544ea7a8ea324be3ddaa88d1ef07a93ef602f8fbcaa1f2e84a85550d81fe5362a85ce25173a4ddca1acbb7197a50d27dec1a11f79448e89194f0a7eb4fd48345509872a4542a83d09929d1507e142941ea5a729a49238a66a0f721045c8907b17364b4a75ec3231d79541641d882909c23aca7dbc3bf230d481e9038e25292e2e747db4d818d923602a81cea129e93a5684c8e2329d23a52a80cde122c953fe40e87d5288153f68d591a11faa5132672c0dd19c953ee71194f2a9f30ec413f83cca9ef3b2c846811f204942367658dff070a062a74ad4f32219512e1c2838d1bfd3fc6896912b161244bc92f907d9eee44e2a07c1a327a53d9e02f8186a127424c7b3940ea03f1cf480f5071a0e241f47f8944b1d294dde83e9376a8173fc4a055207a0fa41c490350f3a8963fc483e90f2a24f512c7f891269edb512c7f88f6ca11f3fc48474e8f9fe23a3a70fd07d1c3d388683e8e209c9b41c47264e83a8963fc47414e25a0fa38928ddd07123753dcea258ff11ee5440683e9100a273512c89c510ba216512c8464e79a896442c73c54f5a8962b02a79d07d16e153c68388be09c6f38dc53c4e359c6a291aa77ce3714f553b6a258ac2a9d7512c56254e9a0fa2dcaa73d07d16e953968388be2a9c741c45f24e0d9c6a29128a9cb7b0c622de26d5cb9b17023ede5db8fb69b6f36dc6d551b9a7ae3b2c41c51fba3f620ea863c089218d3c1e41b85ad1e0d44368388b8b170e2e845da9137197a44348dc8be3292e454a691c1211d9947e61b881a707a541be1f68e6aa957487ca5554df835246be04881d2a7e71a8ca2b54db8d463eba795c5bd1e55489e9138a38a5a72e047dbcb97286b41c4a1a52338242529a819c4e71066184aa1acbb328694f2641c81b31072037c7df4e9188f2135a815c31b20554db63f793ae9c0b381441b5411a822380a885ce3722164db441c8e9121562a029b6ce3724be442a71bce351c6e29149b68837279248b4527536d9c6a38dc8298a44a0fb41f4420936d2066210a885ca792215453e4128789229d421e30f9042a0c309e4143884a9c6b38d47f8ca01243e27fa819d0331fe220d267cccf91bfd538670a90a2a6ff413c39e937ea8f71a8ca3d53f5a7ea422a95fc6d5257e4d3a6d5cdab1bf9337e3ed87f69be337d46f8903aa7130e541429388a03b0a5c142884308f2407281ec8350a2640f266cc8390ac2428c7a853e5a28e4f92a4fd25f14e14dbe5c58b9f17422e449b78b84a7bf0fac75d533d8f26147c99e54078c42501a828cfa11c0139c630b8e00a87b06a481a507197be0a5c5ee530da61a41c27eed09b22823c72961d177047a) (ReplayFast.packedGroup 6 0x390a734ce6928ba223c7f551a39dbe20046b2545d9cd21e3c1ca88431e1e20a436a87f2aab74db407f809124f60a3ca0d82d319c2556a96ed17123014c2e09081d30f1e4c2c96e81d728ba35928c1c6d706561ff47ea91829cd339a4414883b03463faa734ce691076068c7f54e699cd217048d181031e65468e73485c12a0a13840d192c29cd339a4414929a9cd3494c3c78e6910863dfc3c78e691086468c2df936d01fe0244ab79041109253fc41c94df108249ec9ea941b051e0b4c41a86d705e60bf477a93ff1e1645149b3914d106e04b497285eb0a86484c77995490fa21ff2a6fc5bf01fe1d0495b8eff106e436ca6f812d0a7141063c791a32ade4db407f80912082210493d93d528360a3c169883505e60bf49f493ff228a4d9c41b812d272a4e2c98f50418f1e468cab78e69108616fc9b680ff01221d04a2b8d0720820b5c76f80d3019a436ca958ed72a4e32cc29c8de3025a55249b393e9052a0a3c8ff88370b2e16449e193c11a5202ec05e91bf0092017c76881a3236947fe04881d30f1e47fc8a281d729be0f9c41c8f5529fe5174760556fa6da03fc04892a120b606840908841030e515c02b805b05ae034c0668cb302b20f2c1e9827f19fe41e442588372a4e55ba734d36d01fe0c049dc941b201f515c42051a38b7e4db407f878f0e7a1f0c9dc94791085556e17e8f0a9e4f4fa44244e83a1e63a0c5cc8bb31c993eee53a94eea8c7290471a5483805a212a726d0891c994aee41b8dc725754db6413936caa8f16ac41b536da6da0e44aa394830b860244a3181a324423eeaaa3d4830b86551c79394631076556c8d1554789c6520a793c84928c6520c2e1936d01223c9c0d18fbb2a8e403a7ddcfbb03953c9e7939482a8c7520c9b683d70f1e518c42085c30d4a43ac7348f26a90703fca41883b03464952aa3c1cb2a8e4e4a9bbc12d039534866908d291d75520ea4188c326ee3fdc9228f40a6ef4db4a418741108239a4a4188c31cdd50364c78991281a4b529d3c091274e49eaa41c0ff2905425e8068d64a1db20e47fb83d707c20f8c3e58edf298a17ac806883721da473c7905483a906425c048937726da393c41b915b05ae1a8c99390a71dae210441a8ef9006201042958539025a143428c8f8b20b2072c7a581d32566015c0bc81810f1e0f8467b92451c3a42ec3e592fd1bfe49f476f825706c244fa8adce4f106e520c84b809126ee4db487590e9039e04b429c8ef9214e035c670915b01220e44963842f106a118c98988411cba528479f515b81220bdc186915a9c9f520c84b809126ee393c16b90a701a63be429c812d235e075c9224e4fa906425c048937726da43ac8748e4f025a14e477c80d703ae4912a0cc2d7106e4b943ff87db0fba380486693f90ada3be4707919525aa03528e3cd291a5651328add0eb21d2073c8ad812d238d520e7a090978b7e20ec0d192549d3330cc74c9096a8c71d04a315377a6ee20ec07e9482a6ef048476e93772831482e75986132136482aa0cd36d2832170435290eb279e47bc772537782425064352936d0b82024439e90e8a8330484a0c80fd01224ddc41c902d243220daa0cd41901223b149bb936d197a048441c80911e963b74816878f106e532442481a71d6d32f609080911d8a4db49bb8839197a3d2c76e902d0f1e0f8441b85ad29921f244248edf082e35947fb84e723514dde9bb883b01fa5062a9bc0352a6d4dde048937705ae3b14351921f01fa2104a5181210122516c41b804303a607641b981a102b54dde9bb90ef106e04842ef85ad1d4e02449b68f4b1dba3d7c9d18f6307c210a49e794c9109240cc0d383d31d6e3d547a18e111dd543be090937701fa4b040488f5f2492450436687fe9d4f03f4960809126da04840ce90991d4e551c7a586cd03a63d7c87784290ffe210c0c681870faa450491c8cf7109220dc87a92e310821cf4841537789ce16fc759552d906e0294a964e259c4a4ddaa71c5ad2ad14fd69fa8848a2133e743e8903a9d4f067490554f1872a0904754c12b06d23d62905c0fd04794cd699a920aa8c7170ca315437a86e39ba75bc0fd220d486641d921f24323ada9b6d36d24a539367558e4d186a443c74cd1231d323aa2743c8391d0e074c0fb81f329854eb69d68f551d0f04ac1ec81caa20f082c11e5143a2861bea9b6d36d0b56441c0d18f409c6318a4718510789ce4db42d5910701fa08f47fb8612a20f4db42d58f40aac30e146a5cf551a9637fa9bfc74126fe210293ed27d10960eb4ab051bb9e1e48aa6a5c36107993cbe7659024a80b46bc0e581ad28093ffe41c88370352073c1ed8e5b1ffe3cbc0948835262604b429c904f1dce20dc41c81a9236235840be81771a960f4a9b6c8370b7e03fc3668f4103464db48a0823ca8b351648dd91069c9b39347434ea99d5253c2a77d4ef1d4d38de71b9108a9e753bc8844e359c6a297274bce3514b538367068a5a9d1f3a3c74b5125a24a53ca756cead29c53aae75594e49c5338a4a734e279c4e53a2753cea729d5442688494ea9d4b3a94a764f719ee253b29d8d3b11fc1550eaa18838aa4f02aca934e759a4e39d271cce391091352e0dd8d4aaad355a441d53278d4a4c9aa2dd45b10753dae90f8f6a9a07349c681540f8eca503a7eec2111fb94e9669e93a4a65f370499753198d46)) (q (ReplayFast.packedGroup 6 0x39a43c68f0f0ebe3d9c0c38e411f254f76734878d213220ec9ee82d728ad4f7641d8e69213254c47fb878d0b6e341ca6f90d5066e0cc49ee92289bb3200476052299a0a3b7c73490992982071c3c680d3214a33b46598cd722fe210ca208fd51002212476083b307720efc91454df9cd242643c694df25824f0aa6fc6d721aa39a4a60878d107620a4a6f87f89f2720d473484970d523e4c6ec90e0a9bf20ec4148e690b6e1e34a9894df108249ec16b8329256949ee734883b10520a3ca988fd50b6e0bf41798f3324f547560d091d4a4f749ec9828f0b290a20daa6fcff71faa39a43c688290b6e0bf46838edf289e20044249007290a3f3286ace6929821e3441386cd0fe6351c734883b0b6e3d0295ad44f0f91470639e90e2a06f207479b55558e7e14e29d9d08b1cfd4f963af876b27c955a62d595689a8335049d9536da8f2210a734ce6926da555481b88cb2a1a21026f2d20f1091459642188351082186423191650256555c6f28e73106e1484aa48ffe9ce7210441a846310861864066930522da034c73980af23820134024503781fe024481b929aa96f45146fd883726ce04b498f5037a06e4db4aaa82d71cd20c141988297066e52dc2df93b91df64ad442188411dae436c29c90d7025a072c7a5936703a61e3c1f1915f200e43544248823201a341ca6f8de31072210c30984cd098a3d449d7914b0fc239c2a5bd03726da555416b8e69060a0cdc1988d05052e52dc9dc8efb256a0a5492481a71086210485390bb1db2034c022802f106a1864876954108f2460496e8e0f025a3b747a581d30f1e0f8c0eb9007106e212495bc823256d43b6090839125f940de0488e69107616fc81b883721da20a48fd50eda06e20dc41d85bf1cd20c141c8882929c610bc737878f21d940de41d90370b7e391441d936d2aaa0b5c7348305066e409c0e98849201a4792722c12d0252391429c5037812240daaa0c771050a210a81bc83b26da555416b8e69060a0cdc81b88370b5a3ce442495412152521480383e3072210baaa0c83b105239ba81bc12110764db4aaa82d71cd20c1419b90370396074c813883907c606b442485e510465504737956d0f660c5c90754859fee177c9e45555aaaa20ec0d18f22aaab5554a4280ff10524db4734830506620b4c2df936d1cd221043a090eb258e20d49ff8091039604b429c54859cd204842df8829290a48c439e809121d152160908e6910821d048758edca04b0a3c8f7829727564092813d36d060a409c7b7948520bd55561428843052e20a473485bf051e47bc9d590eb2aaa20d2a17c8372a5a52240a6942ea7eb4fd47575069a0d23aba73fce7f1d5d4fae1e693eb07953aae8448eab198630d474c9092a7670e1476651859d964612812c2851085483e3ea85e51e39557e1ea888f07994fae1c68f549dab1d7c66f4fbd9af24272a7ac3c9078a3d9a7ffc8430daa3bf2734ce691076040c93f4e6981fe39a427085c1105254140d192c2a1b305f40bb931caab7141caa45099905249fa734c0ff24fe39a49638835213202440e5812d039e16fcaad88410e82118c29c4e699cd220ec081927e9cd303fc4148e69081a1e3c9b6917f10863dfc9b68e69081a45fc42190d910521e3c7ff8129106a459c19893c30b8220a49608f329fff4db4734840d22fe210c86c882908160f64202878f1ffe392c045809b037a20d4a7a845f1dea3ef476a883922ce0cc49f586d701d2412c42487fd1e5e3854aaf87d11c3637f49078e00a2cf0a5c14791ef27561aa44204fbda6da45fc421809b106a3bd404588291e1e1d947de916706620ccc68f93eb07aa03a48258849244a409418f8f0d1f3617ac9d94fff83a63ffc9b68e69081a45fc421882920e93ffe9b68e69081a45fc42190d90b8220a4205878f1e1e4b043b2875f0ed63ef48b393d307aa3ffc41c93ad10924ca68068e089fff1e3cab494411f524dd441b51678b8220a414b828f23de210435484670f9e459c6f09251a1ae55227decf0f03423ef49e99311244220d442086a924a143664148e69081a1e3c9b6809101fe033477c931b10863dfc86c8fff26524f0c1985329824204b42df91ef0a713ffe9b680ff2636210c09488351dea103404880cd1df2048409685bf01a60f6c3af8fff1e16029499485429fff03fc2068091019a3be4090812d0b7e47bc29c50d9a6da39a420680ff0122034c1ed93671e1647bc14b81d32ab6210498d88430b7e03346598ef910520f64202878f21b23ffc76a8839035243dc41b8e5b20620ee48c1900d0f32557c944946ca06302440e98839035221049b680ff2636210c2df8f67030e063441a8e4120623a1c30c93ab229636d490691650d3e36c272dd36d01fe3c2c14a827f1052066c1df884b230602b49064fffa6da03fc98d88430b7e20a46a387650ebe1dac07f80910a763bcc41b8fff1cb650140eb951b271943669b68e69081a03fc04880d307b64d9c78591ef052a0a5c0e9955b10824c6c42185bf019a32cc77c882908160f64202878f21b2055c81788350f6a52dc34f861922ca54ac76a930b28ba0ee48c1920d2abe36c2a2ec83903a6416c0c38ecd1d0e3904a8c9289230154ae787876520b60f4c0c38cf719823d5493e8849015a02a49065183a6da21248c1952b23913b561ed878f26da4f0c76a83370faa) (ReplayFast.packedGroup 6 0x23347335383906e177c3ed9382a90b521473450b79a1e0f6c20890b703aa47a40949164a54f39a4a9985b3254e068c7a352a781fe435498d88431cd20b543c693db254e459c850548581d6017c81e504b906e39a42d993c3261e412c779914d290a4662953ce69092e03fc86a931b10860b5480c884108ce47cc0c38f0f0daa1fcaa6ed4dd06654f6e9e993daa76b38dc56c8f7922223a5c53a8f7115aa3cb487f8e2922163dec70f9507171644547478a5714e2540c5689133225a53ec5c3910d1742542c9da9091254e549280cc0ff20323c42a11c807109141ae0c3838d1e5d50ae2f08e6ea3833be4a444cef80ae03840754d05866e0cc46828cef109554ce07f95332381481e8fa9206aa6739a42858e690b6e1e343b3882b2a6650ac309906b0ab6133c26985870b8e1ffa835ce690b8a17242c384d10ffd50ae73484cb099213342ad85870b9a1ffaa99ce692a66040c41c8ee9034608f2a99ce690b6e1e343b3882b2a6654c4a158e69099613242ad85c50b0d50ae4158e692a623fdc2db95330f1a1d9c41c8e69099250ac8358586a857132c266942b28461ffa99bd337106d47068e0882b1cd216d427093b0a41f212419b8317241d4c1e2d9851308c655528e0c091238151d69eb9474a38339a42db873d23820b5c98390e301994c1e39e91c105ae21049838ec31cd21e3441590b526324bcc14294f51ffe20d28e0ce690b6e43548e08841260e3b0c734878d105643549c3812d2786529c16a8331078a43929c3d0d505aa4c1c7618e690b6e1e3441590a51df24e1c9e2883524664f0c4218e0b24053b0e3b28ec31cd216dc78793bd21be3d9c09692f510694c1e73485b710561e3486a81a307923acc27390b5260d470673482d92382429286ac09121aa20ec0d19176a1ab4354734878d0b6e20a49508f931a8e4f8c420901f1de239848278e6910521e347678f33072a1b544214f33905216dc94281a31e65407e414828f203d351e9508e69105216dc6a38f329f2720a4734878d27864a8486a88291cd23e4c9f188410f1a4c3c78784970b6e351c931920510861dac75984ad26a23bac28285871b0a150a931d263105239a49f18841092e16dc3c68e610f9253c47758edf108648842828fa90b0e15a46c28f2b060a20d4a2091e71faa50dca614f939e1e3e4c42091d524c720a4734878d21693e4e73485b7024220a40d08f9324c54a8695094db105239a42db90d50f1a513c16b90451f1240643f987ff1d9e0c3c21693a7061a543417b88431ece439441b869d106a3bd48f594190f5e3e5c8108df51b763bcc9fc94df1ad6161aa0cc8291d9e1fcc216922b10863bd441b87cb0f3221241d49395030e0634720941910723b340b283691eb238c49f55419906e20a43ff85df0fb63bcca0c4f8985ae41144148e690b6e1e347d481a3111e406475995310fe61ffc767830f274e0c34a86842505ee3e2442188370dde5214732903729c637ec827873724ce471c71c80d50256479c7ac8ef9106a18a47d59354a89f4a84a6d88291cd216dc86a878d1cc2413ca27873d20321fcc767842d051e0f2aa27c8291cd216dc3c687c91dbe398482792a129b643547d4819b0346223ca98945720321fcc3ff8ecf274e0c34a868425286e513c17b88371dda37647608d0b29c652149ca88391e7e37ec9088d25064e49ac8ce50198dae1b34a0d530f8dae1d7c9878fa0a54b087442452a1a9b64a844148d471cd216dc7a0941aa54320a46a394db25423c3c73485b70f1a1b5c95282d7203253649dc828f05fa0bcc7d087f910864c147ea876b106e4b947798e0127923d9c910883527fe43329e4c28f105239a42db8fa929c63ca49e48f0b01a940664148d471cd216dc7a04f899cd216dc16b87af21c64292952c8291a8e536c7878e690b6e1e3473087c9254a0b4c7939220a9e31b5ca788283061e3e843fc92b1286e2122952c8291a8e39a42db8f40a5434a84a6dce690f1a20a442094db254a0b5ca2b52a5905239a486a878d27e645fc9e188431b031b54767c7f30ffe0e44767842e99ff33fc82d54a7a94e210c6c092a51f11536e734878d10522104a6d82d728ad536e4148d471e1e39a43c685b71a0e536c9f9917f10861dac3af90191ece40f280cd17f10861d0473485b7034a40640cd8f27066e0cc4075903d1a0a34dc674812903123314425802d2912035441b8cb9256639b2793c8291cd254c48bf88430f1a0bf418282f3260a510441b8fd51bb22004a428f26a9b7536c787812120b6068406980cd030e32cc01f80572a9e33fc9608337066209fcaa652c1905239a43c693f299ff068467f83d306c60dac8e8554f9e1e04840d094a71086034c86a81d519c2033401f8cb31cd21e3441485b71a0e553c17e830505e6412c9828f0b288234a4055883704fe3f5497e907eaa9f1e3441493f2a9b739a43c688290b6e536c7e3876510860c041428330a03f407c39e833105ae1f0aa6fc56529be553a9eec6d708561fca6eccedf107616dc7d483bf1bb254c2a6fc79f0aca37f280cce6900be05e441a90b120314a9602f88351c821b3495255018e52540286ad0d529be4f74960884105a63bea960d2531cd21e3484c92c105ae515a960ce6929821e3484c93dd25821fcca6f90d506620a1436a8842a7bb537c86a93dd10820b4c14783309f27))))) (q (q (q (ReplayFast.packedGroup 6 0xf649888ecd1082386c6a792572a9247bc2df90d6aa330f5c3c7932b0daa1fcc3b58f0f1efe33e441c84e105aa487c1ec8ed906e20484a8c81a123aa416c41a8f1922a221046d08507207a056ca388e4b1c123f929ccc835255a37f49cc84d6a2a31e3c1eb87f31e1e0f648a888431efe348caa451519e1e0dc41eb83d90f1e0a148a88f1b1fd23804691ce1b1a45394636a924b1085411e82380431ca154ce1eb878f202a51049258842aa3320e427082d5243e0f6c1ec8ff7201a17aca8c9337106e3b2ca4c90c7260933e61eb878f253253fc92588429aff457c2b48d7f1b1a49e47ef524b850a4e926ffc69f0d2e4d8a771c3711dc54e9690f82d5269d45f68be8336a1bb3fdc86e4d5f9abe4e946ff4f318146034aa59c839214637f43ee919ea43b46f4425829528060f3aa67c5ab106e533ca969079200e0a540838332a0df1e3c837921d10914cae4159478a4cb0ccc1dd91aca37b09fc1d883cea6db22748308323066d395e41494a89a3f0ccc19191b2a34b46944628eb2a6df2e2c9b7521d9072179441c881d25321f548d284c3233d538e41494e299c720ac759506fa0de20da933c83910923b2c9338ce31eaa4872ab2d31705aa559468f904f0f76395c9b64d1f9a3e04242d59565294a3fdc68f85df10724c5c16a823d08ce21049ab845f106a00f48de92650a824cac78787670eca210ca598e571e62090c925836519f14cae2d594a51fee117c41a884926564f84a9981cb20120f048c35265a4ca3bcc3c487f2a37b117c0948834aacb4c5c2d5873d05aa3bdcab28ed7269e499477987890fe5347e98b85ab1e8e3acc90f84e71df20b5406680cf1a3e559692b828f10814c5e2d593172aca20d48de812d1a86024c7a58cfb109220ac2f58fc5294a40cc0e5921f0f1e0f6c16a947901a6210c1428f0aaacb5594283933499f74c5c09685ab237a350c7a5882b03961e3c1ed9479108633ec3f986cd1dee4da267dc76324ca4cd429d85070e7e3c5c4204d438b56022441581d3036620e42ef8fc5294a487c16a9366a37b141428a9334a62f16ac98b4ebf9e461d9442187670ec6233c7878121277a063402c8ebf0d9a1fac8de8d4319f6058c0af952d0bbe4e8c8cb4ebf80c220d40908f2305aa52cc0698ebf251e1e346a180a5106e4e8c2d2921aa367418442583210665350e16a936928020f6c17c8d429d7f52cc03088351c82048495382d52672074c9b383db07b240548af81f9200e4da475f8fd528ea139c7ba91ab1c2a12ec6fd82ef20ce09948d954b380c220d427094b2a37b0b5436b86cd269e0cdc8de82670646512483091c9005e545a9b4c2d5200e4da4a0055518f1e4f72780d1e11e020cda921c79124864cea807c2d705aa0b4c807517f9df212bc0664d819d8e43c286ac78d0b0d395e22f8467106a210401e8e56aa1b29c4a908a58a3730fbc8dc52a79cd216cc7b3520b9dd208f2a1fcfd521521fe266bc3cb07a6335ca1f4f679ece20b490581a309ce3aca9f1c8350926161c6bc9172a4173d9c41684e7241554ce7ea90a90fed53de09794f6a11b04ac8464f679cd23d9c414953327c61e34953950d108203fc86a80910b6e515c3a082d7019a3be40ab8df8aa674a9c1828f6701fe4354a9988430ee239a43c6882929823602a99c0ff1cd216dca9992a727a245fc82790a4a7c73d9c73492a72a1a210441493e29ecf20a47b350dda7ae3b027b3ce690b6603fc95382d51ece543442090dd03421d04aa84f67a54e0f5c7b392a7060a03fc98d884321ca1dc46c050e58f1a39a27b3d2a7072203fc98d88432a1a21047348f672079437673485b301fe4a9c18282d5066209fc14a83911cd2437428990e5216220d40cd8179011e03ac7a38ce5198a520c066517da83a034a953d2a7209e39a42d9917d21b6398441482d71d6a45fca308842a1b745f473485b3254e413c1b78371108237e416a80ff21b545f68be80ff21a945f673485b3254e0d7c1b380ff22fa3c24a46517d905220e407f92a706de210473485b3209e429486d80912636210c8be836706be0dc478a944129fe496c7ea87dd27d220dc9c18ef31dbe14f46ad91f2a7d3212407f836f108239a42d9904f214a436c048931b108645f41b3835f06e20fb46ad91f30a7a3bcc72c952d27d20a5c1e183bb1ece3a6c41a90070c3253347098da51bf947ce86d8e690b0247cc7e54d5b877a3ea47604fcb8a2620d40968fcb1ab63c3c1e181d527ba0cc278ac78d1cd13c26734812d0a263c247975551a1b614e2898d13322622b8c89c90532aa14bb69768f9aa54f20a49538e690b6603fc3c68f15283621043a090a522fe3dfc42150a585ae0b5473052a7905203fc86a931b108639a416a878d0b660244a208fd5254e42940698ef919664f6c0d081a3034a066c4478fa919da4f0c17982fd1e4e1dac8a2904b106e40dc6904ced81fe39a4a0d8331066e210413f91ef19da521429c884b198a42c29edc0ff21aa0b548528ef90122034ca99931b108639a43c685b327b6406414b829504fe47bc420917d216e4f0c17982fd261e3c3c8a28f6721ca20dc41a8ef30c324eacaab8da50d3e4a748b850b79cd203fc86a931b108621048be82d5214a02440698cb30b660cdc6769485283a0f6c85b84111dbe4e0c41c8cef1096057c82b903ca2e3210c8b892dd1bfa) (q (ReplayFast.packedGroup 6 0x44aca8a4e4d9e764f9a6a8d28527a60e443f94d5587520d84aaf4e83825201847d64f7b9d1254f474b8a751ee22b5479690ff2a0e290452b8a712a062b44899912d29f62e1c5cd8e3715b23de4888912922163dec8808b8b222a4dbc74f8e2b096e2704741526783463d1aaa9c8232aa553164248839082e53149338d551aa2557a860c7c323de4302968d15f0ac20732a4ecd9729394a2e851928aa5cf4b9c4df53df85f60bc4424900727be37ea6a0c3671a8247da7accf0f072241927adcd1b10923d6c7ac832b25a1422639e8538a26b44d48448e4d224630c488792db28b13fc68968ff11616548ca9054678daa519a8b5c843067234cc8b7916b1c823f7c9d4917aa76f4edc0e6501581260732a0fc371283d51be42186d528dd3626a4c90c6a20b1b548824cf5905233d26c1cd831b11337641a928109a933d667a810905aa3372728c6d70d9a1b547285287819a00b497e4cdd99ea0f5c3c78cdd0b5620dc94381a327b94a1e8a0928728821b5c3668e51a276210a66eccdd19ea184c7fb81a327b9337667a8cdd07ae1e3c90f86031ca21fcc80a8fa105aa3a2c0d18f0f262208f4420914124ae20dca8c8521278e451c6e98538aa331d0429d4e8b8f1e0f5c66e8e510fe63c3c7d08cf5243e0f6474591f9033a0dc4421823d1efe416ca8c81211e1a21240c3815b042e33040178cd699bb33d41eb878f2656210c66e921f09ce138416a91b927c23c3c3ad924b202a0a1419893fd06660bbc77c8ce7262e33e401f94ba99f333d41eb924b202a1e3c66e84e7243e4f843ad84e105aa4cac421828527fa3be419882ef19ce4c5c090819d06660f6c1908319109237ec67c9367241620e2673c3db106e4c148a081bd266e431aa5dd1df033a048401794baa4970f5c3c78cdd2656492c42153e18f1e0f5c67a932b27c2210a8dcc3d719ba1e3c995884324963fa266eccdd0b7e184a962d2c510714f76084823ca7c31e3c9f093dd237142067fb9007109217ac80685e51b5242047df4cdd87ae33749f0878f27ba33d4995884323731b3416a81092275337667a878f07ae4cac4218cdd1faa405436b86cd05aa042489d4cdd99ba179441c85eb106e40341eb8f0f1fee1e3c9958843254e0f6c1ec8fbf20c633148dc8ecb02be493c7e0814305aa339c83080b51fcd337666e8cf507ae1d6c7fb83db1092559441b83ed283a40547ea8fb51f9a401aa0ec84907ae1d6c66e956519ea3fdc3c7932b10861b3441b83ed07b604247e6936899bb33d47fb810923bd3f9e4218fe719ba50746fd82ef1a720cec80986cd25ad33d667a93ccaa8706a4aa14cf5a43e138416a8e51202a33d40de80d32a6620dc0eb9374aa6754cc42483db09c2487c67a81bb05aa07049b3900707b2394480a8fd50b5655a48da8ff7289a0fa49334cf589ce54cc4248e51202a3f5427082d5243e0f6c67a91d5277e02248038333077e461c74d95471f514efe42482d501a6074c9df91b51f52471c97d953b1f7e20dca3a831326094bee06992fb22f9475667a91d507ae139ca998849274a1e3c72887f32712210c3b5921f09c23e849de90151e1e0b541ed812d0252070c9ca883522fe034c23a952d07aa0a5c14788410c323e548c78dbb255a47bc6d2552da09e0f1c29f931f1e163964a964cf5a3aa0f641eb84e72a6621249d2878f1ca21fcc90f84e11f424ef480a8fd51e1e0b541ed93111082495c67a81c7038604749ca80d31f1a51ac694904f062652da67ad21f07ae139c2709533274a1e3c72887f31f424ef480a8fd51e1e212416a83db07b2061c0c68cc119ea3d547c6946b08020d7c80383231d8247440448f31243933d63c783d71ca21fcc78793a5031a061c660921f09ce1384a998fa1277a21248de82d507b6059467a816902ba20e4a679569236a3fdc83751d587b20f5c273953310924e943c78e510fe64e24421921f09c23e849de8f0f05aa0f6c76c812123aa0dc467f905b0342482442094451f1a53e467b8da11d9a40f40b3815b1072074ca6780c11eca46d2a9dc5ab2ad254ec8da5389a43e0f5c27384e12a664e943c78e510fe63e849de90151faa3c3c42482d507b64da49c48d170112034c9828ce119ba20dc2d595691f523efa9decf0f10920b541eb83db0f1e4cac4219369050a345c0448f3106664ff49828323106e559401f905b0342048416a8ebf277a20e402c815f236551aea3583d2a47b0ecc9ca884b030e33040c65389a37a0b549b48285271202247988333202e0f3c02c805d064648f29d2c3d709ce487c27083db2a6621243c78f7f10864da404482d501a6338466e8d17260a20dc14285ab2ad24e947378ff7287e3efaa99d53319f220e427384e105aa487c1ed9037106e06a489d82ef260a431c99b85bf1dcd54cea9987d3254e139c27082d5243e0f6c42186d51c3604b409481c322fe365481b88369b2b20d423a82d501a602947858297051e21046ca861927321d046d24e1b87ae54cc3e888432a321e3c7bf86d50fe63f5467c88391c3640dc41c883703520f5c95384e70f1e3dfc36a84e105aa487c1ed83d926e63cbc2df8fa91e423efc69b8d31066d3cbe41c83ef1d963cbc8318e4126024baa9b9c839106e06a41ed83d926e60fc41f78fe723094dce41c883703520f6c2df8fa926e63c8270dc3d70f1e4cac78782d5243e) (ReplayFast.packedGroup 6 0x345c0449304a3b3207c8ec53bd842e03eca3a53898ac250ca9d2c7f5119e1fe28bed27f28ea138484d8612a8eb068c11e4da79b4e1f0a7d7cec71f5d54ee787839525461fcaaa3c1a327b94d163c793449d370b5414294dd08214efe16283eb0821475692b8538a59f139c9675569a27a11e442154298a72150c6ed9428aaab495caaa54cb85a6532a9eccf871bf548fe16b87c4a30f21248c3923f082e4f629bac6d5269e0a1442150cf9c96034c67a90ceaa6720ac81994a527f94d1616b9344a5af3be40ab8538a91f177ca47883aa0274a9c41d80fd034645da86cd0731ae23b1c3e24f35946e3cd451c5189970e462295dcef9006e377aa47c5df291d3c1e2f28f06a5bf4b7c42152db81324b6a921c51f24853d4e7a9883a9a73365c69c4ee79faa1fe268fc83b0bbe46d28b0d2a70d9a458274ad5231d293c1e4148f069eb734747ad523d876248f28fed1fd108533760488cdca6db4db468f52df85de4b7a96dc4e725b53b6e76d8ee6a5631cf495854f7a9ee41aa754c38d1d514b2616a92c89cf739ec42450dd8bca4372aa9c5ad2aa542962db90a4aa0354044204dc19b824aea678ccf121b152962e094a4a34b469441d4e579cae20eaa71d4e3107545fe90f917ea8870b5ca214e618b6e3982a09d2a7282534e66cd8de0a1cf04248734fb582123ed441291771a720b547284d398b7e1cf43e14fb58daa210c16b8109050a4d3a842d0851071507685191eca34320e425a8575200a46828b5c2ef22d5559690f82d7096203327f3d21f09c24c7680780cca0f749a42a08835025a41ea80ad10924d215048c98835025a457c80a51098a4244247794d45a00e37ec20f907e9a97426c10590aca9370184a3c8842a61b206c415930c9c471d6c3b18e00aa1b3cb488f8ae315a2414ca8695029cbf0e44090905b03e6397a913cb0b1072497c71b8ad91d0254f474b8a751ee22b5488e9111225226a473c9113220220dc571934d244e3cb470190ff1f725484a83912d20fa388a90bce9f231220e44208b931b5650d48639217293544c6912922a9f733a3c7dc9130a0f7024c0e54d8982ee3622a8ec12b1ff5338e671883aaad720ec1089178a1232c2489694fb170e46245db8e9f107221247b4906927ea422ca859091225e44e47bb8a6914ce55aca8e854d0aa241ec1478d4b27d6351498e520ba09e47bc7c7542d85a250b2a5dc5c11e8d535ea6b8f5099f306a493c4f8799c23e1a997d32f1d61339e67388290c25339e6738601034e3fdc77b823c9e7b3f1c79e4ce790523acaa05d2bd28163802925d0072a2938660648e18a5ab338496a53fb86260bc419a53ed852e0a149f68ffe9b5f21046d793989c33026404480cb27cd3e463cb86970f893c768e28e009b7336e46df8f1ca5cf4b9c4e04ee7879a0f4c14b8f0f1df94b2e3cc88370f1a1e243c587970f2a4b2c3c7943d106e1e3441487ab0f4e1e243c78ee71ff54b2e41c85e51d721f549654ee7825a150441b81a91dce04ac7c8531d961244b4a7d8b872a16424489791391eee299c74f83cb263a38641b493faa7c33ecc2e591a8a3731e349954cd79a6a34bc19b510f8d2a1a749b150f190721f8c25c8f5109ae4556725926ca2c739042398186a9ab16bca6a4de1938249bc4df51358f161b4c3fc52e18d3e4b82879cda9218d4b7e1888d33062a4b7a7b9c6d50ed61fcaa8fc6c52a3d4fee9fd950ea85f50bca005423984a3da4a1155239d1254f45208a5714e2425492f95212a4620e2a9ad0ff22322c24899925f2a6950d65c48b81173e50d274ace0d1d1254f45208a5714ee53bc56c8f791d4a2b5479691172252540c568913322323fc474a4f7b807e041c0cf805d050e381a89bce0d1d1254f45208a5714ee53bc56c8f7914e23a9456a8f2d222e44a4a818ad122664464a83936f170e46245db91372216446c88091b71d3e38ac7bd89bf1ee643cc7128bb3226954de42182f9050208fc7ed5189973a2e6ca4b8b809f9f487c7e755639ed2558c4244f678fc63d429cfc11d273d3376725809319b95196a328d629b0300d4091815aa3fb010c4208035106a18648e2918f23fa36f46c054b990523be401a94b9106a11d402188410c323b84a3885830a1215fc7b386d509ae35d48c494c12a6d462602188410fe651047d095491b7e47f476391891bc21f3aa9bd4b928e2160c4148035106a11d42bf8f670daa135c77c8043108218647708d752a6e519c90f9163034204b4017803f0722416c0c391bd19fe3304425832322aa0a5c7718741273a1f0a8aac035106a11d4a5c8f670daa135c77c8043108218647708d7528ce487ca0994710a1245543ff875f23fa4294878913d221d45567ea87ed22aa3bf2a9bc0431082199485e95371b7e3b1a786c2d30502411aa8cc371286150be68b8089285d3a2e17d82f12ad9519623a94649cf70c4c73d5433a2be07428d3d21f0212469a9fdc84117224feca19517ba68220d2a2cc28f05a6411a9e5ce4b01264f2c41a5511a09e544296dd21f01123932887cec7224736f48c75515867621f419a4d779b32365c9004ecd87960da41b08ecc9ae735cc41b50bf90921f4481f8f59217d48063a092009adf35bc6bb84d6a4033b1c900544b80aa20d26aac28f24563554a25507d90722c2c92f907ca8ab1e3c2119454a8030a14a00512ba122))) (q (q (ReplayFast.packedGroup 6 0x138480792e519b220d4a6a879f2ab64ff47f3828f1c96022404c8841200e35dc78983372146210c36b94d0aab720d4414900f2ab6352aa6ad4d52991556e273921f0112026470c9007052e0a3c789884110863ffcaad93ca9a97068c90f8f25106e1e7c77c8829201e20e42df84e101a6352c2c693a3025a04842a14d4b9df220d40d1921f1e4a20dc2df94750bfe20a46a592ad29ae4dd46e88e011de6141c79492b90a89374678788351ba237348b1812127414dd641484e7201e20dc270921f26ea1fcc7b79323232a14847798eeb1dea1464421931f26763c3442054d7a506535c8cb84c31bda1ffa66cc829243e138427385bf0bfe44e47c7947503463c94807883710723364094809327aa3b649b381cb27460334420947f1a0e1d046bb879f1dae428ca6b8ef31ba637549ba94012aa21fcc42194170722358c8a54cd9906e20e42b0921b106a024c9ea80cd108251fc6838d77265e1e7c9418cd8a2733e3c0d1921f220d3e3e4148f8f227216fc2ff884910721f549468dc30346139c270921f268e20dc9288fb5274a44bc85e87630eb6210ca0e82ff1b32365ca658faf1081494641c87d529921e549288841257e3c146f58f0f22ba35f49928ed9024220d494091a1200a5094a59849d1afd37ae78292992a9237aa928d357051e51647828f1125324ff4827913d1df2494442154c98f96341c827884126ae3c429a3c849227220e43ea8f8f034616fc90f88290f324adc9a394c90f962104787877f209e4a1289cc8491f1e487c9f78837256e21043cc8dc30b7e20a49ab91391c094fbe10294749f1f3e3c3c6878b0f1e370c42485ff034616fc270921f105251d49f7914110723e9c81a930903ae428c06787971b46010c3e2874110813e9e0d1921f1f1e4fbc41c947522821e243c58dc3109217fc2df84e709c220a47d387970f4e428c76b9309233e4d4c8ae8e5520ee35ec6ee4fa78346487c7c793ef107251d48a087890f16370c42485ff0b7e139c27088291fba3e9c9f88841051e412485983331a5a478486384b52612395280ac6d508ea4d8a9f8c8390e823e4476b90a327e13e3e3c4878b1b8621242ff85bf09ce137c270921f105220dc3cc8f8f0f8a405482c8ed71de635cc29085250a4e37c46f48def207e4dd46c98f990fee534c89e88411086440c82650599d721e3490f92a709ce51d46e18f8f109220dc3cc87890f161e3c2ff81a30b7e13844148ed9024238fca2c883503a24a04420915f23263c1c41c81f320aa063482c88431e1e36cc36a90d909ad405675c8dc31f1e212441b87990f1a1e243c5878f0bfe068c2df84e709c2487c41490151db2048441a81d122be464c783883928ea07cc82a818d28de0f1482388409f1f413c42488370f321e243c585ff034616fc414873d23de4dfc9e983cb079a3e3c421838d244a50e485f8dad2335370e42481a30b7e487c41482d31082370c97688370f324b22976c78d28ea1e243c5878f05ae4fbc41c87410f8a3e4476f879921464c240e88e55206a04b409580c325da15026e1c829201d3ae642481a30b7e20a475c8dc323e2453c6e58dc70fa21d8480e92cb1dfe50843ff904f27a24a8a965ceb91092370c8f8914f203a16fc41492cb259140763b088490fa2371c6e585ff243e20a49ba87ff259637c481d877b2039453e4248dc323e2487c414914f2ad2475c9ba8f04a3af139c0d185bf09c2487c4148f0f0ee2210c91091d7050a4ff4a288ef902b2435aab4c8491b86453c8f884e70bfe068c90f88290f164b2c9f788390faa37947d290c92ad21dc442182851e2642cc17c9426aad3212496581a3243e370c95384e727de20e43ea878b1d7217fc2df84e110524dd4729956921e2482c3e28ed71b463b649b18834a29f16fc414914f25964b228a7c829201d47c627385bf243e20a43b687891e0a1b5c9ba941b23e23bfa782c7ff228251d26e1c849106e370c7828eb909ce17fc2df84e1243e20a49ba8e050f12453a702c799034616fc273921f10524adc3e58841209e3c428a7c849106e1e643c7878d229e1ee441b8e051de6457c76b812103a1453e41b87990f8a1d0477591ef1de6210479493fc9e0b20dc3cc85bf10524b226e1c8490f323ae42ff85bf1052372c6e18dc71bd21f446f8903b1f324b2480ec4e70346487c414937528164074859842d079d532641494c90ffe0b5c9ba4eb9909217fc4148eb9106e1e6478285bf1092139c75c88370f3217fc4149139109220dc3cc914f0ece487c3c7878d0f1637247ce8e0123361c943e290150f0e0b5c0908297039635ee1998099284d372642488370f321d9c6e48d7b1b06156c239925910693ae63b388490bfe068c90f8829225e1e2496593ef10721f547d28f9d0ef21ddc6be8767109220e43ea8eb923da13042ad512f9f6a1ffc8a094749b0720dc3cc914f1b063802aaac12d02425552a0ed41d107144ae068887d01ad44e639e87ca9cf333d499c54a5905617047a394a51fee551a6c4cffb03a2457c8c95315a18e4c5299bc83703523fec0e793371b11455e41d85b722ad534e0d194d29c6f38dc740953d1c063a3c71a8a751ee22b6c8478a5914e2540c56b911d222244a473c911322023ddc89c8ad3223e43fca838b8b222a4dbc7dc912b211e3ddc89c912f1eda414c5714eab9ed230c4755552d9a22) (ReplayFast.packedGroup 6 0x3b6c28385190a6a135c770843519ea36e46ba88491b1207447638dd727323e6497794951071342e0ce83712682487c716917705aa342c7bb86d523f21384a2c88412902507c30291df292234046ab81e119763b8c14b93ed25fa4ef41048ceb109220e40678fc329fe20d43dd87bd253d4bf6680884b25fa3c3c1c68fff28963ec29f6cf7f27da33d43c6917a9dc70dc419983311dc64f4c9118e752a7655443c6909e9a1709fc1998d0b079932ee0178cbb019d47e60ce921f22ee0b541b8940c9aaf487c0ce8e2d22ee1384a2c88410c0a0dc46ab91f91db654ec92c8834a683404c7bb86d5033a1354a328f0f021245dc9a088290fe54d06809878d26813dde695819d1e4542ae80984d4a19f457c8674ea3aa063a8c54090ab1eed441e08481a30bbe17ac41c9107109137062ef85bf1b824b443c78cf525c9521e3c48f72a7cf54b49f353f78f1a1e3c273921f27ee500496d81ad039950ae2df942aa4cb139c14288430daa0a3c14a8297106e212490f8f4719ea54641f682d5281a3f341dd836724ca3b04195831b0626401c77390c7290e51243de8e7321fa4aea764c5bf0e8240027a3c5c122fa3d1a6aec839213e353c6ae8ec8aa770e44a9d517d821217048be51438d9a450aaadd0dd10714a261028fe6a90300fc14a93fca1cf0b548735403a80651d2780cedf209e0b5c20387c49a5734ac2df8f011052184a780ce13106a138490f8f012902024c0665481a43e51d4709883509c23c047e18ceb09ca137ca4092890722556c82785bf034600dca3f803310b24abc0168841025a472c71e8ed10396404497e805500c2145467e88431a0a524c36b88371ff23bcc826875d237a37a2780d55b081e4a9a709d21f2512556c7098463108222649ff4e139c261814270921f29024a2469583912ab616fc0d194751e020b4c7a590d1217204b428c818d039607449b390c70132457c0f98ea111320cca85cc4e1243e413c2df94590a71434690f904f0936144c86a878d21c614e42a2948906ee4342780d55b1e02103c9534f01908234ac90f94751c261814270948125120e44aad904f0b7e068c7a58f01025a144c8e58519031a072c0e89367218e02648af81f3107244f44218ea11f9e0ccc36b829729c21a7c9d54ea19072413c6949007063e033c424815924d21f547504f01a09e14e40aa8ed927763e5489e88429c27138490f94812512556c82785bf0a1a384c29c81591e023d2c9fe80cf019a226442090c7279634a478988429e03556c20792a69c27138490f8ef908c62104169889927f9520667a8d2b0b7e20a49538612a51334ac2df84e7104e184a695d09b1deb0424a3a52879f8604a40498ceb250d556e414955b0b7e3f9c84d8612a82b1a5ca584fe7821251d2aadd55b254d524ea3b80cf1f86524a8cbc839025a4b640e581d1031a024c8af8835232e146492354e1a026392c86394e109ad556e27385ff0c0a138490f85bf0346551caad82d51dbe10147f39415220e21247a58ef51a56457c90692892902392470982fb0fa63c0485c4d2ba43e139c16a84e10c0a556c2028f4b282a3bd469590c72a8e3ba40e74ef585aa10147a581a3220e3f9c41b95471f86034c41a90c71a4e0ccc7898ef4a92740f4a494ef5908647bc14b8ee9051e3bd442093ed1cbe3ffc6f492b29e97335c1788391085d505690f84e709c218142df955b080a3f9c41b82d52a8e17fc41c9415012604a40668f4b271251fc3c694d7265d505641c921f09ce138430285bf2ab610147f38edf05aa551c2ff81a3106a50546958f6f218e03349078dfb1c260bec7b083370662097421b8d03224221044248fa51b56428caaa87d503961ddc99e91eca41f20dc8a68ce120e6433e2b081cea82b487c27384e10c0a556c16a81a3282a433c0698089013220d42028edf05aa3dbc6fd93bf1a4e21247d283331e260a3c421884108ea3bd4a3792151f3236aa7b7cf6f05e2483a7f3cedf05aa551c1f881e301a6431c1788337062e3f72aadc2d528194df641786129b570e441e9511999ea0752a86c6d71e1e10b43f94f3d85aa3cf27dcccf5213d4fbe3e5810927de20dc3cc8f9f1091503667a8410a663404c4ec4d139726442c5278e812a7a3a5c7dd8ad92226440453a8f7115aa44748889129236e34346899331281a2e247018b9f1d1e3ee4a868e9f223244b4a8394fb170a36aa6a9cd531aae0f428e3c5eb238d52fe2db94be9f073e0c4205227a44e4df2a99c20528e94c5e2d693171df254caa6aca39028a28da8a9d1d322a637f2a4fd49f1d49355666e81caa4030424728c2d51ca1400676f83ed0f8952eea5d883aa27316fc3094e698f1a39a49a0c78f268238fca338834a66f4cdc41c4f8f9ee23a9454090ab14e14a9e95384e7243e20a42df81a31f1e44e43c5910710723c9441b9259106a400416982c11082417404490c72802385c42190151b3a480282ec78d0f1e4ce47af812d20b9400689c9259106a3e3c27381a3243e51d4270900110825164147833327fa4ffc21c8e191ebe04b408e93c51aa94006953921f09ce44e47c781a3257e496441a9107107216fc8008e4b01120264a00900710860ccc23a84d7096a12e47639024a0031e343c793391ebe45fc096900099b34ab436a92e1202944e695384e71f1e068c90f882922723c9441b88390b7e)) (q (ReplayFast.packedGroup 6 0x394473781a32a8e4a0c70093c70e5614ea941c1d125061fdc787818d03e6371a9b4ccf5012620d428981d1013202247fb8e47201a551c42490e30bfa4da4421847505aa139c90f8333052e3f3c36b941f1162141c8cb85bf285a210430c8efd238a55248a3853b0a5249928cbd197025a41cc7fb8ef505aa33d49ef8093013220d428990e303a2391c90f84e7201a0ccc19b918710920bc41dd93bf218d4f7e8cb812d20e63fdc16a93df106e3b4c41c85e527ae503469f91f703564462769c1a922314f7e8cb812d20e63fdc67a85df0bd642a441c911907224f7a8cbd19720e63fdc77a90e2a32f465c839941f05aa16fc90f85fd291a0e448ea8841250a5466a8c8f6aa32f465c41a90731fee3bd4a0f85bf2112118c8718841243e139c14793fea1c716fc4148eb2a32f41cc7fb8ef505aa465c420803721c60e441b78ed31ab20a3c98893d71f46092441494b9298a3cdc7b550e38126507c16a85bf211245fca5c5197a32e52e68398ff71dea16fc4148eb2a7bf10bc0d993dea32f507c16a85bf243e47526e3c8391b8e1f6c8cb50738b7e34ac41491b49c9347544204eef9dde42b47249072a83f20a4a0f85bf1ded507e67a88291e8e507c42186d52972438c8af812105aa16fc76c80cf019a20d4725809908ea0dc47be8e7908224ff476f81dd19b6385c0d08837052e056c8f7828f0a5621049d591911ae23b1aa0fc5bf10523bdc4148f472972438c8be82d50b7e033c0668ce10132507c424900d1cdd507e8be936919c6507aa5cc035106a438c8af85bf29721e3490d54b999ea52e44148f47283e41444248e8b024245f416a85bf26724d9c04c936919c552e682888491d16048467a8035106a4eec02188411df20b5442184750c324854a5c8f7d1dc24ce404480991c32401c14b83370dae39e46ba91fca0a3438c8be85bf104640347374e8b806a20d40908cf50192072c3c690e322be16fc90d4d4d9a9a431c18c831d1095438e8718843024244647258093106a11d47be8cf503a220a4a33921f1d1640f44204e8b9e8e5162871c121223245f441490f38132022416a85bf1dee3acc8da84e726d23fdc7898849210217ac66b90f2a6d3487c2739368a1ab16fc67a81cb2232457c86a4f6b906e487c16a85bf19ea068c7d481a1291a46d420893d7266e3dac42091d58e8247527b5c78d05aa33d490f85bf291a10441f88f472a5a139c147942d1ed6506c9fe88350dae34b477c90e32436431c2a187370e5636147459050aa33139c90f88291e8e0b542df8cf52a32068c4479385291a3ce4420841110920a3ca6e93fd0e7a4b5aa8cc4e7243e20a47a382d50b7e33d4a4684112a322104147941b28b24ff436b8ef90a7242243dd8d50aa33139c90f88291e8e0b54a8c954310860a1489d8f1305de349c863926101a6338488c538583421d049c25543aa32487c7a382d50b7e33d4aa180cd039644648af90d5277651fc41a55439c96024c41a84631f2954662df8129024220d423187410a7135661b782d928194dde0d18eb29eab33d42df82d528620d9c7aa9377257e487c08492370daa338c6ac537799ea50c49bb83671eaa0d7c1f695192a8616fc3c691f71fce54c4a8d90dd1a7e3b9aa8cccf51e8e50c48fb85bf05aa5464827836f10824ddc6fc838506ce3d547fa82111f5252d4a39936b079e46f44218295250e40f26fccdf91dee495a9bbccf528620d9c7aa91f726ee4b626acd36b10854dde67a8f4728620b542df81a3078e48dc7a093fd291a38649bb5543aa8620e296cccf5286216fc77b948d1e4a04b496c8e6f1ff63564aad536b850a4daa9d9cc7327ea38bc40493b29ecf20e425c8f66a48f491c41c508da71e42348355331a662344a913d331244d38de9988e36a027404c80a4cd9a02633626d7d0131b5d37fe8098dfea21f404c88753e1a0264f826b7d0131add519e8099466a26f4cc489b528ba0264a2a74ad3311d293fc69988ff0aa474cc4a9153b5a6624ed2a90d3312a413a3e9988e8eaa7b4cc4a9e4e93a6623a4a748d0131d2141c69989070a8d3404ca345363a0264d8a7bad0131ee943e680990f8a52f404c94b5235a02648d2893d331224d3db69988f6ca11f4cc48474fb3a0263eca7bed0131ef93d5e8098f569cf3404c26b50e7a02613528bed17d033a3c8a8bed17d1c96439c73c549da026366ca4e517da2fa3ddc09082d502123e7c41c9341033a3c8ca52932b1f6a20ac76c88430fe64a6441a8f0f1092458c75f9413013202249b44f9fa2fa4d047bb819d0242551c791932b1f6a3fa4421905503e63ba667a8ee903a145f68be9341033a04247cf88491e4616fcaa3909b2a6620dc986878f0f1a1e643c48121221236228bec78f2682067441c917d02120b54a4888370f7e04843c68ed90f5a4e24791948f03964d9c41a919301324a043c4878b28263c1c9b4945928de2102783cf07109152463df917d05aa04243c793411eee0674a4893dd0422450442491051036210c090878d0f5a54b471681cb1fba3c4c04c92a8a7bb06749ee5491833a4f749a082111092206c84d819d0c263c8a8bed341033a3c8c415917caa13173c3fc534186e206749a0950910854d0609090130daa0dc40ce9341243e38b4a48917723be16fc30284e128b221048fc8edf1a1636040ad8835207a0114a3884750c32) (ReplayFast.packedGroup 6 0x54ec953900f209e16fc8da8cc590824f5441a85071c2220e42df8ff70bd63efc8318837198a057c6848e791e924704a4491731b0e3ca2684c8411c96126c06980cd03a602a493581771a1135be98988290ff216fc3e588011ade487c08491a89adf4c4c41487f90b7e1f2c94c88390f3220dc40087950f86369c7d0951f1ade20d495690e7254e46d26b7c5bf10523d1c9ea88411d8e35bc67c8eb11e9e161a66ac3cf243e3d1c42492db06464e5406981871966335491e4dd39dbe487c92b87410b7e3fdc4008ebb06564ff49e981591dae475486b8de31ba638027c3c0d3030e32cc6608cd51d79543641482d3051e0cc436b8fa11dce1fe4a869047851e4c4c7a382d31092411c2df93fd1c32034c77c833306624f5441a8ff7234620dc2ef92e51f0e500480388431a3a346c7b98ea9256243328d1cff7051e4c4c7a388490b7e0cc49ea883527ce347468d8ea925621f2c7e491a329854d5e3c6878f051e0b4c98988291e8e32249ab955901124d9480153578f1a1e3c2df82d3262620a47a38c8926ae39fc8458c931a5649b4a13914d241a400a9abc7890f1a1e3c4148f4727aa20d414782d326ae4ff4823833327fe386421d81cf1cee034c670900d25de4f1481491bb0fed5566424906920525562936c7890f1a1e3c4148f4727aa20d4169952d051e509ca0093e7208e4ffc4218099039e49b473b900d03524bbc8ee93c51eb2405aa13d3130f121e2c2df828f05a620a46448e7f2116324c1c887e92836109419982fb2102509ca3991311fe54da69899369106e554e2d68f39254e554a9b4d31310520e549b495390b6e1e3468387952a7e457c2bd857703aa024c044883522c6406c7ef8ce71b1a394495e933b284154fe3c685b72a7e0754725809325d2161aa9fc1ad201a06a489c8e512a7d54e6414943303a23fec978900d2a7220e4a4591390ba2155472884c30fed4da6989882926d21e24921943303a23fec80688391ece522c25a8ec728ad490e98993690e6a1e24741883527763eb472088290b6e490c843851f24e642947c8869f22fe43142c35369872a0634989882926d216dc3c68d070f2a49cc0ea8f1f248d49ce98988290b6e1e346838edf256e3eb47208e83106a4eeca0981bf24e6515c807851308c644f49f1951f1d8d49cea5a9272a6d34c4c1ca8829286607447fd9369201a20e47b3948b096a3b1c2df91e2a6d306340e88ffb248f491ca9c4e51872a139c1428829243e0bfc89e941b2a2a3cec4208d350e8210bc2df9344a7b3343c68b8cd705e2420419b536785ae487c04493672956530467081d4a1c71b1487151c79fee451441b90a9238e4f62843c8350a3e421a7dbcfb70665465e273882d26ed438e3ee87f8a6274c4c90f810921c54c4e4149313106a04a48cb8e5126d233d488c81cb0f1a4be47295119a62620d47a393d510824da416a80cd1df239444248e5302524da48cb8cf5039644643c68fa1283e3ac47aa8dc1106d3d560d58f54a83f16fca0f87410a71394e98988351e8e4f54420874126d20b540668ef90252465c728941f0b7e33d441c81cb1e3e1e3441b8fa11ca61454779853aa6274da4a0f85bf19ea4c4caa38e772111551e9b482d52a8e034c4148f46aa8f551c4218395050a4da498985bf19ea20a49eb8e771f72212474d904f1ca53a6e1e58e9b09ce4dda7dcd197105239449b48fb91f421fcc1ca8285283e16fc67a8e53209e37341e5932926ee3dac85781ce9ca7507c2df85389f731e343dd8fb8a7af20a49b4941f2626465c72885bf10724f5c42485e52532394c3ea87bb0f5a373c81d8de7219214ea9ebc8392a8e210c41493d726d2507c98991971ca216fc8338edf0f621eb46ac87f31f422104970940d274220daa06ccf50b7e4da43d691971ca21fe477382d51dbe50341b391a30f6a3d1ca9692232802533427391571b6e450a8d1cff70bbe171c8d1883724364e7a833c2d5050a419c41c882926d216fc67a9431106e177c86754319e8e394416a85bf19ea54b4a1892232802413c3c684e7252e1f3a867c839106e433c77753d7a6d24c4c24d849d091e4f5c42087411f734da4a0f85bf19ea072c0968538aa8f4da498995470936127424793d71f722102911d36919ea4e7c7aa4fb98e82126c9b4941f0b7e33d40e5812d0a714f5e9b485bf19ea3564147836f2abe20a49eb883903963ee49ca92231092068c7d48f39266d4f5e76f93d72272139ca168433109247846f25547a6d24c4c728946708ea4da467a88292a8e39dc86a948d19e618644208d59051e0dbca8c9222a91b4da486a81292085551e4149369232e507c2df8cf52232073c096878d24363dcc7d09428a6d34da4096941f05aa16fc67a88291dee551c2df936910523bdc096809901120b5467a8eb31cde139ca468e490822476c8405369a6d20264a0f82d50b7e33d490088291dee3ba4aa3d5471fee44e4273948d1c92104469391d5218e210469690389dd316fc77b8cf51cde3acc72384e71c93507c16a85bf285a3922879d1d5108148069008829037e1e3404c80930112465c2df8ef71cde43cc7598e511086139c773903d210250b442052018b7e024c41a878d243606fc725919703464804aa38cdd25023ba43028e792a1220e29b4c093106a143441493690a2622c428c8507232e16fc8d38cf5283e)))) (q (q (q (ReplayFast.packedGroup 6 0x20d4044928129820b4c9648f3b10821e9c70b846326d2210c36a86191b5d4da60d0812109ce487c9b4940110915306090931310523d7c04c878f09ce4a9c90f83331c8e52a2a5ecd2b0b7e52f44148eb2a97b52f41f194c11a56487c27093d919d620d40499279105216fc1f1878f26264d143e590d71cde3b7c41b8ff7201a39ec9824e43905e4f329ddc6d727761b34a338843050a4da47219514a97b4c4c4148f47297a487c9ec9367106a04a4049936127aa35a43c6884128ae1a7c34b90a31072435c80554bd905234ac9e653678b7e20a47a39313243e139c26f93d9106a04a404993d51ad2072c420878d0e82515c683900f1b4e4d9ca5595651dbe52f47a594bf1ec23ea46e58e9f21ae51fc76b900d106e14546c88de328ee38048e183310fb641dc94a4f61806632cc09480931ad20e440c380111ec255b496a8f0b1bf6483413f8d2901562124943923d2359394689a90e31bf9481e6f18eb0a26f1d948324e9fa36a4a9c3094d11821251d2a3fd47f01264c4cab28d10aa6b548c7068e892a7a290452b8a771d4a2b5479695352a0e540c56891331fe253ec5c394ef15b23de488b912926de442c88d91011716445474f8839161641f492f9137240d34462db878d0f854f6627384e1243e16fc9ec8d1105f60b2c04c8f6107c6033473b80131ca2506c4218841207a4ce48ea5549a31e36f46d753d999d64f64aa491cf21ae44f2aa4d3d90b7e34ac8da4cd589ce138490f93fd19aa0cca9ecd21f2131473e86b88370b7e0b0480793450f1a0e449788dfb05e2473c217513d89c2487c41b952d09ce44f44218475262616fc9ec9145260a37ec7e19549108240f49e5812d1b523f3c19986d7052e471477e87f11a0d36a67fb8da9037a391aaa4c83709ce138490f941b051e55241994ceb8b7e34ac27384e1243e1d048f7884105a6506c199882921ae39bc41b9549884a55229acd359106d3a8e76f92c8a76b2a049da5095a12a3a8a8acc475106952b67019520a5b7392c0e753fbaada3434930507f825a3fea854c8290fe54fce41893f2a63b3d1c77b931ca38f0be4ab65553a626554a86bd0d71a56485286bd4430b5a435c8e385eb0bbe42a483f51c7a88616b477b931321ae1e343c792a729c6485479c8839238e21249fd92db039e06cca5682fb1c99510e2d69139220e3aca8e3c78f0bbe42a42d68ef7238e0e4421751c7852e3d1c36b889d065e0bc417d91c71f8620d414788410fe23bf283fd21f20fe212490f85ad27f64b6ca21900f0661510e7a382fb238e034c1949443289941fe4248ff71e8e4c4c2d6828f1082341c76f907f22b239ec195832d06360ee486380d3085e0f8c8e35215907616b473752e58b5e4b9292bd3131e8e403c42092570b7e341c9f98ebd066e1b5c8e29079106e4b9490a80cd1966212c05080ab19d641fc7738cd7270148564218e4b01264f2c90a88350a32186478e51c59086210492b80d31f86392c9e58835242a146430c91c52a02380275ec31306363af486380cd1966034a7c3c3cf202e4e749fe83b3272a38647c3522ba37a4f54147922b106a405c1d993951d9a4a040c3883919824d3c2738f74a69f0ccc9fe832324d53b662df9313201e435c76c934f1b8a552c1478ed90b7e435c7a393d5106a0cc4814902b25b60bec06992fb19c23bcc70991b49de73fdc2ef90a91f7d552e2df828f254e0cc473786d70b223e843f9954b1de54d3e189828f0665371676c85bf21ae3d1c9ea8835201e371477c8f29008649a42a191ef1dd604b428983310dae4b6c7d080d303a633848144dc58b7e435c6e24ed9a272441c9e650d789ce3d0488391389b8b3d1c807828f27f9372e6e58dc51e8e16fc91b900f21ae20dc7798ed9269e210276cc74124ae3b5c2a28ed92499435e7a385bf26ee48dc807931321ae392c04988350a0e508c0679489016e385c9a7884128ae1d0492b8ec70a8a11247468d850982462aa11c5bf246e403c04988350a0e055c8ea934f1081435e7a385bf26ee48dc80780cd22fe055c86b874110824d3e14785bf232e48dc6e58dc51e8e403c9a788371de63ca49fe534f8b7e48dc7a393d5106a141c1479197201e54b49a79423205221247e892311aa24ffc29c534fa01e16fc91b828f269d3f4698985bf034639bc6e58dc50e7a3f44927814f1ad9508e3f98f0f1dce1fe47a3900f0b7e48dc989828f034639bc8cb8dcb284621249f380992345508e3fc828f0b7e068c737919710021f2c3a087f90b7e068c7379423168248dc7d493770fe61e146e6904f1e1e3e847738c3119263d1c80789a925323cdc4028839161620dc635925f269a4bbc7df9063198a4dc40bc84c126264f540d089c119124f4c41a9321149e4ecc19c85071c6e34c456491c12852486a9e9d3d5106a552423a95369aa33d1c807904f0b7e1d0439e88411aa24f4c0d19237232e39bc79b8f4928360ccc41b82fb2a9135463a088410e7a413c2df87ff1aa248dc8cb8f109aa31d04420873d209e3542788cfd51e8e403c2df941b06663c4417d81a31cde3cdc41b9549aa5a4202977c72b0e6e413c2df8829201a06cc99492ef1b963e843ff954928a6210c72891a89a134c4c77587370b7e439c953951b10724ca441487411082504c873921f1a123d26773842528353426989874110523d1c873921f0e7a) (ReplayFast.packedGroup 6 0x41e489595650b7e3d4c4208b9126f233346688cc719a63d1ca08883720f24c4ca5e8c93212232fc5bc8ac913523c5c744953d29aa518c5208ccf1fc6293c52b8a7729de2b648858ae31ef2446ca918ea515aa3cb488b8e1f1ace48d494081a9035a457c58490ff1c5220e49ad8e032a4242545689133225a389c5c28b9b1a324ddc0498099037a20d49dd8cdc9a3320e43a085bf19123d1c90f84e7254e033c06b8c311682346480792ab29f61e2ca1a93f51f22428ca4552818b7e4c4c7e08ff71d3d48d62df93131dbe076c683878f03a142467a988412aca1d042df8f47262633346688cc719a6504441b907921223b7c68387c50f1e1e2c16b86971ff6033c0688839243e48dc7258093246a4a0441a50918b7e4c4c7c28ff71d3d55966668cd1198e334ca08883720f23d4c42087412aca144c41a802d212155967a988410e8255942db8ccd19a2331c6699411106e41e47a2802f1df214e27a2c5b71e8e1e347a294b5019e0b5c98994569e8b16dc7c28edf2626341aab2d411106e33346688cc719a641e47a98cb510821d04848c5b71e8e3bdc85280cea69720e484a934b212150462d69313282217ac74f54438fa21fdaa08d3131e8e50440588d151a1a16b47a9884110920b0480394430dae55940678fc301a632dc41a8e4b1e8a1d043e286a3273a3c4c14b884308ea18646bb91231cf1510ea088d0d1092345480382c11f9e510aab2c5ad243e52ac08491a8a957487c2d691071d6550469899410a19b487c2739400a82316b47a98841282204b40908129106a1d042318538a7cb210441a84630e8214f42948521290e35dc9f290cd0fb24192659c39519653d8e0908841025220d423185ad025a1d0429c4cb3850a4e5aa08c5ad1ea65044659802d1ec6032406590c71c2e35dc42180890b5a52ac27392a728023ce442454ab8b5a4ddc95f8cdc9ec73d4c42087410b5a3d8ca559442a82316b47a988412822510cab287411ec55046a2185ad254e504479c8848a8233d1c78b89a901325044744953d26f23d4c73688409aef210441a861908ea1b543a08d7708c636ba736d4bd09ce487c044940110861b547258093106a11d473c9487177a4a9c5a08c31218e39b404c8c93191216b474f8f391a3e3fdc9fa88391616497c20f92c5035206fc5708ac92982293c80d93b4a6f34c4c4179379015e20dc2d680b11ea6210439d8fc724b220d4a37905d018602fc8638cb90f8a1a8c14282ef066132e6989882f26f2028c05788370b5a3a7c65c8f5310823f1c92c883528de1e3c39d859120f64da4a214fc7a97a4c4c4178f4726f202bc41b85ad1d3e17ac42480b119663d4c420873b199a331c668947b1f8e51e44218ef7263a3af486382ef050a0ce265cd313105e4de405788370b5a3a7c2ef88390bd621247fb80a3016232cc65c8f5310821cec731878d0b12486c41a94bd2372526c4218d45106a02541279168a6f34de49a485bf262620bc74f8f4713523c5c744953d149e3a5c7a988410e7632245c88cb7196232d40168ef916f239f451b88350a762904a9193072036295c5648a8114ee52f488594f31ee2540c6498ad915aa2b44a37911d223e446c88b8e1f1ace49a4a0a85eb0bbe16442c98d77109241a441c8b0b0f8a2b846f0908b24be43fc35191331eda449c7148c311fe244947128e2117123da4713918917662e7c5db94351d5a3aaa934c5bf105e3a7c7fb873b106e3e147a68edf035a40343e288490d463bdca005379a69216fc989882f1d3e3fdc7a38f5310821cec9bc921f01ae033c04992c9106a3b7c9348591106e05147c253798b7e4c4c4178e9f26f23aca9a4c5bf262620bc7a3802f1ea6210439d9349243e139c69980d7019e024c04482d7106a1f14a37879928022122699d349243e4c4c4178f47005e3d4c420873b106e04ec06782d70f8a3b7c7c28ff71d3d4d26989882f26923aca736cc25062e308a8facf6923ea212278bc98f016626427a9c8291e8e00c47a988431e2e39b490f84e7051e0b4c9fe4e6d90523d1c36a946721ce20d47208129012639b465c912a9e2f20a47a380311c963c5c87dd21f05a6033278bce4b105200c478b9443106d3c5e4148f4719a633346638cd120f244aa93cd15f24f13d4e4148f52a6f33fdc7f35349a54e16fc9be8ff71fcd3d4e16985bf1e8e3d4c17c82ef1dee4d22a7bc06129ed4d26018934926f2033a7a9cf53051e20a47a382d300623c5c9a480cd218e0334725839521f64ff495f8d3309ce432ca33916e9ea716fc4148ef69c0f01747035553a62652f44148f4705a616fc953921f030a52a40bf81832aa63d4c7fb900d106e52648318e55260a3f54a2095369a1320a44e08de10982130c89a878b0fa234246b7516ba2d6210a6decd9b1b7a2ea45c98a4f159237848518839161641c49988e2b20da4c52ab0c12b19e20474ab09016a31f4c4c4149259106a1e2c2df8297051e47bc14288411086118c36a84750c3236bc8c78dbd1cf2392c82e54c18b7e4c4c41481210342530414b828f23de0a1414a827f1082210c36a8cff0f16496471f88352502118c30c95491cf133fea5e88430daa0684090921f105254ec7bf9465031a061c67f8d6f1982495c42454c18342139c90f88291e8e5304a9d900f27fa05641e554c1834204842df931310521e3c3c592591ebe)) (q (ReplayFast.packedGroup 6 0x403e8078ef721c5403e2df9252a1c73c8c989953b21c6369c827873d23de0f2a871d4bb2a76438c791900f1e2e3d1c989916110861b54a3c94ff1dce212491591bd2442430442087cb0d46336476f8f87106a0a549438ebb1d820c8c91e51619e464c4c8b088370bbe3a7a8b0d1611e463d1c807952d1ca21f544248f251e8250028b0d4bb1e463d1c807952d21c63a0c41a92ad262612d48b094011a76212282ad0551f5a074c0af805d1a994afe36a8843257e0a14a23904f07953fb641d81091fd952ee76c94bb24a64a9c89c909b1a2152ee98992529db320ec2df8ed9107652ec7a092370fe63fa47bf8843050a403c2ac8f0f1f423b9c3fc8eb3243e46d498993a9199a1f2c6b78dd3208e210291bc83b1efe210c36b8285201e4ea6759921f1e820cc2a03d40727513b660d18fce9a2f20a47a3519788f24a2a7e7cfcf232e1e3c68b883b0b7e3b644148e9f246e372c7d48849257e3e8498287f8a3b31cf48ec87cb1c4620043fd4fa99076465c3c78d171db220a46e585bf1f5248dc74f94631e82537441b8fcf257e51547d087f91dd620247e48ec1077e0cc468e93e69db352f441d523b9dbe202c91d8ec0a9bb20ec68b85ad1e7221247e791970f1e537490f84e110523b6474f88410e82341c2c881a11dad537641d85ad10524dda7e7d1970f1e20ec414900f1075465e8cb883b1a2e06842df8829246e3f3ca6e883729c620e468792bf1e72212498a878d1f424b9476c8eb121e54c5641d94dd106e538c41c8fcf034216fc6878f39109220a49e6888f26c220d498a809922fe072c73b9395278a544429c53159076465ca6e883729c620e42df8f41105248dc7e78d0f257e3ce442493151a2a3a8c8c78e4c9a1f20a416082cb1a1e4c52a6ec83b10523f3ca6e8f3b1a1e4bc2a6ed4dd1076345c0d085bf1e82465c4148fa9246e3a7ca318fcf257e3434a4491c12a5a026404980c1106a4b3475187890f164acc66f8f390b26212476b91ef1c99337e8638e151e423f0441c915f201a06e48518cdf1c8e37b4a7e52b3a566141c2a185931cb23e12959ceeb1c023b5c959852d1f093a8e41d8d17105216fc7d492371d3e3d047d08ee71b961fe475193059dd620043e552cd8b7e20a43c685131f42372c9664d0d9a1a345c41d919728c620a40d085bf246e033477c8f41257e53747d48e9f1f9e4c147ad878d1f42372c7758e631dae481c29c4f5ba73e3d6c0959097039d3d6e44781cd201a3b041de83bf07823d6c1984d0d9a2e20ec8cb9463105206842df9237019a3be47a092bf1d3e223c7e78ee72a5a4c14686878d0b7e20a40e58e55231e04b4095900d0352498429c88491072210c76a92b0a9bb20ec2df8f41232e20a491b94631dbe4b2495f94dd1dce54b48ed80d303ba39528edc83b0132476c8c78332a9bb20ec68b81a10b7e3d0441494631dbe4b247d49237111e3f3ca6e8e63238254b429c812d1ff64edc41c80992a363a8aa6ec83b0b7e3d044148edf25923a7c82791ef0e7a0ccca6e8d271092546c863900d03aa418c0958cf0a32f52f441d4d3b9046179474f4d17a62620ea7e7c83b262620ec7e785bf1a2e34ec4148e9f1f52403c687878f232e21248068f392a3620dc41c955d1ff5465e7e7919710760b4c4208d171a5e34d4a8a85bf10523ea416b841f1072546c68f8837077e3b248d64fcf9a2e34d4697883b1f9e20a49e64d0f8f1a403a68bd1971a2e343c41d88291fb220dc90a85eb0b5a3fdc91b8ea29fb320ec41491971a2e343c7ec8e6f1d6648dc7d48ea30bca40348408fbf23de34dc69895149d4721248038ebb1d463eda840c8291f52345c6878839035242047df90631a6205dc7e790a5268a3fea7ecc5bf1075465e41d85bf232d3cd651c8a371e6a3f62666c83b0e6e1cac75991ef0e82210416994bb243e452441a84730a1a333479494bd09ce2104169921f1c024af42ad8df729aa1b5c1984f2989ce1d0442082d3243e47bc79493fc9c5b20ec2738eb2a6b3414c9ac4ccd999a1d04420873d051e413c1698e2d280620eca828e5710523bdc6ed955f06664ff49ca843b1c323d7ca864ddb8e8221041698ccd209e1cf414785331bb61cdc71694032a0a20ec4148ef7229220d42398eb309ca137c72b853710924034aa991731b0e3bac95e940b28421f442ad86d70f4e37cc6c79023066d554e725849b2aa6074aa01c1090346557ca01927f21324b0c9898eb89c5b3d044138109034638b49614ccd872248840d194bd1075518e4148f46a9ab1fd446887f6a8231b1425c8e789e2f20a47a389a91e2e3a24a9e9411106e5354a318a41199a33446638cd320f22b8c9bc8f5317222104ab28ac9262652f48858c89192616fc3a0912b005e32dc6588cb5005a293c5bc8e7d2a46295c7198a772a4253bc7528ad915aa3de4796911b222e387c6b38f4d0352457c41c8b09212a43fc5688e29226644b47138b8517363e444248e9d18623da48ba4e9d906e139c3518e9d20023e127c8c8391f22522c3ea9135214545d642493f5286a53ec5a082111fcd3d362df93131e9a3fdc74f512b9ea621043a085bf1e8e4c4c6668cd1198e334ca08883720f244ac0968121025220d4231853d028a45d40dc8f4d1f3652d476f923f019d45d67a380d701a252d416b91751f0944ae7a39411106e33346688cc719a6) (ReplayFast.packedGroup 6 0x3f0c7eb8ef910b2029405a91451bbe4fec97b824f0de652bc3c7900ea31b3f9ca5e883aa4b3385c90f91c10f1e4bc492c918d097212fc41c907f2085463670b8f3b1b2e367c8c68e7923c2392c8e38336a8c320ec6df87d328c2212490f84e725e250028bccd171076068c8bc54099b36367c78184b922b311d424d8e78a827504c6ded4bd1076068c7915413a826519c6de92531072068c86152538346494cab58848a4a712e46cd8d9f1e06365c40c92530f1e456487c921f24fd456672581cb22ee04a48ac94089ebb12e47ae932d2612487c7d9949d106a392c93b4dbda826519c8428fed903221240d18feca10b1e349295467a8ce20a43c69252a8cf365c6cd8d9f10524c4c92992a724b21e3c41a847528ce4a2c7259084a827366c6cf8f031076504c6de8829201e50ec69cc1a919f2395441a8e4b08ea39e2a1dc83b282636f4a3084e718622d04564943b1a723a04a9e8d1713524d347018e8f1c6a53cc56c910b245a29dc7b88ad5223a446c8808829290e2ef48e98d9b1b3e3c0c6cb91f510722c243ee8ed52222465c9999129222a4a4c2ef8ae31d2a5304527529390721f74414900f1b36367c7818e171b2e4a4c7a88e5524f24564a705461907620a48078d9b1b3e3c0c7d99259106936f63c68dbca32f20ac89b4dbd907620a48075413897220e492f8b41107650ec5de8d9f1b2e47d40d488291a2e403c4d4878f0f1a395404c8cf9287a07447258835025a11d49e59413108230c46de522d94ae2964527922d2a4150ee540943b232e52f4a3051979502465c41c883b02124d728cbcd9b1b3e365c8cb921f1fc150eea1d883b1eae487c0d19176a8772a0423c8d9b1b3e3c0ca5e8829201e50ec3c787dd1b7e20e473c81a925b53d5e54084791b36367c7818d972156465c7258839035208147ab81d302fe46c2832d43d0f1e4194a5e8829201d419641d819d22ed546e8bc85bf22f220a4a8d8eb3021251d2a8dd179297a45e42df921f28ea45e4273951b1092419442194e3286a20dc4148ed90f1e4bc4a00506590521b543b884791cde3b64832878f0b961724748855b1f02392c99f543590521e3476c510d8f1a2b22a9dc78d2a76494c41481a31e45398652b8a76aa7752f494d54bb85ae0b54a5d953b1cc2042493f5189961244b4a7d918917164434a1a91532a1d54eea5d82d505ae398441d54bb8e820b4c420500fa4a6403c989883aa23f3cb488f8ae115a24d34a919502a01f494c41d85bf201e20e4a5d953b24ce4a24a2387cb1dbe3bdc74188430daa3b9ca208f4120b6057c0b5947928ca212475d94811d79519694494411d06210ca9d81a128ca1b549298d6f107551e6a5d900f107254ec741884328f2510482d816b02be4a24a238ef7034251947a086d524a620ec78b921d1ade212290ec22124395106929883b28823fdc8da54419d06210ca208ef725121f2c6d39267288e403c929883b236a3acc76b85911b22200426f95669d073bdc94487cb1dbe369c933944724a620ec8078e832456390ca3984df1dae3fdc2c88d911bc620dc8e1924f0a464762915d253107648ac7fb91b4a4573d04a5d900f107248aca9d8121031a05b40af8f7b26863a0ca3c8ef725121f2c76f944724a620ec78b936d21a620dc7e681a922c63f047359061016a3ff497b833925be353479083e703a93d069298f40a6db403c41c94bb245654ec090818d02be3bdc7bd9289288e4d0c424925310763c5c716936ca457494c7e74e83a4a63f3c1428ef72512369c3e19267288e52ec929883b2a763a0c424922b108251ec7c34e839dee4a243e59267288e32246498799106e54b4741908b1cfe200ca0086cd0ff13a0e807883924ce4a243e58edf0f3220dc0d491631dee511ca96934d15c652ec74188351b4e547c956953b26860a1463987c324a62d0441d89a9150234246648ccb1ef60174703926b149e42340c3939b271e3be44208b911a7a354c0968f9527e61a7c763922f1e6a54bc5df8c311bc238ac71780b5211e4bdca9a8fdb1592501c7de921aa2c720dc054821b1f81342694487cb0f3220dca8f8c731dee369c3e19267288e494c5a0883b2a76403c5858839297646d4759880b101a20046358c25288238bc2738e83106a3c5c68491631ade1b5c369833720aa37f2684ce83106a4ab468484e7186254b49a69343050a3c5c4d4925f15020484095811d149e49f47208e2b1af238dc17c82ef15920714ab64e419bfa3b1c36988411ade4904720908c9af304b4618934d106a26a47158e371592486c0e281c71af2034c8bf916b213a4514a03916ca0ab06a4741883526860a140c6916320aa057c28992df23824f8a944d53b209e1cf48f783cb1f9e494e929900f10720424a3a820b10924a2441b8fd3051e210498992b69fa70424a5d900f10723f4c0d1953b0b7e4afc6a783cb1a92390480890e726264a9a808d53b03463f4c1e5904f0b7e403c41c810928ea082c424951f202220d479e92aca023403c41c81a329763f4ca9d8d4f0796352482785bf202221740b28d4127dd3cf69898da69fa716fc0d18f17201e20e408494bb28ea082c42482070412426c94488372a7651e47e98f3d10864d0c8308e9f22fa4c5a933c5c324ce3d1c7915115a22a46dca4b8b88a1c708447f34d3ba62634ea807d00f03463f3a69dc5bf1a75))) (q (q (ReplayFast.packedGroup 6 0x39a452788391e462a049ad8e812a7a3a5c8888f471086521c36a8ed5266626a47068a4114ae29dc7c78ad5223e43fc7148bbd16824f34a158f69209e30c48d484df2a0e20dc570879d25a63a4aa83c8491ed22c24807910d10723c8c540935b1d0254f474b91111e8e4ccc4d48e0d1482295c53b8f8f15aa447c87f8e292a0e4dbc5c593f5221653cc56c91131c3e44543c58d9f269a380ca90934b15c61e743cf85950b1e4b4c70090a3202638dc8d551a9a09e30c49be8b09201e44347348a4f22ee20e47918a8126b63a04a9e8e9722223d1c42194bd290e1b5476a9333135238345208a5714ee3e3c56a911f21fe38a45a0950726de2e2c9e68fcf221653cc56c91131c3e44546498c892352516c2f1883715c64d2c9a694aca09f21249be8d8b1f9e403c74287a91072210c36a878f09ce516c41b904f106a11d481293e11f06517c7ac9285273e4e42827d00f0f1e4d82742cb09201e44347348a4f22ee20e47918a8126fa4d6c740953d1d2e444488588431b1652f4a4386d51daa4ccc70694f315b2444c70f8f471352290452b8a771f1e2b5488f90ff1c5244546498c89177a3a142ef85e5106e2b8c42493f5209e1f145848f47297a521c36a88391daa4ccc807910d1e462a044d48e0d26b63a04a9e8a4114ae29dc7c78ad5223e43fc9a695232a062b44899912d1c4e380ca908d9f0f161e3c9b0883508ea4d8c6ff910f1b3a2e4c61891f52312438c5a0539186d24e42827cfcf209e3bac8f78e1127d53a168bb8e9e9b171e3480753cd89ca4f3271bce371b163a12734c84326fa403c734878d29814df69be921f1c5a3d1c8bb92a71e7220dc39e94731fee51bc42082d322920a3c41a952d025a04849ff8538aa5b3d1c807878d05a654b414794bd0f1e3fec41c95451092500419893fd27ce210c70c8d1b226e4e7c9db8ea91ac951be9be9177254e403c3c68f39106e51cc7fb873d297a487c716878f1e8e51bc41a8093025241740d6900d1092500442191370eca19947ea8787076a48ec76092c9276d51be807878d1e7220dc9be9177254e487c716878f1e8e51bc142906510725514424942f25ea4fda832d0651ff64bd609692f4a0bb024c09481cc9e73403c3c68f4722ee1e3c9be92a726c220d479c8849243e38b48c7873d27fe417442082d328b24ff429c8e191ced4176807878d22ee1e3c9be92a726c220d479c8849243e38b482e946f011250029bed37d1fee338c77b94749c5b38b48198ff71fcd403ea5e900e9d2f3a5ca798ad91ef244745718ad520a63dc45208e609acb3f546b25177a62620ec08493131076068c8bb4fcf83463f3a97fd34d25fe20da791cf23107620a4a548f23107634ac7fb951a9e473c8c084882924fd3c8e6958f231a5616fca8d8ff726263a7a695c1a31f9d367e6cf8d2b297a20ea695cd9f1a5604247f04d9f9b3e385ca9d883a9c2f1e34414900e999b16fc66685389b3f367c4218e1724ba20ec7e78d171d66487c8e08f03025a04849bf85bf0a713c0e759921f1b3e210c92e883b09ce385c78192f11e763c4c7fd81cb2866026472390ac9d67497441d88290b7e3aca92ed25d1eba068cab595329b2f365c6cd84b921f23ecc9af553382121b146cb8d9b28ea54cc84d8839215a455487c556ba43e4a9c8bb525da4ba403ca5e883b0346497480794bd2ad6430c424525d905220ec40c884904224972781c78f1e062124871883b105252f48074f038f1e430e86194bd2535430e40c900e9ebb4c4c41d86c503463d7486188389b3f366c6cf8f031b7a20eca338829201e1e3c929883508ea45e48cb87dd1b7e20e48ac8e791c9606a40e75179a8ce45e46de883b192620a4807878f18e633e4a1c876b262632243c68f0f1cfe34e484584b91c5e20e4a8e937a9e1f36f441d946722f2324c414900f0f1a1e3c67c94391e1e3f3c69c84b910723fec8c793969a7320a4807878d1b36367c7818d39239a4a4a67cd3f526263222929cdbd107645e4a338c931052403c3c7925319f24c4c09480931072073464484b90fba457c8cb948b27e9494ea338dbd107620a43c6900ea8cf36f4a5e883a9b7b36f40d1946724a63fb48425253a4a6430c41c51799b7a45e4a098e3b0ca249d480794c710725044945909b28ce42b42bc9252a517365c3288d9b1b3e4a2ca0888bd1a9d531e71d9275201e1f9c3c794130c9e194432591791b36367c781821d040a224ca63884910763d1ca0485bf039e46a4a2f9258a8131e348075275a2f249d441c821d040a212440e883aa4eb45e471d92752826193c32686511b36367c70b8d9725165044a04921f092e20d46a78285281e413ca5d8feea4eb20a441d925324e938ee8bc8d9b1b3e3c0c71d883b2282535271dc8291c7650e49528838a2f3504c6cd8d9f1e0645e48c68fe71076353ca30878d21515186a099179231a3f9c6a7883b1b36367c7818829201e1fdc3c794609a9f20ec7e78d9b1b3e3c0c70b8f0f0ee21d9432586510c9e0a146a78829201e1e3c3f392f11e76439c273925919a9439e6cd8d9f1e06365c94590e71072392c9384d4f8eca3c3c1428d4f0ca21dc46cd8d9f1e06365c852921f251651a441c94f7106942963b28f0f050a0f2c827864f0c9a1dc46cd8d9f1e06385c8528fef106a51a424d84e706624ff41348ef9030e04b4a3e4fef9fde) (ReplayFast.packedGroup 4 0x1b3496790cb1aaa42349ca92411ec54036807878d26fa45dc3c781cb039e40344248fcf196545de8bb8e9f26fa362ca5e948710923f3c8bb8843201e1e3c76a9361106a39a4a2f81cb1caa39dc0d4883727ca463c88391a4a31f403c7a392a7231e43ec77c8ccd2ac1517e9be8d8b290e21247e78843201e1e3c76a9361106a11d484f86d51c96517c04480992156401c90f918f1c9a4fac199841f1e025132a43c8431b1645dc807878f1daa4d8441a8475297a1e2c36a94871a76510c9948e151caa074472590ab1cf24a9c9378de11cde05fca944de1a2ee362ca5e88430daa403c3c78ed526c220d423a948726fa510c9948e551c9642ac9538b411a7639a4527878b013238546f081d1025a4f2c4208e7924de487ca2f95631d3e2a04618812b18e6403c8868f471fee17ac8d88d6102ee489c9ab54438daa1d7ca214e15a01e34ec76a8d8b297a3854421878f213e521c9be93291caa0744863812d02564f2c8c788411d0a3fdc2f5949902ee05f46af93031d953a168bb8e9e9dab403ca5e878b10861b54a4388391daa3a149fa87970f2a1f542f290a325214fd68bb900f1d0a1ea43d388391b161e2c42186d50f1e21249fa92a726c2365c41a847526c652c48718836a7eb4df4a5e88491f9e45dc6448c9327ea3a14584900f221a)) (q (ReplayFast.packedGroup 3 0x32cc6aa4ff79fee20e4725910d26ee403c41c88370f1a1e3c9be8ffb025606a48bb8395050a3572886cb0b201e443441c925f1e8e26a4989878b201a026497f8e892a7a4b9c7018e8f1c6a3eec56c8e4b15c63de48888a75106e48b4a4f8ad51e5a43fc7148a710f1a1e3ca1e8a4f0f124df47fd812b26b25484a898ad1226644b4713936f2216444c70f9115213e48bc0d48093106a02247fb94bd192632248bb8c73243e139c9538c3128022d04ab18e7f29f6422c5c38e2f2a16485c83e901b1501392e806808922ee17ac42490cd0bd62124806808922ee392ca5594009c974df47e78e4b201e1e348bb83950f1e) (ReplayFast.packedGroup 1 0x94d88290b7e4c4c74f9177201a022404c8ff70bca21247e7924b219a403a925c6d70d9a0a14925500fa01e1e348bb937d0f1e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2200000000000000100102002000000100020002000000001120200002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2200000000000000100102002000000100020002000000001120200002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2200000000000000100102002000000100020002000000001120200002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 45, 53, 56, 60, 97, 113, 128, 157, 169, 176, 188, 249, 253] 0x2200000000000000100102002000000100020002000000001120200002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 88 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 23 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
