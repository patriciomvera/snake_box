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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1b634c2d853)) (leaf 0x1a625c4a893)) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x130830)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0xd75a7248)) (leaf 0x1ee2dc53897)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x13d8ca)) (leaf 0x1f23dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xbed7623a)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11762726c)) (leaf 0x1da394718a5))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xec5d1254)) (leaf 0x1ae32463847)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x153ea028e)) (leaf 0x2023fc7c8c1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0xb3d60234)) (leaf 0x3605c0a01322584a088)) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x10c611420)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0xe05b924c)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0xe21bc36869) (leaf 0x13be704de)) (leaf 0x1fa3ec7a8dd)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x121892)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x13a8c4)) (leaf 0x1fa3c4768e5))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x12d8aa)) (leaf 0x3b06e0d019a3286204c)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x152874)) (leaf 0x1322240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,(up h 73 [74, 75, 105] (by decide))⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(inc h 11 2 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 4 2 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 29 4 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 17 2 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(inc h 46 6 (by decide))⟩,(up h 128 [127, 124, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(inc h 1 1 (by decide))⟩,(low h 76 [75, 74, 80, 68, 92, 108] (by decide))⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(prev h 26 3 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 56 [55, 54, 52] (by decide)),(prev h 39 7 (by decide))⟩,(up h 126 [125, 122, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1a2334648c5)) (leaf 0x16a2644a885)) (.fork (.fork (leaf 0xe214426849) (leaf 0x1328b4)) (leaf 0x1be36c698cb))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xdbdb035e)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x1da1c43682d) (leaf 0x13466127c)) (leaf 0x4007c8f61e83605c078)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xc4d82302)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x11e635270)) (leaf 0x1d2394648a9))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xf1ddc256)) (leaf 0x1d63346588b)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x14c868)) (leaf 0x73))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0xb9d6c2d6)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0xb215424819) (leaf 0x13583a)) (leaf 0x1c237c6c8a1))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xe5dc4386)) (leaf 0x1822c450841)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x148e8a288)) (leaf 0x1fe3ec7b8df)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0xd2d9e244)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xea19431825) (leaf 0x129e4c276)) (leaf 0x1e23bc688b1))) (.fork (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xfb5ef25c)) (leaf 0x1ea3646a8d3)) (.fork (.fork (leaf 0x18e23c44887) (leaf 0x158880)) (leaf 0x1422741081d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 74 [76, 66, 90] (by decide))⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 54 [56, 22, 118] (by decide)),(inc h 37 6 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 5 7 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 31 4 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(pinD h 51 0 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(prev h 2 6 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 15 3 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 43 5 (by decide))⟩,(up h 127 [125, 123, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(inc h 9 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 34 6 (by decide))⟩,(up h 120 [119, 104, 88] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 21 4 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩,⟨⟨(up h 67 [68, 71, 99] (by decide)),(pinD h 63 0 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e02403803) (leaf 0x13a25446885)) (leaf 0x1a62cc4d893)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1318b2)) (leaf 0x1f23846c899))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xd9dac248)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x13165b27a)) (leaf 0x1f23dc748d9)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0xc1d7c23c)) (leaf 0x15229451885)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x11ae2e26e)) (leaf 0x1ee39c718a7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x12b8a6)) (leaf 0x3a06c0c918c31044048)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x157ea854e)) (leaf 0x4e01c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x11b806)) (leaf 0x17626c4981b)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x10e615428)) (leaf 0x1fe3846f8db))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xe2dbe24e)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x142e7e284)) (leaf 0x4007e8f41d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x122894)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x13b846)) (leaf 0x3d83c0768ea1c83305606c))) (.fork (.fork (.fork (leaf 0x10b13f) (leaf 0xf8dea25a)) (leaf 0x1ae35469853)) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0x15587a)) (leaf 0x1a624c29813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 1, 7] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,(up h 73 [77, 89, 105] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 36 7 (by decide))⟩,(up h 124 [123, 116, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(inc h 5 1 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 30 4 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(prev h 47 7 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 77 [73, 93, 13] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 26 7 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(inc h 41 7 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 118 [117, 120, 114, 102, 86, 54] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 5 (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107109) (leaf 0xb0d5a2b2)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x10a60d264)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x12689c)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x137e6827e)) (leaf 0x1fa3ec758db)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x120890)) (leaf 0x1622a452829)) (.fork (.fork (leaf 0xc217c2e821) (leaf 0x139842)) (leaf 0x1da3ac718ab))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xf45e13c0)) (leaf 0x1da3346288d)) (.fork (.fork (leaf 0xfe1ec3785f) (leaf 0x16ced229c)) (leaf 0x790ea1cc390610a2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xbc571238)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x114621440)) (leaf 0x1c234450861))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0x1298a2)) (leaf 0x1ca32462885)) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0x14685c)) (leaf 0x4007f8fa1dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xd4da2342)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x12c6514a0)) (leaf 0x1f23d46a8b5))) (.fork (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x12f82e)) (leaf 0x1ee3646b8d3)) (.fork (.fork (leaf 0x1922a44c889) (leaf 0x2bf)) (leaf 0x19231c24847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 3 0 3 (by decide)),(prev h 0 2 (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(inc h 25 6 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 38 6 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 84 [82, 88, 20] (by decide))⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 19 4 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩,⟨⟨(up h 63 [61, 55, 47] (by decide)),(inc h 53 7 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 3 4 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 28 5 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(prev h 10 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(prev h 35 4 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩,⟨⟨(up h 68 [76, 84, 100] (by decide)),(start h 7 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1d638c35863)) (leaf 0x1a626c4b893)) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x102dfe260)) (leaf 0x1b235464899))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0xd8daa248)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x13065927a)) (leaf 0x1181f7)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xc0d7a2f2)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x13783e)) (leaf 0x1d239c718a7))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xeddd4254)) (leaf 0x1ce35c63847)) (.fork (.fork (leaf 0xf21d434859) (leaf 0x1488e0)) (leaf 0x2023f4788c1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xb55632c4)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x10d613424)) (leaf 0x1fa3746a89d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x12781e)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0x142854)) (leaf 0x1fa3ec6e87d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xce595242)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x125643274)) (leaf 0x1fa3b4728ad))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xf7de825a)) (leaf 0x1e2384688cd)) (.fork (.fork (leaf 0x10e21441803) (leaf 0x1538f6)) (leaf 0x13e23c0f80f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,(up h 73 [75, 77, 105] (by decide))⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 23 5 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(inc h 11 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 36 5 (by decide))⟩,(bitC h 58 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 4 6 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨⟨(up h 60 [58, 52, 44] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 128 [126, 120, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 1 4 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 26 5 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 126 [125, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 8 5 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 33 4 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩,⟨⟨(up h 65 [66, 67, 1] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x2023f47c8f5)) (leaf 0x1aa2744a885)) (.fork (.fork (leaf 0xe214426811) (leaf 0x10960b264)) (leaf 0x1b634c6589b))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xdcdb2362)) (leaf 0x1f22e454899)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x13f84e)) (leaf 0x1fe3f47d8eb)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0xc758730c)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0x11f637270)) (leaf 0x1f23a454869))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xf35df258)) (leaf 0x1da3346588d)) (.fork (.fork (leaf 0x1fa1f43a85d) (leaf 0x14d8ea)) (leaf 0x670ae13c24045086))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0xbad6e238)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x11361f43c)) (leaf 0x1c236468861))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xe75c738c)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x1458da)) (leaf 0x1fe3dc778bf)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xd3da0246)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x13c848)) (leaf 0x1fa3e47a8e5))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0xfc5f125c)) (leaf 0x1ea35469895)) (.fork (.fork (leaf 0x15226444885) (leaf 0x2b7)) (leaf 0x7e0ec1b833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩,(up h 74 [78, 66, 106] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 25 4 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(prev h 6 5 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(inc h 31 6 (by decide))⟩,(up h 116 [124, 84, 52] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 19 2 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩,⟨⟨(up h 62 [58, 46, 126] (by decide)),(pinD h 52 1 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(inc h 3 1 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(prev h 28 3 (by decide))⟩,(up h 112 [108, 104, 48] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 127 [123, 119, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 10 2 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 21 6 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩,⟨⟨(up h 68 [66, 76, 84] (by decide)),(start h 3 (by decide))⟩,(cycle h [25, 27, 29, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1622b4548a5)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x105e04262)) (leaf 0x1f23644c859))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0xdadae24a)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0x13365f27c)) (leaf 0x1f23d46c879)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0xc3d8023c)) (leaf 0x16a2a452825)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x138840)) (leaf 0x1f23a4738a9))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xf0dda256)) (leaf 0x1d633c668cb)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x15eeb6294)) (leaf 0x43))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0xb8569236)) (leaf 0x1ba2844e89b)) (.fork (.fork (leaf 0xb215c24819) (leaf 0x110619268)) (leaf 0x1fe37c6b85f))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x128820)) (leaf 0x1822fc588a1)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x145e84286)) (leaf 0x4007e8fa1e83b05e07c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xd1d9c244)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xd219431845) (leaf 0x128e4a276)) (leaf 0x1fe3bc7586f))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x12e8ac)) (leaf 0x1ae34c49853)) (.fork (.fork (leaf 0x3104a08c11021441004) (leaf 0x188f0a2ac)) (leaf 0xc216410819))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 24 4 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(inc h 12 2 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(inc h 37 4 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(inc h 5 5 (by decide))⟩,(up h 82 [84, 90, 18] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 49 7 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 2 3 (by decide))⟩,(up h 78 [77, 80, 110] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 27 4 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 42 6 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 34 4 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [12, 16, 44, 48] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xb2d5e2ba)) (leaf 0x16e25c43817)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x133836)) (leaf 0x1c23746a8cd))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0xdf5b724c)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0x13a66d280)) (leaf 0x1fe3ec758db)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xcad8e240)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1c21842e851) (leaf 0x12263d272)) (leaf 0x1f63ac718cb))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xf55e33c4)) (leaf 0x3b06e0cd1943104604c)) (.fork (.fork (leaf 0x1fe1fc3785f) (leaf 0x1508f0)) (leaf 0x5a09406805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0xbdd742e6)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x115623444)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xea5cd252)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x150e9a28c)) (leaf 0x4007f8fa1ec3b86f0be)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0xd5da4346)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x12d6534a4)) (leaf 0x1fe3e47b8d7))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0xfedf625e)) (leaf 0x1ee35c698c7)) (.fork (leaf 0x19a27446885) (leaf 0xc21742884d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 0 6 (by decide))⟩,(up h 75 [67, 91, 11] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(inc h 13 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(inc h 39 4 (by decide))⟩,(up h 125 [127, 117, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(inc h 7 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 48 [46, 40, 112] (by decide)),(inc h 32 5 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(prev h 19 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 63 [55, 47, 127] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [2, 6, 18, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(prev h 3 7 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 28 7 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 45 7 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(prev h 10 6 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(prev h 35 6 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 22 4 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1ca38c32863)) (leaf 0x1a625449883)) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x101dfc260)) (leaf 0x1f23846c8d5))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xd85a9248)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x12fe5827a)) (leaf 0x1fe3dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xbfd7823a)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x11862926c)) (leaf 0x1de3a4738e3))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0xecdd23a2)) (leaf 0x19231c43847)) (.fork (.fork (leaf 0xf21dc34859) (leaf 0x1546a128e)) (leaf 0x2023f47c8e1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0xb45612c0)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xba15429815) (leaf 0x10ce12422)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xe0dba24c)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0xe21b434851) (leaf 0x13ee764ea)) (leaf 0x1fa3ec768dd)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xcd593242)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x124e42274)) (leaf 0x1fa3c47686d))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xf75e725a)) (leaf 0x1de37c6788f)) (.fork (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x17aeee2a4)) (leaf 0xba1340e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,(up h 73 [74, 65, 105] (by decide))⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 23 3 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 11 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 36 4 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 4 4 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 29 6 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(prev h 17 3 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨⟨(up h 60 [59, 52, 44] (by decide)),(inc h 46 7 (by decide))⟩,(up h 128 [126, 124, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(prev h 1 2 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(prev h 26 4 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 56 [54, 52, 40] (by decide)),(prev h 40 6 (by decide))⟩,(up h 126 [125, 118, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 8 3 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 33 3 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1fa3b46e8cd)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0xe21842884d) (leaf 0x108e0a264)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0xdc5b1360)) (leaf 0x1f23045c8a9)) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0x134e6227c)) (leaf 0x4007c8f61e83a06c078)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xc6585308)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x11ee36270)) (leaf 0x1f23a4648a9))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xf25dd3b8)) (leaf 0x19a32c4584b)) (.fork (.fork (leaf 0x1fa1f43d85d) (leaf 0x165ec4298)) (leaf 0x7f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x11c808)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xc216424819) (leaf 0x112e1e26a)) (leaf 0x1c237c68861))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xe6dc6250)) (leaf 0x400608be1782e050040)) (.fork (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x149e8c288)) (leaf 0x1fe3ec7b87f)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x123816)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x12a64d276)) (leaf 0x1e23b458871))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xfbdf025c)) (leaf 0x1ba354698c5)) (.fork (.fork (leaf 0x18e23c43883) (leaf 0x2b3)) (leaf 0x15229c14827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(inc h 25 3 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(inc h 37 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 6 3 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 31 5 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(prev h 18 7 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩,⟨⟨(up h 62 [61, 46, 126] (by decide)),(inc h 51 7 (by decide))⟩,(filled h 62 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(pinD h 3 0 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(inc h 28 2 (by decide))⟩,(up h 112 [111, 104, 48] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 15 5 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 43 7 (by decide))⟩,(up h 127 [125, 123, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 34 7 (by decide))⟩,(up h 120 [118, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 21 5 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩,⟨⟨(up h 67 [65, 71, 99] (by decide)),(start h 1 (by decide))⟩,(cycle h [19, 20, 83, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1ba3344e88d)) (leaf 0x13225449885)) (.fork (.fork (leaf 0xde1442780f) (leaf 0x105603262)) (leaf 0x1f236464899))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x12581a)) (leaf 0x1f23045c8b7)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x13e84c)) (leaf 0x1f23dc6c879)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0xc2d7e23c)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x11be3026e)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xf05d9256)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x14a864)) (leaf 0x5d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0xb7567236)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xf21842c857) (leaf 0x10f617268)) (leaf 0x1fe3846f85f))) (.fork (.fork (.fork (leaf 0xe21041882d) (leaf 0xe3dc024e)) (leaf 0x1171bf)) (.fork (.fork (leaf 0x2003886e0d81a028030) (leaf 0x1438d6)) (leaf 0x4007e8fa1d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xd0d9a244)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x128649276)) (leaf 0x1fe3c4778eb))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0xf95eb25a)) (leaf 0x1aa34c49853)) (.fork (.fork (leaf 0x3105209411021441004) (leaf 0x1857032aa)) (leaf 0x13a2540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 74 [73, 76, 66] (by decide))⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 124 [123, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(inc h 5 3 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 30 6 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 18 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(pinD h 49 0 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(inc h 2 1 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 27 2 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 56] (by decide)),(inc h 14 6 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 34 3 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(inc h 20 7 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩,⟨⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xb1d5c2b6)) (leaf 0x16e25c49817)) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x10ae0e264)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xdedb624c)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0xfe1c43784f) (leaf 0x140850)) (leaf 0x1fa3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xc9d8c240)) (leaf 0x1622a444829)) (.fork (.fork (leaf 0x1c21842f851) (leaf 0x12163b272)) (leaf 0x1de3ac718cb))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xf4de23c2)) (leaf 0x1da3344684d)) (.fork (.fork (leaf 0xfe1dc3783f) (leaf 0x14f8ee)) (leaf 0x3205404805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0xbcd722e2)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x114e22442)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xe95cb252)) (leaf 0x1aa33462885)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x14fe9828c)) (leaf 0x4007f8fa1ec3b85f07e)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xd55a3344)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x12ce524a2)) (leaf 0x1fa3d46a8b5))) (.fork (.fork (.fork (leaf 0x10c145) (leaf 0xfddf425e)) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x19623c45883) (leaf 0xe21a428849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(prev h 0 4 (by decide))⟩,(up h 75 [73, 91, 11] (by decide))⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(inc h 25 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 55 [56, 63, 39] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 7 3 (by decide))⟩,(up h 84 [88, 68, 20] (by decide))⟩,⟨⟨(up h 48 [47, 40, 112] (by decide)),(inc h 32 3 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 19 5 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩,⟨⟨(up h 63 [59, 55, 31] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [2, 4, 10, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 28 6 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 45 5 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(prev h 10 5 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 35 5 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 5 (by decide)),(inc h 22 2 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x15229444885)) (leaf 0x1a62cc4b893)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x103e00260)) (leaf 0x1f23846c8c9))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xd95ab248)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x130e5a27a)) (leaf 0x1f23dc7a8d9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x11e80c)) (leaf 0x2c8550a614828c41022)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x119e2c26e)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xeedd63aa)) (leaf 0x3a06c0d019231044048)) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0x1576a754c)) (leaf 0x2023e4708c1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0xb65652c8)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x10de14426)) (leaf 0x1fa3746685d))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xe1dbc24e)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x141e7c284)) (leaf 0x1fa3d47687d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0xcf597242)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x126645274)) (leaf 0x1fa3b4668ad))) (.fork (.fork (.fork (leaf 0x27c2f82003f0740d81701e) (leaf 0xf85e925a)) (leaf 0x1e2384688c9)) (.fork (.fork (leaf 0x11621441803) (leaf 0x154878)) (leaf 0x19e23c2780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,(up h 73 [75, 89, 105] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 23 7 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(inc h 11 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 36 6 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 81 [82, 83, 85, 89, 65, 17] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 30 2 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 17 7 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(prev h 47 6 (by decide))⟩,(up h 128 [124, 112, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(prev h 1 6 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(prev h 26 6 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(inc h 14 2 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 41 5 (by decide))⟩,(up h 126 [122, 118, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(inc h 8 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 33 6 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 29, 27, 23, 15, 95] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩,⟨⟨(up h 65 [66, 69, 1] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x119882)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0xe218428849) (leaf 0x109e0c264)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xdd5b3364)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0xfe1c437867) (leaf 0x136e6627e)) (leaf 0x1fe3f47d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0xc8589310)) (leaf 0x1d22c4548a7)) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x11fe38270)) (leaf 0x1f63b4758e3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xf3de03be)) (leaf 0x1da3446688d)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x14e86c)) (leaf 0x790da1ac35061092))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xbbd70238)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x113e2043e)) (leaf 0x1c236450861))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xe7dc838e)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x14ce9228a)) (leaf 0x1fe3dc5f87f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0xd45a1340)) (leaf 0x16a2cc4a835)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x12be50278)) (leaf 0x1fa3e47a8b5))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0xfcdf225c)) (leaf 0x1be3646b8d3)) (.fork (.fork (leaf 0x1922a444885) (leaf 0x2bb)) (leaf 0xfe1ec1f83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(inc h 25 5 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(inc h 38 4 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(prev h 6 7 (by decide))⟩,(up h 84 [83, 88, 116] (by decide))⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(inc h 31 7 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 19 3 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 53 0 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 3 3 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(prev h 28 4 (by decide))⟩,(up h 112 [108, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 44 6 (by decide))⟩,(up h 127 [123, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(prev h 10 3 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 35 3 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 21 7 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨⟨(up h 68 [66, 84, 100] (by decide)),(start h 5 (by decide))⟩,(cycle h [29, 31, 61, 63] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x1f23a45c8a9)) (leaf 0x13a2644a885)) (.fork (.fork (leaf 0xe21842884f) (leaf 0x106e06262)) (leaf 0x1ba36c698cb))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xdb5af35c)) (leaf 0x1f23045c8b5)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x133e6027c)) (leaf 0x4007c8f41d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0xc458123c)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x11de34270)) (leaf 0x1f23a4728c9))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xf15db256)) (leaf 0x1b63346588b)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x14b8e6)) (leaf 0x64048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xb8d6a2d2)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x11161b268)) (leaf 0x1141df))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xe55c3250)) (leaf 0x1822e4588a1)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x144858)) (leaf 0x4007e8fa1e83b06e0bc)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xd259d244)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x12964b276)) (leaf 0x114a27))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xfadee25c)) (leaf 0x1ba3646a8d3)) (.fork (.fork (leaf 0x3105209411822042882) (leaf 0x1578fe)) (leaf 0x13a26c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩,(up h 74 [76, 78, 66] (by decide))⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(inc h 24 6 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(prev h 12 3 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 37 5 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(inc h 5 6 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 31 3 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 50 1 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(prev h 2 4 (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 27 6 (by decide))⟩,(bitC h 46 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 15 2 (by decide))⟩,(up h 96 [92, 88, 80] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 9 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 34 5 (by decide))⟩,(conC h 9 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 21 3 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 98] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x11a804)) (leaf 0x1b22644b819)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x10be10266)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xdfdb824c)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1de1c43782f) (leaf 0x13b66f280)) (leaf 0x1fe3ec5d87b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xcbd90240)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1c218428821) (leaf 0x12363f272)) (leaf 0x1fa3b4758cd))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0xf5de43c6)) (leaf 0x3b0680cd1943104604c)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x151872)) (leaf 0x11e21c07807))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x11d88a)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x11662526c)) (leaf 0x1ea3b4728e3))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xeb5cf252)) (leaf 0x19e32463847)) (.fork (.fork (leaf 0x108177) (leaf 0x1478de)) (leaf 0x2023fc7e8c1)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xd65a5348)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0xf21c434829) (leaf 0x12de544a6)) (leaf 0x1fe3e47b877))) (.fork (.fork (.fork (leaf 0x19214424809) (leaf 0xffdf825e)) (leaf 0x1f23846c8d7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1aa34c2a853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 76 [75, 108, 12] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 26 2 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(inc h 13 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 55 [56, 23, 119] (by decide)),(inc h 39 6 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 7 7 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(inc h 32 7 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(prev h 19 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 29 2 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨⟨(bitC h 58 0 3 (by decide)),(pinD h 46 1 (by decide))⟩,(up h 128 [127, 126, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(prev h 10 7 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(prev h 35 7 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 4, 100] (by decide)),(inc h 22 6 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1f23643c859)) (leaf 0x1a626c4a893)) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1015fb260)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xd7da8248)) (leaf 0x1ee2dc53837)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x12f65727a)) (leaf 0x1f23dc5b877)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0xbf57723a)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x117e2826c)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xecdd2254)) (leaf 0x1ce32463847)) (.fork (.fork (leaf 0x1f21e43b875) (leaf 0x153ea053e)) (leaf 0x2023f47c8f1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0xb4561234)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xea1742a853) (leaf 0x10ce12266)) (leaf 0x1fa3846e89d))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xe05b9370)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0xe21bc34851) (leaf 0x13e6754e8)) (leaf 0x1fa3ec7a87d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xccd92242)) (leaf 0x1762ac4582b)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x124641274)) (leaf 0x1fa3c4768cd))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xf6de625a)) (leaf 0x19e32c6388f)) (.fork (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x1528f4)) (leaf 0x11e22c0780b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩,(up h 73 [74, 77, 105] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 23 2 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 11 3 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 36 3 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(inc h 4 3 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 29 5 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨⟨(up h 60 [59, 58, 124] (by decide)),(prev h 46 6 (by decide))⟩,(up h 128 [126, 124, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(inc h 1 2 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 26 4 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 56 [55, 52, 40] (by decide)),(prev h 40 5 (by decide))⟩,(up h 126 [125, 122, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(inc h 8 2 (by decide))⟩,(up h 85 [93, 69, 21] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 33 2 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 20 2 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1f23a46c8c9)) (leaf 0x1aa2644a885)) (.fork (.fork (leaf 0xa213424811) (leaf 0x108609264)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0xdc5b124a)) (leaf 0x1822e454899)) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x1346614c0)) (leaf 0x4007c8f61e83a05c078)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xc5d84306)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x11e635468)) (leaf 0x1f23c4748a9))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xf1ddc3b6)) (leaf 0x1d63346584b)) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0x14c8e8)) (leaf 0xf3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xba56d2d8)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1358ba)) (leaf 0x1c237c6c861))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xe65c5250)) (leaf 0x20230458841)) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x14968b288)) (leaf 0x1fe3ec7b8bf)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0xd2d9e33a)) (leaf 0x16a2cc51893)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x129e4c496)) (leaf 0x1e23bc58871))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xfb5ef3dc)) (leaf 0x1b235469895)) (.fork (.fork (leaf 0x14e23c43883) (leaf 0x18ff182b0)) (leaf 0x1c628c31823))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,(up h 74 [76, 66, 106] (by decide))⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(inc h 25 2 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(prev h 37 6 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(prev h 6 2 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(prev h 31 4 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(prev h 18 6 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(pinD h 51 1 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 2 7 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 112 [111, 108, 48] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 15 4 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(inc h 43 6 (by decide))⟩,(up h 127 [125, 123, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 34 6 (by decide))⟩,(up h 120 [119, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 21 4 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩,⟨⟨(up h 67 [65, 71, 83] (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x19a31446885)) (leaf 0x1a62cc49883)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x104e02262)) (leaf 0x1f23846c859))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0xd9dac356)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13165b4b4)) (leaf 0x1f23dc74879)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xc257d23c)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1ba1f43085d) (leaf 0x11b62f26e)) (leaf 0x1ce38c638a7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xefdd8256)) (leaf 0x3a0680c918c31044048)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x15b6af55c)) (leaf 0x5b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x11b886)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x134838)) (leaf 0x1fe3846f8d7))) (.fork (.fork (.fork (leaf 0x620b414811) (leaf 0xe35bf24e)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x143856)) (leaf 0x3f47d0f41d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xd0599244)) (leaf 0x1822c454831)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x13b8c6)) (leaf 0x1131ed))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xf8dea3d2)) (leaf 0x1b635469853)) (.fork (.fork (leaf 0x3105209411821441004) (leaf 0x1558fa)) (leaf 0x1322540c815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,(up h 73 [65, 89, 105] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 24 2 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(prev h 11 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 36 7 (by decide))⟩,(up h 124 [123, 116, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 5 2 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 46 [48, 62, 110] (by decide)),(inc h 30 5 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 18 2 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(prev h 48 7 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 8] (by decide)),(inc h 14 5 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 9 2 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(pinD h 34 1 (by decide))⟩,(bitC h 53 1 3 (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(prev h 20 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [10, 12, 74, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b109) (leaf 0xb155b2b4)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xe218428811) (leaf 0x10a60d418)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xde5b524c)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x13866927e)) (leaf 0x1fa3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0xc958b240)) (leaf 0x1d22e4588a9)) (.fork (.fork (leaf 0xc217c28821) (leaf 0x120e3a272)) (leaf 0x1f63bc758e3))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xf4de2258)) (leaf 0x1da3346284d)) (.fork (.fork (leaf 0x1fe1fc3d85f) (leaf 0x14f86e)) (leaf 0x10a20c02803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xbc5712e0)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x114e2226a)) (leaf 0x400708de1b8360680a0))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xe8dca252)) (leaf 0x19231442845)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x1468dc)) (leaf 0x4007f8fa1ec3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xd55a3246)) (leaf 0x17e2dc59897)) (.fork (.fork (leaf 0xf21c434867) (leaf 0x12ce52278)) (leaf 0x1fa3d4728b5))) (.fork (.fork (.fork (leaf 0x107145) (leaf 0x12f8ae)) (leaf 0x1b235c69897)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x63e)) (leaf 0xc216428849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 3 0 5 (by decide)),(prev h 0 3 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(prev h 25 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 13 2 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(inc h 38 7 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(inc h 7 2 (by decide))⟩,(up h 84 [88, 92, 116] (by decide))⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(inc h 32 2 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 19 5 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩,⟨⟨(up h 63 [61, 47, 127] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 3 4 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 28 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(inc h 16 2 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(inc h 35 5 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 3 (by decide)),(pinD h 22 1 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(finish h)⟩,(cycle h [36, 40, 44, 48] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1f23a43c869)) (leaf 0x1a625c49883)) (.fork (.fork (leaf 0x1961342580b) (leaf 0x1035ff260)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xd8daa352)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x1306594b0)) (leaf 0x1f23dc7a8e9)))) (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0xc157b2f4)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x1378be)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xee5d5254)) (leaf 0x1b2344648c7)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x1576a7290)) (leaf 0x2023f4708c1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0xb5d642c6)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x10de14266)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x12789e)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x1428d4)) (leaf 0x1fa3d4768dd)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xced96242)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x125e44274)) (leaf 0x1fa3b47286d))) (.fork (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0xf7de83ce)) (leaf 0x1c234466851)) (.fork (.fork (leaf 0x14622c42883) (leaf 0x17e6f52a6)) (leaf 0x15e23c1780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(cycle h [52, 60, 116, 124] (by decide))⟩,(up h 73 [75, 65, 105] (by decide))⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 11 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(prev h 36 5 (by decide))⟩,(up h 124 [123, 122, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(prev h 4 7 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 17 6 (by decide))⟩,(up h 100 [99, 104, 108] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(inc h 47 6 (by decide))⟩,(up h 128 [126, 112, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(prev h 1 5 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 26 6 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 126 [122, 118, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 8 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 33 5 (by decide))⟩,(up h 118 [114, 126, 54] (by decide))⟩⟩,⟨⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(prev h 20 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩,⟨⟨(up h 65 [66, 69, 81] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x119802)) (leaf 0x13a25442815)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x10960b414)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xdd5b324a)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x13f8ce)) (leaf 0x1fe3f47d8db)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0xc7d8830e)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x11f63746c)) (leaf 0x1de3b4758e3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xf3de0258)) (leaf 0x1da3346584d)) (.fork (.fork (leaf 0x1fa1f43685d) (leaf 0x1696cb29a)) (leaf 0x3905a0ac15021012))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xbb56f238)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xf216424819) (leaf 0x113e2026a)) (leaf 0x2023846c861))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xe7dc8250)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x14c69128a)) (leaf 0x1fe3dc6f8bf)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xd45a1246)) (leaf 0x1762cc51893)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x13c8c8)) (leaf 0x1fa3e47a8d5))) (.fork (.fork (.fork (leaf 0xaa13422805) (leaf 0xfc5f13e0)) (leaf 0x3d06e0d81aa3104a054)) (.fork (.fork (leaf 0x19226444885) (leaf 0x2b9)) (leaf 0xfe1dc1f837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 74 [78, 66, 10] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 25 4 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(prev h 6 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(prev h 31 6 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 19 3 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩,⟨⟨(up h 62 [54, 46, 126] (by decide)),(inc h 52 7 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 3 2 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 28 4 (by decide))⟩,(up h 112 [108, 128, 48] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(inc h 44 5 (by decide))⟩,(up h 127 [123, 111, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 2] (by decide)),(prev h 21 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨⟨(up h 68 [66, 76, 100] (by decide)),(start h 4 (by decide))⟩,(cycle h [27, 31, 59, 63] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x1822e4588a9)) (leaf 0x16a25449885)) (.fork (.fork (leaf 0xe214427849) (leaf 0x106605262)) (leaf 0x1be3746d8d3))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xdb5af24a)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0xfa1c43682d) (leaf 0x13365f4bc)) (leaf 0x1f23a46c879)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xc3d802fe)) (leaf 0x1ca2a452885)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x11d633270)) (leaf 0x1d239c648a9))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xf0dda3b2)) (leaf 0x19e3346584b)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x14b866)) (leaf 0xc3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0xb85692d0)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x110e1a268)) (leaf 0x3bc3806f8da1ac3384f05e))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0x1288a0)) (leaf 0x1822fc58841)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x146685286)) (leaf 0x4007e8fa1e83b06e07c)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xd1d9c336)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xd219431825) (leaf 0x128e4a492)) (leaf 0x1fe3bc7386f))) (.fork (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0xfa5ed25c)) (leaf 0x1b634c49853)) (.fork (.fork (leaf 0x2904a08c11021441004) (leaf 0x15787e)) (leaf 0x14226410819))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(cycle h [84, 88, 92, 96] (by decide))⟩,(up h 74 [73, 66, 90] (by decide))⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 24 5 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 54 [56, 62, 22] (by decide)),(prev h 37 4 (by decide))⟩,(up h 124 [116, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 5 5 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 31 2 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(prev h 18 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 50 0 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(prev h 2 3 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 27 5 (by decide))⟩,(low h 111 [112, 109, 107, 103, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 42 7 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 34 4 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(inc h 21 2 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [12, 16, 76, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xb355f2bc)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0x1a615429813) (leaf 0x1338b6)) (leaf 0x1fa3846e8d5))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xdf5b736c)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1de1c43784f) (leaf 0x13ae6e280)) (leaf 0x1fe3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xcb58f240)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1c21842c851) (leaf 0x122e3e272)) (leaf 0x1f63ac718ab))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0xf5de4258)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x173ee02a0)) (leaf 0x9a11406805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x11d80a)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x13683c)) (leaf 0x1da3a4728e3))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xeadce252)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0x106a0b) (leaf 0x14785e)) (leaf 0x2023fc7e8f9)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xd65a5246)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0xf21c434849) (leaf 0x12de54278)) (leaf 0x1fe3e47b8b7))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0xff5f725e)) (leaf 0x1ee35c69897)) (.fork (leaf 0x13a2344280d) (leaf 0xe21b42884d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(prev h 0 7 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(prev h 13 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 55 [56, 39, 119] (by decide)),(inc h 39 5 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 7 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(inc h 32 6 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 19 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(pinD h 46 0 (by decide))⟩,(up h 128 [127, 126, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(inc h 10 7 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(inc h 35 7 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 22 5 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1ce38c33863)) (leaf 0x1a62cc4a893)) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1025fd260)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0xd85a9350)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x12fe584ae)) (leaf 0x3ec3f87b8f21cc3585b076)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0xc057923a)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x118e2a26c)) (leaf 0x1ee3a4738e3))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xed5d3254)) (leaf 0x1ae33c63847)) (.fork (.fork (leaf 0x1f21e43b869) (leaf 0x1546a1540)) (leaf 0x2023f47c8c1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xb4d622c2)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x10d613266)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0xe0dba372)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0xe21a428831) (leaf 0x13f6774ec)) (leaf 0x1fa3ec7687d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xcdd94242)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x124e42482)) (leaf 0x1fa3b4728cd))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xf75e73cc)) (leaf 0x1c2344668c9)) (.fork (.fork (leaf 0x14621c42883) (leaf 0x153876)) (leaf 0x12223c0880f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,(up h 73 [74, 89, 105] (by decide))⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 23 4 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(prev h 11 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(prev h 36 4 (by decide))⟩,(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(inc h 4 5 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(inc h 29 7 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩,⟨⟨(up h 60 [59, 52, 124] (by decide)),(prev h 46 7 (by decide))⟩,(up h 128 [126, 124, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 1 3 (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 26 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 56 [52, 40, 24] (by decide)),(prev h 40 7 (by decide))⟩,(up h 126 [125, 118, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 8 4 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 33 3 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 20 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨⟨(up h 65 [66, 67, 81] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x2023e4708d9)) (leaf 0x16a2744a885)) (.fork (.fork (leaf 0xc214426811) (leaf 0x108e0a412)) (leaf 0x1f636c698cb))) (.fork (.fork (.fork (leaf 0x1521a414809) (leaf 0xdcdb224a)) (leaf 0x1f23045c899)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x134e624c2)) (leaf 0x4007c8f61e83a06c0b8)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0xc6d8630a)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x11ee3646a)) (leaf 0x1f23a464869))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x12c828)) (leaf 0x1da334658c5)) (.fork (.fork (leaf 0x1fa1f43a86d) (leaf 0x14d86a)) (leaf 0x2702e03c04005006))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x11c888)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x11361f26a)) (leaf 0x1c237468861))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xe75c7250)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x108175) (leaf 0x14585a)) (leaf 0x1fe3ec5f87f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x123896)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x12a64d498)) (leaf 0x1e23a4688b1))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0xfbdf03de)) (leaf 0x1ba35469895)) (.fork (.fork (leaf 0x19224444885) (leaf 0x2b5)) (leaf 0xe21b41882d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩,(up h 74 [78, 66, 90] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 25 3 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 20 [4, 52, 84] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 37 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(prev h 6 4 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(prev h 31 5 (by decide))⟩,(up h 116 [124, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩,⟨⟨(up h 62 [58, 54, 126] (by decide)),(pinD h 52 0 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 3 1 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 28 3 (by decide))⟩,(up h 112 [110, 104, 48] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(bitC h 57 0 3 (by decide)),(pinD h 44 0 (by decide))⟩,(up h 127 [125, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 34 7 (by decide))⟩,(up h 120 [116, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(prev h 21 5 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩,⟨⟨(up h 68 [66, 72, 100] (by decide)),(start h 2 (by decide))⟩,(cycle h [22, 24, 54, 56] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x1422744c895)) (leaf 0x13a25449885)) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x105603404)) (leaf 0x1f236464859))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x12589a)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x13e8cc)) (leaf 0x1f23d474879)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0xc357f2fc)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11c63126e)) (leaf 0x1f23a4738c9))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xf05d93b0)) (leaf 0x1b633c668cb)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x14a8e4)) (leaf 0x60040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0xb7d68236)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x10fe18268)) (leaf 0x1fe37c6d85f))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xe45c124e)) (leaf 0x118a2f)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x145683286)) (leaf 0x4007e8fa1e83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xd159b244)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x128649490)) (leaf 0x1fe3c4778e7))) (.fork (.fork (.fork (leaf 0x1821041f821) (leaf 0xf95eb3d4)) (leaf 0x1b635c69853)) (.fork (.fork (leaf 0x3105208c11021441004) (leaf 0x15687c)) (leaf 0x13225c0c817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,(up h 74 [73, 78, 66] (by decide))⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(prev h 24 3 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 124 [122, 116, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(prev h 5 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 30 7 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 18 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(pinD h 49 1 (by decide))⟩,(filled h 31 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(inc h 2 2 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 27 3 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 14 7 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 42 5 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(prev h 34 3 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 96] (by decide)),(prev h 20 7 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [11, 12, 75, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0xb255d2b8)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x10ae0e41a)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xdedb636a)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xfe1c43782f) (leaf 0x1408d0)) (leaf 0x1fa3ec5d87b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xca58d240)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0x1c21842f821) (leaf 0x121e3c272)) (leaf 0x1de3ac718ab))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xf55e3258)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0xfe1bc2f83f) (leaf 0x1706d929e)) (leaf 0x11221404805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0xbd5732e4)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x11562326a)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xe9dcc252)) (leaf 0x1ca33462885)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x15069928c)) (leaf 0x4007f8fa1ec3b86f07e)))) (.fork (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0xd5da4246)) (leaf 0x1ee2dc59837)) (.fork (.fork (leaf 0xf21c434865) (leaf 0x12d653278)) (leaf 0x1fe3e47b8e7))) (.fork (.fork (.fork (leaf 0x18e15c24847) (leaf 0xfe5f525e)) (leaf 0x1be35c69897)) (.fork (leaf 0x15a27446885) (leaf 0x19a32c2684b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(prev h 0 5 (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 25 7 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 13 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 55 [56, 63, 23] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 7 4 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 48 [47, 16, 112] (by decide)),(inc h 32 4 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 19 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 63 [55, 47, 31] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(prev h 3 6 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 28 7 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(inc h 45 6 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(inc h 35 6 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 22 3 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11404805) (leaf 0x19231444885)) (leaf 0x1a626c49883)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x131832)) (leaf 0x1c236464899))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xd95ab354)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x130e5a4b2)) (leaf 0x1f23dc7a879)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x11e88c)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x1ba1842e84d) (leaf 0x11a62d26e)) (leaf 0x1ee39c718c7))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x12b826)) (leaf 0x3a06c0d019231844048)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x157ea8290)) (leaf 0x42004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0880f) (leaf 0xb6d662ca)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x10e615266)) (leaf 0x1fa3744e85d))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0xe25bd24e)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x14267d284)) (leaf 0x1fa3d46e87d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x122814)) (leaf 0x1822c454891)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x126e46274)) (leaf 0x1fa3b46686d))) (.fork (.fork (.fork (leaf 0x10613f) (leaf 0xf85e93d0)) (leaf 0x1c234464851)) (.fork (.fork (leaf 0x12621441803) (leaf 0x181efc2a8)) (leaf 0x3205c0a813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 34, 66] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,(up h 73 [77, 65, 105] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(prev h 11 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 36 6 (by decide))⟩,(up h 124 [123, 122, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 46 [48, 38, 110] (by decide)),(inc h 30 3 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 47 7 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 39, 71] (by decide)),(prev h 1 7 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 26 7 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 41 6 (by decide))⟩,(up h 126 [122, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 33 7 (by decide))⟩,(up h 118 [126, 102, 54] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 2 (by decide)),(prev h 20 5 (by decide))⟩,(up h 104 [100, 112, 40] (by decide))⟩,⟨⟨(up h 65 [66, 73, 1] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [9, 10, 11, 12] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002403004) (leaf 0xb0559232)) (leaf 0x1aa2d44a885)) (.fork (.fork (leaf 0xe214424811) (leaf 0x109e0c416)) (leaf 0x1fa3846e8db))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x12681c)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x13766727e)) (leaf 0x1fe3f47d87b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x120810)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xc217c2e851) (leaf 0x11fe3846e)) (leaf 0x1da3ac718cb))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xf45e1258)) (leaf 0x1da3446684d)) (.fork (.fork (leaf 0x1fe1fc3d877) (leaf 0x14e8ec)) (leaf 0x3906a0cc19021022))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0xbbd702de)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x11462126a)) (leaf 0x20238468861))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x129822)) (leaf 0x1aa32462885)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x14d69328a)) (leaf 0x4007f8f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xd4da2246)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x12c651278)) (leaf 0x1fa3e47a875))) (.fork (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xfcdf23e2)) (leaf 0x1b235c698c7)) (.fork (.fork (leaf 0x15222442809) (leaf 0x2bd)) (leaf 0xa213424845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 20, 36, 68] (by decide)),(inc h 0 1 (by decide))⟩,(up h 74 [66, 90, 106] (by decide))⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(prev h 25 5 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 38 5 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(prev h 31 7 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 19 4 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩,⟨⟨(up h 63 [61, 59, 127] (by decide)),(pinD h 53 1 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(prev h 3 3 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 28 5 (by decide))⟩,(up h 112 [104, 128, 48] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 44 7 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 10 4 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 35 4 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(prev h 21 7 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩,⟨⟨(up h 68 [66, 84, 4] (by decide)),(start h 6 (by decide))⟩,(cycle h [34, 36, 38, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1f23dc5c8b7)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0xc214426849) (leaf 0x107607262)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0xdbdb024a)) (leaf 0x1722d454899)) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0x133e604be)) (leaf 0x4007c8f61d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b815) (leaf 0xc4581300)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x11de34466)) (leaf 0x1f23a4728a9))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xf15db3b4)) (leaf 0x1b63346584b)) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x1626bd296)) (leaf 0x6604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xb956b2d4)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x111e1c268)) (leaf 0x1c237c6e8d9))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xe5dc4250)) (leaf 0x1822e458841)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x1448d8)) (leaf 0x1fe3ec7b8ef)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0xd259d338)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xea19431845) (leaf 0x12964b494)) (leaf 0x1e23bc768d1))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xfadee3da)) (leaf 0x1b2354698c5)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x18c7112ae)) (leaf 0xc21741081d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 24 7 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(prev h 37 5 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 76] (by decide)),(prev h 5 6 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(prev h 31 3 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(prev h 18 5 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(inc h 50 7 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(prev h 2 5 (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 27 7 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 15 3 (by decide))⟩,(up h 96 [92, 88, 32] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 127 [125, 123, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 34 5 (by decide))⟩,(up h 120 [119, 118, 104] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(prev h 21 3 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [14, 16, 46, 48] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x11a884)) (leaf 0x14226444819)) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x10c611266)) (leaf 0x1fa3846e8cd))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xdfdb836e)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x108a0f) (leaf 0x13be70280)) (leaf 0x1fa3ec7a8ed)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x121812)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x13a844)) (leaf 0x1fa3b4758ad))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x12d82a)) (leaf 0x370680cd1943104604c)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x1776e72a2)) (leaf 0xb21240c809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xbe57523a)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x116e2626c)) (leaf 0x1da394718c5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x12a8a4)) (leaf 0x1ae32463887)) (.fork (.fork (leaf 0x10c177) (leaf 0x15369f28e)) (leaf 0x2023fc7c8e1)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x124898)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0x1d21c434849) (leaf 0x13d84a)) (leaf 0x1f23dc738b7))) (.fork (.fork (.fork (leaf 0x1921a424809) (leaf 0x1005f925e)) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1622844888f) (leaf 0x1ae34c2b853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 76 [80, 68, 12] (by decide))⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 26 3 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(prev h 13 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 39 7 (by decide))⟩,(up h 126 [125, 122, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [4, 12, 36, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(inc h 4 1 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 29 3 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩,⟨⟨(bitC h 58 0 5 (by decide)),(inc h 46 5 (by decide))⟩,(up h 128 [127, 124, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 36 [52, 4, 100] (by decide)),(inc h 22 7 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x35bc5ff8d6912b625644938929122a245c48488f51af6225445388b7118e235c46788d1018e11543c84d7b922e24544ad8959111a223c06484570f2135e66b88d7912ad35c64a48d43129535e66bc8d731aee25144a3892f126235c446c88f917fa249c6bac9150fba245a5fecbfd121935c6498892f119e1f544684d779ae635dc46f4d739ae635a44644d739ae62ffc45c4d739ade35cc4544d799ad635e26b7cd6b1ade225a6b5cd6b1a7e220a6b5cd6b1a7a359c436886f10ca219c42b8843107a1edc41f4d799af235bc6b98d771ad22ffc4968bfd121a24ac48b8915112e22a445c88c911be23e446c88db119e234446388b7114e2254446888f0196116c3c84bfd9aee35ac69f8d6f1ae62ffc6b48c9317fa35b446e886d11ee220c487889711e622a446c88b9119135de6bb8d69119535de6bb8bff117535de6b98d77115535ce6b78d73113535be6b78d3f110935be6b58d6f10e535ae69e8d6b10b134f64288d3d10a535b66b688fe9af335e46b48bff1aee35cc69f8d6f1222244c47f8c9311ee2ff446e88cb117622ac44d888510e235b643287c110cd2ff647f88cf0fa62342649c8ff11ca1f5c4734d799af235cc6bb8d6917fe34fc6b588fb11fa23944738c93110a226c45588bb1196237446f88cf119222e4454889711062ff442c886d013621925fec85117fa214a649cd6f1ad621c4439886710b2324c4294d799af235a45ff8d771ae634fc6b78d6b1ace238447188cf119622ec455889911362234442887110e6219442d800d107a210a6b9cd3f1ae6221a69fc87b1a7e21f26bccd691af223326b4c8bf1a9223026bccbff1af222f25ffc8af1a8222c26bccd771af222b26bbcd771ae6227444f888d110e21ec5ff887c9af335e46bb88a09af335e46b4888a9af335e46b688789af335e46b888629af335e46ba884e9af32fc45f7883a9aef35a46b988889ad335b46b488769adb35c46b688609ae335d46b8884c9aeb2fbc5f688389ae735a46b788749ad335b46b4885e9adb35c46b6884a9ae32fb45f588369adf35a46b5885c9ad335b46b488489adb2fac5f488349ad735a46b388469ad32fa45f388329acf2f9c5f288309acb2efc3d08bbc9ab3356455e4d639ab22aea6b0cd591571357e6ac8ab69abb356455a4d5b956635663cc8ab09aaf0024404800a9aab0024403800a9aa70024402800a9aa3001440080069a9f00143ff80069a9b00143fe80069a9700243f1800a9a9300143e880069a8f00043e680029a8b00043e580029a8700043e480029a8300043e380029a7f00043e180029a7b00043de80029a771e8c3cd87b09a731e843cc87ae9a6f1e6c3d187ac9a6b1e643d087aa9a671aec0054d318d72002a697c6b7001534b635a800a9a571acc0054d298d62002a693c6af00153496356800a9a471aac0054d218d26002a68fc69100153476347800a9a371a340054d198d16002a68bc68900153456343800a9a271a140054d118d02002a687c67f0015343633e800a9a1719ec0054d09801619e40044d07801619dc0044d05801619d40044d038c56001a680c629000d33fe313800699fb18940034cfb8c46001a67cc621000d33de30f800699eb18740034cf38c36001a678c5fb000d33be2fc800699db17dc0034ceb8bea001a674c5f3000d339e2f8800699cb17bc0034ce38bda001a670c5e9000d337e2f3800699bb17940034cdb8bc6001a66cc5e1000d335e2ef800699ab17740034cd3800e176c0024cd1800e17640024ccf800e175c0024ccd800e17540024ccb800e174c0024cc9800e17440024cc78b8a000a662c5c30005330e26480029983122c0054cbf8912002a65ec487001532ee242800a9973120c0054cb78902002a65ac47f001532ce23780029963104c0034caf8822001a656c40f000d32ae20680069953102c0034ca78812001a652c407000d328e20280069943100c0034c9f8802001a64ec3ff0005326e1fa800299330f940014c9787c6000a64ac3e10005324e1ef800299230c2c0044c8f86120022646c3070011322e182800899130c0c0044c8786020022642c2f10011320e177800899030bb40044c7f85d6002263ec2e9001131ee173800898f30b940044c7785c6002263ac2e1001131ce16f800898e30b740044c6f85b60022636c2d9001131ae16b800898d30b540044c6780120b4c0054c6580120b440054c6380120b3c0054c6180120b340054c5f84f2001262ec2770009316e13a800498b309cc0024c5784e2001262ac26f0009314e128800498a3093c0024c4f849a0012626c24b0009312e1248004989309140024c4784860012622c0050482001a621c005047e001a620c005047a001a61fc0050476001a61ec0050472001a61dc005046e001a61cc217000130de10a8000986b05440004c33829e0002618c14d000130be0a58000985b040c0044c2b82020022614c0ff0011309e07e8008984b039c0004c2381ca0002610c0e30001307e0708000983b037c0004c1b80ca001260cc0630009305e0308004982b017c0024c1380ba0012608c0590001303e00080570005303600080550005302e00080530005302600080510005301e000804f00053016000804d0005300e000804b0005300601b800097ff00d40004bfd803200025fdc01700012fe600a800097ef004c0004bf58022) (q (ReplayFast.packedGroup 6 0x399e14f827d0589390e7218b6a9ccb390c5b64e639c862dba730cb7b05562df272fcbb306722ed272ec5410a8a151c3c987a506d6063272dc287048d33863c8846508d233846508d369cb3353c69a4e57865a0c9469c4e558a721e52729c419085a34da728c1950f25345e3d283bb1a2e0cb469c4e4f86f605c2726c44d018a1e52725c26104b234d2724c25f04ae34d26cec7871b3936ae3ca879309d236aa723c4a7023a1e4a722c62f0c7634da721cb671aa22da26f9c4c11be539060dd81e09c7f1e5c07c81d89a2f0eec64483be9c3704343c74d138c6a191c69b4e398dd619142f54e1d8ee61e92711c4b91a7538c63088c489c3f0344020878e9893185430c879d045a0afa609cc131c56312415f4cfb8f4a1dbc67d87749c1f06dc0d981b91c1e387c0ad869f1c6138f66418d389c6303e43d287930df61dec37687230e4e200c0ec84971c62384c71e84d11bf61e7411682fb057e388c71a8e1d0c9a1e7a714c3f90b6d38f63d2872b1c7a1dcc32b82c09bf7181c2ff8d369c7b1e9439587730cae33cc162875d0ff21b1c3cf4e238d821b2c1a44e1d851e0a2c3a84def804a0fbc3c74e138bfa384a715c2c1057e314462a8d349c631e4c26c8e310a11387e70781b9036606dc3d2877b0f261bec70f81551c5637bc40586a51c3a1e743948e230ee937be3d287930df637bc3bd86ed0e4e38f469d87a50ef61e4c37d87290eea1b5436c8d230ee6338c40186ed0cc638843ce86070c2a03e40ec8dfb0eba0a4c67982bf1a6e089426c879f0a12192c21a879100e202ba71ec7a50ef61bb43c986fb0e4e200c2528e3d0a16136471486d70db6384c710879d0c2a38e43038d129c7303e40ec8e210f3a1e94395877319fa33cc32b82c50eae0a443c88499096e15841f9846b1b0e02a2710c2fb1c41384e3d2877b0c0a384a714c7930f4a1bec252877b0dda1c9c401876f0eea33ec7148cd50c0a181c3ce80f903b20bec2688e35845a0d2415f83ab0ea238ce367831f0f3d38ae71587a51c661cac71a8d3b0f2638e426c8e1b1a271e943bd86ed0f261bec69b8e3d0e4e344c68b8e290edd38f63d2879319d2338c2828d1b0edd386e3c987a51c661cac7158e351a761dec37686fb1c361a643934e3b990e32341a84e1b8f4a1e4c37d88031c36181c3ce80f9005605ec0544e398f4a1e4c37d84a50a1538d63d287930df637ba719ce2b0f4a1dec3c986fb0eea38cc3cf8e351bde34ea71bc2c50ff20b0271ac6d70db60bf4702c3510ff60d2a719c77b0f261bec719850b09ae34ec36b86db05fa0d44367831b1c0938ce3c986fb1a3637bc69d4e31993e13c2717cced1c5b327c69b4e2b8f4a1dec3c986fb0e521dd436a8d230db20bf41a8831b1c0938a63c9850b0a0a1364713cced1a6d387e3d2877b0dda1e4c37d87210e46387c0aa87a50ef61e4c37d877510461e743548e231c3938963288d369c471b5436c8e21845a0d2a70fc7930df61bb43bd87230e5238766f786991a75386e3c9860b0c0234dc26c84310a1138662528d3a9c2f10d42844e158f4a1d6c32f87729c2734dc328872b0ee5384634c869f1a75383e28e850f0f2e06cc3c94e0d87b21e3a705c7030dfa1e4c1ba87a49c13171c3cf4e0785220a2c3c883fd0f3d381637687589c07124c2478d3a9c030e5c39e87a49bff04b46fec1331a7137ee3d287290efa1dd469187589bf31e5439a84530a7137de023879e9beb0f043d24df3898a04bc69d8d551a7137c61df87a49bdf1e4c24e84d70a1537b6101879c9bd72f8c5f94d479a8e2cca6f4cd471661379e6a38b2e9bcb351c5964d459a8a27fa6f1cd4513f937866a289fa9bbf35144fc4ddd9a8a27da6edcd4513e935e66bc898c9af735ec4bd4dd99af625e26ebcd7b12ed37566bd89749ba735ec4b94d719ae225526e8cd7112a5373e6b889509b9b35c44a74dcb9ae225326bbcd77128537266bb89409ae735cc4924dc79ae6248a6b7cd6f11e137166b788ee9b13362446a4dc39b12234a6b4cd69118937066b488c297ff2ffc45a4dbf97fe22ca6b5cd6b1149360e6c188929b7b360c4484d3f9a7e22026ddcd3f10fd34f669e88569b7334f442a4d679ace21126dbcd67108536d65f2882e9b671e8c3834db18f420de26d7c79903e136b63cc81ee9b571e840b74da989aa13846d3c1930f253696116831b02aa0d226d1c51d0dda1c8a6d0c7a10dde0d926cfc5211b3b1bb438e4d9b8a32366637d871e98970afc62582c29b2f024c038825b015d365624f84a91a75364e37686ef02fd364639687549b1f023400f80b29b1b2fdc3d34d8b86560ccc69c4bfd80e205fa6a3cb291a8e2caa6a2c9f11a8a27ca6bbcd73125235dc5fe4d85812a025c3c98d350876353469b4d739ade35cc6c24d779ae635dc47c4d6f9b1235bc46b4d739ade35cc46d4d89919e23446c3c0750f2210ac03d878e9b0b23d4484890b192623ba6b7cd6f1ad2231a6b7cd6f17fe22da6b7cd6b1ade229a6b5cd831ad622526c1c88d111e35f6024879107f601143c74d799af635e44be4d7b92de352c4b84d799af235dc6b9896b12b236046bd890d11ee23e447288d90132233a6bdcd711af235ac6b78bff1ae635a44b58d8112da25546bf8941124e35ec44a88a71afa22dc46388da9b03256c4ac87db11fd35fe4ad8959125e1f844984d7d9ad6) (ReplayFast.packedGroup 6 0x3dfa7f7c4651d66335467b8f889fdb0a2c7f5c225057d3a8626a8ea09a7b34f44354f679ece280a7f4cf6714093f9e7b38a069fcb294c52b4fe394a629627f0ca5314a93f7e53d8a7e9fbb29ec5404fdb94f629f27b2cf65151d3f667b28a909faf3d945464f639ec62d327b0cf6116e93f567b38a089fa73d9c5054fd194a6296a7e7ca5314b93f365298a5e9f9729ec5414fc994f62a127e3ca7b150d3f167b28a929f873d9454a4fc19ec62d3a7dfcf6316a13ef67b08b769f773d845bc4f5f9ebe2e627aecf5d17493d6e7ad8baa9f733d9c5064fb79eca2a5a7abcf5717a935ee6bd898a9eab3d545e24f539ea62f2a6bccd7913493ed678782ab0ef13ece3638df69f6308941654c4d86920d4410c8c350f4d314e6298c4d015d3ebe6be804700821e7c3c7856b0c7e16da7d6c3cb078e1ea27d5c36306ae1c727d4c0210f1d3e9e24a81150f1d3e963d28ce319ce1dca7d1cbfd00e206040574fa187da0fcc3c7806f01513e7e37d87229f3b10747b54f9b9afa3e4c75986371f113e6631b8efe9f2f1bec3d24f959c3234ec24884b69f2735f402384649f23346c69d4f8f9a363e3665d8d3a9f1701f469a4f89995e34da7c3c1b303bd3e1635186a906913e0e07580af184207827c0c1b303721e943c986fb0ee53dfe65b8d3a9efb03e415f4f7b889639527bccd2f1a753dde3d283950f293dd670583af0eed3dce6528e549ee303bc7b7c07101513db6222844b1a6d3dae086878e9ed30f543c74dc9837a15443c94d7798ae317c06c4db787260efa6b3c47708f60762649c5cb0b9239ea765c7911d96035c6c0c0c11a6935c61f483ef07da1e7403880f11a7f09940544d8382ba05a43c985170df635fe70c850a9adb35b44824d799af235ee6bd8d7f1ade36246b48bff1ad6360c69f8d3d10d621946b8896712b2371405088e49aff35fc6b98d7112ce36044824d7f9ae225a46e889671afe24f26b6cd6d192637144834d6d9ada34f44358d3f1b0635ac5ff8d691b12324c4754d3d9a7a359c6da882d105636dc41e87b3107d35c66b88d771b8e245c48a8dc9125e1f744984f679de628027b2cf650f2a3d9c3cb8a8b03722a227b2cf650f4a2a2c2a78a889ecf2a2c7678a889ecb2a2c7668a889ec72d246a68b4a9ec33d843c88b73052a2dc27b0cb730c9e2dc27afcb951aa62e5a7aecba31e422e827adcba71aae2ea27abcbd117a63d5c7acc7370f293d5e5e98ead17a13d565e086ef17853d4e5e38e0b17913d460ae817e9e9f0a4414a87549e9b1c7c67785909e97149c7624f49882a34da7a3ce571be93b961a4834d18de04147724f4598ba34d27a1cabf0ada2b027a0cad115a616142be87a89e7f022404687a69cff39fc26687969e7b1e7469b8dfb0e3e33bc2c74f3b8a121e4a79cc3ed0f1d3cde1a2834702913cbe3ca85411e5d3cd66a88d369e67136c0b687929e632f745ef4f2f89aa3952796c7a51d323c543cb855103b53cae32587549e5333cc69b4f27835e1e5278cc0711e313c5678a87a49e4b352469b4c79869a31e41a44f23931e129c4c84f2185fe1a9c3ce4f1f8f3e16ec41085b89e3b09fc1448d349e370a9c7834f19805602a278bc3d10f1d3c5637d8f0e9e27382c7874f119a7e360a77cc79100823be2787c7750f4938e62ba8e389e1b2afc2bc8ac09e170a9c12982c69def1e4412e8ef71a6a01b406b4f099dda09f41438ed91a6a3c1e12982c09ddb0b0c15f825d1db13bbe7778eec9e0b051c0a1834c9e0701b40408ed89e031e4474a80d501023b5277fc431086634da77ec6fb0ef13bee6be80471dd93be603f8e949def094c12e8ed49deb1ddc3d24ef382ae134c3cb4ef182b20c6c0a44eef8f3e204c2e04eed8b761e7a775c7710f493ba62288d369d971e4403680b901ad3b3e7678eca9dcf0d341a48c891dcb31e469c4ee386ba0d5c3ab4ee18f3e08443dd82129dbf1ee40a44edd8d521a8c1a84edb8a8a15243ca815d0f253b6614f82a51a693b1e7638e491d5f3abc04980aa9daf01ac0bf4ed5816e02f469a4ed38f2a06ac60d81ae9d5f3a7c05487cf1d5d3b462cc85a10f513b3e0e385470f293b360df81c90f2e3b2e2a587929d93011c0684ec7810a01a40584e838af615fc7414ec58f2e03d40ec4ec38186393469a4ec183e60cfc1b34ebf822e04643d34ebd8a8a159275dc78f07b6203c1e94eb98f2605b40c94eb7841a1e7a75ac1211a713ace23687909d63010414880d09d5f01e469a4ead8e5e0e843d24eab841e1e7a754c7a50a8a1cec3ba4ea79c160dac3914ea581b61e42751cd031a6d3a863c98e9d09c205b43ca4e9f81561ed40574e9d83221e4a74dc1ad0f293a663d287810df615243ba4e978f2211ac40884689d2b03443c84e938f3e1af469885c09d2301cc0338d349a13342468283391d0a1e92747c1bb036606f43d287950e5a1dd2746c7a50e5a15143be87749d171e44235881508d93a260db81e09d0f063c3c94e858db21b6c69d4e83888611243d44e19893a3862740c5cd0b9e0d2273fc15b099a076273ec78f07f215ac1e84e7b82aa0c6c1a44e798c2e09b43ce4e77831a1e4a6ccc77f1b3139d63ce856b07da1a942e3858c9cd739ac5ab4e739cd62d62738ce6b16b539a67348b9e9cdf1e443188e6d889611a2735cb531a9e2d52734cb9b1aaa2e72711c4bb1c45))) (q (q (ReplayFast.packedGroup 6 0x2c246b490739b862cf459d90731b6a2e2c6de4f778a8215247bb508387220e6467ac7a50a8a1e5266acffb2062335467a8d36a10332c469b507fa086349c7fd4e819d0208c43ce507d8f3e18fc2e58ffa9ad72bb45834e6995da2c0a6eacac515a936fe6df8ada9abf2b1456d4fd99fb2357a7ebcfd71abd356e7ec8d5a9ec33f5c6ad4fe3944a3f8a7f0ca251fc13d9e7b38a149f773eec4e24e7193562712739c9ab13953f4e4c189949ba7260c4cd4f559eaa374a6e5cdcb1ba5376e6ed8dbf9b7e3f4c7eccfd91cd739ac7398e711ec23ef67de8fbb9f763d7e7af8dd51eaa39a2624c61118913d566b68f549f0f3e1c3cb4d3d9a7a35aa6e2cd3d1b8935be69e8d6e9eb334f47ac4ddb9a7a376a6dfcd3d1b7d3f4e69e8fd29fb334f47ec4e6b9a7a39aa739cd3d1ce539c669e8e709ec334f47b04fbd9a7a3ef27ddcd3d1f753d7e69e8f5e9bab34f46ea4e699a7a39a27aacd3d1ea93c4669e8f109adb34f46b6507b8aae1c2283cc6dd0da541de0e9837ea0eb074c0fa4d73867e00c26b7cd6f1ae53d666b7891e9b8b37147ac4f119e22246a6b5cd6b12353d666b589209adb35ac6b64f579eae2f627a9cbb71ea53d6e7ad8bb09b7b36f45d84fbf9f7e3d625ffcbff1eb141ce7df8b84a0e32ffc5c24d479626351a6e0cb131b8141be5888dc0a0db2b9c57d506b95ca2bea7e3cae715f935666ac8ace9fd33fa45674fcd9f9a3f1a7e2cfc51f8d3ee67e68fb8a0d33f147dc5067943e28d2832ca1f146d35164ea8d449ebb275c6a24e4393ae390a6bccd79137937466bc89ba9b8f371c6e84d739ae63d72788cf11120535ae6b58902a0c72f6c5ef4db9907a36e26b2c83d1ac936ee41f8d649f833f046dd4f599f822e1a6dacfc117013d8e7b18b7e9b773d8c5c14d6b9ad623aa6b7cd6b1add3c466b58f109eaf2f3c7ab4f5397763d4a7adcb911eb536f65c78f5a9f7f2d047df4bff967e3efa6a3cb271a8d37065928d469bd32c8c6f44d69964237a26f3cb1f1bcd370e58e8de69bcb2c6c6f24d89963237926edcddb15ad36fe6df8ac69bb736fc5614d59955e35627f4caad1ab1358e5558d629fcf2aa46b14d61954e35827eacaa51ac1357e5518d5e9abb2a846af4fd39fa635726adca9d1ab936fe6df8d5a9fa736fc54f4fc794f23f1a7dcca771f8d3f2653a8fc89fb729cc7e44fcb94e23f2a7b2ca6f1f953f765368fdc9fbf29ac7ee4fd99fb23f7a7ebca671fbd36fe6df8fd69fb336fc5344fcd94a23f327e2ca4f1f993f3e5268fce9f87292c7e74fd194923f427dbca471fa13f8e5228fe29fcb290c7f14e6b9cd63f927f0ca3f1fc936fe6df8fe09cd729046dfcdbf144539ce5138dbf9b7e284a738cdbf142d35164f68d449c8727bc6a24de393d6378a732c9e91bc537864f38de09cc727946f04ddf93c6377a6eec9e11bbd3d867b08ddc9ecf27746ee4dbf9b7e3d9a7b0c9df1b7f36fc4e14fbd938e36fe6df89a89f7726b46dfcdbf13253d7e4cb8dbf9b7e26026eacdbf130937664b28dd89baf258c6eb4e699cd237526e9c95f1ba936fe6df8dd29cd336fc4b04dd1927e37427aec93d1ba1373e49d8dce9b9b24e46e74f559eaa37326e5c9351b9936fe6df8dca9eab24dc6dfcdbf123135b66df891c9adf35bc6b64dc59b8a35b26dfc9011b7e23a2788cdbf11d934f669e8f109bd72f846f54db9905636e26b2c82d1b713d4e7a98d651ea93d6e7ad8f5d1cd22e4c7af4fbf9f7e3eea7e0cfc11f793d8e7b18f609f7f3efc7314fc19f8239927b1cf631c853efe7df8b649f833f045b14f639ec62d827dfcfbf1ce13f067e08e729ec73d8c7354fbf968e3efa7e0cb451f813d8e5a18f629ab72a6c6ad4fc79f8e3eda7e4cfc91f853f2e7e58fc49fbb3f747ec4fdf9fbe3d927ebcfd714ca3f6a7f0ca3d1fc135166a28fb89bc7378c7e94de19bc23f526efcddf1fcd37766ee8fe89ecf3d9c4ed8dda9ba725746e94dcb9266372a6b5cd6b1b1136fe6df8dc29ad735ac6b44dbf9b7e37026b5cd6b17fd36fe6df88a31b7a21a46dd4db99b7236d44204ead9d5a3d627cdc0471f353bde1298ef6a0070c648014f81836e3e027d0c3f11f4138e66a68e389cb7353472d4d779aee1e427bac72f1ee941860d88794a0bf06ac3ca505d87761e9282dc53d0f2941662b28796a0af14dc3ca505584021e72829c76f0f4941462358790a09f14143c9504d8a761e52825c50d0f2541262858792a08f141c3c9504588ce1e426d8ce0b1b61410e2df879ea0833544316503f8b721e7a81ecd4b091936160438d84a077355434a50398b221e7281bc3bd0f4940d60d48794a0670f0c3d250318b7a1e7a817c5950f3940b66a98682a0570f4c3c74db39c1636ca6a0cd4100b540a60ef8796a04f07643cb502583ba1e5a811c4690f2140862328790a03f0f6c3c7501d87ae1e3a80dc0d50f21406606b8790a02f08443cf50159a9a091a809c2130f3d40460698790a01f163c3ce500d8b261e727bfc58d0f3934be6978f7ea01711dc2354df3827637ca804c16309d21e4a803c795196e32e429d5005829204cc0968c6f1a71400e14583aca0031e5c23b85649fff08941a44ffd810e01ac0574ffb8b6e1e7a7fcc077004602a2700cead1c021e527fbc6a10d3634ea7fac085012634d27f9cd4d0bd53fc60d981bb0f2a1cb43d24f7f9a36) (ReplayFast.packedGroup 6 0xd32905c7930f2a483c3ab920b1a4a1c4470892139c3248462729048a41f1e4c3ca873f1b261c34804904d209248366948e18a4171d5c3918d250dfe3e52904c7950f4a1cb43ab8d0d1b2640240888f15209a06046949103016246d43ce8def0d4a12da903c3ed1efd48160f3879ca4070a0c14c8ff4a403440c05786131ce947fe0239182a3fb145c8fdc6ff0e3d47e673c860d058147de18991f582660522706ccad1c1945261a5834d05e645228f9c34d23e3043c8f7c1051cad47b6086878ea3d70c3c69c51e98f4a0dac0af8f46a3cf40846509022a3cb31e41a682f72309478e0829184a3c31ba48b08d92a3bf33646748f6ca1730d241a58317061e42e28eec49b0aee40b2879c79502d643ca8edc7930a2e1c3c82451d98d3e472a8ebc221063a0d228e7c79107f2473a8eacbb521762eca8e9c0831a6946d67f881b32369474659b82351669473e89690209827304c05550bba176362a8b3c28522cd46de32591b70f3d47366608d370aea40aa8e5c5170df61ba439351c982663c9a8e3cad30fe22b428e2cabf03da2b028e1cc17015d47067b69044a1c737bc1f690e3015146fe0d99024a34b3d6448b8915089e46928dec917089a24528ddc99122b6263a8dcc9c11be626fa8dbc21f236546d67c890071d1e347c69d51b3a2ca190c15f51b191ca025447351a591fe37148d288e4a35f28a47f251ad803e023c0555175805245d28d5cb010fee2bfa8d4c7930a2e1bec8abd04f1956455a8d3c495096d469647f8dc51eb2239c48a8e4d2315468e098803b029146866b283cf1b71467e55f8573158136b63cf878f0af236b28cecb0115fe082c10287a6a2f300ac8bc4d199dd6346470e519b86de3a728ccc9911b2a263a8cbcad303ee2b42845c79509be422a8cacd7d22ca461a8c9c79702b6409a8c8c79702aa409a8c7cff10ead463656c8aeea31710d46c251899daa45fa8c3c4631d2946166468d38a3073a543ee80dca30344141a9517f9d4a1f1480c517d9a6a059c0bf4ec9a2ca18fc3218ec90f3d45ee1f68def0f3a45e613580a8a2ef0a0414b8d349f23401c7c851758446350287bc02921ed457e306915ea2e72c041048afea2e33fd4057516f91ca10d44734c47988e3b528b6c4911a7545ae3d290f91b0545662279158a2d31cb43ab516784f634d2893c79f0b8e449a8b2c64f0c9a1e44146879ea2c7058476b50f98f4a1ca487c51618e5a1ca46c18794a2bf1a946cc515d9cea1e7a8adcd951aae42f2839cd5f15ea2c3c6b48dd515e22c2c83951599d86111c6a78d36a2af10ec69b51558dfe1c8a8a9c71d103e1c928a8c56f1fe5453e01d803f0f4d45365bd865516f9452e04b8d34a2930c3469c51478f22361c03b902107ee1e3a8a2c6990e3d450e73c8265226e1c7a78ac7930f2a1e9439686fb1e2a41346979048a283389470e513f9d863a6a89ec721103a1c9289dc2250f3d44e670c86ff209144de352879c9b9337243d2513588763cd469a4cb58f1e15ac65a8e7ca26739e438e51319602081c57f50d384c2434a6d9c3ed0f3941ee2aa907b1b6544be6be8047208944b620b84291a6d44ae6278e9c997b32f469d511f8f4a111488f8f6c9c4f33f4713512996f62df415182a71a69449e2b58ffaa24b192c3cf4e4f9c9e073a78cc2651e31448e6568d36a2431e5c07c9106a23f389488ec6f91c39446e3968756a23317f43028f6ca22f058c0ae8e54a22b348469d4cbda0ae32f472a51138c6e19248875111884e1e3a887c7911a6e3db420b8eb2a21b18fc3cf510b9fe21d5a884c7a5036e1e52883c79702aa409a785c2651e160b1c1518d34a20b0cbc1938d38a20702bc3df80b0a20306cc3ca50ff9eda1e5469b815d088e3a6a87ec15d1b2543ee22784471a6d43e66918f14a1ef007c3d34e1f8836387a87ac79502ca43ce0968f26a1e332b480f4caba09e32ac82450ef9ea63d5a874d0e90f2d37f63ca8f27020a043c6fe50ed957e079c56050eb938204d44df50e982aa40a2873c7330d7a1d62872c6a52129438e03b878e9d731e5c07c8eb89d033c847408f84a1c31e4c3808ced209d3ae63cb8155204d36a66d48eb90f29437e3c88ed5203143762a28edb0f2a071c6d350db9cae362c74c50d9898a130469d50d782aa078286acd0d0e39434e0f19014a1a30bd4110834ea19f1bc431c85751fe543363c883f7219710748104e099c121e72864c7a51d9a4172863c7911eda3aca862c7911eda3a2a861c31b045a31e2860cbb51b162eca857cb0115fe42bc2cd87a8a17f264408d898e9c4b194c71250bd9c8e3ad285dcd4b1d0942ce08290b3217331fc69c50b7821a0414087878f1dce42ae11690aaa16b1a9484a8f84a167041471e8da6a163245c05f8914a15f2c042d28afe990b3a746428e50996b32d47064e27994e389a856c6fb1e7542ae11a8225214a1e7a854ccc50f51429e3ca8df320ad42963ce83eb0ad63dfa851c71d0e3e1bac3808d36a1431a5c34e8d3a9e93108c7a4509f85e60bdc69c509d96f6423c5be509b976a3a145d950979afa011c0209096a1331c7468a8720a12f3c5c2b5879ea12b08b43ce508f8cb2423a849c1c30f4d424616287f30585423e32b8d36a11b1e54845cdf32099422615482ad0f4d4216580859f15fd41be5718adf20de4212843c6f70e45421657b8af3161a)) (q (ReplayFast.packedGroup 6 0x55418d87850c1a1844309879d01de371c03881e1220602a47c18dc90052134491091051b16395c61a90f7099a00e43d28605242a05243c981a1180204e491d8ea51c4a4464273905aa47b134463c8d39099a32347784d678f22190c0aa87911ace04343c78e97223248f4801c225045a457291ec10d0f1e1e440aa8d671d2e44643c2831b216a043c082923d1f56400c89080f90f3e07841fc8e751b9240841328d87083a02bc268817f24423a3c804819d0302395c38e86e91e2948f62928e3ea007055418d912120061344773523b8f4a1bec8295239990631f41aa4e3d991a38f291bce57244148d6213849509e148ce698903ea46307a42b6879ca45f2c042d18afe98f71e9482e903718f60e4469c4dc78f2e03bc8134ff38ace3fca734d22d1cd135d631b8d798e6a1d52804c16920121e526e8cd7b1ba2269c6bc898f0fca26426b7d19f1ade24c44978d751b8d48b658a91ab162d48ae5ae826916bd48a65d78e33175935ee6bd8cdd822225fa8cfc867233e1e741f98864a33f219c01688649af326846bc4dc79eb2371a876d0ed233e1e728c9c4cd2325337e66f8cdd1e2d48366918eeaa30f35f48c350a784ce4892905c07118da47fc366879f0e8a45940aa8ec9008e078406e8dc9244a095c905825f1da946e687591b90f2931b663691ff0e8a01c48b286c30f3e011c8c180dd1de61b0c3cf80470d821b140f08149021e37240cf90a6a3c70fb478b4c6d82aa47fc1909165104a1e7c1128047069231e41a68eb7029231b48f1516b82c245aa8c8c6110c324642754c17f2306445a7c6cd191f1947fe0aa91fea16f2afc0f48ac09917322c69c516d8a0642668ad8da6a303086c8c0516b810a3a72908c38d0e393d1e7a387a4a44735941e68db89d573aac3f79016a39716a42d3901c994740746518f16a3ff47fc2689026a323087c14682bea3ff47fc26690269c6309a491251ffa3fe078286ac29118914826082918598f246141a651ff821647fc3c99209064204343c790d51d1e1e741f58e31216a464468791cb1efe488c3d25191864242d48ff8793241204343c790d51d1e1e741f591910a4638c46e48561242201c40db916b2132364c8b651ff821643541908ff123223b8c904810d0f1e3a3c3ce83eb0a4638c485a91ff1a1a1b1c3ab879f216e400a8ffce4100e206cc3ca8ff11b92044425b91b51a4647fc754870f0ead489e1a683251dc9435686a8793241238c46e49227036e042c7a58321021a48343c752278f260c843d290b51b35435671892091e96042c0d98ff121aa3724190810d0f1e0fa485a80710e3a1bbc0889133096e413469491b49c630c849048e311d1e18543ce5225851a3faa747c2fb1e5b08b41a44e3184d248247188f4b0c221854148828d0f3a1e7c11692210d8e0d241608f2105f20edc3d290bb1e5a3a3c3c94f2d8f4a1bec796873f0e453a3e7f88e8f0e1a1d5a911c3211aa61b1c3cf81050456435e72b834ca42348240388321216a04343c783e90f2648443a691ff21ae45b2908c3e90f2a1e4c9088d0d1a221c9c3ab84b70e021cd42808f49088148861a687f506a148363ca90d507d242d4038871d1b261cfc8048111209a483425b521fa0ae32bc826521d8f4a32ac8a0521b9a96395a90cc7951c46413290bc72310461c82904c10b2411482e26380472306415a907cc7f1b4d36ce77383aca267058c277817ea41339fc9044c4d85361e7a904d20909a2409a904d20900e2313486bd0d706463ecc363913302921e7c0cf829b01b944ce6a990d71b920c8c3a38fb30d8e05243cf81050536460c82b813b1a72089463c4c4da4120c8c8138525189a44cc3528edd1f0a1e74196832504421e7c35e8e111a96043c69c513380e2409c2929209021a1e3c86b8c4d036e39043c990d71b921d348ff8e19022212dc6f7917b226602a2626d0d71b920c8c03887a5189a1a9476e8f850f3a30d461b9103045e308490a87930df6426470c8e11209e412404884e50f4e342e3ca80390262052290ac08d0f4e00e40a48c0124060372626d0d71b920c8c086878f00e2313490a50999a46349479652158f4a1e4c37d874d21f21c8c70c917b02224852626c071189939e67fa9200989b435c0d98dc90e9a47fc8da8c4d1cf21c748bd8111096d31360548def022212da8ffc7471a521af482b879f053647fa904d02709a2409c26681e11b9238cc813852500e248240da81b31c1e06dc3c987a521f20414088810f189a426468591caa13307840d98793036e1e9437d8dc90a4a360c6c990b50e4d31363c987a50df643e47198e79015e02a46f78bf7242a38646858d0d1f661b1c39181490f3e0664099813102fe34e41c58c790452313290ad0b5096d37267668dc8a41338cc086878f03c2409c29280712412390490a909922f648446a98d0b0d8e343c3cf81051cae0d34110822b1efd48463c9879524221cfc6c99009209a48348ed52118f261d5c6928e1922da1c4c9088e10a2db386439384b70dfe45b284cc5252132435668590d4a1331e4c3ca8e330a4a01c484c873f1b2630ac8048111021e413486d8d29069a0d4476e8e190fea36cc25b50999c661d5c84c871d1a4a34ec76e8d4b021e395a90ac79300e239e40548def242a483c90587570e36349470c8111096d48567198d530d8e1e7c0828e57044a) (ReplayFast.packedGroup 6 0x21c8564d778f223a547528d7705323052971c7910c9e3c52970c5c902aa08c48f5ce570696488417a91ea9af735ec4dc523f9af626da6b7cd6f247d4b7e47288e72362462c3c952dd81e61e4423c80fb0f2d3d362ff8f4ca2db382c8b651b59b9246d2859cc75216549fe1f4927ea29349248a450dd8a9243727f7cfef0f2133262b38cc8a5834b043c852bda57a1e4292cc51f24b144ce3779132a1c70fc4871514780e2451a8bdc3e922f5433e30290cea05b125c8164e2d80fa38b26a2c6ef1a8945fe8bf8790a3c71c7c28084b6a5b71e3c20e92daa46f055418d92369993332c664878f07f244b48f152db87d24b663c783f91e2d4b5e3c2871c9a7f03e469f52d59d5a1d6a969c6c30ea14b463968e549bab2bbc5788dd515d54b3e13e82871fe94b362688796a597151495552c989a21e5a673cce70e453eee8068ce51efd3c463c7842724830fb473e4dd7a06e1fac8194dd19ba2419c6b7923f1af626dc4e88e65143a28c47dc8fe91eb237346eb9241133e26cc4e68e63143628b47e78fdb1fce2b348368f111b96374c4d789c91bba28645148fd11eca3f54565906f159235747ef8fe51fc628ec51c8f671e4646c47dd52c7870240ca962c39d1a714b0e2688796a05b1b1c2b4902ca53b2b7456c8af315de2c3c94e52c1884e4afe1fc90209e8747147a1879ea57b11cc20f90209a1f34446878f16a5772c5c2d98b14a573361c0389288a21b443c88652b78dde0e8c7568758a21b0d2437783a7063a44343a852b58f2e11f4959c7970a8241627b1cf6317194ac635285250e394ab670592aca55f3ab43ab52ad9d5a1d8c955c7a51d9a37c2954c7970a264a9e2a49058a54b283c8048a10a31346243c84e2d84c60d6c80a5291a52238b482551d184d2099c38e52a38f2a1c7438f87010dfe1bac3748e231a764a8c69b4dd595d2471c6ea529d961637a494e91d0a5471ccc90f52a1866e1e9a81cd0391042403a8e8ce5f23a22cec7df4f738c661d52650cca11ee54a7e6f48fbf16764a766e18de7245a2c1294dc36b071d4a663198d78a52f0a9c94b50ada15a1e4a94bc2a3211e352469a52958f2a1cb4826512b98a244aa714c79f0ad638a2660d01d1982412260acc151a694a4e1168265057d4a468248cf1209532567bf8c95205d4a263c8847725114a3e11a82bea51b1e4474a8ea505323b52945cdef01554a2632190209d87245c48a91bd1d861e52943c8e5010e239a942cdd724814a0e07780fb20454a060f6878ea4e7298c2998a609b6b270425e89be9f7f2cf47df8db524e549ee93d8ad2a4ef49dc93a8e4924c949fe6f783ed0f3a0994609cc13015149f640c84b6a4f7160c56852798bfa181469b527784f60a7c16152759a6a392414282bea3831e4489691c0a1db03bc90551c5a38a43b43c75273971636f2938cc891e4d3b867709017202635f478b85730f1d3de668c8f791dd53b4625084a31da2386272fcbb91cbe3d4a816c6a10de640b2937cad30b022b42936d0bb1dd549ae0d981e0a12f01043c78495212d49a670c904aa4af495c752526784aa499615282c0a4c71e5426a8df8a4c33b64160525f82c23b6468b525d9afa3a5292dce19096d49663769252a4af0a2476a52558dde0d5c3a84db3863636ca929c6a50c2a1c72928c667057d493e90a82bea49b1e54925c5410a8a1e4c1b587a4a4930c5417b8348a48f10743c84c278f26057c6138da6a48b0d2c1a483151cad329e8108ca71d65490e0a48c2923c948260a4810f2411443e71983489c7b344c8114c2d985a38f2737ce6f0f2244b4887863d2041396e1b08e5a9bb30c647ff4d459e420e2c38e4eaf80463aba6edcecd03764162839c7a50df21964915c72d1c39469614f82c4a33f467c8d25229a45248ac839506fa45248ac8374fc1a4563f0266eccdd233e376a735ccdd233e39aa7ded19f19ba3ef27afccdd233e3d7a6e8cdd11a893d766e88f5c9c8737447214d3da33e34f26e2d19f1b893c468cf8f109adb467c6b64dd399ba374a7aad19f1ea935be6b78dd89eb3467c7ac4bffa4562ffa7ecccdd233e3f626dfccdd233e36fa7dfd22b1f7d3d6e9148f5a9fa733747e94dbda45236f2838d22b20e136d69158db49ec748ac7b14fbba33e33747dd4d5ba33e33746ad524199ba261a91fccdd131135ee6bd89a2a47b183473a51819b9238648da8792a42b0a5414887509e930c740238149020a4792653cca719ee34da8f2d1e506913086293900902ba3b6c3c986fb1dfe3cea801c79306da320c6d34e179c2e1e4a903c79d0ad6481a78ac7911eda4142889d1130f21359e086878f02aa0c6c3c28d671e2a400c3ce8e750d4a1e7c023829b01de371c03881e1230603742928dc903463eac1d6817f1c02402472a4e4b8b3a165c3d450039ace3c54086878f021e0414088815506361e140778dc700e207846e484cd200635f401c8047007a1e7c72584d12442362c72b8c210f4a149423e8f490e5a3baa7a4c78f0ca2194c7a4901f1e2e11042ba8ca91c49308672b87a5186a362c8829103184248543c986fb1d19392e6e3852500e20fbc1f4917b220602a46108e4b1e421a8c76e84af2302395c61a92150f4a1e9c3c980910df6413a725c0711f561c7c0bf8181182e1e4c72586fb05061e941c983aca007371c80184d1247a488278ac10f020a)))) (q (q (ReplayFast.packedGroup 6 0x4a7e8a3929e9ddb011c0a45251846a4594928529f96164a7a783cf071e3a3bb2783c2a51e0d36063a591fe9aff35fc3c94c199ada34f46dc8917122a3b0c60c8d810f21390e6bd8e43238a1e547ae8db513b147166bd90eb1c8535ee6b78d7b133a47143c9923f217e269a8e2cd6f1af63c8c4ce4f439e861e748e28f0d0f3d390e4e88e429c071e3c1f585711e2d3af675e8796a547052461491849adf35bc85bc95b25ba2562786cf0d216e1e3a711cd4f1ed94bf679086a323ad3ac63c8806f1d614b5e30692d6a64b330c3d453538522037272fce5f1ead4096325913b23654b463ca854d25a14cf639987549a5b34c46968f0ea5c3010c904c31d044a490a788c78f092a3c4289bc79509aa3db472a525b88a61e5268acd15096d3fde7fb925a992743ac4e451c795c62bdc57c8ae9238e2b728a9ca2d1f6d442639a872b221144f6082810f1a72395c17983509acf15ac66a52818ae64a028a3cb37046a2cd29a8d35104ca1e742e3879f063a03e48a38d67227a4d4415d82650f3a1734334866f1de60d341a48f211c821e4c8a98c6f1b2630ac72b51e19c161c7a9a8d3510a2e47846b38669192644dc11a8c2b021a043c3c78e571e0a48243cf92e11ce944de338866f26a203e489b8795267a372481251fd9c2247f299ec6670ce219bc8a38d67227a478411a93510cd24cf4649913726a640249928f210d3e1a9497e879d1c3241243858da50ea14c963ca871d0e3e47f437486eb0e024c9497e8e231a6e4a8c70c8e0320b632b481e53538f2a402407c91ff0d7e1b2436687911c321e7c704935320963dec8c580af016643347d4927ca6a7372481251379ace03e40db8ef303c1324e6b380f919261e540db8ef303c1324e9a891e1046a44f48a386690cde199c89081551b2615048a98f211926443c3a8533d81f24cf2812d0250a824c7293ecdef0a3247fc36490cd1c321e3c93e8023226d4d4607c8d670f2606ec77981e0a3c303e497a4e0984f60a7c165513da27a13440aa8e3ea27b44f41338d670cde199c07c823502aa07849a79227046a38248f0834aa69f1bbc1ab8750a6973b6481b51e186820ed41c7533d82aa39029a6d14f202d44f67198ef3227a1e7c2e485c71d1e1e7289ecef301f238cc6b3913d046a0d34719913d1ffe0bdc0828e56a27b13448134d679de6199c6b380f90cde199489e9027269a1e5499e905323c24d048a3934a9c130bec18e8e08a69707840d9934b0f25478671986df046a0d341958ee4a67b1e9407c81e1269a1e540d986fb0f25359e9a6879501f219bc33281e11f021d0c07c866f227a07849a6879503661e4c81387a50cd21bec28a8c930e4d4d363d2872d269a199c3378665227a359c1ab82671c3a3bac705838f0dc208d418d82f7069a04146c54d678f4a1cb43ab870f1c3944f607c8dc91de607829a6d34d1de638fa9a6d34d227a1e4c3d291470cde199c07c8d670f2a151439687550eae47fc89986eb267a1e426b3c0f902aa49aa9a6d13d269a03e43c98ef324d54cfe7fa8c15267d4d363ca934d1de638fa9a6d34d0cd219bc292871d0dda359a9a6c7a5269a15142928c939e4219bc33880f9263a07543738dd919261e7a9a6cef31c7d48ae91587a4a27b1e9437d91470cca19a433780f9227a4d2c3ca922b8a9a48aa9a5c7a526964d348f0534b8f4a1bec7c0934b1c394d366e4934b8a9240928a3c6670ce201c43c891471b0e40846be80770f1e0fe43cf920901f213447799026a41308d40aa831d241143868708cab1a6d387e3c88d871c3d4c6e28a931aa65b1e44810932d1d154d263a88d250ead4c7e24a841b263d4d1e3ab88250eb13c660788f18a68b0fc47bf534395b2370c57a8b08a37f46fc3cb53418f161d4290cccff20854c963ca8e23264a486299fc39b1d354cf688f8e54a6771e5c0aa9026a67318343ce53378f0a184438e53358f2a456481a53338f2639443f58e86a66309a407882c4a65f1e9463383911e8d4cb63238f6ca65735043d3532984fa4a4a993cf271d3630b460a83c4a64b340c82d51558d324552991c22d04ca0a4415f53218636488260acc5d18a2305298fc4df09e14c7682c8ef303c14ba672480af25cb3fd497292e8a6371bec3c087209d9b071c76687930aa21e9298cc7950f4a0e5498bd0f51e8d4c561b183570e454c4e7908e1124360d4a988d2dd03ae4162888cd7d008e010c3c891112511483e616920ea48f35f4023924720414c3e28a87010e3d4c3613480f1057d4c2e3c5863f0ea940e681c879ca4cb10947f9529b84ce4a6a950c335254132460788c911e3a095c9324eab84be4052648c2c3057e097c76c4c4f9cae3d1c6279036990f1e7c6438c911d5549169228e570ff60d42983cd7d260d4c262a08792a60f193c06790209c0f193c703829120414c167938c5f20c14c0e1f68ee0a6032bac8e38ae8a5ff3a346758eeaa5f74bec3ca52fd8f2a341c3999218a3131e447809177052e01b48c44f7b8f2a1cd47bd52fb8e5a151472a52f99d4a069c0a452f782ba3a6a765d0df1d964b443ca52f59de6134481352f38f4a1e4c85686fb1c4e3872978c3f9021a1e3a975d2eb0f254bbe976807d00d63fd472480aa99eb0e4c1cd8cf4a5db02a405880851c914bae21d8f3a9a5734ac70e52e99a6a3fd404b90aca5cf1c2c2569048a5cb) (q (ReplayFast.packedGroup 6 0x40f26f3cde72199358e6b18fa89ac3358493e4de39bc64d52732ce6526a937866f093569cc7398c9ab533fa67e1e5286fd0df0f214f0e9e187949c8b209c7224c4f989e1e92973c4b325cd42ce0ba90b2a7bb4f743cb520da41a1e929d4d3a90f2d419e8338790a7731a8c9dc4d5da5ba3572932c60924c9483e630920e9c3f106470f530d8c1a4c328ecc77b23b14fae71986d0a7934f243cb4e39884638e29d2d3a50f25404680887909baf375c3d253119d9e4c42867c42f219d4fa67249170a5a7192c96953e58f4a1e4c2a493e4a7cf270409d89bea65f181499753e58df6149498d87231c2612b4655518d8f3a2bac8cb918ca1bf3c7486f53e38e523a62857ca29135e42ba9ddc79f008e0c749dd53e196f64a5c5be53df865234e271cc60b1c714f762399058a7b73fc43ac53378a524cda9afcf8f203d471e57b91c715d5377e6ef935ea11b4f6491f8bfd2012458484653d99db62ff2774c7950e6642326f9cbd71ead34ae3d286fb1a5648ea6fcc795008e0c748bf8e951dda37e48bb8df31a9e3ba482d53d7a0123b6c85653d58222042c25b53d3a52e0b129e8c64b1d293dce3958f72a45b40240c18d7ea28b1bdc8a24d699ad240f27f3cfe71f5140fe3d286fb0a923494696903ea6ff2bbc9bf51a1a3421e3a8b9d1731f7d351e9c98e70a337024c8cd4ddd8c0637726e0cdc11a8e48b458653af8f3e2c5c9d752f38e5a3a349798d2f0a7d4a7e84e929ea79f35f475b516fa2de34dc472843b11cd4f3693c8720a15f27249ba4d5d9afa11847804d259a46349474c4ddd8c7645427ead06d25493de682690071ef14e163ca8a611eba3f7c9c25187a2ca461a942ce33028e3d3c74a53b99e421a949dc879ca3bb1ba48ee4dcd9af639949aa8a311c863f0c7e68fe926863d646e69285133226d44e68e6326ae28b47db8f651faa49f45718fc7135e27246ee935f14523f947ef8d5d26ba2b7c7df8af927023d847f08f671ce23f4c6e58d3d11ca239c21b8439215d4e5e69e9396a7971af43638d3aa793206c82c53b598764ed29e3c4cd0f2d421e69d8e11210d4f16352860d0e4d483639c920c9c971e7c821901d192e392a6c0c7571b021d529e1cdff278634e28eec69f0d8e4772833c0e920cd4f0e1ce8f26993f327c6529046a783043c9dfc10526c54ef60ae81c502823c9a6fbd33d1c661af46fb92f8a0f741ec2a953bb84423ada722c5fd24f2391439a8756a773088418e834ea76f315462e9018a2d745ac3c953b584b645c29d9cdcd250947ee34b91faa76340bc407900ea75f44c47df53a38a2a4e8a9d6d0091db64a529d5d3770f3d45063d28ca122814ea628a92b2a6e34dc47e9526f93924dd4514529fa53e49bc69b513591ca239c04b9134a3930e648e453a7a5ba03bc82c4d798c5e35e29d0c7a51c4a4e829d2ce770fd23a1a9d1c6fb242d4e863d28eeb20a61cac3828d369acf1e7c20d8d66a73f3c7474a539d9c0a0d443cf8e3326ed4cbe722938f1a6d44d647288e722de4a1c89a53979b964e5a631cc63265d4e6e0b09332a7331e1c3cb51a584fe46927a1cf431ec14e5e7b08fd31e873d0c7f04dcfa50a37346e78931272b46f469e4dc39b8643329c9cdcb1fa54e4696e847d204d4e3e3958756a71b270409789bea70b39c46ae8f6726ba3f8456f8f6127094e2e7258f1ea71335749ae8adf27014e1e9af8ddf21d639c29c2caf927014e0e0789322a703357c57a8dd526ff2c3c6a3929ea6fb354c69c4d899b124d6a72fce5f1e614dee18e8ffea6f33f5493e4f5d938243644df4f418f3a2ba47a08f5ca38b183c2e386729ebb2bcc7ae5229a452357c9808af523894dde31f9340a493089492453759bba4d7a9b0cfd51aba49f49b053739a3a40329b8cd3d1b954dbe3be872d268d4db67a383691a714dae6ae935ca6d33b7c0838c8f213d40468088ea4a6cf041c9b150118fbe40429b2c421021a1e3a9b1cdff1a720c3c0a45361a6ba3efa833c0b51d49374618783171a7142c68588914a54b39cc6ee935f14523f947e58fd524fa3efc9ae8d5d216f3f7c7ee8a611fc243ac7a1ce711ecd4cde3519336a28f451c7a190b7254a37426eacf431ba94a1685b9284a4533d0c8a3922899bb4a9485b8f4319b939ae95290b71cd53ef685b8fbc9ebf42dc7af4f55a16e3d526e5d0b71b9535667a18d5897ff451c5ff4fd9a54a42dc7ec4dbfa54a42dc6df4d5f9e86357a838d14720e1356e95290b71ab53fa67a18fe89ecf4a947b34e439c864a948335065a54a390c832535fa54a28629aecf4315914d6e8a38b389af735ec4e84d6f9ade267a9accd7b13a54d5e9528a1aa6ab4a9450e527d9e862b2a7d4cf43159943368a38b3aa07b451c59e53439ade267292dcad30b122b428c6caf315b2471658791c4a4df49bc8c650b1922e42c492d5257a4ae3a52837d24b1bfe1e527c5c06b1f154bce3c9851525e53efe8a38ae315be2be45868d691a8e3efc8378b3b26024d0a786c60d256148fe0ae8bfca447390c6b78d7b1e8642dc95289d11cca28745188f591b9a4a144cf89b3139a398c50d8a2d1f9e3f6c7f38acd133226bc4e48ddd143228a47e88f651faa2b2c8e390671f723564836878f1a7a372c7e98e711ece3f8c7ef8d5d15922b7c5798b0f1a8e4a7c5778ad91abe3d047b092231cd53d7656c91c595de) (ReplayFast.packedGroup 6 0x4346c191610f1e355c87c8d2d21b6427c1a58e05046a3bba8a2c0711d923bcc38b90b51c661d429ded2d50f2a1e9498dcef3099a4c6c3cf8ef3020a4ef473a810d0f1d4c6e023831d23ee44f28fec7311a6d4d5e082810f1cad4fb69f687e726ad42360db81e0a5ab4b546a28511211a150477991fd0df61cb498d91450c1a1e7403893a71d9236043aa92b31c661984910922b06723bf28a2c72d1de6150428891451b324bf4973879f09ca4f2c98551fda3fa19b48fe92dd00e211dc90086e9211a35142a08511020a49143ce86a523f61c7c8bf831d0f3e39d4086878ea2ff1e74352810f099a3bcc288810d0f1e39d41f6879f1f2a3bb48bf8ee909ea4f52922c105021e1e947798e5724420c3c1168dbca3fb4804374908d099a35142a08511256647f438680ef18da01c4764931d1b264cf491651fda11a351428892b300e247f40778ec8a3fb42346a28ef3099a1e9490086e90a2247f4087879d0d4a1c7c70591fb256649140828ed4a48b1a9437485112622482c086933d248a1e3a8fed1fd22ca18fc3cf93bb044231dc6f151fd845a489c719830f062e4cf46de8d4b23fa34ea900cd45211a13342888f0d0f3a480496e80711d921d443368e331de61c741168f84a4034acc0778c6d00e23b243a8508da11a351428892d50f2a13342ac9201263619b408286eb0df63bcc6cc84ad0d4a32ac3ce810f045a4d6c8aecd8b1cae4e82900d08d00e211dc96e84cd1de61e5408681050f1e48043ce917f0c1a45728bfc047063a3bb48bf9189021e067c0d28c4ea40304143d28ef324020c3c18b822d1b7949161f68f94a11b4b546a28511211a1bec2a4931b0dd2491490e8e13195638643318d2aa43b1bac37d8d99095a487465587411c4a4f249a88672a48b3bcc28892450c1a1e740829177061e0c5c1168dbca2ef3bcc910810f23dd49166cc86a5020a4ef43ce531b8a921bec288931b0e4617f42568cab265d3d262668ef3021a1e3c73a879f1dda043c1129184a19b1d4438e8e3321693b563d28e571a2e3d1c7568ed51c660c74985879e9dab3bcc15a834ca11b1e94779908d0c1a1e749008105061e0c5c1168dbca11b1e94082908d021e395a846cef30f4a04149de908d063a1e7c73a810d0f1d4236779810d069a1e3c73a82250f3d4ef69de830f062e08b46de53bda442043c8f752019de647c491053579e421a949ab83529bf30c3c6de53ed9e421a941a59357845a1e726dece571b7a34e296acef325aa35142a08511099a4d5c03893a7021a3b249f6878f0e5a1d546c087571a1a4acc37786eb1b2644cc23b923f22c6061c0878df924021e7a9abd2d51a8a144495a807101de4d5a96acef325a9311e7528c471d294b5696a879f008e0c7426681050292043c1129184a5fb1a9497e879ca5ab18fc3ca815d1a8a01c46c98f0d0f3a4b543d293bd0c7e38cc3a853bd8a221bec85a8722a5ab1e5408781051cae488471992d5277935163c98ef3099a206c6a2908d00e23b5408690cd0f3e011c18e8f491dda086411492450e5a15149d38ec91b2e3b8c8b191771d51491618e804700e2041408787a506d6395c89e9245191e04ac09b8df51e7e376c98880af08ee365c74a838922c645da866c78f020a043c866936f0e3240f2866c79300e2041408787a51cae433430687190f3a0bec9ce535d8b8e481a866c7a51cae433473a931105f64d746c9939c9dab13343c98d45020a043c779879502ba3b543cf8047063a3d24776821904524d8c8d1812905e60db479f8e05185a3a1a76acd45211a1e4c7798795247e1bbc1ad8ed526aa0574086878f021e206c38d8d7127aa42640d98ecf279135c60868d710f1d3b563ca815d00e24b7423b8d97268e3b547568f5aa6ab18fc086878f1cea1e5491f8e8f1c664952846c071099a1e4c082810f08fa206c7798611211a04343c79355207a49f43cf503d8a8a1cb49b7903d0e1e395c6c58f0ea6ab041408787a526aa0dac6ed879f1e8e0c747768c8f227942363088793021e1e540ae817f021a0e2c3c7927d0f3e39d4116910c9a8b01c42668ef30f2603c47648d45021a1e3c9ab810527da1cb42a28d810eae1d549e486ef0dd21bac8998e3308ee48fc8b1810f211a37e40a4879f007200f49008089011a4f7c910933920794f7e88287a706624f7a9f6c4cd26ae0414086878f1de61e949f68bfd021e4d743cf82251bc54d763d28e57240206040c290cd1e8e1834756935d0f394fb60828ec90dde3c343a8879d1c6648840878e56a6af1334086878f1d92206c779847d0c22043c082927d0f3e4d543968d811d794d563d28ddb219949f61128de29a8b03c42668ef30f261e540ae8d45247e04146c9810f1e1a1e74881927d0fea0bd49ad93631a72441401c803d06523cfa93ec22d221935163ca8d45247d3ea63ca87a5038a4c5a866c7a51cae39d481e92211d5a0c3c6fa83731a7140f673a935da616399671992209a8b184440d8ef30dde3514786910d045a1e726f1c047063a4a8a9adc34b1e0a0bd49b14dbd85ea0d2a7add035027e3a9284cc7930706477484c507186a605141a54f639ec641c47ad4bff97fe36f26f2cde526b54d669ac8de29af735ec7324fd3a6b239926b7cd6f1369374e6b789b2a6874d0c4d94dcb9b96374a7aacf551fa53f667ec935c9faf3f5c9ae4de99bd2))) (q (q (ReplayFast.packedGroup 6 0x3c94783c795020a37fc773817520693c969ab936f268e1e9439a8f251e0d4e469ab8ef31d8a1e1c377807101e2134485a8525099a4e4438e8723021604343cf82690f1e477405780a91bde2fdc86c8795020a31d43ce822d1e5a488401482c118f231ac611936300724f7a63acef31d8a1e3c37793910f3e15ac3c786ef0e3a09a476293910f3e03c4038934718ea1e4c8aa8f950d7a4d24698918724a240c263acead0f2a1bbc3918e0b01e23b1493580850126057478e811118ea4f548b68fa91d9e1ca484393c91976357480e50d99de63b14086878f23ba13443c3936f21ce4d1c3d2873521b21e748f89220a1b34d5c13480f1234a01c40548def1de63b14086878f0a4a42d46fd856b1a92324411a822d201a347469d8f9509221e4c65193e91afa4bc41448e94a6fb4df486c4c7398e636b47608da0a7234d5c078828d1c624a4c8ecd2b10f3939d61448e2aa3df30843ca4dbf99ba36fc5788b0b1bcd4b564e69358a27326646b74c4f872a05940b38c4e9bcf35ac6f34d078f26341c89c53578f0a4d5a8a5c31107320eb26e3c79710363af29abcef326ae13346e353579de64d5c3cb80f5204d4d5e9ab8ef3063604343c7914b25aa184426891ef0f3e3a3c73a51efa6ae0c6c8a591ef1de64b54308810523b213447ff514ba2963bcc2668dc6a2974b5430891ef1de6452c9ab831b020a04343c793910f4a357c3cf8e75216a08b46cd87931f0e043c2688e7ea7234d5c18d91ef22960e5414883aca3df47bc3ca8ef3272213346e35391a6ae4b549c88ef3229614a4308831b021a1e3c75e8d5f0f3e39d4855822d1cf60be40828e7f9dce0a441d64d5fa6ae3bcc18d8047021e089485592a2a7233bcc9c850ab9de613446e351efa6ae0c6c3d292d50c223bcc086878f1b8e13448f78edd21560d32819c37120653d567aa8f431abd452e96a85290c224d5c7d58ef3063642d28f7c10f23dd4b5696a8ef326ae0c6c85a52138f26484c69d4c4f989e34d2943c8e511ce4a1c8a54eed80e2480c88152d581e24b5403893571dda3bcc73f8dc70ab613440878de504d218347b880af1f061e7400f8029264239543d29315218604149ef531580e20a0c14c92030f261bec9729009262a05fa72ac105246d37969ab8eed00e239fc087831b1de6371c268855b18da379496a8fab02fe04148048291075a38040cd8ee71caa08d41168faf23053bb696a807126ae1e5c776879f1de61334268831b021a1e3c7a48c8904d218343ce9321218632ac3c993e30f2a3e5c1d683951c261e927cbc6ef06ae0d7c39191ef1f2d4f8e9ab80710f2e133464482690c1a1e742688ef326423d248618cab0f2619b49d44cab820a02a46c7810f220600a404493dea18700e406e8c011de132267a4879726ae3bcc18d810d0f1e1344776879f25aa3eac73a83ad26423224082810f218634e2709c7930a921bec8ee8e131956127470c8e8527c54ef63cb847720b13d2614893569ddb1e5c9ab83191de613342688eed020a043c8c282210f3a18347a452d58a4a3bcc6e34d339a663c3a9abc10b26ad4e6e3c98085273537566af8dd49a8b144c9595357a6ae351426892d49a8b1e5c0778d449cbf397c3d24d459de6409a9abd3571d7213446a25173a18234e48b98f52990f1e7c643831302914d5e9ab93bd0a2235e42688ef30a82133495a90ed256611dc719810d0f1e01c49d3917b1d92043c088810517fe05fc8048c1f1b561cd49164dab8eae34346d58e191a5237dc8264dab8e2e12da916d0090e5a3ab43d28f4723d2395c7058351206e3cec1c293b7231602ba60fc17f1c6604343c7917b033a060c60f80471f661e7c35e922c983f3a940a48c1f183630bc6d58e4f03992ffe08293bd0a2243b495984770a824e9c0388ec9021e1bbc1ad8ee326921cb475687a517fe395c790838107124f5481980af1c3230547d98ea4a56b4ef495a80ef241535e69ab84d1277a15042888ef31af24d3c03893a7021e3b243a892550eaa4cf4088817f0e5a3ab408290090f4a395c8ed92b308ee3fe47a391e926da40dc705830f276e3cec1a8918b070a02ba7fcc071021a1e3c8bd817f0a221ba491651db80e205fc8048e4123b54d3e9ab93bd0a82144495a847d01de4c749a780711d9205fc3a8933d2012060c8ed522d9c3248b438984b6a6af3bcc3cb80ef204d4576082810f22b94d3e9a7817901de3b228edc6e91c32476a9ded3bd1de613443cb80ef204d379607781e0a77b042c9de4e698fda40d27d7cfaf0f392ffe37783591cae4e729ded3bd1d71379e6f38bff17163f046c48e691bc9476617b82fb0f3a3c84179909f1bfe0c3c776810d0f3e4d743c753bda5aa4ef4038860d0f3a351428887150e361c6417d8105021e47642a48ef326ae4e9c306879d23ae1e7c2a486110c2614440548ff91bde1e3c8ee8e1506a2436c3948e219c324f5270ace33061e385469c87291aaa3e529abd3571c4147663d2860d0f3a4d5c7798e20a77b35149de92d51de61444038854923b21bec3ca8105021e4c6c9f687271b26360c8b08d5721b6427c15e834aa7db1e54038810f020a3bcc2a491d91e421a943ce93ed216a08b486d9105061e45847568d3902fe3204198838d0282415481a8c1d017643da98dc7950a2201c498d810f020a3bcc2a491d90df63b248a287271b26) (ReplayFast.packedGroup 6 0xfb48068111021e4f546908daf0f2612749e58ec524ba3d2a6d7c79d0f1e0fb43cf856b015245c480a80af1b5e023483a8033005d317680383a31e074e8c80382911e060c6c1d653a39de638fa781c0f11e061e943c0900706ae0d843778ecb26ae0a449988269057e38c486a8235045a1e7c3ce80710bfe4e8c3c980a922e237bc6a893b718ba4d4c6be85250e461bdc020864b0f1e38a48968cb527953c0e0788ecb26ae401c148933106c23b646a4829f1e060d5c3778269057e38c486a8235045a1e7c8b8879d0f2637ec28a810b021a1e1c319878f22aa15ac1f691dd1f2a1af4749875c9f571e049d14ef79dee1e527eacfe71fa93b2e7658ef31c7d3b2e76580f10f0e4d5c8038291057e0994292900705221e743528fab021e04142688ef31b653b2e782810d0f1d3c1611690e5046a481c7824deb8ada3aaa72fce5f1bd53cc67988deaa0c7418c6f55099869642641a451efa4aa3c16112879ea5b71cb42a28e1c9c730d4c3f3834aa1330c5c72b533d8d7a4cf29c8ccb11ed13b163cf864b1c51401e8038ef31d89401e26690071de63b12803c0f100e2401a635c141027a4612803d00718d61e1c9c8810d0f1e05fc087810509a2402484c879f1c72495496d8ef31e0a1e9476d91ef26ae3cac7a782bf189609747654f059bf2489a96dcc6b272204343c7879f24aa47741f4811102fe149c3ce86a50ad63bcc9ea92db0f1e38e480484d102221e1c9ab8f051db647bc94287551e9e0d348c38633058647c46518c21211e3de2782c105021e1e948f88f05069a3a54752830f250a09fc1448c1b1a723ab469a8ed920654266268810f213147be395872d23dd401e635939100e21e1c7198527021a1e3c0bf810f020a13441f490990f3e495435e86c71de63e141a693d523e2362c70c87a50f263b6c8b0815d200e3c3c638cd1f27954266779909898d731ac7798ec498d71334635520b84be4a5a635c0f118d6441e3c3910698d703c48839391021a1e3c038810f02fe4d5c078852509a231ac3ce86a507da4f5477990990f3e2c548ee856b241631c413380af182e48fc38c8f7f046a39d4947523f84ce4e44086878f02161e7c8ee807102fe14942688c6b0f3a1a941f68ef327aa043c615923f0f2612947ca8d57213e0e3c70590b90e4e08d42ff91a4a47f099c038817f01e248fc7d18795268e4dbc75691e898e34e449ab807101e20444085810d0f1e1494268817f18d61e7435283ed27aa043c77990990f3e2c548ee920b0ad630ac7a68c710dd64a643c984a51f2a355c69c91a5046a31e40a3901119221e949ec93d71a56478c8fc930d05124a5a808cd4902ce306c69b87951aea40428d2d39100e205fc0788111021a1e3c635879d0f3e15ac35283ed240e3d2c8c38e930ea94a663c78071022203c491f91630f2a4a6469b8ca31afa0fe474a827f05124fa2638d3910a4a01c40bf935701e20444086878f09a231ac3ce83ed0d4a043c77990990f3e15ac7a693d5162a47749059009242e1c7413480af182e31c43c993a309f61e9464891a5242a08d4162918b1e960a943ca8d7d07f23c02638c07102fe03c413480af182e1e743c7879f0ad6044463887510b16461c7a5520b9bd628844ec8071021e46e46bd8a3102fe31ac3ce810d0f1e15ac08583ed15d2269c088935701e223fc5eb8b891c86482c54c86bd1c3246643c98a3b268648fc8b191b11f8627343ca8a611b8a3f347ed8e631b9e3fa47f38a2d133241b47db89af1eca27249bc937514523f947ef936b18e234849e58cb719764eb48e5901d0f4a2c046be83f91cc23efc74a8e5f04fe3c749da8bcc98e34d5c078807120724034134928f015e024c78e5099844a378a9c8d3911de63b129c8c0f126ae4e441c692250f3e42643c3838b0dde04343c79255057e4854268810d0f1e4954779910ea4ab08d411690e5240e18543ce4d839db6360a84cc78727220e34377935700e203c40548def2132495490a82bea4ab4d5c07890a70f3e1e1c038810d0f1e044411a822d21ca481c3ce85ff0ad63d2c8c39254a13313441c58e3321323bcc1a45099a6ae03c4853879f0d7a38cc086878f23ba0e3403880a91bde13440ba81050a4a02bc3c3838b06b60d6411a822d21ca481c3ce93d50e2a181c70c8ef30f2642641a88d97010a3b3c8f88d8b1e3a1e94829929705894e469c88ef31d894e460789390a7a3382c3b18f46a4371e1c9b790e70f4a486c7085391a7220c7418793d10a4e1e1c63886ef26ae04140868d3924a613443ce822d2526099417a9071051232046398deca7a34d5c0788787272238cc37793d10f3a4a4c8b28750a7a34f443c9810b27220c743cf810d0f1e47741878c71020a34e46aa80710a4a03c43c386ef0d4a4ac41f68f9504d202bc8738c74a7a34d5c078807127a21e74881822d252609940428e74a7a34e4418e879f028e01c407887871c661bbc9588269015e02140498f1d27a21d428c5c7930f0e1d4487392990c96462c77c904b0f1e477470c4c6ba6ae03c40389103045a4a4c1328c171ce93d2e6518cd4a7231bbc7798ec50f0e4e447a5925309a242d4266879d0e3a1c8c1168f2d1c1631e46358de325461e7c79280f501923c1c96e936f268e4c446a28ead184e3d1a792c22d1e5a31ac6f1879f254631e4300860b1d8a1e1c3778c49019a)) (q (ReplayFast.packedGroup 6 0x49b2628d007021a01c487180af1e22425c6288d769f431e7c3ce8f2126d21e3c2b5920707da3eec6b38149191e30a484f51efa4aa03c41488267057e04348f7878e982b30540575255899a49540789330a4ab401c28d92551e420bec17e82f305ee1e740788d9d214e1e7c81680711f423fdc77f8111096e3bcc086878f2732406c3c98f37093a465280dd0070f3e1e740868f1100e203c40578d97010a406c86f8f1d007a30f41ad8dae9fef1e1c3ca80f124aa0bec3ce90070a363c846ce8fa1214e1e7c81682fd1fee4d1c9b790e71d5a1cd46ca87931c32044425b4d958f4a03c417d879d200e146c7908d9d1f42429c3cf902d05fa044425b8e191b2a4e6c6488235068604346eb878f1db215ac98f8d4d1f7634da7fbc6ed200d4e662b193989e6f0bcc17b8111200e0bec3ce80f1214e1e7c81682fd1e421bd479b878f1e220fb42b584b71de6386424e86bd1fee361c20d91fd1afa335492892330ea947f66ff80f10292406c8fe92849e6f0bdc17980411de64d9a7fbc2f305ee04446ff900705f61e7407890a70f3e40b417e909726ae3fdc7798f3720360afc93391911e9d406e078900720364d9c7884eff85f61e7480383f126ca425c17b82f31dfe1f9c9df4eff85f61e7480383f126ca425c1798ef32009351e7f28fe314763d9c7918d469e5f3cbc77f5255899a49526cec26904ce367292ac78701e24cc4853879f200e1bb49a392551de603c499882671ede37bc03880af09a2429c3cf90070dda146c9279075046a43943ce902d1946485413f8289189a3fd43c98e1927a9328e80380f12662429c3cf879d04ce3dbc03880af1bde0b1480c8c151a9a38b42b68fbb1efe04343c78f11092a3a546be879f19463d2c69b88252431406680c9006a4ab134477980f12662429c3cf900704ce1bb492792551ed5406606e901900823c42927d10f249d38d67d39006a0eb03c483a8e34a32b1e7c9a3856b07da3fdc9ab93491a6249448ca90309c0330dc79f4ea1a4963a826eec42f1bb94f3608381131a714cde0388ec8a4b304d429f525796f642245be4e919d5a3caa840cdef25dd337e80f8cdf210148a684e9228a337466c3c9501ba0363a4492b501b84fe02f480d51918e521e92797c7351e5d47f66a791fc9a3f11dc33953b1a7621e7278cd24b2595499632292649e673ccc3ca533180e24cc47799026a6634cc480386ed0a3a1e1c78c8d1f232249643ce93371892367479090070f0e1bb49e68e01212208b415f8c710fce0c6c18b831d06961e7c325921b276e3bda638cef31e594cde3c3822d266d464668f90071e3214747198ef3189242d46ce4d1f8f0e401c37692151e321e1c803810b24b21e743768e3326ca147468f91910f3e3bcc0868fa7216a1e3c278872307d231c268fd0070a3a367477990b49e333c6468f8787200e147499886ed26463bcc83a87510eba380414d83ab1dda4e0c3cf810d1f4e1e4c302878f23ba13446f187111d023bbc6988cff1c3249e486a8c9f09e1378e3c38e010ea20eac91087930e461bec8f887a4a6473c6468f8787200e147499886ed1b3a3c8477986a320ea1d4470083ab045a0d2283ad1651d924a4a626d1650d7a31349a44c6d838a1e9278ccd1f1e3213447198787200e147499886ed18da41d49498ec9264609a47799221021a3e9c6f1878f0f3e32e41d68c5f1c8a47c49f24e45a52602a47228e79221e07ec80a4c5f99ea317c800901899731e7c719922125261e1c37687571d5a32e48f893e499731af413492931c661e1c28e86ed1972368c7088f851c8a354493c8e1f24b94c8e71990070a3a367477990b49c8b02a473c81f9202941d63c38d1f1e3238cc803851d0dda459483a82691c8a4c8c718822d051209fc9a4879f22e21b1c3c991551de6043485a878f24fe3e52722c7871a3e134471990070dda3bcc9108e451dda47c49f24e459a3e13443c390751de6378c3cf86bd1c66401c91082690dda39146d18e111a96363c8f893e49b1f3e1411790070dda440c6c78089021e486c68593de9c8b1e1c80391650dda1d5c7568d1f1e32134483a8ef31bc61e7c719810d0f1e3e9c9108cb923e24f9265cc7111c1617f413487870a3a1bb40548def096e32e4278841b1c8a4cbc0878fa89bc7043c1108de2a0eb38cc803851d1b3a3bcc85a525d89c613c278ccf191a3d4f367648e009a3f401c37687870f3a347c9e6826925614f363c3900726621bb478692b1244a17fc90a879f251e359c9cfce950c9638063a8875d063638041d64d1fa00e1bb43c3879d1a3e09a49584d1f8f0e401c376851d242e042c78686a5244a1e7c36386bd021a3e9c3c78f110ad60fb425b8d1f1c324f2c3c98cbb203a02bc6be808501264e7a99bd3370d460afc134871ca1ab136486a93cc9acf010479c8d66a1ab1c0426c8d369acf401c6be8041212e359c3c74f0380821e3c6be8ec9224d4dce34b937298e312dc65cccb918e14cc60be900698bb33bc69b53a38dde3ab49a392b70f3e08948874d21a03a348465d93ca9d970c3c84f4cd58f3a1e7c2b583ed240e3eec66a53578d7a1b1c7fb50efa1de418a803d00726ae3b2c9d1882327061e7296dd2db0f494e8e07893a3200e04349ab829118ba3b2c9988f0318b609a415f8e3121aa08d411682330f3a01c4292810b0bfe1e7c3c7879d0ad6) (ReplayFast.packedGroup 6 0x39c288ac9c9272626c2837c36d20dd401e803851b099a44540789330a22b3bcc88a8e351c7647946be92550f16401c9d3807126ee13449d58041008e00e401e902d06920d447d3878f0f3e30dc133917b015202bc9e08bf71d921e9c950833d219e4e82764d0071c76445471a91e509a249549d5902d069201c4023878b274e4ddc7648fa700821e3c11a8267015e45ec83e8fb31a86022c2678f390f3a45e477d84d7093a412a77dcefb1da234548274f39a00e3ce484b84ed24d141f60c5817d071d3ece3cf8d7d1f6615dc83e4efb808e1e7c9e58d3b1df634c43ae4ed1808e1e7c2528ed127963bea8f2c4cd1c7649543c590071c6a4e9c88a807126ee13449d58111029230a48f293411d4a1e546ee812902620d4461b906708ee4004707931ca0cf099c83380a9015e30446c64ea5829230a48f28235274e01c480384d5021a042c278878f0836109c217917b1d4a4be48ae926324420d449488d370f3a3c8484f84a51f76355c2b88f94a683134492a9115275605243c58e35274e01c476493772682445471a811109a2401c92a93ab1c76052461491e50f164e9c03884d5021a13c43c7842705723a5271dcef31c761e4c92a878b200e38d49d3911500e24ddc26893ab008e00e401e902d06920d443cf8c3722063cfc61a8c31066e30cc19e8e8d04ce460c75693471e260e8c1c7518382ee3c9a746ce8d1c1605dc6d3510384ce02ba71dcef3099a49543c58e35274e445403884d1275638ec17b8ddd0f2a05249518c29213e04ec88187a50e5a415c15c9182a207134492a9115275638ec17b92a30f1638d49d380710f26390480082b91d2938ee2689255222a4eac3c9878b1c6a4e9c03893771d92052471d93418f2a49ac09890011d4a099c0cf80a9268202ba71dc4d124aa44549d58351029230c41a48c370f1638d49d3807126ee38ec3ce9103045e3cfc6008ea501ba11dc9de9203263a43b49ed4e3b89a2495488a93ab029238ec3c58e35274e01c4764937725961e948b4872d0eba35549bd879e9aab1e9461492550f16401c9d380711aaa1374260810d1b2e4a54788928c9aab4f2c6aa810f1a714b2e8f883509c6b3bcc26892551c6a40b49659115275615243d291f106a140b680380410f1e1254023902d0f3d38d62668e34a5430d241a88c11254138d67799255222a4b2c2a0879509a24eac2a487a5029204cc89e52cb899a3bcc96553ab9c660c7418d93aaa59703c4038925525961e5471a910d1e420bec17e879d1bba011c8938fb31e05377617b82f3020a4d8a886c4d124aa445496580711d921e4c9bb8267015e0234044910d00723774712879ca7831e3c20d84f11962407a886d2cb0f2a1e4c13384cb221a0db49e0510da4aa445403887951d921e4c9bb80af012602a46f7878b09a20e3c8868c47278a08b43ce53c5846a3b3c30686a503fa4f1468f900f19661dac6758d1d20f540b679082fb05fa1e748169126a59715149259007222a01c49bb879304ce02a46f78ecf24aa1e2c26892cb1e420bf417b9337022212dc9d18e47217a3d1c63192aea74705dc6d352cba4961e2c1c7910d0f160ad496583a3274538963c5822d0692443c18d87509bbb401c020878f007a011c3ca8ecf00e249543c584d11e723c0c6ee841b1c66443c1a88c370f4e04a419b8c33067a1e9476d8e251e4e3dd46d3534181261e543c5928d0eae4d047568e3321e60524099812923ca427c6088e0106a144563769006a24f1e746be804700821e7c3c7863f0b8e0fb42b59127096e407480686bd197644529b3c11326cd425e023879f0d7a3c0a79cd00700823ce484b5377a4aa184492a847d200e4d943c584d126ee3c8417d82f305ee13343ce83f1212e11047798e5d1dfe4e9c9e49337263a49f43cf85c724ca40b48e290a51c4e1e3c9b387951e5e1e4c720918f1fe21e94778908b1c493bfe803925526ee0bec3ce83f11de6397423e936508821334767811109e23bfc27987951d421e4a72ed0070de6495423e936526ee0bec3ce83f10882133417b82f305fa3c843c58e5d274e495423e90070f164f24379879d07e2134498e8111096e46046ab927d0f3e171c85293cd0f1d397617b82fd1e423b3c08884b709f21e4c04a915b1cba39440ae8794a6ef3bcc26680f109a24ddc18d8349021a3c143c75377a6ee49543c584d1273a475c3ce91ef266e47fc3a851efa4aa11f4803936507e2110484b878b20b23b3c8f784f1266e4024279875720061e4c756852d21e61e54912c10f26c547be8038495021a1e3a750c0951d414dde3769006a3af4954268933105f6475c3cf93771c663a3a92acef324aa0a448f780f1266248943cf86cd200e1bb403893830f3a1e1c95882690bfe4a3c6b3817d273d489607890070a3a134492a8dd9244a3c846ce51ef8f0e401c28d8ef3099a49541ab9255063647bc078829104ce0afc11a90a70f3e0b149c1879d0222401c1d68e1f1e420bf49b4878f1f42314478883ed0ad6361c74a84b7201a35f46904e1f82164954268831b05220eb40788267058a0d441d887a51d5a47bc15f8235214e1e7c9c1879d0222401c8168c511b0e387c80c86a51d621e3c788856b1e0a10bc1f68e951f761c5484784b71afa359c77a901d0d7a3e3a758c291200e03c470f83b10f4a3b7c75881a5085a1e5484781130a8a))))) (q (q (q (ReplayFast.packedGroup 6 0x39c44e089bf27ce4e3425f84c31e8208b46de909918d2354a7f9c22d044a1e747f9879ea6fb04bc9be53cf9d663a2c9e74c4f8f4a06dc627532781464c9a706c6350f1e344c8968e0ca54f145495350958c2a42527a6c79d1e9a4e9a993c07d00d602949304ee38df217fc38f5317a0fe34ea93dccfd1a0638727e0cfc1122d354e5308fdf26d62b7c9c08f611fc23d9c73889bf1b820d248c28d5305f249ea769ce970a5e416262bcc5b18ae0b1291cc5fd0c0a4702616cd87226530e679189a71d85453e48b90fb1229370e37586490ead454630391509d0737ec741534d853a3164150934ca06b1e540ae90349bab192c3638750a71f18dc9c7527ba4f64e126adcc3d27c24eba9cacdc5276626644d789c91ce643ac9c993950f2949be7b28fcb14c23f94875926ea6ff2b8456c8af726fd4d869a18dc5276626644d789cf26b228c47e18de1145a3edc7e48fe726ea28a47f28fcb216e4d826dfc02701ee054c01f82271a8135a69a18dc5276626644d789cf26b228c47e189c91bc228b47db8fc91fce4dd45148fe51f964de48e38adf248e2c3c6b48e431f9a3fa48368dc1234236fc48a8d5b19ba37545858dc2a33b07040e1919ca48f2bd4579930115b14f8673093e10f494dde767807d1f1633d489f51819afa05228c9c2fd25354a76143827d27d136de14f8db6a4f71e74574927b25394dc67ac93b31ba627347318999135e27249ba8a2f1f6e3f4451c8a2b1ece46c49b852419b0e01dc920878ea1534b74035914ca05f04343c74ca18f2a3344650932c992b1e743c8879f0c0e191c2b39023208632548178443089242a27b1c2c90fb20b0a751cccd19963742670ccfd19c1336e66d8ea29ba31a948514ca5994a32bc82250a39bf6428a71cc22d244238e46e84f438f2a298c8758f42a4ef089493b53899ec23f749c4514d9c92498271cc32d05ea38e29eec54527b936fe6e293b31ba627347318a2d1f6e3d949bc8999135e27249ba8a291fca3f7c9b58adf15e635ec5188fc31fb63f9c72190691fd22b8c7e391c71b82468422389171b7d433638e90cd25fa449271ece3d0f214e5e38e8f85a1ca3e128e4d1c90f293b0e6e293b31ba627347318a2d1f6e3d949bc8999135e27249ba8a291fca3f7c9b58adf1af628c47e18fdb1fce390c7dc8fe915c63f1c8e38dc1231a4e0476193969c7b3db471e4fc1a2b224526c4ce3306363caa6b5d2dd01f24f226e1cdc31ad6379c6c48b891f8245347b150b79fbe42dc531939527254afe3c8864b257d404e3cf82c718b2405c8098d7d1d7648148154e0d9c1a3aca9d8c787276139a6734906099df33bc81c525f8f261e9492f8e9c9cdb1e4431b8e6ca7634ec407c9192a2171e7c3c7864b2195464e13386ef06ae401c3c892b72692042c8c952b7a2ca190c32592b6a3271bbc1ab93b109a23bcc0f091930ab6206c3a88e331d1e1e74871910b0f3e1b1c8c08111216a12da885c6ef06ae401c3c887511c664ec426881e122161e4c9bb8225241204341a68d7d1f26491c3c78c3523ce361c2148f83015202bc5fb914f066a30e419d93a10581442e7f8910b268e459432192b79fd61e7a9bbc561276144fe89f87949e8b03e40f0512b9d9e3b643d285491db615148958f451d354ec61ab90070f224ec43d29377279215247678edb0706369c2a2879506b21bbc95b879f0c9636a49a387511d5a38cc7938dff185a31f47798350a56f4ec43d2937727923b6c76785490706369c74e835b06b2089495b87a5279215243c9809324714ade1c1937727621e949e485491d9e45aa91cc7a5279215143ca8ecf1a6a4c146ff8ef324714f0e0ae93c2a7634ddc9d88ef306b60d649e484d11d9e15242a08795256e3b4c1b49316a56f4adc1ce8e3322794ec61ac835b06ae4ddc3c9836b2762401c3c886ef2792371c7678edb0ece437474e8ee3268e4c9c13391650c861e7c1d99254a7634ddc9d88ecf27914ec63c9836b06ae401c3c886ef276237c47568ee3268e099c8b286430f3e495611282c8a7630d641ad879306d6497c74e829f1fe9497e0af925ea6ef15747798357200e1e449bb87a508e61bbc9d887511dc64d2471986e51d5a49543cf86c71c4247c496383509c431e9413392dd06b60a7c1528f8b266245c43c991f106a23c847105255844a489a9bbd37724aa3ab48f28795200e1e4423b847304ce4b741ad83591de613449bd822505e60b046ff817902ea305481a537786ae49543958729200e1e4423b847304ce4b741ad86ef0f3e192c6d487511c661b1c0858111021a05e43c7933107f24ddc3c985490a2238647798e8f0f3a1bec2b58cc126ad4dde3c8878f07f2099c05780851c5608d4116879d199215ac9d386a51f7548e618e9238a74f1e3c3c8912d1a6e383482253b1a00e1e4432593b10f3d49561ab86ef1dc64d1c9d8879ea3cb0d5c377911b26de1e7c9d8c225276138ee07b80ed0f4d432e3c883f92195483e30385ff23813e663248f98a763401c3c892dd04ce46ca741c79d1d064ec2646cc8d241e34e271ac083015d36a680387910f124b4a9a5c2c1068641728e3cae3238d3b4e3ca87a51bfe43d47698e572695491e021878f08e6491a645cc7919160d327eacfe91fa943ce76785490a8a43cc3c950bda17a36a28ecc26904ce09948ec53319bde10fc0545371a6e2) (q (ReplayFast.packedGroup 6 0x344c9788ca0a0974cb42b1855f1de6477c7908e2722ca412c9d881052296427a713d00723be158c2b084cd06364cb42af8ef31c4e1e5482f90211afa40141799056a0bf401c8c6856126da417c086878f1d2e4cb46378e270f2a04148ef85630ab63c842af8d871f3a33640bf8f511aa2340c67e900902ce1e4c7c0909f22960a1c07c92e9189d3e063ca87231f02382c37d9318a0bf389c3ca91df0ac64cb4790855f1de64ec48254e27a00e46342688561099a0c6c9968ef318de04343c78e97089633648108d7d25e24a8c112879e99b34634086878f23be158c9968f210abe44b467382fb0bfe1e728efc56309a215842ad932d23be1e54803918d0e9e33643a18c6f021a04143c78e971eda3e9491b85ff0f39477e8c6855b26da1c3418d87430e9e09a426885630ac21334996855f1de6477c63c82f5046a1e7430680f91fda04343c7874d1d89477e803918d0dde041466c90051afa40848118d87021e05fc7a8813f1a7240241cc8f3b23be33a471390fb20be38729b6c6ed265a31bc803918d09a21584266831b1de64db47788edf1afa1e3c213817d020a4c1c81083ad0c9644ec773536da00e4db43d284d10ac61584266855b06364cb4790855f1de605f47208c670e3a339c39186f720ae1e5490f937d05ea1e7407c86071f4e43143cf50579e42412a90fc7950e5a487c8c690070f2a415c826844b1fde37ec614cd7d0f3a1fd49514c67a65a319c614909e98cf401c8c684d10ac20c6c7798c67191e46141d6916520424bc4112879e9c834634213810d0f1d4db6268932d26da1e7417c8105246d4db6803918d0ab64db413485611de603e430685ff0c0e30dc7208e891fda1e4c3ca879f226e43148848e52a6db46349968f210ac6157c77980f9186e390474486ed0f261e5439384d50e024db4729811109e136367058f2104d20e1438f532da00e46342b08ef3265a36342688dd90f3e4bc43259020a65b4634803932d0f0e3e0c60885611de603e42688e7b1b4a376411a879d0f3e31fc87192f1021a1e3c2b58e0d20863a5c68091cea65b401c8c687871f0615842af8ef30f2603e46ee8e410f2a1e9426884cb099e39ec6d28dd9046a1e743cf8ee325e24cb464a8e3d082e40ba63fc5ff261d30462688c10986b03e461b4c119cf608d413490e5044a08b43cf9207021a1e3a7c1c6a321ca39ea711d007231a361c7c58e232089314e62b827d06360eb27a2c4d502fd3636268918d04ce3e7407c902d1b1a3d140c48d8701522fdc6298ef31f06304473d8da5063608cc61a83b518fe08746d887a706fa41dc6b981d1182a04c42668edf024a341a6c6c2672001304618d83509c1f459471983ab0ea1412e39180f920961e4c37d8e890f4940069d8838e9907401c497518da00e1e428cbc377032d31065758e43134e3d649d98dd325aa28c47dc8fe9139a398c5168fcf1fb63f9c8368c3b1882465c9438ae11a7a2bdc6e590af222a37047e58fdf26f24dac56e918c98fb31f4641834ea0cf13343cb523da47a1e72699cf331d0d34be8248d7f1a5e34ca6eec1b3186d3a966c380aea683264408f898e9a63421492d8d369927324c6f0526981f24ade13392b6a12f382c1b5871ea41713343cb4f7d9efa482c7b14fbb9eda1e742b58e8307ce3eea68ace631bc227646da89c89d0711142258e831ed93b463c8912d0c96454477d504b836630da77dc7910c960fe48e05179815a1f640584f39821e134426692a29a8735447c5517d9f1645f27d9c9b11e464e4a83ec15526414e266bd8f59276634f46e58d6f139a398c5198f5f136227249ba8a2f1f9e3f6c7f390651f723fa47388f6714563f447b2937915c63f1c8e390af271239ae7af8e711ece3f847358f231475433e61f8c4500d645c2950c7911c7e4bc495e4ec99e420bec38e4c379de60782673cce70e393ffe747879d1ffe0fb479084b6a1971e4418e879f0c96432c086878ea24b38cc18e91250ea13d167798f44a4231bbc9084f3389c23cca7d3cf0d256209a47f650bda17a1e4a926c2690e3d40de3d2903721920e54926515ba2b63942816cd871f3a02ba908c2692421401e803879701de3bcc8134e47931e391c4c8524795be491a9d5cdef00463dfa979c54525e54d369a6879ea15301f485453dda7ba1e5a858cccb216133067568756a017401c3c88643201530563d287930f2a15340e54d079bde00ba9b0d39526c14bce3c392f2a69b09ec9a650a988ee42a2989c6a326254a9e9538796a287099c8a14db79b6e1e929eec52727b9367628e8d9ca6e74dcc3ce4d059a0a341a635cc2918d539a67348794a3cb13343cb5331a5ba4cc2944d007251142c666790b09c433c8c89c52c781f24b1c7108783204e479413392b6a3cb157c351871ca58f3884325879f04d203e411291b2a6fb04ec9be4e218f2203bc3c890071de6409a82fc1b720bd495607c821f04ca46ca6a9cf510f2931a600f808d01553d0613d9012a58b476405450b1a162453c3c8536d9b9206dc7bd51159f6e3f4451d8a291e4644549ba5363a6c631949b650bba1764882857cdcb215e351a9c5d38b0f3d41763d2905d206e0da49624fb5a1763ed29f3c4d10f2d38e62688105021e395c71c4f618f2e06ec814538194c23f7c9b58adf248e2c3c6e087950f4a39847988e5f1eae4e047b08fe11ece) (ReplayFast.packedGroup 6 0x4c76222918c9d67401c7595023a00e408a810d00720414bce97987a49b6b401c8104f45a0123d126efd3751bbe27646da8e70a11b1bbc3769007231a432c8468515099a03e498e81b70f4a1bec0d98ef3021a043c3c784d1228640948e7879f044a0c74624834d1dca35f47c9832b23ce10a482993a11fe7423c71b51cfa00e4afc6c3817f2012401c74b914324f63cec057843b239d423607c8ef30a8215243ca908d0f493a0e116879d044a1e7c11a8d871d06181c3758ff29d074634803879d1b0e01dc3c783f91d0641128b5d18d0dd23752930d0cf24c1464e8c68477044a1e7c325822d046608d43c987a525ba432c9d8919306d6099c800916b06860bdc9a58df5055e0a9414f8ed919823e2c9768e2d0e3236bc91893aa98cb319485990d0a197463486585271de64b0c8d984d10c2a1e7484a847320b23b3c905810f1c721e9476d8dfd820a31e47738dfca417463480391b324163bcc96184d10c2a1e747ce90cb212a182c300847327ba3db486290c725c61e949e7879f1afa321c08281e51b79432e803918d08e6432a892d18d063644928d9c0f9231a401c96190950c16180413485271de611cc8d98c371d9e3e748288f150f2a49ac8468793087a1e9437d90ad24f63e22961d18d200e149c23992c320b23b3c87a879525664f743c990cd063a3a4488550cda31a433496193e721ea1e549ee87a51de6492c1a68349064a041484f524ba31a43342398527258643d43ca93dd0f4a4acc3c9905924964ec476782250f3e4a6c8728c6322d6361c6f54c63a00e463486684730a4e4b0c9f390f50f2a41646318ef30c963a2c810852f0eae3cac38b85ad0b623a3c9a2879ca1eb433496193e724163bcc87a92bd23ea1e9295ed18d25864af486693b10a4e11cc82c8ecf25523b6c3c9817f021e027c8cd8e9d1f1641bc9ee9304a3eb46347ce847323ea192c3cf8225244d47d68039021227a35f48fa50f5a00e463423990ca98c7463486693b108e6149c96190591d9e482c779831b18c61e4c2a092a91eee1e5487a83ad231a1e947ce9307021e4d8a631d18d219a11cc29392c3257a4ec482c8ecf020a318c3ca810f02ba05fc8e480a7213e34e41b6900098c7463486693b12586149c23990591d9e04149ee924b0f4a318c84f929a9d231e941878317021234e41b98e90a19b463480392bd08e6149c96190591d9e3bcc8668e270f4a4aa476d817f2196027c7c291e11d39389e8c690cd257a149c23992c320b23b3c713926925523b6c74e809f02fd389e29392c327ce3bcc705871f1e4243940829098a4d346342398527258641647678ef324d23e740828e911f0a043438f878f09fa389a934d2c327ce3bcc9348f2121ca041484c5269a31a11cc29392c320b23b3c934809f02e63a72934d18d08e6149c96193e720b23b3c77981051d2249a48f88350a4d34634961852708e6416476790cd020a3a448b58deb24d13a468c68e33063a0c5c18d879f1d223d1a6f5c2350fea0d0c112879d21921e7c1f882af1db237ac7bf5269a5864f9c77991f1069943368c686ef0a4e3bcc9cb83a721994b0e8c684d125863bcc934918d200e11cc266810d0f1e107495f90210f3e35f490452c3a31a401c2938ef308e64b0c375810d1f3a1e3c95f83e90f3e110497e831d044a3ce438f8d7d19e14b0e8c6932d0a4e3bcc8664e2787d2110295ec6ed200e463495e8ecf1c4e4b0c293936508e6367c8288757198214bc3ca811109e2460c0868177021e37fc3c783e908821f5c2798c849b3f13348c692c30c961e7c2688225224a4af47678e270a4e3bcc9b2847306923c847648d9f0f3a0fc422087d71f3246343c9822506920bf417b936525c248243c78d7d092a48d47018fff1e66456a95ed18d25863bcc37684d1224a4af43cf822525420d22624c22525454af6803918d0c964bc495e52a1a31a401c2398527099a134482c8e271de63c846cf9269257a35f4803920925421e7a703c1b31869389e3769007231a4d9423992c31c4e4afc3cf85271de6133426891250c2a182c30090950f3a0d2417c92351f364a8a713c10d0f1d4b0e266817d200e4634239932d2586149c82c8e271de6381c95e8d7d25e248243cf4e07a31a0c6c8b283ad2106192c3cf82251dc9389e8c6900706363bcc9b284731c4e182c30a8601212a1e74703932d25860d2417c8c49209635f4863817d0f2a452c772504b86364cb4961834905f24a8a624d18d260e4a8a703d18d1c4e4d94239920b1c0e03e46244e278a4e3bcc18d86ed272d329e1438e2a99e333c4653532da00e157c779932d1e420c6c2ad84cd0ac213442b18e2720964db438e871f0e8631bc08681050f1e3a5c67587f520fa48dc9518d8b0f4a35f477586f919c133ae803918d021a1e3c74b81050abe3bcc3ce83ed27aa1bac3748f05069a31e47738d8b1cae436c69c8eeb0f26355c6758cfd236a43fa9b6d007231a4db49d8831b1de64cb4790856109a2389c17b82fb020a04343c791df075a1e7407c826705160a1c3cf92bf240e4d746c3902d046a05fc60b8e2aa3bf3b9c11a9207044a1e7a825d18d0abe1d3c934871c9c4f46347139269200e0c6c2ad8e270e92412c3ca91df04d213442b18561099a4cb4790855f1de6339c6378ca10f3e04343c7905f25ae30a4737505f81f23fb2650d18d200e))) (q (q (ReplayFast.packedGroup 6 0x38dc61293de9b5f1bb48a4517ba07e1e7c3c3831d044a3c64085917b24164adc40d87951b5e1e942a2911b1b221cb438b870f1a1a3c3c6918f91096e3bcc2488e85069936be3ca903f0f3e1e1c6d78f19021645ec90592b71036382470587130e1e40043a893490f3a454494d87930dfe1c047ca8f151a223faa9e8cecf020a4f42704c267044a38243ca87871e32206c9d8929b0f2615043ca87931e8a385a6d7d03f0f3e3c641338daf1c5a02a45fb91490f0e45028a4c31d044a3c6440d93b1021e04140bf900902ba3bcc26687932292490c8d19227007e4f7c3d2808b1db61bec79d5141a4624eac78c881b27621e548a0929b0f2615047a28f7b225a1c0497551418f2a482c95b82670f4a151488d872d0e1e38748a08ff2a07f3c648bd920b256e099c40d903f1b5e02bc85c879d0d4a3ffc3ca8efb0f4a1df42a2911b1b221cb499e870f0d8e3c3c7c893d49df73c641338daf015e4adc3c3879524164cf494d87930f2a3c64905881b276215047a28f7b225a10ec77d8f3b1c321c3c6ea529b820a4a6a7ffc6a50ad638b48628f192416042c40d93b1020a044408693d50f0e05fc80e8cbb02ba3bcc3c993570ea21c3c7ff87a523e245247148eca9fff402476d8f7325d644b285cd001045a0bec0828ef3217140fe78c917b218a40fc0888fff185615ac3ce9001045a0bec77990b89fff043478b503f9e324ec40bf810d1e221e74779903e9e33042c40d8d8700ee1e3c08881731de613342688105021e3c6495b8fff207e1e741f68e7c9fff3bcc03b878f00fa361c3cf822526f60c749048ee7230a322c17d8fff1afa44bc3ce84ab1dc23c5c13d856f205b388c99a4f1989a2043c08287871de605cc03b878f00fa01ac6c3881b25ba03e498892bf20b21e7c112831d1bfa3b9c8958f18a417482c086878f09a240b477984cd063644f495f879f241208946be93b11b6a45941d690831dc944f618d920b1d9e4ec46c38e2d02fe041476d87a5227a47c48418ecb206e0abc1d6502d8ab2482e133881b1de61344996831b0f0e3a3c82c879d25ba3e747f6879f0222482c3a3810d25ba099c87193b11e2239f46c393a102fe445c7f58792a4170444268831b265a206c3c3905925ba099c7ce8fed0f3e4bc47798e8f0f3a438c9d8810d0f1e3c4473e856b1b0e482c8168ffb02fe08d49478c17194d385e70b8f7b1b0a3cea714c2351c513fae7798787207e3fac3ce503f85f608b480084d1020a42e27f5cf9d25ba432c40d810d020a042c087878f09a20fb435293d5093a3bcc26685591fd61e7c73e856b241640fc8f88ecb046a4d5c714503f8f3e431481f91dd1c313fae13382251fd638dc9bd9209229209ec84f803b007e395c6c5832924760a9c8448f8b1c6a49d2800c2fb04d6400294dd3b125364b3c17b8e571de6134417d879d22921e7c0868f10a59f4ec494d82f71cae3bcc96784d122921e7a967d3b125360bdc72b82f305f63c8440d836b09a23b2c96792f1279e3e2461a93c31d064b741598ebd1a2d4f0e9e187949d074f3c11a84cb0f3a133c865826727623a0c057817f030e0444086900902ba33243c78fbb25f6464c8114f89a196099c9d88f8905ee395c2928f2103763bcc0e293111bb64b247658795193a132c74180af030205fa967d3b11f12149417b8f2106d6432c18d932d020a458c72b909f07220eb48b28267050e4b3c76c84cf078a3bcc0e2931125923b2c3ca80af09963a0a7c4d3b125353bee3c98701209d3b2e1a68ecb069545261129148a31b13343cb4c41820a34e2912c1052449320e6418c40a04b40948c652b7a56e4632816d02d23194e2664193889cd7320c7354fbb9f76463261cd18d190630e27d9cc831f65401e8038efa9da3401c76850af990642ba92ad25523193f067e0918c9e9b401c7a6520fa00e483a88acc83222948e680392389da7401c76950fba1f646329d3d007274d32968038ca49bab37548c65241a482463295fd007257d35a66418d692319370e6e1918c9b1336248c64e3da00e38f2736d0071cd94d868c68c8326c144fe89f918ca6ef4ddc8c650b7a31a320c85b537199064dc29cad18d19064e52761d18d19063b0a8a7d14f231942a6854918ca71f4e3c8c64d479906351a762cec523194b4e969918c9fb3320c7ec539399064e4a6e5cc831b954ece64193b29b9b320c6e64d759aea4632788cf112319488e6419222a66b4cd48c65307a60e46328a3cc83228d3326664918ca5b34b648c64e299c524632971d00725c54b0680392c0a5e34bc48c64f7b9ef646328e0d0072381444e80391129e2b401c78a5235a46a46328cfd19f231946f68de918ca3cf401c8f35159a2b246328dbd1b72319447e88f918c996b32d48c6512da25a463288cd119231933766418cdc9f7b320c7de4f5f99063d7a795cf2b23193db67b6918c9f273e4c8c64f9b9f36463274bd0071d2d3a2e8038e8a9cfb39f48c64e4d9c9a4632689cd13231941168039044a15b0ff48c650518c9246326dec6412319321e31b918ca79f192c8c650c78c864632862c3f923194f76408918c9f3b11dc8c64e3988be4632905c45d2319425623a918ca36711c48c652c388e64632859c81723194eae214918ca463105c8c64daf883a4632716c42723194bb622b918ca69711648c653a188aa46328e7c44b2319) (ReplayFast.packedGroup 6 0x8b49108f2d236e0be478d926c9e3f1e7c9e790c521c615ac7628f1f274e08d46808e2b1d4a4112908d03f265214948838ef304ca1e741f691d922864844376874f21ae1bec771879322c639247478d510f3e043437590c50ad64e9a86bc26906361e947828105021e435a883d2dd220d3b5e0b98ed6a6533c8435186a50f3a0c6c7798f2c9daf043c08281111f3a0c6c08692dd02fe3b5c6c38e8f0f3e4314920879d252608b4994916524fe31ac82292d91de615d4773902ca37746ec3c94ddfa18a1e7a971d16505164b043cf4e59850a39649714e739ce6377a66bd0c50f1d32969c98e70985f34f49c94c3ba7d230ec93a50358f0e1d42786c78d1e194c5e14293e8996b1e7c6c38077248232d43c7849b0ad64c5a879c79f0f3a438c0578e9f1b0e49043c78cb5093615ac83f93731a754b361169226a21f3c8435190e51de6443a61ec787224a3bcc85a5087a07e1e1c3ab85250e461d8c84392dd01f24162843cbd7207e2f343c387570a4a1c8c3b290631eae446c3ca86fb0f26057486591b10ec22df43af8bb514761bdc6738a630ea238cc9a48cc1271e476447f810d0f1e421c89683ed101a42049459289204241143ce8c3d1c9a02345c48561045a2a64966906717723bcc25a84ab13b243ac74d8f5321e6269c4c88ec3206a30bc1638a21194a4d32843c71d19ce1e3c843912d208947368d88ec2994b4f2c91a8ca52399421e3c7912d1a1e421c2488f17203e335c89150f3a07e1e1c292906721e64b7454c90cb23b245949a487511c1e42d46739397055e3154609910f0f3a37bc011931305f21e3c9c792a3225a35f408893d51a1e407c65d9086a72f149481f90b519ce4e5c8ec8757058238dc11a822d0f3e1e748718607021a4bc43c7856b24324e9a62ac9d9177240fc95885ff0c0e453c96e90cb23b2438c2929217171245943ab875117ae23fc5e68c55055e304c8878c79024e269c989911b271e1d7c3b087650f2a298c6fd92df176a2df483190eb244a3d5c6be8f53022204349e091a114424e22989c34d23e21e92879d03f0f0e459466087571c1e1494779905927ce3b3c87993130f3a485c70587630f4a37c41579226a1e7383c15890b5255a1c8a989d03f045a3b3c3c385251de6459466087571c1e4c4c88d87630a923b6c87987231e4e3c841a7810f19193b261168ec906914c4e3c38265045a0afc8b2934919821d5c707822d207e1e94292810f26264f4439152618dda1bbc1168265207e1e1c8658bcd24c23cc403591c31dad498637686ef0a4a099481f878721962f348db90631eae2f5c996926122563ff49eb8ed6a36f1ba437686ef0f0e432c1168265236e304c1609327077205fc0578c171db645842688f091cca1d52798c7a51e623c246f952618dd21bb4377878721960994867822d225649dc930879f00fa05fc76d916109a23624913512ba07e1ba4375822d04ca1e1c5e690631eae2f5c18d874325260e94160828722564a5c96490bb1dd535964d3878f15d61e749c48c831fbe35948d08db91f164dac1e483cd1aa2491c9bf87a91a6e2b4c2c38ad0a33f133437486ed0dde043c8dc810b13b240246c9807d0dd644d476b912914422e243c390cb11fe28e48cf8a611871467e3c9903f0f0e432c8cf93b31c4213344ec8fd30dda2884518906514723f0c7e686eb0dde1e741328b890df6152447f900915d62f348758105211a27340868d931dae4b742b08e630f1e01f4087810b153228b489491351f8243044d38fe91de63edc69e8f2325923f246e58fb3215e2ee47f3926f216e41b49bc936b24e61e7c58b831d1fda43bc93b8bd714c6418c29a8f5721b643448b952739772042c4d3810f00fa361c875879d045a2e2480490c5279e3294822927322b214cc7618f5324f631ac734527ba0c649ec7ab8d3717ae353c9948f8aa1df40fc3c984cd0dde1bb408290eb14421ba437585610f0e432c3ce92c917723c8c54c92dd04ca2e244ec8a3911fe2f347f6810f17ae430479d900902fe3b5c085807d24ee269c89491351d8643ba79dc793063a1e1c86585150a924b7413286fb1e7635fc7fe872924ee3bcc3c985151e1e436c37190d11a72355c6bf50498f2614542a4903f0df63cec82487871f561ba49798795021a42347478ca9022235fc3948d251a561d546798e2f1c723aea846c515211a4162654cfab0dd21bac37d85490a2a1e1c65490a11a4a33b2850ccbb21423e3c67d90a299db1ca4695875519da3ca2981cd87022249049814e8f863a3e74112878725ba0a2c7f692931ec639243ce8c5b0d4a0eb4292921098af30f46228c5704fa44ac1624f19990e3c628c6c9a7271138ee10e8e3a9e331cd43ab503fa07e03e49f387871de63c64376918d224a3a3c3ce83ed021a1e3a78cd03f01f24b7440d878720b23bcc98893e71e324ec40bf8c2b021e3b6c3d2929b23e21e4c7658541056641743ca518da07e4b7407c93e70f0e3bcc8c681110dda4494747879d021a0414087878f1e2238b43cf82252412322c9838ee0a07f40fc086878ea07f134478c8267207e02bc3c390caa07f40fc3cf8f1924164adc133881b0f0e432c0548bf722f636bc3ab9149249214d491a52498f0e482c95b8f1904ce432c0548bf71b5e330418e822522923bcc2669249069a31e492191a31bfe0414888803f2306)) (q (ReplayFast.packedGroup 6 0x404c6568f0a9a03333c6808b01228d407e82287a502224f5480f935f21e21cac67e8755241a3e32661c105021e430481f932d0dd246e40888e4b0f0e432c086878f0dd61bbc08589a70a4a2ee4510856115323e745c49095236623fc5eb8bcd0f3a2ba41f693d519863bcc2668559203a27643cf831d23e61e94831935f23563d5c8a790f102fe3d4c6698d510e56361c03e909d1c461d54822928714c633f4911920d233146ae8048f9d25ba40fc3c38ee321e23dec0ae816724ee412280ec111207e1e1c086878f0dd61bbc2928f9d25ba40748d5879d07da15ac9208f4d02fe15648048f7b02ba059c93b90490f4946ae2668f9d207e4cb43c390cb04ca4074082810f21821ba48dc81111c960434377810b134e14945dc8a210ac22a645c492dd11fe27649308df91ea61e947fe9161208a46ac69a807d02e649048948ead0eaa4aec35e85450a924664531879314764732756cf9d0f0e432c132831d021e1bac96e8ead0e5a4cd43ca8a63027e04a40988dff22b243bc8ba90d1065e3a6c6349092a57741143d28f9d0f0e432c13286eb0ac22a6496e8755257640ac78b8cad25163c2c84092e5233e1e4a785c7a51aa209ec69b8f0b223934d63c38d34a2c31ba43778f9d1b0e4e840bf90091db63cec8b09116a357392c6fc87a5265a1e1c132901d0222043437486ef208a46ac69ac17f26623b6c78b91610b661d528d5d03f1f3a1e1c86582650a4a392c6fc87a51ffa2ee4082810f21824b749308f5313b20c748d586e92372044408686eb0dde042c2b08a99171223fc03e8173248244a48a38d4f0df234d438f8e4d04f6338c16292db053a0a8462d879514c63a6c99a91a321de070409f8c6921ee4caa80ece4b021a1e3c7ce92dd24fe40728a3caeb134e28848a78f6d0f2a298c8a38c8323423cd48be501da03a2bac9e58b15020a043c860903f265a1ba48dc81111c961e1c865810d0dd61bbc08589a70a4a2ee45108e430ac22a647ce8b8925ba23fc9ea84cd0ab227649308d7b1ea628c46fc87a526be453c8788f5919a642147b993b3213a1af48cc8e1926e226643c98a3b135e46c47e18d3d1f9a3f249c98fd4a6bf1e9437c8c970e3e05fc7d28ce31b0e1ca49af9052a1e31e3c8968d3721e2411264bc7a522c21be47d2871e9bf3043c0828df9244d407681f878721964f2c13281050222392c086878f0dde042c292909523664b741f6856b24824f5473e901d02fe02a42ac84cb192e32ec0ff938b225a3b8c84c87a4a71740247bd938b02ba4d5c3c953cb822240fc3c3810d0f1e1bac3778525212a46cc3ce83ed0ad649049ea8f4d203a05fc6618c9719761564804938b27963dec0ae8d049c9740fc3c3810d0f1e1bac2929095236608d411690e5044a1e743cf83ed279e43142b58f4d02224f542658e4aa65b1e1c779932d2586134418d937706c20d7c37793c91d9e041408681750f1e4c6495385450f261e548e48d39190a3fd40468093260a33d40988129227e3a5c6de91d918d638ec62b4dbd8dde40fc7868dbd0f3a31943cf5319a5864cb49e48ecf207e14949bb836106be1bbc18d90b50e46382c98c8db727521e4c7fa925ea5874b0c086878ea6ef4ddc81f87870a4a0c6c99693c91de63b3c26891e5020a04343c7810f1bbe05fc76d913b0f4a4eac91893dd23e20d3499083511dba08d43ce8c7b07da3cf474583951cda1e52745c2af0759377e087810d0f1e04146c3913b863644ec8b2828b1bbe36d289dc3ad1dce4afc89d51e5a3ca04343c751e5821e1bb42929235201238b43c3932d09a24f2477991e506363a2c2958f7725c60eb2745c31b1d163acc3cf8d7d18914dde961810d0f1d3dde81f810d0f1e4b0c292878709a23bcc08781051d9e472469c8f7719ea1e4c6428ff526ee35340bf86ed1c5a48d46578e971d1645943cf90d30f3a1a941f6921727aa382c85e4caf8dda04343c792350636043c08291c91a7232bc8839061191a4cfc69b8cf725821e7c9dc90d10e461e7470583ed217a4f52883d0fb267f42d4673537781263b3c086878f258601f49bb809d01324cfc74b9165218e0b12914cdc31e3234da6b4c6c31e553d0e9ca93431b8a4ecc4cc89af139e37845168fb724de4de49ba8a291fca42dc9b58adf26b228c47e18fc91fce471c7218fcd1fd22b8c7e38dc10f2a298c7a190eb1ad248a2961cf9d258642548d992dd0a4a441c61f828704be01f472d9331015204440078e8f25260afc3cf93cf046a439486285792086403480e8cc51936326499293d4a20f13442ac903f220e3e7418d932925ba3bcc08592111fda1e7c62987a51cce47749e793730e9a4c4c11a822d1d8a1e729b9c79f218a149496192dd0e464b343ce90e30ad6489c11a937321e641fc7fa8f950f253ff696192dd1ffa01ac86793d70f261bec39186ef0dda05fa629d211207e441c994852525864b746298ffd00d6433c9eb87931b263e7a629cf9d25ba48447f6879f279e4314292903f220e132c99492c3212a46cc6298ce70e461bec37b87931dae1e74871856b253a08d47628cb5201a410c9e59171198a12447d68d51225a0f7294ecf9d25864b7415f929d0222490276bc7931f3a4b0c96e929307524a740bd8ed698a73e7496e92111fda1e7c8ee91071de60c6c96186ef0e861d3408686eb18a634d46a78f1f0f3a) (ReplayFast.packedGroup 6 0x1e947038793181208b43ce903f1f55302607c920523b21e542688ef3224a157c6048c79069240146be8dc70ac240826e3d1251de613441a48f210abe47643ca80f9186e06dc3d2938f1b8e1e3c980912c9b8f47643ca8ef3240a13448928c7906921ee48025301a07e339a836cef3219638fa956d0c7056e4ab43ab4fc79f8e41b49808ae09e3306ec61a51d99de6476478c92dd224a03e46b593a91b8e4f9c3c987a523e242d41a68ea7056643228ecc5251d713c6671f903f224a3c646738f210d4643941a44f19a24a3c6471f91d90f3e4b4c9b787a5259a1e74768810d0f1d47669028e3f23b2449478c810d0f1e44b488d87930a8213449148ccd1a924c74273900b204a49dc6be87a502924b443969258a45338fc81f84d11e3248a46e8872d0f3a4b343d25025999a40948e0511ba2363c64086878f225a449469b922920a24544396879d0f4a4bd4966511b9c7e432c8ec90cf1e3204343c7912d263a402c93b87a522364f3c3cf92c70f2e08948b290c723b20afa604d3cf18121e7a963ce3f279e1e7c2af92c7224a3026812822523a23c841a45205899a3ae28b7d16f23621e4a940d28124093ad63c390caa15b42b471e52f78a624bda723c991131e391c75a51bb9e4646ea9a0c75310521d527cacc87239e41126d4c787219623fc6d48dc527663e543c99341227226646048c0d1806303c79f8a3b09a237fc574879d1816288481f932d1c862f345eb85250d4a478400e8bfb17ea2fe400d89a715a236e49ca89af1ada273c9c993591bc228c45168fc31f6e3f347e48d5920d639440ae90090f2a29847398f651452358c7f28fdf1ac22b7457992170f4a376c5c48e612665376e3c98f9d0c1a376c84b8e76a42f1e5477192fb0e5a370c7b653338f4a397c9bf936b153206ec61a4e519442432c47f8a3b0d4a14949968bd7207e2f343c98bb91ca23a1c99993111c161e9483192170e3e3b8c7ab84cd0dd61ba4134860d229e276486780af171201f48948dc5276644e48a9939526ea28a47de8f671fc642dc6b08add15e626644d789cf26b228c47e18de1145a3edc7e48d631c863f346ac906b020a043c86091b91ea63f649bf51e19bfe1e743528525219640fc6048c0d1806303c7ca87931e7e0444085810d0f1e0fb425b811f23c205cc7288e872622382c92680aaa3c3432c05880ad262209a48f08e76981737fc3ce8c0b181230346018c0f1f2a1e4c79f84d11d7e006c3c78f110f3e3bcc28e86ed1b4634cc91a4ebf8a3a432c3768ebf262202ac134903f25613afe28e8e771c1640fc90b4c0b9f2a1e4c6048c0d1806303c79f8dff0f3a302c5fc8ebf023e147435291a70f1e432c03b91789b47382c3528da3070e4dea8d3c3ed234d46be3ca8e73235e4e027cad0cb0a2a40fc7ca85491d4637fc3ce8fab265a1ba404782571f164a9c94586a522be34ac15382c522ca4f5c6928ced8e521d529ebc5150d4a3eac3748e1927a934ae6958e1927a94a9e96e80f9254d3e2e81f8dff09a23e2a7cac7a5207e13446ff8f8ba65a14547798f8b24aa1e7a7c5c10d021604447a651539b8a4ecc4cc9395135e273c9378de122a53a8e81f851509a237fc3ce932d0222042c086878f0d4a3a8c1f684b71de612947c58f4d0f3e49543d285491f561ba46c991331f2a40249eb8d25209235246764f4d8f3a1e3c1f686a5096e129424e916b1e9a4d5c7ca87311e55495618e92549f173e2c08892410f3e0c74086878f1de6043c082822504f6322c98152d1863a1e547b684e725a21e9492ac22523e53d363ce878f0ad643149e786a51d460fb47a6509d9cc242743d24da991ca02444734dff8f0e432c00f8dff0f3e36a492a92dd1f3a08b41328c12a4ab4afc086878e9b5314943c390cb003e361c6d492551a7e41626d4d2dd04ca02a292acd8724aa36a46c98edb0f4a3bcc11684d11bf136a66c385250f0e432c00f8dff0f3e4cb49e7916b1b524d1c81a9349258a38cc7798ec904d202b404680910f2638648238701254604343c752a39d2e340c89652559bfe1e7c804810d0f1e49548628d871b264cb49e790352546443c84352a38f4a1e1c2688ef3224a47c491052c5a1964b7496252558f0e432c00f8dff0f3e1e3c86292bf25124b741168265182537fe3c38ef309a20c74110834909a20be4110831d1bfe432c2b08ef3003e133492a92a31f26361c69f4dff84ca0c7411084d11de60d2417c922118f214948658dff050a09ec8d692dd26224f248f887a4a6cf010c9b351ad803e46b48e980aa9bff37fc11687872196099400f8e1b235a02a47c580a91b0e0c747d88c13204a31647ce8f93257e405a6ffc31d045a149496e87871de64c4407c84d118f2488479682f92792489c3d253c98f0e4f2476d8dc70f2a31046ff92709a8300fc6a051338f4a40fc37486eb0a4a1e1c6c9913302ba3b6c3ca92fb192e3db2976c917229e4bb49a586eb187a421a7a0cf410f3d330e7258ef3063a47cc3d28559021e041481f932d0f0e043437486eb0dda1bbc2928cc3203a09948b08ffd208a407c99884ab207e3e7499687872196099496e928b021a1e3c1f68b170dda04140878e4b1de60c748f987a522c22ee48608bcd17ae418c7ab8f53099a27642ac86e92372042c08886eb0dde158454c8b8911fe01f40b991291d5a34048d4908104f6)))) (q (q (ReplayFast.packedGroup 6 0x30de07c8c871996333c61b8ddd1b921e547bd8c2d1e293d8696e8561204d43a6874906d265a1e5c0aa90e920da4cb47b08d130f4943a63c387970ef61e940dd90e89a27344c99691209a271dec8364cd3999e334c68992830f2e354c3c3906d0dde04343c790c5251235a439a8d030f2a3ae48228d8702ba05fa944cd5325124a0c3cb8bd70f0e2ee466b8f730d8e40fc5e6902120c63d5c7a9810f23a9408694187971aa64a245eb878720da04343c78cd71ee638cc8628ef323e6392c8104cd79cbe40fc5e64d53a5064cb43cb5283a506354c0aa8cd71f0e1e52944d283251235d488087951c7a354c66b4e3d999616d46678cd31c7a3e548598c78a20335d4880906d0e7e1bbc94485b30b6a16ac75a8ccf19a6344c0e281b30fd23b343d2879721963fc4292817f20b24ae47244ff18dda41b2880ceb50f0e1e5c66b91009aeb3ad46678cd31a2635d43cb8ff1268135d63c38d751ee631b43ca4eb5a512333c6698d131d6a4e8461a879718f246fc3769034a37f4a2475a93a1186a31e43cb8ccf19a6344c3c3906d0eaa1bbc8df4c798f2e3bcc6678cd31a2638cc36185ab0b6a16cc1128c790f0e41b439f90211f3a39249895021999e334c6898ccb1c7a40843ca8d8721f931e63618e33044a31e42da86cd199e334c6898ccb1b3a4b7471e92c10f2a4d9c3c74d9d8d8638cc11283491e4216cc2d78ccf19a6344c6a88d9d1d8e1e3c9608e2d1f3a304c6f7811125b13b1e7638e9f1d5e37bc3da808501263fd47bf8c3b22ce07ac3358eab0dde41b29d0cc35265a1e5a724cd5125ba42043779163021a39249d081111e2d39266a88e491996334c8209045211e361c98b82c4a37f1e5c681872b237e1e9496e8f9d22c649da75aceb51de640a275cd0c51c5a4112944d28925074cb43cb81551c7d48be862922ea5134a246a98cd70f2a05547c34cd782aa473c6678cd31a26409c0868cd72505354e6a987870dda3ae26a9cccb199e334c3c38eb90ac20434377878f218a4afc71e8d871aa54a266678cd31a261e5c944878720da34040ae810d1b261e3c6c390c5208934063cb92891a0246fc7ce8b891532288485690b11eb24ecc75a88ff236234f46e58d6f1fa628c472190bf139e398c5168fcf1f9a3fa43c3916b162a42146678cd31a26332c84e879514c24cf47ed91991fce3f1c99d854114764d8408589a6a6771e5439a878720da333c6698d131aa2332c88b8d93021a335c71151bf999e334c6898e97021a1e3a680c6ed1a0135a63c48d689a031e5c3c3906ca513473c3ca90eb15321e5c8568b1519a6332c84e815d0f0e3ad483688ff0dde1bb46c9807d021a042c6c3878f0222431492092890f3a2e2468050af934e42ba85fc9af1362269c85f9392a15b276426689d9215a1e543cb80f9237d42b66678cd3199642b496e933a9bab1bb45105349935e273a917c10d0f1d4dfe9238fbf26fe42149178ad315a234dc2c48d3a9a6329847ef936b248e2b8c7df937f1a624e12836ceb920da40fc3cb52d39f6e3f4451c8a2923624e549ba506d9d721e5c292906d0f3e4b4c9e793491baa479c70391d123b21e5475c8797224a330477992f1210e1e9496681c50f3a1e4c8718e1927a93306836879f279e330470387231c163ae43cb92f1210e1e948f88df4a0db3ae43cb84d11de60894892906d244e1e92836d1e71c0e1c8c83691d1179a2f5c37d8793219e3a747ab90630eca49dc86387569d3b47643ca906d1c0e1c8c70586fb0f26057474e91e723a2433c8d88a3b240a04343c78ce7271e44b489291a3044a2ee438e8eb915321e5c47f89d920ca30146038dbf007e350487b89a7244a47dc0828def0f3a2ba46308c7d022239f478686071bf6430472393a5162e2e248a791a11ea6024c7af91671e863adc5109281272248d274ec7930112070c74e50659c0e1c8c37d8793271e48148ec87951772479c673871d20da474475c8a990f2e449453190650ec61d7c3b09059176a2df47a992ed279e4bc484352ed821a1e3c89692ed1f3a2e2486791b1234608946d488ff21d62764085810f020a269c9ef9051234232c49c4828504f628840bd93e8a0a334dc6fd90510f3a421c8688d7d244932c60888b8923621e3c47f91a12712288491a817b02fa32c405793311e823da47fa92812029419683688ff1c0e1c8c37d8793236237149d98eb9153248144ec91d90f2a43ac6bd906514c628ec8348fe902ba04343c78ce7271e44b489291a3044a2ee48f38e0b0f2e36a49a387570eb2370c863914f1a6e2e2469e91a11b963d7c6b789b1139a324c4e48a3326ea3f0c5178fdb1f6e3f9c7b28fc726f2042c4d38e711ece28ac7f28fdf26d60444087810521823d4c6ad9081096e343c6be8e39244a416463e90dc9a1f468468793c122da28840e092572711479e7038ce70e3a449496e8ef323ce1e7c086878f2622336c11292ad0f494c4675c84d10f2d336e11291f10699479e9e7934725e2408c8f38cdb20414ab69028eb90f2e3bcc8ec8795021a2ee4703872325ba41649568b892622382c6738bcd1532449483688ff21d6298c4ec8bd7271e1db437d87690ed63b6c3b1912d20c61e4c6d38bb516fa370c7ab91b118fa3d4c8a78d37244a46847cd92351442042c8c64e07a24a3c8435190e51de60d2275cceb923b21e5407c8c37036e) (q (ReplayFast.packedGroup 6 0x1ac03e8db51db24b74725914d21320b041cf8d8d255545ae3cf906d25e204343c790c5265a4f3c8b58ced1b06364c6c38db50ac24f1c996879f279e432c83692f1021a1e3c862916b09a233b46c18d931b0e36d42b08a991b12298c6ea90eb0216269c8cc9343139a23fc375807d226a4e546f08a2d199e453c69e9393270e28a47e88f6526f2390c96a8a311f723fa47e78fdb1fce3f1c08892410f3a42548d992dd1eb24ecc08791d525724f845c48bb913b242bc77984cb23e64982676d3cf0d7a33b2667d06d1baa390c6c48a6325e243ac08589a7219623fc99686eb199e45bc6e293b31ba64b545188fb9139a353c3cf810d0f1e43149e7916b2332360c9ca8d931bc2361c03e8111021e28b46da8c19248247547e7856127263f6c54c93871ab23f9c5148fc71fa23d949bc879f279e432c83692f1021a1e3c8628d871b6a158454c879d212a46cc96e88ff0dd6333c8b78d4f00fa30647e092b9171237149d98cd1213a43ac08584d1177237548338ef30996276493090af23e735947a94d898f3e409c83692f1021a1e3c862932d0dd64f3c8b584d1267a1cb42a28d831b123bcc6c98d871b6a3e54725900723e61be47d292ff1c221c7a978d06d265a1bac3cf93cf22d61e5499e92f11c7e1be437b872d0a8a3db465e4e3fa04e41b4978870d0e161e54375879f279e1e9471f8561021a473c3c790c523824c3c78c87929c7f134499687a51de6409c5e68bd71cbe4bc4530906d1baa042c4d387951c7e27648de8f5927664d247ed90cb0f3e45ac9e7933d233223fc9a18999135e273c68a8a2d25a63d946b18b151532133c2658e611e0a2e249d491b3238e1e4c51c86ff1eba37328e3c7a51cc229848368dd50f2a38fc4ec91bd1eb24ecc9a48fdb2196466447f9343133226bc4e78d15145a4b4c7b28d6326f2471c5718e5f1c863f4c5188fb91ab23f1c3758cd3236234f49c991af14761bfc38084ff09ee3d7469d8f6d200e32fc82d53a99e0a2e242688a6120da375408589a7204e1e5471f89d9237a3d649d993491fb6432c3cf932d22d64f3c99e919911fe4d0c4cc89af139e345451692d31eca358c54c9379238e2b8c2678ef31c863f4c5188fb91ab23f1c5eb8bcd20b24ea42a18793147646bc8d88c2e9e0b1e942688ef320da4bc438687950f3e4f3c7ce810d0f1e3c14769923d1b123cb408291ea9c2336247908e11069e352c0878d8aa5e329848368dd50216269c81387951c7e276426891bd1eb24ecc9a48fdb1c861e7c996916b279e4cf48cc93431fa628c47dc8d59219623fc4cc89af139e345451692d31eca358c7e38bd7179a2c5497885410a8a1e4c51d87a51cbe439438f8a6121964cb48b593cf0f2a4cf48cc906d1baa38fc4ec88ff268646f47ac93b3133226bc4e78d15145a4b4c7b291b1272a4dd45148fe51fbe358469e939319a61bac086878f218a4704907923919a22bac5c4909d1a623c6454c52f19de61e543cf92f10e5a36247c284d10f3e4cb43ca92f10e5a3624779902720da1bac9e7916b0e3e09a488c92210f3a3b8c90b9009021a364c3c78d87218a3e548e051198f3e4f3c7ce9119245e408a910d2211ad608b479682c105f23ed2978d06d25e21cfc9c68ec5045a1e72762c2351d8a04343c7538da65a1e54978873509a2409c3cf93cf267a1e94872938d0e3e3bcc83686eb26fe47ac3ce85ff200e04343c751eb85f247aa9c6d0270e3e1e7c996916b279e1e5499e9199237a432c47f906d0dd645bc69e939309a22f345eb8e5f0f4a29846ea810b134e38fc4ec8f5927664d247ed8e4326863f4c5188fb91ab226644d789cf1a2a28b49698f651ac63f1c58a8d4b271a042469d90af1ce21e3c7ef8f67218a48e48e0920f1ac22e24674925b15d6398456e8ce515e6346c999904ea6ff409c268932d0f3e4f3c3ca933d0f4a439438f916b233246f486588ff20da1bac978873522de34f49c98bcd17ae397c7798a611baa042c4d38e3f13b23d649d993491fb6390c9a18fd314623ee46ac8999135e273c68a8a2d25a63d946b18fc7162a0d2c84c83391a964e348578e711fbe3d9c6b081090f1e43149078aeb19cb34ec862923923822e246688ce51cc24dfc81d8fd71c3228ec7f050e59de63c8470890e51a964262978cef30f3e36247c284d10f3e36243d290271de61e5483686eb279e1bbc38f810d25e21e3c7bd920f0f3a47c49104f7b8f2a35446698f7b1c463d143c94cbfa71232fc6dd4fcba72a4dd45148f651f96298c5308fe3237a43ac6525157a09e455c04b8d42a2af455c3c951399b8a4ecc89c92d514623f0c7ed8fe7139a37845168fb71eca4de48e38b0d1c8641a47f48fc71b824dd45148fe51fbe4dac923929f161233448d08de9229e33747aa8af11bcd41b6996906ca693374c7e98a311f863f3c51d8a2d1e46398c4cc9348a04f40fc3cb80f9207e1e5c0aa9026994b3d9c69e8ca4a26b46c489a87929c7f3bcc2668e3e9cb309ec72c4ccb9996333c05680ab1b0e4b7478a4c87990e1dec395875499a7334c3cf90e91ec21e5c7798c871a06041408784d125fa0c747258cc3230a13348c04d039ec21e5c9968c870f0e3bcc669879f1996333c082810d239e1e3c3ca8e970a4a340c87d810f20b21d542688ecf25ee38cc1128ee69ec343a47798f61186d473e8e78e9723d9) (ReplayFast.packedGroup 5 0x4bec29f90eb0216041409a9115021e269c85781491f9246ec8608fcb1cd600fc7f38f5326f23f747e3936b275e3efc8b9917d1fea467463e91969ebf41b46ea903f099a27648de8f592766432c47f91351a7a372c6b78fd31462390c85f89cf1a2a28b47e78fcd1fd2334c69b91a11ebe2c5c7ce93e1179a4cb45eb90631eae1e948d992dd09a22ee427384eb1476426c7db8f531f923f9c7e3926f1a761bdc68c914327a534ee8368dd5099a27646698f9d17124b7499692f1219634ec6938d911c7245944d392a5226242040888cdea2cb12d42588cde9a4f37546938b010216269c952526fa0da375481f84cd13b246f47ac93b3219623fc89a8d3d1b9635bc7e98a31217e273c68a8a2d1f9e334c69b84e714763edc7e48fe724de4de45718e431f9a3fa47e384d117722f349968bd720c63d5c3d284eb21363d4c7b6911727c24bc41128b891de60c748b2827b1b2244bc7fa92ef1c3a382c37b8e871eba048c63e90af134e48949c24e1d8f4a38747879297198e348c32d93eb20f21972791d06d1baa40fc26689d9237a3d649d990cb11fe01f489a8d3d1b9635bc7e98a3127c2361c5e6932d17ae418c7ab87a509a24bc41128b891de60c745dc8e430f2628e47918fb31d321bec7e18fc5139e34548a18e1d1fd228b494b8fb7058a3f248b28fe71b2241147e38d250b6a35fc70c9213162e139487091571a12426c67c8ccb069e3d4c5808127134e4d82824d0270f4a1cb47ce92dd1d9e41b437486eb0dda4bc43778c3f1a9e3db4087817f020a402488b90491e761e726a7cd4f22ce1e9437c907322860b1261fcc3f188631148be91630f4a1e4c7a286fb1a5e4a52813c4d125e23bcc92a4ecf9d9e15143d28ef325e2134492a4ecf9d9e409c77987950f261344087815d25e20c741128dfca04f13442a487a51de64954978d06d25e2409c9e78d931e9a057498453cfa65a1e7c9e79027267a45ac3d2906d021a1e3c86286eb09a2361c95c806b00fa36d47ca8ed925ba392c80382c124fe4394134826519de450a813c4d1265a45ac3d28ef3204e2f345eb8e5f0f3e432c83692f1021a1e3c862810521d61bac9e7810b134e375447f8a63229a13344ec8f4d1b0e4ae4035807d1b6a2e2489a93e11f823b6496e85611c960b0493f8a99213242a4134826522864e247908d512072468462e4f4d89a24cb48b587a51de61e7c813906d25e204340858d93022205743c98f4d1b1a42328a6c4d1265a45ac3d28ef3204e1e7c83692f1021a042c8a68d93022205743c98f4d045a37e26c6d06d1c9637e28a6c4d122d61e94779879f20da4bc4086878f218a04149e78d872572))) (q (q (ReplayFast.packedGroup 4 0x4d0e8de8a63219641b481f86e909a2043c8dd8dd5099a276408589a711fe1e548759343139a398c51692d31eca158454c93792366390c6bd8a311f723f3c7ed8d591ac63f1c5dc8bcd265a2f5c92a90631eae1bbc376810521823d4c5c4810d0996133c3758f3b236205749ca817f26ea01f451493e11f82359469e8d469e771e7481f8561153213445dc8bcd265a2f5c92a90631eae41b437786ed237a1e54082810f21823d4c37491bb0216269c5c487a521d6298c26689d90dd64bc46ea90cb11fe28e479d900902fe01f489a93e11d85495677992f109a249528dec4d1237a3bcc92a92f0a37b1344978831d1d9e3bcc26691bd021a1e3c83686e90dd61bb43778d87187e043c8638d6b1892353c6be8f6d2226408a863c7a50e5a431c88f8e969b0f1e943968ecf1de646f4086878f20da1bac6c3806b257e36a488f900a9b531e9482c84d125e20c746d48d6b044a39647be8c4b069a3d8c93a8eeb067a4d328ded1bd1eb24ecc81f8ecf099a2764779906d0dd21bac9968bd7179a1bb426892f1063a2ee46ea8e430dde432c47f8da925ba3e742b08b891532089481387a520c61cb47ab90491b0e01ac03e80771a9e44d49f0878f1eda34f46e58d6f1fa628c47918cd3222e42fc69b9007139e34548d08b17145a3f3c7e68fe91ebe) (ReplayFast.packedGroup 2 0x46ec08589a717121e9476792f11de60c74266810d0f1e43ac53189d90dd6375486588ff0ac22a649a186a507da3b8c9ea914f1eb24ecc4cc89af1392334c3c98a390df638646ab87291a4a34b462090db190e2c04868916f15d244e2669d06d0dd6453c6ea90cb11fe334c8d891331a6e01f48d093e12711)) (q (ReplayFast.packedGroup 1 0x423281fd1bd0f2a3b3c779906d1ad640fc82c908da11a49ac3c9503f89a22ee481f8bcd265a2f5c92a90631eae41b48de8795020a043c8608f530dd2) (ReplayFast.packedGroup 0 0x44843c385251d9e3bcc8de8795207e3e7482c906d1ad6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2200000000000000100202000000000100020002000000001120202002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2200000000000000100202000000000100020002000000001120202002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1.H4 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2200000000000000100202000000000100020002000000001120202002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 37, 45, 53, 56, 60, 97, 113, 128, 169, 177, 188, 249, 253] 0x2200000000000000100202000000000100020002000000001120202002000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 18 ≠ false
    have hv : Q7.OrbitH7.ext p d 18 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 17) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 88 ≠ false
    have hv : Q7.OrbitH7.ext p d 88 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
