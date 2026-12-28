import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2023e4748d9)) (.fork (leaf 0x13e2444788b) (leaf 0x1478de))) (.fork (.fork (leaf 0xd216424809) (leaf 0xeadce252)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x11a804)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x1388c0)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x105e04406)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x123816)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x139e6c280)) (leaf 0x1d239c72869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2402803004003004)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x12e8ac)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xc4581300)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x12ce52278)) (leaf 0x1e639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ea3545a895)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x2bb))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x110e1a432)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xdfdb836e)) (leaf 0x17a2ec5983b)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x145683504)) (leaf 0x1f63dc798b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 39 3 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(prev h 5 6 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 35 5 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 27 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 42 5 (by decide))⟩,(up h 121 [123, 125, 89] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x5)) (.fork (leaf 0x1a224446889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xf25dd256)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xbcd722e2)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x125643274)) (leaf 0x1be36c6789f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0xde1ac2784b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1558fa))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1338b6)) (leaf 0x1b235462855))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x12589a)) (leaf 0x17a2e45a8b3)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x142854)) (leaf 0x1e23b4728ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1722644a889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xffdf83ee)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xcbd9031e)) (leaf 0x1de2fc5782f)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x13466127c)) (leaf 0x1de3a473867)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da394668c5)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x13683c)) (leaf 0x1be3746d8cb))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x128820)) (leaf 0x17e2ec5783f)) (.fork (.fork (leaf 0x15623445883) (leaf 0x14585a)) (leaf 0x1fa3d4728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 3 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 33 4 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 22 6 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 7 7 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 37 6 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [110, 111, 101] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x10ea1b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xee5d53a8)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xb7d68236)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x12163b272)) (leaf 0x1ba3544e85d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ba2744a88d) (leaf 0x1538f6))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x10960b414)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x124818)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x13be704de)) (leaf 0x1d239c54869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x12222408809)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xfcdf23e2)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xc7d8830e)) (leaf 0x17e2c4578a7)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x130e5a27a)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1da394568a5)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x113e2026a)) (leaf 0x1c23646b859))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xe2dbe24e)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0x13224444809) (leaf 0x148689288)) (leaf 0x1f23d4798e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 2 2 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(prev h 39 7 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 6 6 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 36 6 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 43 4 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x5b036)) (.fork (leaf 0x16a2744a893) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x12d82a)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xc0d7a2f2)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x128e4a276)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2023fc4087f)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe619431843) (leaf 0x10e615266)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xdd5b324a)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x14267d4f8)) (leaf 0x1de39c678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x102dfe3fa)) (leaf 0x1de37c6784f))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x122814)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x1021c437831) (leaf 0x13766727e)) (leaf 0x3b8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1d239c728e3)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x13783e)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0xe75c738c)) (leaf 0x2023045e8a1)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x14d693524)) (leaf 0x1ee3cc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(prev h 4 6 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 26 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(prev h 41 6 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 23 5 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 38 5 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 15 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(prev h 44 7 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe3ec798db)) (.fork (leaf 0x19e27c4888f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xd613425843) (leaf 0xecdd2254)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xb5d64234)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x11f637270)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1622b41882d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1528f4))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x132834)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xd55a3246)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13ae6e4da)) (leaf 0x1f23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x11620c05803)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xfbdf025c)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xc658523e)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13d8ca)) (leaf 0x1da3a472865)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x14227c4e89b)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x111e1c436)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xe0dba372)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x146685508)) (leaf 0x1f63cc71873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(inc h 1 5 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 39 5 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 6 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(prev h 42 7 (by decide))⟩,(up h 121 [125, 113, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x4e01c)) (.fork (leaf 0x340580a012223846010) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xf45e1258)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x11d88a)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x126e46274)) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xde1ac33863)) (.fork (leaf 0x1be2844f89b) (leaf 0x1568fc))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x10d613266)) (leaf 0x1ba3544a855))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xdc5b124a)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x14167b4f4)) (leaf 0x1fa3b4668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1b22e44c889) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x101dfc260)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0xcdd94242)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x10416f) (leaf 0x13f84e)) (leaf 0x1d239c53867)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ee39c6b8c7)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11762744c)) (leaf 0x1f637c6d8cb))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xe65c5388)) (leaf 0x1fe2fc5789f)) (.fork (.fork (leaf 0x15626c45883) (leaf 0x14c691520)) (leaf 0x1f23dc798d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 33 7 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 26 5 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 12 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(prev h 41 4 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 23 3 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(inc h 8 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(bitC h 54 0 1 (by decide)),(pinD h 38 0 (by decide))⟩,(up h 115 [116, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 29 4 (by decide))⟩,(up h 109 [111, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨⟨(up h 69 [65, 77, 85] (by decide)),(prev h 44 5 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14224447889) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf05d9256)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0xb9d6c236)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x12363f272)) (leaf 0x1fe37c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xea1942a845)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1548f8))) (.fork (.fork (leaf 0x10aa13) (leaf 0x10a60d418)) (leaf 0x3a03c0700d119832048050))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0xd8daa248)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x13de744e6)) (leaf 0x1f23a4728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1422644b889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe615429843) (leaf 0xfedf63ea)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xc9d8c240)) (leaf 0x17e2bc558a7)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x13365f27c)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ea3cc5a8b3)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x114e2226a)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0xe3dc024e)) (leaf 0x17a2d44e83d)) (.fork (.fork (leaf 0x19226444809) (leaf 0x14968b288)) (leaf 0x1ea3cc728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(inc h 2 6 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 32 7 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 25 6 (by decide))⟩,(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(prev h 40 4 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(inc h 7 3 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 37 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 43 6 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x73066)) (.fork (leaf 0x1aa2d44c895) (leaf 0x160eba296))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xf85e925a)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xc2d7e23c)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13c848)) (leaf 0x1e6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17e27c4b81f) (leaf 0x2b3))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x10fe18268)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xdedb624c)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x104a07) (leaf 0x144681286)) (leaf 0x2023c4778d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x14227c1081f)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x103e003fe)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xd1d9c244)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x13866927e)) (leaf 0x1e23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xb1d5c2b6)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x11b62f26e)) (leaf 0x3e86f0dc1b63486509a))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0x1298a2)) (leaf 0x19631c61883)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x14fe9828c)) (leaf 0x1ee39c6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 5 3 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 27 3 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 42 3 (by decide))⟩,(up h 120 [119, 128, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 23 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(prev h 0 4 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 30 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(inc h 45 5 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x19e2444788b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x12a824)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0xb4d62234)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x11e635270)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xde1ac1782b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x106e06262)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xd45a1246)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x13a66d4d8)) (leaf 0x1e23a4738a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16e27c4b893) (leaf 0x14c868))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xfb5ef25c)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x11f80e)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x12de54278)) (leaf 0x1ea3b4748e5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1be35c4f897)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x2bf))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x11161b434)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xe05b9370)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x2022043f871) (leaf 0x145e84506)) (leaf 0x1ee3cc59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(inc h 1 3 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 39 4 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 35 7 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 64 [63, 56, 128] (by decide)),(prev h 42 6 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x7)) (.fork (leaf 0x1a228448889) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x12c8a8)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xbdd742e6)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x125e44274)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x20238440861)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xce19431843) (leaf 0x10ce12266)) (leaf 0x1ba35462855))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xdbdb024a)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x140e7a284)) (leaf 0x1da394668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xba1540e815)) (.fork (leaf 0x1722844c889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x130830)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x121892)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x134e6227c)) (leaf 0x1d239c638a7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1be35c678c7)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x116e2626c)) (leaf 0x1f63746d8cb))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xe5dc4250)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x14be9051e)) (leaf 0x1ea3946a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 3 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 33 5 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 12 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(inc h 41 3 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 37 7 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [110, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(prev h 44 4 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2023f46e8bd)) (.fork (leaf 0x19e2bc4780f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x12b826)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xb8d6a236)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x12263d272)) (leaf 0x1c237c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0xba15426845)) (.fork (leaf 0x1ba2744a81d) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x2bc3783005f0b41582701e) (leaf 0x109e0c416)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0xd7da8248)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x13d673282)) (leaf 0x1e23a472869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x15222414809)) (.fork (leaf 0x115197) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xfe5f525e)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x120810)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x13e8cc)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1622bc568ab)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x11462126a)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0xe35bf24e)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0x19224444809) (leaf 0x148e8a288)) (leaf 0x1fa3d4798b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 2 4 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 32 5 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 15, 111] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 21] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 40 3 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 37 1 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 43 5 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x6a054)) (.fork (leaf 0x16a2744c895) (leaf 0x14b866))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xf75e725a)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x11e80c)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x129e4c276)) (leaf 0x1ce394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da3345688d)) (.fork (leaf 0x13e26c4b81f) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x134838)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x12681c)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x142e7e4fa)) (leaf 0x1fe3bc678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1b62744d893) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1035ff3fc)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xd0d9a244)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x137e6827e)) (leaf 0x3d8770e81ce38863066)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xb0d5a2b2)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x11a62d26e)) (leaf 0x3786e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xe7dc838e)) (leaf 0x18e31461883)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x1468dc)) (leaf 0x1ee3cc6b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(prev h 41 7 (by decide))⟩,(up h 119 [127, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 23 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 9 3 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(inc h 38 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 0 2 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 30 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 15 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 123 [121, 107, 59] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x15e27c4788b) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xeddd4254)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xb6d66234)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x139842)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x7e0ec1b833)) (.fork (leaf 0x13a26c4681d) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x108e0a264)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xd5da4346)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x13b66f4dc)) (leaf 0x1f23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x14620c11803)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xfc5f13e0)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xc758723e)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x12fe5827a)) (leaf 0x1da39462865)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be36c4f89b)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1358ba)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x12789e)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x1448d8)) (leaf 0x1e638c59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 1 7 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 39 6 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(inc h 6 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 36 4 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x5602c)) (.fork (leaf 0x13625c49883) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xf55e3258)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xbfd782ee)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x13b8c6)) (leaf 0x2023846e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x2023e440879)) (.fork (leaf 0x17e2844f897) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xd619431823) (leaf 0x10de14266)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xdcdb224a)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1021e434839) (leaf 0x141e7c4f6)) (leaf 0x10e1ed))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x4207c0e81b)) (.fork (leaf 0x13e2744d88b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1025fd3f8)) (leaf 0x1de344678c7))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xced96242)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x136e6627e)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba36c668cb)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x11862926c)) (leaf 0x3e86f0db1a43284d05a))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xe6dc638a)) (leaf 0x37c3f8600bf1742d84f03e)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14ce92522)) (leaf 0x1fe3dc798d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 4 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 26 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 12 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 60 [64, 52, 28] (by decide)),(prev h 41 5 (by decide))⟩,(bitC h 53 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 23 4 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 8 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 38 4 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 29 6 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 15 5 (by decide))⟩,(low h 95 [96, 93, 91, 79, 127, 31] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 44 6 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023e460881)) (.fork (leaf 0x14224446889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xf15db256)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xbbd702de)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xde1b43582b) (leaf 0x13a8c4)) (leaf 0x1be36c6b85f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0xa213c2684b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x10218428821) (leaf 0x10ae0e41a)) (leaf 0x1ba3646a8c5))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xd9dac248)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x13ee76282)) (leaf 0x1d239464869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x13a2340e80d)) (.fork (leaf 0x1b22644b889) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xff5f73ec)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0xcad8e240)) (leaf 0x1de2fc578a7)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x133e6027c)) (leaf 0x1ee3bc748e7)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f63cc5d8b3)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x11562326a)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0xe45c124e)) (leaf 0x1822fc5789f)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x149e8c288)) (leaf 0x1ea3cc6a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 18 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(prev h 3 3 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 40 6 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(inc h 7 5 (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 37 5 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 43 7 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2744a815) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xf95eb25a)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xc357f2fc)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x12be50278)) (leaf 0x1e639471863)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x17a2d44e895)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x2b7))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x110619430)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xdf5b736c)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0x144e82502)) (leaf 0x2023c4688b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x15a29416825)) (.fork (leaf 0x1b627c4d893) (leaf 0x151872))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x105603262)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xd259d338)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x140850)) (leaf 0x1d239c728c9)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xb2d5e2ba)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x11c63126e)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0xe9dcc252)) (leaf 0x19a324628c3)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x150e9a28c)) (leaf 0x1ee35c5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(prev h 5 4 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 35 3 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 27 4 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(prev h 42 4 (by decide))⟩,(up h 120 [128, 104, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 24 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(prev h 0 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(inc h 45 7 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2023e46c8b9)) (.fork (leaf 0x15e2444788b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xeb5cf252)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0xb4561234)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x11de34270)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xda1ac1682b)) (.fork (leaf 0x17627c4d81b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x106605262)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x123896)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x13a66d280)) (leaf 0x1e23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x640a813024043084)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xfadee25c)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xc4d82302)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x12d653278)) (leaf 0x1da39471865)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x2bd))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x11161b268)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xe05b924c)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0x2022043f879) (leaf 0x145e84286)) (leaf 0x1f63dc79873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(inc h 1 2 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(prev h 5 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 35 6 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 27 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 64 [63, 60, 128] (by decide)),(inc h 42 6 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x85)) (.fork (leaf 0x16228448889) (leaf 0x14a864))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x12c828)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xbd5732e4)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x125643484)) (leaf 0x1fe37c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1a233c2884f)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x10c611266)) (leaf 0x1b23544a855))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xdb5af24a)) (leaf 0x1722d4598a5)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x1428d4)) (leaf 0x1fa3b4728ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x420740c815)) (.fork (leaf 0x1b22644a889) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1005f93f0)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x121812)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x1346614c0)) (leaf 0x1ee3a473867)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3946a8c5)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x1368bc)) (leaf 0x1f637c6e8db))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x1288a0)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0x19623445883) (leaf 0x14be9028a)) (leaf 0x1fa3d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(prev h 3 6 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 33 4 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 12 3 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 22 7 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 37 6 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 69 [70, 65, 101] (by decide)),(inc h 44 4 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2023f4768dd)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xa213425845) (leaf 0xeedd63aa)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xb8569236)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x121e3c272)) (leaf 0x1c237c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x20230440841)) (.fork (leaf 0x13a2544681d) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x109e0c264)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x124898)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x1418d2)) (leaf 0x1e23a4728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1322240c809)) (.fork (leaf 0x10d197) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x12f82e)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xc8589310)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x13165b27a)) (leaf 0x3d0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de39c578a7)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x113e2043e)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0x10210418821) (leaf 0xe2dbe37a)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x15224444809) (leaf 0x148689510)) (leaf 0x1f23d4798b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 2 3 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 32 4 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 6 7 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 36 7 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 64] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(prev h 43 4 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x5d03a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x12d8aa)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xc157b2f4)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12964b276)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e27c4d897) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xe619431823) (leaf 0x10e615428)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xdd5b3364)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x142e7e284)) (leaf 0x1de39c6786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x13e2744d81b) (leaf 0x150870))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1035ff260)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x122894)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1021c436851) (leaf 0x1376674cc)) (leaf 0x3d8770e81ce38853066)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ee3cc738e3)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1378be)) (leaf 0x3e86f0dc1b63484d05a))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0xe7dc8250)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x14685c)) (leaf 0x1ee3cc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 4 7 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 26 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 41 7 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 23 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(prev h 38 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 15 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x19e2bc4888f) (leaf 0x148860))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xed5d3254)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xb6565234)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x11fe38270)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1422744d895) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1328b4)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xd5da4246)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x13b66f280)) (leaf 0x1f23a4738a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x12620c09803)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xfbdf03de)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xc6d8623e)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x12f65727a)) (leaf 0x1d239462865)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba36c4e89b)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x13583a)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x12781e)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x144858)) (leaf 0x1f63cc59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 1 6 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 39 6 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(inc h 6 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 36 3 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 121 [125, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x4f01e)) (.fork (leaf 0x13625449883) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xf4de2258)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xbf57723a)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x13b846)) (leaf 0x2023846e8d1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x2023c440871)) (.fork (leaf 0x14227c4d81f) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xd619431843) (leaf 0x10d613424)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xdc5b1360)) (leaf 0x1ee2dc53837)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x141e7c284)) (leaf 0x3d83f0780ed1d43906606c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x13e25c0f817)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1025fd260)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x106131) (leaf 0xce595242)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x108a0f) (leaf 0x13666527e)) (leaf 0x3d8770e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1a233c668cb)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x117e2826c)) (leaf 0x1f637c6d89b))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xe6dc6250)) (leaf 0x17e2bc4f83f)) (.fork (.fork (leaf 0x1962ac45883) (leaf 0x14ce9228a)) (leaf 0x1fe3dc798e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 4 3 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 26 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 12 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 41 5 (by decide))⟩,(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 23 4 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 2 (by decide)),(inc h 8 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 38 3 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 29 5 (by decide))⟩,(up h 109 [111, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨⟨(up h 69 [65, 85, 101] (by decide)),(inc h 44 6 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2023fc60881)) (.fork (leaf 0x1a224447889) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf0dda256)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xba56d236)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x105169) (leaf 0x13a844)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xde19c27847)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x10ae0e264)) (leaf 0x10e1d1))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xd95ab248)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x13e675282)) (leaf 0x1f23a472869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0xba1340e80d)) (.fork (leaf 0x1722644b889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xe615429813) (leaf 0xff5f725e)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0xca58d240)) (leaf 0x1de2fc578ab)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x13365f4bc)) (leaf 0x1d239c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee3cc5b8b3)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x114e22442)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0xa612c21803) (leaf 0xe3dc037e)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x14968b514)) (leaf 0x1ea3cc6a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 2 7 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(bitC h 51 0 2 (by decide)),(pinD h 33 0 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 25 7 (by decide))⟩,(bitC h 39 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 40 5 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(inc h 7 4 (by decide))⟩,(up h 87 [85, 95, 119] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 37 4 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(prev h 43 6 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x7506a)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xf8dea25a)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xc357f23c)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x13c8c8)) (leaf 0x1e6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1de33c5788f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x2b5))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x110619268)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xdf5b724c)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x144e82286)) (leaf 0x2023c4748d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xda19416825)) (.fork (leaf 0x1762744d81b) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x131832)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xd1d9c336)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x1386694d0)) (leaf 0x1f23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0xb255d2b8)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11be3026e)) (leaf 0x1c23746d8d5))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0xe95cb252)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x15069928c)) (leaf 0x1ee39c6b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(filled h 52 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 5 4 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 27 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 42 4 (by decide))⟩,(up h 120 [116, 128, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(prev h 38 7 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(prev h 0 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 16 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(inc h 45 6 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fa3ec798db)) (.fork (leaf 0x15e27c4888f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x12a8a4)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0xb5563234)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x11ee36270)) (leaf 0x1ba36c6a85d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x152874))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x107607262)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xd4da2246)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x13ae6e280)) (leaf 0x1e23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xfb5ef3dc)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x11f88e)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x13d84a)) (leaf 0x1da3a4728c5)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x63e))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x111e1c268)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xe0dba24c)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x146685286)) (leaf 0x1f63cc718b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(inc h 1 4 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 31 5 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 39 5 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(finish h)⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 13 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 42 7 (by decide))⟩,(up h 121 [125, 113, 89] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x87)) (.fork (leaf 0x1a22c448889) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xde14427847) (leaf 0xf3de0258)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x11d80a)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x126645274)) (leaf 0x1be35c6785f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0xda1ac32863)) (.fork (leaf 0x14227c4d897) (leaf 0x15687c))) (.fork (.fork (leaf 0xce19431823) (leaf 0x10ce12422)) (leaf 0x1ea3746a855))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xdbdb035e)) (leaf 0x17e2dc59897)) (.fork (.fork (leaf 0x106a0b) (leaf 0x14167b284)) (leaf 0x1da3945686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x13a2540e815)) (.fork (leaf 0x1b22844c889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1308b0)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xcd593242)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x134e624c2)) (leaf 0x1d239c63867)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de39c678c7)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11762726c)) (leaf 0x1f63746d89b))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xe65c5250)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x14c69128a)) (leaf 0x1ea3945a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 19 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(inc h 33 6 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 12 4 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 41 4 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 8 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 37 7 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 29 4 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(inc h 44 5 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x12223c46889) (leaf 0x149862))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12b8a6)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0xb956b236)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x122e3e272)) (leaf 0x1be36c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0xda19426845)) (.fork (leaf 0x1ba2744681d) (leaf 0x154878))) (.fork (.fork (leaf 0x10815f) (leaf 0x10a60d264)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xd85a9248)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x13de74282)) (leaf 0x1f23a4728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x19222424809)) (.fork (leaf 0x13225c4a889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x107151) (leaf 0xfedf625e)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x120890)) (leaf 0x1de2c45782f)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x132e5e27c)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1722dc5a8b3)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x114621440)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0xe35bf37c)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0x15226444809) (leaf 0x148e8a512)) (leaf 0x1ea3cc728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(inc h 2 5 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 32 6 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 61] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 40 4 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 37 3 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(prev h 43 5 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x72064)) (.fork (leaf 0x1aa2744c895) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xf7de825a)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x11e88c)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x12a64d276)) (leaf 0x1ce39471863)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17e27c4d81f) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1348b8)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x12689c)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x1f61ec3583b) (leaf 0x143856)) (leaf 0x1de33c5786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1422741081d)) (.fork (leaf 0x1b62744d88b) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x103e00260)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xd159b244)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x137e684ce)) (leaf 0x3d8770e81ce388630a6)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xb155b2b4)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x11ae2e26e)) (leaf 0x3e86f0dc1b63486505a))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0x129822)) (leaf 0x19631461883)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x14f69728c)) (leaf 0x1fe3dc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 23 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 9 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 38 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(prev h 0 3 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 30 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(inc h 45 4 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f636c5d87b)) (.fork (leaf 0x19e27c4788b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xee5d5254)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x11b806)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x1398c2)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xf61cc1d833)) (.fork (leaf 0x1ba2844e81d) (leaf 0x153876))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x10960b264)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xd65a5348)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x13be70280)) (leaf 0x1d239c64869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x18620c21803)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xfcdf225c)) (leaf 0x1b633c6584b))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0xc758730c)) (leaf 0x1622bc558a7)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x13065927a)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f636c5d89b)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11361f26a)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xe25bd24e)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x147e88288)) (leaf 0x3e87b0f41e638869072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 39 7 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(prev h 6 5 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 36 5 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 43 3 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x5a034)) (.fork (leaf 0x16626c49883) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xf5de4258)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xc05792f0)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x128649276)) (leaf 0x2023846c8d1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x2023f44087d)) (.fork (leaf 0x1be2fc5089f) (leaf 0x15787e))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x10de14426)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xdcdb2362)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xfa1ec3983b) (leaf 0x14267d284)) (leaf 0x1e23bc678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17627c4e89b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x102dfe260)) (leaf 0x1de33c6384f))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xcf597242)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x136e664ca)) (leaf 0x3d8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1be36c678cb)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x118e2a26c)) (leaf 0x3e86e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0xe75c7250)) (leaf 0x1161bf)) (.fork (.fork (leaf 0x15a2444688b) (leaf 0x14d69328a)) (leaf 0x1ee3cc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 4 5 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 34 3 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 26 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 61 [62, 57, 29] (by decide)),(inc h 41 6 (by decide))⟩,(up h 119 [120, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 23 5 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 8 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(prev h 38 4 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 29 7 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 15 6 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩,⟨⟨(up h 70 [69, 72, 86] (by decide)),(inc h 44 7 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2023c460881)) (.fork (leaf 0x16224446889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xf1ddc256)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xbc5712e0)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x124e42274)) (leaf 0x1fe37c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0xda1ac2684b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15587a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x133836)) (leaf 0x1ba3646a855))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x12581a)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x13f677282)) (leaf 0x1d239454869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xda1341680d)) (.fork (leaf 0x1422644a889) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xffdf825e)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xcb58f240)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x133e604be)) (leaf 0x1de3a4738c7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ba354668c5)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x115623444)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xe45c1380)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0x13623445883) (leaf 0x149e8c516)) (leaf 0x1f23d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 3 4 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 33 3 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 40 7 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 22 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 7 6 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 37 5 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(prev h 43 7 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x610a212422843084)) (.fork (leaf 0x1aa2d44a815) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x12e82c)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xc3d802fe)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x12c651278)) (leaf 0x1e639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ba3544e895)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x2b9))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x110e1a268)) (leaf 0x3786c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xdfdb824c)) (leaf 0x1f22e45a839)) (.fork (.fork (leaf 0x1021fc3783f) (leaf 0x145683286)) (leaf 0x1f63dc798e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xee19c1b827)) (.fork (leaf 0x1b627c4d88b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x105e04262)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xd2d9e33a)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x1408d0)) (leaf 0x1d239c728a9)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xb355f2bc)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x138840)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0xea5cd252)) (leaf 0x1aa324628c3)) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x14785e)) (leaf 0x2023e47b8e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 5 5 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 35 4 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 27 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨⟨(up h 63 [64, 55, 31] (by decide)),(inc h 42 5 (by decide))⟩,(up h 121 [123, 125, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 24 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(prev h 0 7 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 124 [123, 128, 116] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x116625288288857109c215845784120b22228c56d11a6159a162c2a9058a20dc3f2843c888b032c06682cc887b183c3be8752886720c40c1887f02fd10be157873d106d10b641a86ab04aa1aba215c829084e0a2416481e10431109e414828900c602aa212c25b04b20b22211c24304920b32210ccb7198d0e461c88b18883f0e4458b441d87222c5220dc391162510661c88b1086070c0c5174417860628b21f5c30314550fa61818a2887cf0c0c513430b861628821f2c30b143d0f8e1858a1c87c30c2c50d43df8616286218fc31f14050f7618f8a0087b70c7c4ff43d9863e27f21ebc31f13f50f5600589f287a70db44cd43d186da26621e7c36d132d0f361b6899487970c744bc432b865625a21e4c32b12cd0cee19d895a86e30cec4ac430992960dc4184893c878f0dc449c43c5904e114208bc825022d040e4108102820320840804039904200e20f8c1f10c2620da1e1c6ef11de1bca1dfc7ef0c4e1daa1dec205066d0eb638b86ec875715b445d856a86cb0d941d4c50b0ad50e962b784fd0a950e8e26c84db108d016602c82c8873b03044154391961a00045874377940a1414503437580c6017a1b7c82d0a9a152c335821707fe00d441440238432008c110435f92e225cc193c43d105d0c7e4fb82e913f10c2e50a8a170a310c1e502887d140d0c165188a33026f04dc29a882c8607288c1768a24812f11ec04b88328177278c4f089b510ee26da05cc9cb01722732005c00b13ba272c4e6830100160dac1b689dd0176262c4cd89ad00160db418e89dd0176277c4e189c5136a26dc4d4899906ea2622180c99f10ea268205dc9cd13962604435898280170ddc05d836d133a0dac4c7835f12fe0cac4b7830506060c1c185831f0602002c6628cc311fd002e005890c86030c0448d431f863e2492185c30b12650c1e183894286070c0c4a94305864e258205dc36d06d60c74195833b136226cc4cf89a11336262c4c68981130625ec4b4895b01760c24182893b127a24dc495811f125102ee4a58945128e02ec1b7437786da0dac18e89c7139226d44db8373135a266c4c6837592f225c4433897286e726dc4da899f10e226821b8c371124e0b744944371860a24aa1b7c4b110550db64c882eb13250dae18e835f12f90c761b5836d063a0c24182894d129e251c49d893d126e24ac08e892886db0cec4ae436b865625aa1afc35f06760c9c4af435f865625b219dc9550006255a195c96305ce2592193c303063a2542181c30706062502183c30b060e24c2185c31f0616248a18fc31f064e330c66088fc864f002c485431f8602246218ec303061224fa181c307060624ba183c30b060e2482185c30b063a330465f88fa863b002c484430b8602245a184c303060a24b2181c3070606247a183c307061232fc65e88f88613002c483430786022452182c303123a0c141838cbb197223d2183c00b12050c16180891086070c0c1828cbd197623da182c00b12090c0e4898301904a243a005c8211201002600488b100150bfe00488af00150bf600488ad00150bc600488ab00150bbe00488a50015001e0048893001500160028857000d0bb60028855000d0bae0028853000d000e0028851000d0006000884f00050ba6000884d00050b9e000884b00050b76000884900050b6e413882310850b36412882110810b2e4118827107d0b26410882510790b1e005881f00110afe005881d00110aee005881b00110a76409800a85371ef400542978f76002a14ac72f00150a4e395800a850f18f400342738c76001a12fc639000d095e31b800684ab18d400342398c66001a119c631000d08b63178006845318b400342018c56001a0ffc5f9000507f62fb800283f717d400141f98be2002a0f9c52b000d0776294800683b7149c00341d98a4a001a0ebc523000d0756290800683a7147c00341d18a3a001a0dbc51b000d06be2798002834311a4003419f88ce001a0cec465000d066e231800683331184003419788ba001a0c7c45b000d062e22c8006830f10b40014185884e001a0bec425000d057e211800682bb10840034155883e001a0a7c41d000d053620d800682831064003413f882e001a09ec3eb000504a61f48002824f0f9c001412587ca000a091c3e3000504861f08002823f0f7c001411d87ba000a08dc00707b6001208ac00707b20012089c00707ae0012087c00707aa0012086c00707a60012085c00707a20012084c003079e000207bc003079a0002079c00307960002078c00307920002077c003078e0002076c009078a002a075c0090786002a074c3bf001103961de800881c70eac00440df86ea0022051c371001102761b7800881370db40044083853a0022040c1ff000901fe0fe800480fb0774000407b83b6000203cc1d7000101de0ea800080eb074c0044073824a0012038c1210009017608f800480b70474002405981e6000202bc0f100010156040800480a701fc002405180fa0012027c07b0009013603b8004809701d4002404980e20012023c05b0001011602c8000807b014c002402780a20012011c04f000900860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xf3c4e5872d0dba145c19d89bd13460f3431a830507920dc438983c7126a217449b472d879e272c36e8829136e26ec28b833a860326d44dd83010675145e4cf808b13410f0e5e58517179905460a8882c84231c1423c83c2841f083c10882c88e57189c24a47238dda23b4379471d94ca15dc5334719855a0b22061c0c310550fb616e864508220fb21d4c56f0751074622881d10ae60b6a389c71312910f3e1e789d487330e6464647158732322a36ec3cf13ad0c1618289748c6b1b744c245e796fa092c5bf45e1956a16c455b456397961b345e644a780da1c6c415448b8e1618d4377864905950f562bd816705b60f2e00282cc86e72bcc0e58af086db2b0c5628ab5156e2aa44488aa086d72df43438b7e86bf1c1c380820504310cb6110885b04390c7e41d82b9063b0d74185c335113e0cb20e7c83703da0e4c16841cb8bc220cc0e581cf1062179c4154307906606d42fc41a5906606d40d2830382f205dc164427f8a2a158a05cc27f0d9a20d205bc83705520d04168409985ba0fb2005c3070e2a0c0c185832b14260c7c1e5835f00160c741b5836d13e627844fa899f06e602dc4d0899f13c627844b889730132122c41440b792f2263405c89a1133e278c4f08981130602dc253882a8173266c4c48999135e270c05c89d886bf0d7c4d483d5017626fa1e5c3d501760f2c4e189db001627d238ac13b14790c1e5288a4f0e2a28fc1838a408e2b0cac50783e5082e0f7609d8a3a86570f7438a83cf13b60cac1e589c48e2b27c41e789d5139627344f789e310f227821e7c32b138226fc1b9833b86122692195c30906be26aa184c3cf0e2a1c64195833b0e260c2238cc30512ed1c5636e89868e27251420a89468e1f2bfc0038b008dfb2ce40028b3a8d3b2d1c3278b488a6f300438e8bfe86a70d4c29b883718be1e9c6304353905a317c1a98c608a6f317c1a28c6087330e64644869d190d0e661cc883687a7329c17f8ca887a332bc0048cb087970d7c4d783d30dba0dac4c5435f87a20d7c18283ca86bf1b744c4430592e220bc4b9835f00ce20a209dca31027628c418288330a6e28ca09dc82d146604ec41d4629965618a459646f182f620c236fc2cb0c961bb236ec98100de260a36cc9e113c613b427382da8dab0b6c369c2eb05991b461fb854c8d93142c2b446bf81ba0b32359c6890d1d0c36622830d188d1a3e34782da88db11b41f883ec8b53146403785a902f51aae41b875511c61d5a2d2c5a5105d07462b181d10acd1a9e129824d0599143e2f1850f0ac5060e0c18830877b20ec1ad83bc8d4720b409a834902a5151e2a3882c8d3f04dc29b883283af06dc0eb85648d3b1f9c4174695905612fc0c5869189960b6a340c221004620dc16c82d101021a02341c7d70e621f3a340c071059919ee19e8347108919c631386c08947128c414466f822205ea17bc2f705f20b32335c08d011e0b22334c2c305820b220c5c82b097e062c25d46678846086a330c6ab1069197e1c982a9071113ae3a8883689d31b0425b86b689cb13a4275884689c71dfc3bd87790efa0b6c27184e5108d19566228781188d194637a88cf0ded0d161a2883a8c7b03f416b463b90760cd4450832e885f10bc197463990620e1c1bf817a83272ad40c98ab68c6f191c16546358c8e1bba237c8330b9a11ba1cccc8719120e643ee88348c6715ac45b85688a2f1b6c36a82da88df20cc298846f0bbe145a29ac61d0a6a18c63c18789108d14fe391853e8c5f29ac53f462d8d82231435d40c5818a20aa315c83b056a0d6c2f846138d6620d2305c6270f6212d22fec4750de90666414819d0332126a2aec70b0ab917e60d288328bef1dbc47387728a7f17a429f45f590760cb4453833086cb0d8c1b245f1865a20ea178cc7305e231d22b0c70b0ac117ae44681a4818f20ac0e380c6896f065c25b45c78c861bd22ddcc45188e16de3c7879105b516ae31387ef0d6d1686063882a8b370b6c30586b2889b1c6c24c40c1905621a4060406f80de1134415457f973e2eca2b6cc0b05de30322adcc930ab5158623886430de9157623c880b0c861bc228fc51f1939156e28f8c9a8aaf1dec3bc88468a7f202440c453d898222dc261453b905a151c0eb85448a5714ac41645358eda23cc3b845238fde148a295c1dd03b2150a254c7ef093212a40cd82da8a5315c42ba88468a4f311417d8c468733321c1cc8c888a4b19f445d867a8a47189c35b45218dae211a28fcc9705fa326228ec6470bfa17ea28dc59f0b3a0b2a28bc8dd0b8d13de23a849c89eb190c22744f3906605c40d144db8ac623542b244d9905a151446a8542898f1fa43f68846897b188433942d785aa226416b44b7850e0b6a0c4cab503122ada25ac67511d619ca0d3c1a71065117622e8834896711ac1df41a3834620ca227c7170ded01be037844f106106b641981cd035912c60d6883289570abc1df443f840e080c164406780ce10fc41a44578416115a254c6b7045a1af2252c6250d6d12860d6888f034d126635f88e90d7912563f786b68923201c3ea87a9102d123e2d9857f0be511ee33b88e70cf511ae39f8741059511a62ca88d905961cfc3e744678d0a1a0416d446590660ed40bb81470345118e250882888c31c4c38c884688b71b1c22d445f8e061bec423445d885a1abc22dc6cb05b5)) (q (ReplayFast.packedGroup 6 0x1cd416547ff8c0614723fac7330fe91ff63be877f05b50c9e19388288feb181c28e47ed865e2214397471985561c623f4c1e103bd1eb60f281de8e7707b41a78218885f1cc42178341106d051601481450e851ce639c873b05951d562c4882e8ea31ce4310874e8e531c1c14588348e131c1c380870510520d24019821a89230d0441d82a107790bfe38482ff0baa1242059c82901662194056471386820814199470f984e30e220dcc1b17ee106a37ecbd117c51bbe5d38bc08dab2e9c5dd46d197062e5a364c37316d91a765ac8b6c8d372d645b9441988321a7231ecabb15a118d655d8ad68c532a3c55245fb951e2aaa1efc3df14fd173e5228a5c827704ec52b448f948a295a1f0c3c90e1e2e121e4c3730dfa2dba1b9c48f07920f841b98b22891f18a45ad43c9891e0f243898ae8891f11543778ad288ab10843688abc88430f9c3648aa687cf0f9c31e8a9087cf0f7c31a8a8087bf0f5c1f38a6c87af04ec1ef8a5886eb0b9c009842506e904ee1e9813b148d0096007800d05ba010c21f8024800f173c003848e84a7094c3468697049a1b521eac57902ca0f521dcc72908a90e9e40887ac8533204434d403b853200ea18dc3a706350da61dc836882330ee408c430986121d521b8c30913a20dc421089e887a70c241eb83d313a50e662fd839885e30bc43a847e78bf61d423eecc4118a51f566218c508fa7310462847d1984230ca3e1cc2118611efe5f7841e8f7b2f1c5ef47bb97922f723dccbc717b91ede5cf8bb48f5f2de45c747a996f62e3a3cfcb7b17211e761f58b6487232b741c8479b95be0e423cbcab3158d1e565588ac68f032acc5644759950e2a6a005c00b14f11d5e0058a768eab27441eb43098eaa0c244d34755934626f21a9cca106a5105e64f835287cb328465243dd993e3292180c30114c10f1e1808a5e80170c040058a6286570f1c52443018eaa0f7420b83e506020cac5084755878e29323a9c3c714950d4e65183528a3f325428f4399990a0e623a8cc8307311c5664087148e6f31fc38a42f198ba0bc22fdcc5b05e115b662c85fa8a7f315c29f441f97fa107a20ecbfb083914de5fc856d0a6e30122b6c56d18211c3e5b586fd8c522d5a1f5cb2907d50fa659383e887c72c941f1469d96420f82314c3730d3a1bf458f8629165d1bf637e8b3c8d3b1a745a5439195de0e421eccaed07b10f3657583cc88332b9c1e443738e2610643878ae506e62bd2387c70f16051c4e56786ef95721b4655186c9951a18f653e863594d20f9e52a83df8276290a1ebc9e706e104ee210813b07ce0f7c50489e507ad04ee09d8a348843273c1e9c9a313710c1649b830487a324d4182435386a60f441e98cac87a30f4465a435388420d4c1e98caa86a70f4465942f185e231c41a98c6685e30bc463d45fb8bf631bc1a98c648bf70bc463c453f8a7e31b41a98c628a7f0bc463b441f883e14dc604441f8ada305220ec41d0a6e301a20ec56d1825106e20d85371805106e2b68c0e87d70fac20d8629166d106e37e8b4487d71a745a943e987d20fac3148b3487d71bf45a143e98d3a2d421f1c3e307d218a459943e98dfa2d021f1c69d169d0f861f083e30c522cc21f1c6fd167d0f8634e8b4c87230e441f0837315f90f863878b0a87b3107c1ec837315f50f663878b08879b10741e6837315f10f363878b068793106c1e4837315ed0f263878b04878f0f1c1f58301141a0f8a1e3c13b14710dc61b883e907c20f645054371827628da182c3cd0c6a0c141e48371078e1c4a283c507105d0ffe1ff803510510abe1578737106d0cde63487b318d50cc65fa8bf306622fcc1458bf486631c1c41a40599076202c406883306620cdc0a480588a3b000432586230bf513964198135060d138e2b786c8810b20b42b986d080bf0b9c042806d00bd11b616e846c85f320dc17c863c89571de43bd84e509c50026004853e874b000428e42e5854212aa171c3a5105905ee41882e305ca05ea106c20d075917b60e585ec86170c2c41d40c58dde233437b40c18182031216bc2d7106d16b62d688308be7001c2f9454d8a9a20b2136c26d10691d3e00085fa8d631d4c41b463f800a18fa1ddc2ff077502be0578828893b1274414449b893620a224fc49f10511abe35888348d5b1ab441a43c580de0f1208bc519022d077e00081de88531abc41a42ef800610a2168c2d1106d03d617480f484d709ac41a426f84de20d2138c271106909d613a8834853f0bbc14f452d85da14b23a2c2e700bd02a60548828816702cc41440ab815620a2056c0ad105102c605888288e870b7401242d985b220da167c2cf106d0b5616a883685a70b4c41b415382a620b219ac33510750cbe197883a86670ccc41d473d866220ea0bfc17f106106060c088308e5f0cdc41d472d8eaa20da36ec757106d15262a4882c8a87150c416454b8a9620b22a2c5451059145e3ac8836898b002440c44c38e9e20da05fc0bf105502f605e882a835306a441941ab835620ca250c4a110651306260882a897f131441544bb897620aa1edc4c310550f0625f882a867700241e0430187b60c044f589ed13c6278405d8517060227ac05d89e113c627b4268882b139a27444dd833b133e025c4d045179052034c41589cb13a226ec19d83cf933e12144d043018dba0f3c4e689cb0602) (ReplayFast.packedGroup 6 0x87444a821a8a0b0d0433340ff81fe14144164933862a0b343c7893292831ca4379429f923e30b2148c291053d09c644a8270886f10dc16d493f86c61c4a243c489090e0b2a436c25f0a4902fe05e886d017d24f603786b692771c5c35b48d38f660d6c3f7877481f703e407d86b08a2f145c41b476f8eea234c3b74939807e030249bc8370fae1cc428b43278b9610ec24e406780ce0c9a468c82d069224da28bc6b111a2145a49bc03302a124d60178667840a199a499c00305b524c641b81ed0d0124be312874e8dbf0eb438b864d0dbd182e38b860a925b0a2440e492b8b2220ca494c64d0a35249e3d883be8ce31c5c338458b859611ac31286470e9d141e2c8882e81ff03fc28388368117022c242882a82e72da45c38b8906d62d5434e41678b1605cc418416594ca299c0b2816705991a462648690924b07b41a0821880bb054402e815283cf079c11048bf88260f02067c0cf01a221123dfc82d068220dc28187a70a891d4e05d83d3119a272a29fc217113e087a20dc2ed05b507c641a87db03e10e6641a88bf0d590cde19b839886630cc43df43d187a20cc420d4537866e14fa20cc3310a6d0dde1bb875286e721ac20c430586ee21ac182837316e50f8e43583e288ab0ddc182845515ad0fa643583e88f3b21ac3ce43c786ee0f1a195c37706550c061bb830087930ddc435830507911b26182837710d61b22210c377060a10821f0c30506ee21ac1f08b9682770c141bb813a92470c141bb845515a10f7e1bb830507bd0f5e1bb830507ad0f4e1bb830507a502ee1bb830501750f9e1bb830507ce2aaa3acc00b0eb11f9e19b87e685e30cdc178456d866e15b23e8c3d10fa11f0e1e887c2883b0cc420e441f86622fc420f492187a2307248fc3d1183d044608880f488fb11f4376491d8d3e20b409a883a923720d416586030cc124660a381490591245e19988870e5d24561b68a891525244e415810f080e1a52485c82d010a0fdc2b9890a922316f42dc82da921f20b40da813502a121663d985f0816302c442c80ae911b188c44648df8d5a237c214490d905a1534485c8d10a8d094e5be825316fd231e38288c69213104c3d8867280cf019c417490793c613444f049058e621ff436e48e58e72239416549039066050c0e281aa9203183c16d48ff8ba6151247ec833038e02240d448fb860a0ddc1eb871d0c5d23e61a4813511ef0cbc454873c91eb1ca437a48f3906606d409a84b091db086c123c245048e2112200c40107de0262475c5890b2220c40b981c5096116b646b85ac8c8b190432282ca8b17162c41748e5906e1f5c3abc60709d5002e1bb875711d6294c47388e5001523ae1e3800a91cf058451f43d19076305c1578c1886ef28141e88a05140e239c1bb882e91cf03fc41643d1906e141c503430591ce0c141ff83d091cf20b41e8803706092396195830090ff20cc04481cd10fd238e09a835b0671236e23f840d054d235638e8a40919f11fc2068098919b278c06989e0846708cc3b948c9905622f623e847f0595210e12a82010d81097e12f82290d8112ee08f811d09750fe641484cb07f2210c267c8bd093d133626684cf108d210e421882883e320d40f888c78876198245fc8bf0c25230e41687a50a06136245dc345106d1c4641985d90ba6069c095882c83eb07d40ef428b85161c4441a48b982fa057424d48b18ade142c2b244d583a61592119c2330ed50e2e1c5838889a713542698846915f20cc0da8135034d22b641d813511570d0c19748a7839a20aa1d5c56f0a120eaa433c7b30ced01a61d0838880c301a403045ff9066071443343718ade0b6a0cbc6b710c61b040cb82da861317fc3a740bb861202ec1b840e7836a039c41748a596ba2dc22beca650afa299a0b0ca6502c2299a450c2f305b1226e22d862d0932187c22082da9133111c1654897985230ea449ca8b1525066e309819b0cc12236301874e910b05b40b782c8910319dc472867890ff20cc0da812b034d0bce17a82f290fb1b040cb86b690f306e40d9884481cf140c41640e193c6278407080e7059921de34f882c90eb2f0c5ec406180c21d12438cbd917d521ae58d81ef163921a641981cd10cf050c0d1486586b61cba0fbc1f703bd218e30d86c104be19f2425c84b08b61af242ec1c709e5216e23382db0c3619f2425c8c70886212a42bc54502aa152a05cc0b905992156281854285e70bcc4224853838e20aa297c52f0a660b2a428ca9315511fb63f6883a909f20ec1ae8838909b10e435a484b88b60b6c30d86c0909320cc0d188810351166e41a845d08b610e42cd484387f2132c2514841907604d441fc83b068618ea260c82b099211042604827904e20ea41ec8290876174c24e48399076050c2f8482782860d8c2f84825906606cc0e081a88c1b20dc3fe860c904720dc1a4882d0a061e9c36e470d8f661cf20f7c1f103de20d2349c6ff0e1a155a347c68f0b7216f4349468f8b6a16f42df85b90d1e211a349c69305b520863d983630ce5207e029804f01611826304851c903b0d24019821890371ecc39e48198f660d6c33948178f6209fa40ac539065d204e09882c89023180430a874e854f0fd404c42a5854e0a9416448058436225c10f480385b6119c30e867c8c1b20dc28b86dd0c1a140416d48018dba095c27547358e66))) (q (q (ReplayFast.packedGroup 6 0x299a1d5cac1151218a21ccc34b0682130a0eec85703ba152a1c3c64d082219ca1c0c76b11e21db21bdc7010c86194217ac71b038909666228c470f2224ca0e2c8bd0596192437a41c38a9a22d42a540ff81fe20ba03bc00100ee20bc41481c308ee253a03bc077105e070e2cb87cb0b2a1b7a03ec597105d01ee380898080ef000403e807b04b2071444d883b106a01dc38b87ef0f62189c39583ad0d8201bc0c388330d961b1c1b887d70816159c3f785190a22145431c82cb0a66101203bc7170702096403b807b00fa000439787b3073220ec1c0807d00f61cbc3d981c5065e2054242800100ee096444d871706f60e1c41a870706b20d543e287cb0756139428784110c9a047c23f8881089e218c41587290e020bd419681bf049e20bc0e18503121a15bc1b8884f12a2063c35e43998e56061c3f986270f661c5c208864d073208c433947f38a360b2a2b3c52f0ad1146e28884b28a1f253c41743ab8aea146a17ac1a911fa072c41887f30756212c159c40b0ae6159a0e1c2d9106e0bd4242883310f206a415981c3038220ac41884130a1e22f244dc83b070220b41a4832f026a20cc28d8575901603c407784890dbd0eb61d684890a350efe1df88348ae315c42ba84608faf0d2c1a083490fae20b241cc82d0ae620e2427c82d0d961b1c22d837110730fbc486405b9062071c0bf805b0de116a604f80a10431166641b80b7068201c603882d8886f205431d440589c6072c13f8451106215cc0e3889b10550efe21b845c873320d419687010c921f2c37b437f906a1b1c1cc40c790760d2409a863a80a720ac418806b038e031c029817e838b01ec03e8001080a0e0403e807b0fda20ec1bf8387000225fc1a088370e2e1cc439583ad1066213c0e288390b521ecc1df440590620e0420283810fda20ec3988341106d10162028599106510163f9883b109e20e43d987170c4e1cac1df87750892144c28684e9059619342028820875b202c49483ac8903202c24049818e2e171a4bfc83b090a17fc244851a92fb01ac430494f8b2a165c16545af89fa16bc2b7852c927f214c424487388fe21ca3e8cae3037e2b82180c7d10602222c52d4301860229ca445ca6514ce222c5294933988a24cc623491f906e140c3088865898613ae47884ea902b247440a883289af135c26e82da8fef1ecc2f8471f8682078c10c4707856a21922c9c593105d17ae2ca882e82c329042e7882d14de29c40b08a53091d069e41985eb034d179641a8707085113162f2871f0fee131242ec85d106524062c488308a431b3c29048ed905a15bc27f854a8733183c1cc48c9833e126a448c1ef04411f5e41b87d70ffa241449b84ff120121ce38d86ec8f2f20cc2fc887303551e063cb8781156a2adc5568aa111222a7a435c8370fb213aa3e1c17111f919ee41589cb079e02ea2ecc67b11d90cc619885d8883f107c2ec43e3883e1f0a1e6c3cd07c50f1e1e38a728fa30c0453a45d9923e1f421f5c91f185d0fa61f4886b07d62d9a2ebc3e916c5121e1f48b60883b2fb420e4473811611cc41544858116121441541bf890e20bc2ec81bf1051121e41685d7105d120e04584831055024624388330122069c0e688c8924304344904905920a20da472c8e5106d244e49f883a874b1cfc30f83a48f7f0d243df48db8a66236a0ddc1b50376039c2a5488d821a244a320c641111923e647c883a904706d40dd80e70a891c462e587108c131ccc30447138682208a21ec71310750516105814486eb10f441b42bd801a0dd20fac2bd03e911b6206846c88371a34353869708350fb61fa83ec92670c5c4994917929e20ca46fc8df1069170e48b883a8923124441d413782ce04dc2e181a28b9f0ddc2e7497b8e0a11c43794979876e20ea061c82b00d6030a450c8a1106125de0e581c70b5b16b441849758a3214540c18973838e20c24b8c7ef0f9d25be15b82b9059125b61b8890c92d7024c3a249699076115c4b3c341065d25965f5841c9243248441b435186a20eea3d6c7ad0591258e3f986bc92c30ff41ff821892431ff428086b09143071c21942b3906e0eec450406982e201a2158c2b105660b2246bc8d7105d025e04980950591022e045809710511bf619887c284a31bf4128884487af0f5c1ef862f02c2294a142c2850ac620d2430c82b018621842d048b397aa10664908be70831228e41484631166128a1b8c57306e107760ee82da850b2f2c1428bcc81ab007c00e89e313c2038406a8829120e20aa438c871083909465be825116fd1bf65bf824f16f91be65be88a316fd0f4637e83d08c6f192431b46778e42104c33b44e78e421c1437c40d381a6139c414495f9056071c06140b1816220a246bc8d70b4901fe03f82cc91ff20b41fe88fe8ea720a44db875292bb1c8441548cb875a232c227495b8dee232c37648c78fb6231a4acc8c71069080e0c98189108907d612c81e1040607d24abc8370fb224124aac149001a082c014894892a700a410c448189021c8a1b6cac506da2a7c5544951905e1f6c21c85a4929f06ac43781a28e471c6c391453d8a7a20aa4a1c8290ba6250a341c7ef0d05253604a8742929707841114949859219ac3a149478822251629983f101310fb629983ec928720a438583fd093d11b6299846c912b2ad44888ab682a720b40da81528ccf) (ReplayFast.packedGroup 6 0x267e01b849c899b1e1426645878b0e20ba0a7c14f09391be6419866b060d05ce4a986f902e51ad656c83d88c1f183c35a499d94de249210bc2170431079e12181e693372e1c4a9422585da135a10bc225042d0e8e1d187fc846b08c411a832c9333123c31742078e020312015c207005505160a28c46932f18bc54a47158c5e18a22adc7150ab51b4634e884f0da126565af8b7093272e1c4a98baa93232b541e6498d8c5e2a54554485f8442217c10f4145862a0c5c16640878082021c0a246c98d92179c36849898d3a1b424c2c5850b0e0b2a4b9c10b08b6110422645b1956a16c455b48d59066164c2c489730345057e0af849a8c2b07543ba423384660dc2184c615061107461d482db080e0742462c82d0ade13f42a647738a161e443b9478f8a06235a2a3c82d0ae60fdc2a3463f8f1e18fa446c47908e22174415413b94a604ea2fbc7210de9053e0a78462827704ec2fb47518b620b322fbc62f11aa022a280c837021a044c28089048af7181c311874e86ff0dfc1df45798af215ec16d450d8c0e1d4226ac691111a101c25fc8c5097d076e28685f683af075c2d281db09a9246e2ca8597123506c60d8883287170e6c1c541b1836207040d549838d921b420a0c1410935257e3c3878d108d0fce23b83f30939248e30389588e871c5c37a402b80561d0c117821c8e6f1cdc2ad48fb8e0a1ba623883d78e361bd2045c6e901160f5a3e8c6e9011623ea368cb930da10c16374808b0fa20c1222ac08b0dd211523dbcb930f6d15fe5c9857e8d93022c37486c88843022c37484208277022c09d478381161ba449143df81161ba41ef40bb811602ea317c6e90c5d0f9e374808b07cd1d66374875880171ba40058a871539147e3c1851e8ab71e0c2ad495397262e6a4a2c6e9150924963748a8291d32e4c5ce48c7917219d23b8c725081e19ca11cc8b908b60b6c11c86ae87c3189c3ba40c1845e03020f9c50b03e61dca0ecc50b0efe1dca012c02b004903d607c80f483a7074c2d281d9036e1dca16ac50b03a61dc40ec85a483a7074c0f9877081c70b4407182d487931ba45c9808b07921b443c483e0913b07bc19646358c6a0f320a8c82d00660542437c89d042d054641680f9069e0542409c82b0e4222fa3e7c34f042d1e2637c8b688f07323c3fd8c9086db2abc1b645b18b6206444184429906a1c1421446e98b2629ea2aac83115422ab448a4437855e10da2a8c0310492199a119c5510aaa08ca371c29f18791b86325864d059518f608a810f0ffa1e3c41b83411309186601b82188ba30a244a945058512263205bc83703da02da09cc1391025016e02d882e86f318f41b940d1859a00bc282405b845a24cc08a810f0236016c4a786190e9e1dbc41d87fd0f1e20dc1a080d100b6253c30c8933021e1dbc3a7811b0dd213a2068c7cf055202fc30986e109d102fe41b81ed132100de1ff80371059016e2c88833130e08b44748593021e046c4c4805b101a20ec06886e306f225fc30f882b0ede1aec27481c711fa022403787270dd61ba40da813712be02fc416809f0142105415385d08dc720dc3be861d0edd034602d880d100e164411688e90b2624cc41480d113051746102892486f3261c11689330c261b8c37287b10c3a104433f41b39066071c04b884881a311dc4c3883b131220cc1168115021e046c4bf861f10561dbc35d84e9038e1e243fe878f0f0601bc39386e908c220dc2e880d105560ab404b8849017a06cc41640d1907620dc1a08205018e10dc16b882d01fe0fc406841b3882a2512068c5710a99016e4c389890b12164411688e90b2624cc08a8005021e046c3e7883b12fe187c3b786bb09d21ff43c7806f0e4e20dc154834110de20dc1a082a91056081441983b511fa02240d981b912be0344222809f0142016c1cf839b06f2176416c81ed118d21be414898310de26461c982d8931f07b4110498d805e088a4a3c4770c9a251a4c5c71912320cba4c4c7b10c3a19342088678930f08a4139876e930b0e4c0f682a905b1260e41a843b0d590a1e55a818d156d08b611682870edd23760e3808911e510162c988dd10660edc202497f8c3e1dbc143862c8ea70d2c39e43d38e9e0b2a1e7c08b07a61d4a045c99f13420f3c045882a87572a5455483aa9267080412b876e8b27059c2c988329253104c392867e92071c8433f48f1819e03022c7c58d0b1e0b2a1e9c3d30176241c4e648e9906214543d8823291b720ec15483b51081231e41a87010c25192632488da916b20ec1a082a90b85226e09a889386921cf22e0c1bf0b821e5a43cc4350b491dce3b888e90ee521be0f781ed109500b641480cd0059219e5be86a716fd218e1e68abf15a9213e5be841b16fd1f5e38287d69097231c41a47f381f20b42028c26d00a209d23ebc43b0d691f162bc8564879b1f441e643738fa20dca1ecc7d107b11e6e3e8879a87231f441c843c98fa20f22364c7d10d910f863e883e0854720dc1c982a305b1139e23884e6854b20dc16480f9106e0a9417b82d68d7b0d0441d46ab86b6219a059c833076a1012016c829005a02ca199c83b05420d0c19945618e421582328c3630be918e64168033121d1606561836d0bc2224a157c2af1075159e488882e8a1f0d2c1a086aa898720ec1a48135065d1016419890310de17fa1d6ca650b02)) (q (ReplayFast.packedGroup 6 0x1e3e49e85a0897b1c5c25e468197ae10622ccc83703da16622dbc4150ce51476281886a80ab11ac28e82ca809f013c02a40b180ca02c21a1c837068616063f9883684e30144340426183960272054c26104d202a2076c83b076a130a02ac83500aa09c4076426f952615545578580813b146428a86f0809b1ec404e40498092013413743e7905e174c3c74319905210ec382846281db0154027826e81d703ac0768073059a0c6417585b6854f0b2c45e82a684ef07b413b43ab879e0ddc52d899d152a0f9c1d5882e881320ac3fe83a308120f021eec42107b91e0e55087829093257c62248038e4a1104361416582ca1c7441643078b26164418347ff8c4e1c943394417882e20ea3c3c833038e221442447798692238a357c3fb121917de2fb883685a31c0431b80c480e301c416846418d22228a31cc57f0f710176399805c8c1f063c35d44df93c6137c4f045fb8ae615222fbc7e5106e1e9448f44eb8782062c1d144e78dc2139a1ccc4eb073116b639086e10dd9166e2cd845b0d5d15b662a856c88031004165458f888e1ada1d1c7790ef60e8a096c12d1125161e2e7871d1339161641580cb12f915ee3d3872e8af31e1c622412195122a4c090882e8acb1cfc32040c39056032c06144fb957e0f62260c4150b4112b65c587b688ab0de42f0882e86d70dac5aa4417855225a217dc089115d05de272817702f220ec22b84c285470bec15143e59062162441743538c9e23e20d2c0890349054e1f28352805720b4417802b026a26e2015c82d11d200ac41b834305520cbc3278417083a20a40a98591105d107638287c30e85105e417858910610566382827e82a720b40198343055220cc09a84c302a6193c0ac43e18c4e1c9448443dd8c6a26ac1e6437b87b20fa21b4c10d08a90d9e2338803081211ea0bacbd50839056e2eb8b7480bf05d402f402b805620ec416815b026a0dec419415b80560dec015883b0c86056c38088e9105a20cc1b3882d106606d40b3879686cf20ac39086f5090a059c27243258d962132191c46710b6102c440415b82b60dec015415b907600ac4748323105a20a4380882f1066082c104830302b62602191c82d107620cc414802b0e0223a426182af0ffe20bc1928980834b12140d2427f88e217da0d2c95d0de904862fd83aa805700ac2c8882e80bb181c497402b80ba20ec416834911d220cc09a81210066054c0158158824320bc414882d1076017447481a505820b0c2bd83250b2615ec414870508761f943d9812110561c8437a41a5905a20cc26188290e0a20b4419820904160c0c0ad8742805720b44198135058222a41618323055200aa0acc833036a04d43d984c3018e082c10481a5134e121404481cb02b220ac3908413102619dc0c5867302fa08a416d85790aca142a090c833026a025c0d9879710d2212441881bf0396127446b858709f60b2c090827e864b20b4419813508ee1f0c23a88310b0a0b2a0adc43b0fca20cc09a848508ee1f0c23a85f9106206fc46b84fb05961fd2080c7ef07c103a61ee8416813b1454460405d80ba20bc326864b0b1d0176419883b137622a419282a905860b04157882f0fca193c41687b311d200ac414843b06ce05c40d987c3105620a438281d90e3601740e581ab037e118c25685ac80bb130422a845b0c1e0b6a015c833105a0d243d98033065a06d43358639034a054c04e89a700ba0404015815b01d10d9e41d87b3137622a44de40e981d204141b48366937b20c428a88c0937723a4416864f098620cc2c8882e93731644419476d8a161db24c5c9e309ae2782041c0831089255605d848e928b2e2c48d4925976e1b52115c06d0e89030611580c091d320ec41783b50b2220ca1bdc71706f523063fc862707011e6e5e28bd88d5f230435743bf8226042c1df40118022003c4aa43e98f360fa21c8c39107d11e763cd879c8a3f0e443ce43e58a3e0f921eec51f07b91ede47487b6924323a45d8491b91d22eba1e3c3c712890c06180894487b32b6c1ec48d594e2249211cc2391069226e4c5883a911b236448d487b8b2223522bdc7330af50fce1f988288f87121444647b5913620ea383c707107517063e18832898b044c49043738f6a1312099c5930b81040607f8100820703fc081402582660092015c13300550c4643d8372861f0c3c188844484ff104413f49399056033449c49b3880e0f024afc95f188d1e0e3c18372828b051462247878f0e311a4d8c24b10bd012e378804b030121c655f86348cf72f1443843ab8cf60eaa26acbb7177d1266037849888ab20ac08784d4879b11541e64327864e20a24d7c7fd0ee926b6000897388ea11dc1654695824e0b2a25fc82b0d2212fc34a46858d0a102c33f462f8c5e17ea4a9c11312e521fe3f287d690f72a243c145ad90561c6c226853d0d8e1a42225c8310ff2112c2f185150b5905860b0892482a32e244a9412f905a06d409781508cf726ac55f42258cf60f3c43f89b481b7278c06d89e081c3278c4f0822501c10b4e41b82d910f60b4a012c095004926ae2f08aa08da7311462385bb062e0c5436949a98fca20da4d3c833122e12840478302934b2ad43478ab68ea32ad455b818d831a1d423bec77d0c3a1dd20c8cab5156e22540c8818d0795268e55a8ab7032206342114045808a02aa4d0c3eb1879) (q (ReplayFast.packedGroup 6 0xdce37087170ce50c3e5338a65156a2adc2d885bd07a90be644188770be105f61a482050aa104960c583c102fa0b6a058c2050ca1000e2d88002803f0be4092801f01610a7632584bc85271e9c1cc4273905a0ff446140038bc222544188003050e0b320f5c573080615a20e2c4070ae611420dbc7250c4e21f435b8467088e191444041818f221db2041c4150086182a040c341107500f601e80810d7e020a06fc30f019d020e06f8082829706e41dd4127859618841e9412585f207aa050c7a5013d0266164871901e902460e585e3030101e638b864d01221bd404881b70c9a189c38b8729024a203441d80790e6220dc1a084110f6219cc1028437014101e632686270e2e026409383730c9a06dc092880b101a0264093883b1066071413982930e52189c3f782dd040a092c299882d0692031c3da88f910be086c469898700f200cc414882f053a20ec40588330296203440388090c4e1fbc02687f30aae20c42ac854f110a148c3cb8975095606fc34785f2853b0a7441b43738f6219ca010c02104a509ce31387170f6219fa0e2c1251076202c41980990296049c406864d0c4e1c5c0e2837304e620b40e2882b024a20ec4058099024e20344038809012206dc32683db053a0f821edc7ef0e2e189c1ed882b107620cc0a5883707c2081439e88f911a61fcc2ac840886e719fc23d820510350a763948205049622ec384883484e7026407980ef0a5d071604c883b01e603bc1a4852f105904a627f82da813320ec3948091036e1934313871708221ec404c86730cfe00dc102824b0142201429f834b069207bc416809f105d049604880f101de1b7a08fc2990d310286339867f0132092c4be409f8a3a20da048c64d0c4e1c5c07980f1090a122445e8125106620ac05086e71076024444383b50eaa20c429181c7105e09cc41b829b055e0dcc3d886728123164c32681b7090a11dc24480f101e622f4092812901421ca441d882b106620a408f86270e2e21a43d883870cfe0814125809f1062205c04881cb0e060a740d48835104607121b9c0bd08790a6e46c897084e71cc43ec8970838b22ec41b409f836e11dc24480f101e622f4094883b105620a408f86270e2e148c0e2809e81230284373883b06e60242050c717107603c407988bd105611dc414811f0252049424481b70c9a189c2278809100e203404888310a46071404f82050f6219ca04fc0f101e622f441584891066071c23b8829024a121432682dd0f620e1c33f824b10c202f4419832d0b8601e444281a90142027c10d41c5905e1efc0df859311f902f612080bc812303c407988bd105612244198477105204a4092864d0c4e1c5c3f787b10cfe19cc1028091102e14542ed81cb0ad20bec14d882d038a138c1b886b304e614d43bb84911099024607880f3091220cc23b8829023e04a409281431042024439e882f037e1efa0dbc1b7120220ba0e2c4430a421b0a0dbc83b0aea06dc0e288290b261ec441981c701121934313871701de03c4479882d07ea0fb444383b709621b7c37b81bf024a04a433f865b0a7624ac23343ed838a20a42ba81b7106602242c981c711e620b41fa882f0f6219343138717122e06a434f81bf0822231433f892b08cd07163858477130102f611f80bc836f15d432686270e2e1fbc07980ef01e220ac43988bd038a103c40683db0f6220ac20788330c4e1dc433f86570cb6119c1f6883b0c4e1fbc2e281b710820a8430a82e487db0fb44164419883224945eb41b7906e1dfc3bb81b70e5917161578731108220da1edc82b100611040cf83da85ef12142e284b083d720dc16682f703d5111641d82b90be102c6414844501620b3222cc03708b104ee1e7813a8fa31f44045882c85e70d6417945e58bca07bc10c485383421ff230cc2050c311eae20a841310a602f2291c06f0a450ffe0df85cb0bf10f1e1e38a6506020cac5208a3f1112299a1a2c837068a1eaa01cc82d07fe00e2153c637054d0f761ee882e8b37166c41a43cd87560f321efc95f10650eae1ef83aa8dbb238c0b046bd8dba20da1dfc733115d04b6096883a84b704541df405f84b6017a05cc0b91795161e2c381608037006c00b81648043008400e81648bff20cc44285fe806300c435e4883907617c4441872e8c1b20dc39887d90c19008e1a08022931f0d042e149058e6225c2471c3771076161c4748a3f14b6294c1b1812c8b9b20a42e6814e9087253c417475f90860b6a35ec24910090f0e17683c28d2b1d7c35b413b8276238a346c7ef0d810b4e32786bd0fd906be0d7869483d707ac16940b9979a0a1405c44ff89fe24120eec80103b912d630d84b50cea1a34110497d806e086a4afc1c7110a068a4aec3490ccd24f639086ec8a6320b42e685311215200641b85030fb2200218fc83b063e0adc164492f90760d0415487ec80bf018c02f421190160842495c7170fde189c43e46dd8a061f6436e48bb8682263a407c80f10651e9e3d388ba923f20ec1a5832e91d3267438e81608a7304d429c8832902b2054197438585820b0c1c286f891c7294c4168a3f0e3a2662460c35506b2033a17ac0f301de03c417a48af8c0a24ba454c7b31169228e32488938b2a0b2a1fcc8290e160fe2440c7b11251216e1da892b105d213639888368fe71ec41c043098dc20c22291c7170a45) (ReplayFast.packedGroup 6 0x17e22efc1cb0bbe068a2ebc2a106b608144c744eb906e140c3f087a309d5173e07f8503106e0e4c05b45bf83d2217a1e7c3cf133a2354445848e8b6b2a244178863089e178455087148b071fec2c188530d71167630585828b1f24442da85bf0d12211a2c3c717032d160e3fd83a10ee915261cd839f048d14ee4ce88e70175039e0df80e70b49148624287868a3f116c35d42738ba609ca283c48f0e2913fe38b86c286471c5c19143e7905e10ec3f283e689cb193c10287170299011e3d886270cfd01160238044817702ec4ce88d511162552267c66114b6235428d8a4112a905863ac816089472e3448d4491971a2482245cb8d0f6d121e2eb853a8903175c5bb447d890e14ea237c48716ed0f6656083d8889f2b044c843c7878e2a62180c301152d002e180800a88071f4431443cf879e173a1bbc3cf06ed02ee05d85ce87bb12441654293852620da090c121107508ae1578616801b003411543cb899e20ea1dfc1090a410a061028280824f1b8409343ab87560f720a0c74102810ede201883a816302c441d40a1814220da17bc59305ed0e46251882886f71c6c2c741ad821a1672095c647077d04860a1842e8117022c2c888328117022c4e580bb02420ddc180861915122a5c22783e90d6a1644566412182562d54045882b10760dec1db8121090a1c8a0b0c78102c1048641d837b110e022c4e580bb02562d541e58acd035a06d41bb83010b1223ac3288a530722296c35a88e902410f2e240882a86f720ec04589cb01760dec045882b07961c840958b550c86104c237865d08f50dee2c8837a88df190c0d243cb9076022c4e580bb06ee0c0410286dd0c8a2a641e583d5159a0e4435a8a8904dd0f2e04589cb01760f2c045883b105604ac5aa81b5026a12040d343cb8b2206b21bdc1ad05f706d42a442258416082444241ad959a0ddc1808a3f0b0e191454c83910d6a2a24137408b8112022c54482fb1076164c2c884e510d22b341128a3f152e194419581ac861f1c644b442fb951202240958b550b222b34406883b0b2616242cb859510622a840e388f3147e0cac1808635152e0e4455686b5122a161c1e784ff091626da0d6c51b02c311f41c8408b94820cac180808b159a0c3c0d6808b02562d540b084ff038e02ec4e6882d10760bec1db8722861f18641c886b5089e2a2454b41ad81162b34520832b0602191454c83910d6a2a24137412195321552045c12b16aa12044e688cd02562d541e58a4106560c0405d81610c8a20b44db808b0242196c1bd412b835a20b4520832b060204ac417846f0a3e160c566412b9542194428f879d159620bc0958a4106560c045448a96825715545568161158602ec18789cb133a296c529812b036a0224475446f835a2904195830100161e045448a96835b141c180837701760f3c4e689b708de141c18083770176272c044832b147e06d41e38a53105e16442c981ac8a0f002c5448a970f02147c2838acc8cc302ec1bb465b95322a541b6444f90622a7c2f0844e875b032c03280b4873316c400d83ad0731195e0f4832c8ca3002c3c08a89152d19160058a990f0118d6005878115122a5a30cca9f1062002c3ca87810bc22a2c54b44218c4e1a3209cc421027113864f184e113c1070e0e1882c8c2f0a8417281d5020105062888926827f04fc0a04615921a04fc228460d8a16065e0a6819685671ec415983a905b511562c8882e873b0e74393878e827311543c1409982720262305c18f0ff918064158089038e16122f9c64f0de9151601a80330a8912f641b87e50979174641b87d90e62183416d88e1098905360a686728647190c191417382e6266a1a8c48508f2068a0a8c99b02a21e2434e41bd851e06f41a845c78e42171a112c301078e0cac1bb8a53044a28fa267c719107d0c9e4148479064d128e26784a28b5f06fc2e481a882a703a41db815281ab278c4f080d501a6213a2cfc34b06820d2441b882d0ba621522cec11b0acd15d615782a10d6115760f7861884572214115455985c21bc22abc831074219ba2a8c835005607bc33041ad825606b22a4c135034d146e529871d0a1111f613786b4827b1e9c1de4123824604f42a443598a3601521aac35506b221121e9c72108f904ee09d862887871d4c41d43878c4a0f4a05cc3c30171047631387b1070d03be08e80ee8a9f189c49d453b8f3e1ea43c48b748a6b22fc41545218e42188c3708672891f0f3c247451d83c224b2284ca5b133913fe05d83cf139a11c44db41df8412077a233c20b0ba1072616d84670d2e22ea0e0c1c103922112275c865106d12f641b87330ead127e3d987b48923185c30083d289131c143a144838ae60bba227caad1585111e3c98799108d110e28485ae887b19a44134411811a19ac22b81e11039103e32782051211102639486f2825b20ec1b182050259100e10287b487db13ac41543db90561ff41d189b287ab202c2cf859d09061b7a1e6c70b130105360a6867c87971c5c2ae43c1859618dc1df427b979609ec5e643bb856e025a1ccc287079622520c0c1810a161fcc16c43398f660cd2145c28900661cea140c34106c60ce2135c835072a0a04135421d84420a2c10e8037065a127a0b2c46b053500163e88a890c520f3c2c38121105e18d41e685b1112a00140b240f192ce20ea077c0ef01e2))))) (q (q (q (ReplayFast.packedGroup 6 0x11161ad84cc802b111441d400d802a00322d1c3e90c89167635a81610c890fc61f88828891f0ad424744fb906a1f94491415f9052174c042840b1172053c27c846712e505560aa815e85c7174c382816e80432da401042978f8e165c2ca894f0c0e049a0d1cb6906220a5c22540218042112a0b7c83508760b8c2a3845c80b320cc41d81c7105a03641ad84450d3e0be40d1816f056e016227ac5e50d5911b62cb846c896716741bc42ff880e0bfa1f8c3f11079123e102877880b320ec02c891905920d2c021894d090700dc26c435d90760d740a182a10615100e41485d307fa1c2c21843cf80f212ca1ddc70b09e90e963138684861b26d41e78a93155220a427d83d90b46100a002c9cd154226d42478a890e2a20c441480050755068e419844503460eec2f842ff8996092c24140db90521c2c2e983fd08620bfc324846b0fde20a44a1862d074a1894186876e80372734415801b01b518b6414870b0ba60ff421888a28c3320cc2398471127d095623888a706a1080612a82010c5911b623682ca89ef189c28587ef0fe50a06140894e89df195441b438d89aa25921c4c38d071109ce139882c886320a421884f6872300dc1c844198dde106226ac4d50ba1076e3bf81da899b1ecc0ec43139066025c42e430d8d221e2c266869081b325e440740d7988a311c18681450626035c06c424380da0c7a005c301001507a61a0820503d2090c110440193c6278436c84ef08011556124825909920872116c22d126615522c5c4770b151836220853c8b1711d423545838cc6162a2acc5230179155630f89870c7d144e1bc808081b30364422450794a6141a09dc9b5105220ac4e589070275141e4168a3f0e3a141a0b9c173175514163d888b0888b051c22244f38a161f12278c1410dc1036e06d813888df1cc423744a198561832225cb690b060f22142c8b30d020a1436886d4887b14543d884130bc6136a200c4f10c610e3e1bb861887030f1c2aa431f85be156218ec2490a09052e2ab815281670e3c0a54087810e164441d80b3089509f63ae8694835f07dc1bd40b3906605c40594179917a1002077c1430639021e41d859110660ed4077882b011221a40bc81cd08ca083c043843c81df1644415883b106602241da886902860734232817901de105c41b418582ba0612077c83b0b2220cc4158089039a11941da886902f2050c2798831094211243fc87170c4e021c22b831f060619a448f800110b20e0428986e1059603bc33981af070103be077882284f309e413e884484d720d40f6828904d5163e2c7868b122109de1c9827689a720dc1c98930800f0b1c26980068b571c9444c85aa8c8f155c07445d79852175a322cb690f5e0dac23e462f8e1e312a1f5c3eb0fa918361f58c3e853f0a7c3ea45d7853e30fa2e8cbc517b516de5e187bc8017002c3c0458598fa1f9a178cc7d05e1155e63e8736818716140614387870e0b2a21ec88f08790a4e1a0829288cf192c23343bf8aae20ba006c093001903de07b83be851b0ec4146457f91ee20ea2bec5d71075030e061806b0e4e16da2a1c57f0f7504c61a78130863f0d74043831f0615119e38b86210cfd09ae211824700ca09aa010c57d004106160c28542864f20a4382832683bb0774389439783da119a002c4ed00090cfe33a88ef0cf10a3619f8397051a052a1b3c64306cd16e65aa88a48b47036c2cec19109db278c27689e08ab72da40ad855a82e72d7c5b881728b070dac4c141ad956e06b455a455b928a0dac02844e5841215ea21ec83b02f210f21cdc62709c90e261cd838888931fe4224854e8aaf16e427e85a48a7705445d5453794b614ea167c395059d128e15480f087ab20dc3f286070a2d0a0e4cd849080770e5416c4039807600e2089c8350512018c089426d97960a0c5e6407f90c60e642da405196ba0f52011c83503da09b445d802300a201fa24dc9970c5d11be43e89ae88ab16742c143d58902128a18ec83b056a0c721d0c83b055222aa13ac55b18aa14da136c83503da0e4c13a4113906a07b41c9826c81970434089811b0ba102ee1ea8acc800b273405d8a8915262aa4417882b000a21c406d819080d720ac03580cb0b410086201837916aa262401083c885472adc2d1882e852f262414385b110cd0a06301858a84af1c9c49c413183da088a08fc82d0f4a23b41b886af05b5003e41d8013001e04c41e5410996ba11ba079c2a90501034e41480d3086a126a06ac17912310276247871506f22da44c480d5079102065af869a80a7014c22a883280a703dc3d880531056104c1df40538fde042441881c702e218341d080f303fa1ec439f86230a4602743bb80810212183441883a1038e05c407985230002155c04b81fd013a1c5c31187b10a4a1cfc3bb82570cb203dc0294081906a020441b877f0b0d014e1f087b10ce614940a681970e561a3443e841505da142c1e286c500a61a9c3bb8453052e047a084c589105d02060f780810e960a8a079c0f301ee042402a463580be2462306c6230e7e192c3d887ef124e1c5c30644b78a1612da314c7290de912c641984b1110e06a229cc69f0a7220b230cc3cf0a362902267ca53099d128e4a284a30f122dc230bc3411176199c394899e8c17090c32b45f98f66170a2f0c82905b60dc41fb88b909da0bba2e4c1bf0b92) (ReplayFast.packedGroup 6 0x3b41a08829105e10ec099864f0416082402e8303039e107424480ff106212141ff87db11ad00ae41d814f040a03b40af814f105e20a441b883b005604d429c882d07ce20c421d85d30fca173c2d28149028e1094382819d064219a4162800d04ce098c4b0819912d9067641b8829105a20bc2e9808505e220ec0ce84750e6a074c1a584bd1085074e414882f05e220ec397844508b621fc3038842833b20a4417843b106e20b42e987e50b4a02141788319033a0e420a7c83b005604d4416882f05e214da015c82f106e017401582f1105210ec382815f07ce20c416485d30fca03b441d85cf0b4a1f0c18c819d07210176414882f0c9e017420e8489106211dc4c2402b907620b41a4882f106e1f940af88290e0a10ec07681d3004a123c39e832f0f6600ac15782c1058619a40ec81ef04ba099c04b83030fae00343a283ff08b620c4037814f0ff214544bb835083a720ec4168349105e20dc3f2815f10521c1421d86270e2e1c3439e832f0afe00ac15782c1058607bc04b87d7098a116c2f281bf0b96069c0e942c9905205c43e1814f047306fc2e5879683a70134418415f905e149c4154133894620ea076c82f039a20a4417858501da04cc41a82f109f620dc3ed843b0e0a0fc42be85891062071c4ac894f03fa18942c885d30f621c5c24482d5012a121422e813702bd05be37e84ee8127024c41d4133906a20a4382883b040a10ec4168135004a031c2e287b511f221ec2c887b307ca04cc24283ab029e16e441b40ed906a03b441787db0b0a20a421d8627039a05bc2e9870505e21c5c12d858907e2164c4a785230c961ec42928239077e22840e941cd9052036432088ca82df20b441a882904221c1438b813f106e02542c48830812b20ec0b781350756025443d416f8986082c10485210be504fe03c87db052e2412076c3e502e2161407681cd1076050c1da8835105220bc09f870505e20d4438b85f3125e13ec41b413f82e220ec07683b5105220bc41a843b105a1c1423c87170be624bc24d87b481db20ec1da8829105e20d421d80ed105a174c38283a1040a04fc1d0882f01da161441a82c90fb60c9a09fc8310a2a0f9c41b834111520aa445a8815027e05bc3f187df106a20a441785d308761c1428a813f0ff20bc441d84290ade0d9422185db0f0a26142d38461094910a63fc883508b619c2193c83510521c14417843b08ba03b4414882f106a10ec41685d309fa169441d83a1040a0c9c41780ed105a20d417884fb10510c9e41b88a90afa1f340f942c9838e20a4382882d0ba620ec1da843b021a042c08783f70bc2053c2df8327090a1f0c2328861123a05240368085059213e44d643a1905e1c5c318416f905e20a441685d3106a10ec214842d02de150446b4353855203c2076c585105e240438b87b1106a20a4382883b026a0ed421d817108f210742f98353074203b43da8837055e0b0416187e503b20dfc0d985cd0aa11616417882b106a149e41488fb00f2192c4a744fb89f6210a1eac2af0b85052e371829f02950e4641788370e621ff41ea8842806320a4238883b040a268c018819112ba1ca41c844ef8fa613ba241c829105a20bc20987b10e4211c441d82050ba6140c1f5864b0c46182431489030496088410f87a7090502c60a180b08797175c1e544ef8b0a25943068152873320bc1cc801a85e320a438285b282971864178814a879703a41e58c350a4e13ba010cb5500410fc64148705105e162c1f8882f0e7e253a1d5c2ad05560eaa00dc9cd151220bc4da801b105117fe442817a80131fac00443eb9052251c42143cb87d618fa049c135004a031c1e582ab01260f7a2abc833055a0aac04b85fe875722140d940e993421f742c280e90aae18642b683ab112d183630685568c831934325894e8c7f161430c86468c5f31241d5862e8723132c1c84631905214dc3e5864d12b516d641489470b6907ee0fd89588c5b20a407688151215183637186188b6b014c449453780a6253a24dc9a90aa10eae32a8c24869f14dc1e34305893616d20c1c8b308960eac5df415590ea13542b18304809f07b41a7886f0e750126024804f030504fe09f81550ad11786086813f0bc1179609f88c687330e641bc45b9906a1f940ec845c887f21f43af42b1856210fc21287ac823b1c5c08e45b388ee0fc20a8cb69132a054224cc5b90505035e12c80d70d96126443042ff89960bfc10e44b38ee608b416d401b8272006c2594555905215540a241a38b661a4a010c1a3073200820dbc7ef028206da264c82b0992183229dc0810a7516fe41484710c8112462b184908a8320a42e984fd0a82232416d44bf8cca2d520b9cb6902e500c601889a30b7e1d42142cb69050909864148413124e098425f43a989c622dc1d444f58a161dda1b5c337112e054c624827483bb20b441b872f05f215ec0ee415185060dac0a843ab89ea0dac2f243059746264a15fcbb709150aee1d5813916be0c12003c2bb057e001a17fc3f705fd14de26786610a6d15b6627856c85e331341784619989a15b22dbcc2b187512065af84808b0b31542c2433798aa0cda256c4ad0b6d122e24585b68be312b43dc449189161eea1b6c99706d905460a884908bcb05445d644f593362eb2266c6c9089507a646f84f481a307a4068448f876a123a23cc4790c31)) (q (ReplayFast.packedGroup 6 0x16440e38597040a0d6c02c890b00f2148c37083dd063e22840ee856710f1012661a80390102120c1cc4041905e20a421a84630346169201fc82f1076008c2ca88310b26165c4148349076e11e401f4039857e00e201fc83b040a20a438b80790dc2015411883cd0c52224201bc82f0b222b32012c82b105e20dc2cb802300f216544a786e10782182441484710e4a18a4313883b040a1ec449489b10905008e0118589105d008e41d80230682189c3f78829106200fc0268717004a050c01b864f0416232c4058557067219cc3e38048806f20ec0128143009a20c400681c7007e008c1a0882f10521fb438681210bea0aac15682e50536025c405871107be01044a680370e2e189c41d81410abe20841b986e5086101262af876a804b01344188023107620a4024864f0416232c5f0880b00ce0abc1d5802480cf20a4024864f11961f1c414883b0092193c465880b041220c4105888517c2013401f8023124e009428c813501ea06ca024c04d004620bc41d8be100920abc15582ad004a025c09a887a80932f8403c8023105e22b4012873f129d00e637e8993071a052a012cb69154201244e6882f151220c402689b506ee0c041c7826f147e0c34529882d0e3a00140ad802b1746156c00585a30a0e00fc0128c25186a008c313800d0fde20ec414829b124e1dbc4058809100e142c5668401003605cc4ca803909aa0afc622896507c608b418a80e90006133420c4049807e20bc2cb8048809b00fc417882b0b2e01260a086e107c100fe417811d007e1cfc4a7403f96d22a84417800d004620ec150835d068200fc4e68a89106220ac4da837706020e3c13781c70a46012451f830d14a620b438e800502b600ac5d1855b0016168c2ca88290ba6141c38b811d0f62189c3f7829b101620244038acd073205cc4ca84d5057e01342c9817a809b0c2c39785390292051c32782090736115c292867317c22214173896511420e1c20f858f0cb22adc5aa809d08320f2c612874b0a061d343bb85530a95012641d82a110620d0409a88ad066a082c10485fe807f165c1f085950dc1008e4178589106e008c012403996d205cc4ca84d5057e05ba011c023105e0b7c17080790b26253c325803907c220aa01cc831038e148c3784023906e008c012c82f00f2253c32587310fde189c3d881d90b0d008e41b8731106220bc3ec8079129e192c40887ef0b261c5c313883b10521ec41f0814d1056071c291817b11420c2c2b38135105a174c28185a5086a1ff427a82da801b20bc2c4883b001a0aa407683930fde07b41a08023028603cc19c82d301de189c0c08586804703b4417883b1062009441685cf1052174c0b8800d05520e4c3f781ed068200ac01181c7009a08142fc8815010a1c1c31d8149028e10942ca8039107603b4418800d009a0d04154863b0292051c0b884250cbe08143838829004a20bc41685cf0ba6205404285f90fde1cc404a40398b3202dc16c8103020e041408c81170092108c0348829105a174c21a80390e1623fc20183f30b0500e641d8205105220b42e981ed068209c4333805d0e5200dc01c8471090a25cc069803f00cd01a63e684b280cf18941ce405d9076081441482eb086a108c30b404d804a01a4416402381da20bc41d8025105a173c41485d3001a0aa41c987ef068200ac415804d040a17e440a8085075211c438d84c905b6187c31e837b01e21c1c0a481470ede109439887c90e7e228c2cc8941004501364158025105a1fbc417862706f616d2012c00d11b6047429b882e801b003441d8133056a013441b400d81da017441881c7107604cc16082c3004a20bc41685cf1052174c0b888370192053c0a48919084a01b40068067105e20a42e9883b056a0abc3f787d906fa16940bf805b1221053e418805d107604cc16082c3105e164418940c9905a14c4485869f06250176012882b00ba20dc417882904e6120a05ec61906d500964188171107604cc16182c100ba20dc076882f105204d41db8479029e025c1898239004a1634334842505ce01b40068067017a1c2c1f983c0817b03b441881c710760814414823f046209044ae80c9017a134422c414f80ba20c40b8883b076e04cc1578837088a20a423c882b0e3613240a7805d10561c6c41d8133055e20dc1db8445105220c40b88479056a043c265853d00de0df4130414f8ffa0b6c30f88d28267053c38b862702661fbc41d805d040a20dc41787b108de20a42e9883b07ee18b42b9859e829f0174063882c82671fbc41d805d040a20dc247835b105a15ec41b8731105e20ec247882d0d7a1d9c07685cf1052174c3ec84d907ee255c21a85a50342183a04ac7170c4e20bc414877d0eea1dfc22a82db086a1f642d2406980a60faa02ec82f023a14da015c82f039a03b441788290e0a057c015805d105a0bc42f580690c9e1c5c2fe80550d421082034c15f107620bc01587171052017441685eb05e203b40f6834100d211d402a86a1084101a638b88290bd620bc2e98705087612744b0862900fa1b8202ec8290e0a1c5c10880950b1220c2015c837105e04fc3d8882f026620a441d805d026a14e4076882f105a173c2e9808505e205240a3842500560aa41c987ef08761f6c034807d0bd611ac2d282cb00b607cc31282db031e147a099c5891061017641d802b0552) (ReplayFast.packedGroup 6 0x1f62c48831038e059c479402190760084416882b01120f940e3859311e5008641a807d027e01f401080d90015008603e8acd0056294c4e6834f099e20ac41d8133151209bc35a859d038e1c7438b88350ac6022446687db17420bec51f8955060a156c2a18589154200844db884b0ba6251c382843b03e2096c216894f111a164c09b81fb03fa12c42448525014e0294246853f118a1a5c16d4021984a2f8437e871d106a158c5d0813902e61e6c4b283cb11661bbc225802100f706b405b807a80fb01f4029c59500a601e416540bb8a0620d43d287010c2202ec2cd41338b1220c2096c83b094216dc3ee856d066e054c31782748253162441840db907604d41c280da8243022441d85891062071c2c988f28087010c00840d7828a095c06b402f828a10e4365802f03d102ce16d83710c2901fe147834d075e02ca038caa11062294c4168a3f00e2255403f411992e6122208bc3b50c6a0c4a087c20502e20a241da808900be071c47e882510ba16bc0dc8549123a24640f08221043e00d43df4107840a0d04305883513460a1c2d88003065a034436381ef0e521f6c30941059512141a081c2e3106903d65508a8910a103ce41584130e42193c20786770c3a0492077c135076a036c046841681db101c26d40db876a05da05dc0bb1059034e20684508193202c06c812b0b2602f44158089038e0bec2d788c307ea253a05ec597114502ee1fd85fa801b1c042b2800c816f1c5c32186270f6215942ca87ef00f21a14165845b030e13fa058c5950e020bd42cb8280813b20ac38d81d10882113425286cf033e1b5c294853d0ad6144445e4097828e2464107800103ca06bc451409584f609b40e040938fde1ec431381b706f6142c1e7400f836a04d4420800f034e0aac33540878dc602f2020c515089201044934071899e294c4168a3f0e3a25544c640698fea006a005c0790015019e43a805d92ca016641d86fd029501362ca803080930224242893d1055010603c846a807f022424283d7105500e60b6888508ae147201bc73f0e8222f42cb85ac8063165c168402b810e00ac08e80311202101441d40318b2e0592015c83b1202021c0a1802b05360abc3988913106d00ae202883a804b20dc0f6825304a20e540384023823a059200dc8bd0b59003645e85c68017165c0b24005800a07344174005800a16244174005804620ec01280b1105200fc2c583cd01da008c41d8205006e20ac006803f17c21cc4612802506820f54414858b136a0ddc5448301071e09bc0058aa110a200c428383d907d228fc529882d0e3a00142438831038e20bc2e9857d186a179c0158ba316aa01440848041006228fc529882d0e3a00dc0028a89154226d41c7885106ee0c04137850707b22d54084802b17460144011883b040a003401f8be10e6230940128341055e17e421b800b07d2121c4e6882f1052174c2be8c350bce1fbc276801b010a16442cb846905462b340f582bb0eb6311c01c4041808200e4040839901761562020cc45188e16ec18b805c807f20bc0068031105a165441485d3004600942be87ef053600fc20183fd0c6e01244178031105a00fc20185950c6e20a441880371056071c2e9804108ee12141c38663026e151a024c04108ee25cc37583870c4a198c3b7852b09d1010641483cd007f008c006882f053600942be87ef0036189c38b87b10202249c0ea84e8803703b40158ba30046179c5448aa1136a0e3c4288377060209bc018850707b228fc529882d0e3a00dc0028831001a202c566801b090225145aa853b09aa002c1f4848701020afc4038809139a20bc2ca88290ba600942be8c351076081408784ed07ee2f844b2841f01d210641e487170816268c4d288bb008e1ca421886e0806f20bc2cb803700f211aa01bc9b506ee2a24180838f04de002c55088510062141c1ec83e9001a20bc4168591159a113c243882908e2165c2ca85d3004600942be8c3501da07b441d8341040a179c0158ba30536202440380db16aa0bfc028810917c200dc4148471105a20bc14d880901b6120a01bcc25006e00e40408379156a2adc31386e10f62163c494403790760d0410286d3002e1552018ca89154226d41c7885106ee0c041378023004a003441788311052171414d880b159a024c0b086b5105604ec22784870ac200dc61280231062003441780250b8a0a6c405809310562b3441d857d186a00ac5d180ed16aa05f4028810900620de4040853b057e13541f1803f105220ac238800d105e165c4038809004600942be8c351076179c0158ba306d217745f0803910921bfc27886e8807f02e4369814b02ea2edc5df40379052008c418800d105e00942e2829b1016024c415871b08e2132441d8205093e0edc09a857d01da07b41a087ef0fb207642c9805b0d220b6c1fc803f105206fc1ff81ab08e600da01fc231043900de0e58368804b20ec0118205001a20bc41488370fb21cc4012859305362024403803702860d8c0968255078608e441686bd1002140c255804102520fdc26c4037804620c4417800d106e20ec5f080370caa308c55085e700562e8c4da837715120c044148a53071e09bc42881610d6a00fc4168a3f0a0e09cc2278b55090e01440848049106e20bc414803f105a140c2e9800d0fb220ec01180250b2a1cc414d88310b26))) (q (q (ReplayFast.packedGroup 6 0x72c1f6404f921e015c20887010b8d013641d81b5026a000c14480270c9e056401a82e90412082c390802b0826006c01987f5081e22f430e803d011201344188037110a1a8c0d581cb00fd01363d887310bc61fc40ed80f2807b20ec17d85891061009e41d882b0112162441881c70b2623ca00dc03300060a24015883700d2006c027805501b2013200dc83700660a2441d8721004e03644bd803d01b200cc0da82890c9e0ca4024801b015500f6023873a804f20dc41d8135006606d414487b1008a193c03e88370f6220ec14681ed026a0d2401981b50512193c0ac8677006a0ab407c83430616006c16b815701c602a405180ab00e615dc0138075034a05a4380816b0f9e0c6c1268697049e00f417980ea80fb0564097803480d304844154055907616240078830808f190c10340458e7604c432186870ced006e41b81ed0692018c134858108ad000e00d8835027e000a01bc7b10c9e082423d88850356072c2798124806b08240198457008a1be200dc7cb0035008641d83b5010d006e0018021106a165c2ca801b0dc21432006c5970b2a01a2001c83b000620b409a8837025e003406c803105f60f92006c003105a20dc097800d004200dc14d403190760234047830e801b20ec15480ee80070084001800d01b220d42cb859500361b8428640039076003406c807d040a008441a87db106e0d042ca8031006a042c1758115000620d401a8439107601f441b8341040a1f6c01986cb03d1000e0018c45188e1b4c18b8249008e034201ac835001a165406c80210b2e00d401b8309003500d641a800d0056165406c80210b2e015401a883b001a216c06c85970a66059201ac03500561ec41d4403585b607142f485dd0006311462385790f1a117c37080c480072b3441a883b001a216c06c807d106e15f42c4802b14a628fc195851b07021ad42ca802100622d5410283410c16000c07a88630212022c23e8aa10b2e30d461285e717c200d404084e7016d01560158371106a20ec00680d900fa20dc2c98595004200c41a08887040a06d40198099106a20dc2ca883b0682165c2998054813302ec16d8407038a072c25882f7011a023c3d886330a32026400081e30e3e253c196840907de092c25782ee80ab1c8437080550dee07bc1af40bb805616542cb84130b5a14140e582f6806b2e844a280351069029e39887db0a060dd40158371107608141ad83bd0afe005415b82df05c2052448c866b110a029c39887db0a060dd4086850b098a1dfc29686070ace253c04880d2814f0b6c0e281cb063e16bc03784a7014e189424a40b786f226dc08240a79072253a052c1711076081401582ed098a0ea40f787b30bf20cb439e82c105860e0c21189190cd60182043c83b026a0e140634059828e00ac10288a907520aa4398859503a20dc416d81cb016200bc48c866b05ce06a42d781bb10721d243a682cb11a607fc1c340478e520cb40f7819a806b12444c980590ac619ea017c341040a078c0178227065900360068087027e20d2006c00d0c9619344a7400d906a008403e88370b2a003441d820506821c84209804706821c84102873f085e10dc1ea88bd046208d447a81e3100a246401a82e7119e11aa023c0790c4e011c4a7874f04962272043c835004201f404388370fea01e44a74087907608141a082a9116a18ec11e82310b2a00340a4802f065a226c0f782e700f2015203fc47b0a0a049203dc83b026a01ec47c407d80fa192c326894e80fb00841f0407b844a245a017c07703c6077a010c83b10560224010807d10590086010802f106a04fa010c07b1846022c566802b14a627341a784cf105620ec03f8a8904de1ad438e8089076a036c51f8955060a121c0e381710b5e217448e85c1005e140c41a8563004208142f388cd0fb62e845f087310caa1fbc2fb8b5500a2150c37e858915422edc43a8965014a0a7c4db8087186a0d6c38382b503ba143c36589510ece063c35d40a5906a1f6c38281f102060294053834b043101ee0458acd0056294c4e6834f099e20ac41d807f151209bc35a871d01120ed406d8a3f12aa0c1424381c702e216bc42e891d005e140c41a8563004208142f388cd0fb62e845f0857d116a30d43988445176e02ec31c8b5500a221d44b2841f0b122a8405b89b700f62efc459812d07a21b5408383c8816f20d4382808506fd01fe2c48830805f00ac38e88350ac620ec01082050bce294c4e6834f099e20ac46687db17422b340458837184a15f41a08121186a28fc4aa836d0d6a04a43008a89060a121c03f802f016e008441b857d008102de5508bb70c722f8437e8a5312aa1c742678305069e0db435a8595106a158c5d080590fa625940438875136e01444258b550c06190c08c402f906a00bc12c407f81162b34015871d139a133c529834f106a20ac0108837024228fc4aa836d0d6a20ec0948a89060a121c0e386010afa30d41a08c250ac608142f38089119a1f6c5d08be1076a0aa403f88b50b8220541b080b7106e00842be8040816f2a845db86390dfa02dc06b882a816f1f4c04389b710961c140f88103014a029c3318216810f294c4aa871d099e0c141a7836d0d6a20d42b18ba110762f8409c807b09022efc4a285d111662594043407b94a61c7409c8955099e0c1441a8ba1132614ec15d807b16a9) (ReplayFast.packedGroup 6 0x19a011c6270e2e12d427181c9067d008638b822b0e320b9c3708196803b047420980f7129d004e5b4815106f22ad455b81ad031216f40128323093100360018007105a003c00d891d107620dc1a0800b110e1ec415085c3106220ac38b8413051a0a7441b82a1068207b414485930b2a165c41286e1054e003400986aa8037003c41b800b1076006c1da83528037162441d800f106e0d0400580031062006c3d880f10afe0aac0a0801d023a104c07b85aa803b20ac1ef801101060e5a00dc0d90b2e008a009c24f1175003e2c4800f107620c400981c70b2612c2009c82b0b2a165c37083e0801f1624007859700a5003e2c98007159a002c0078aa1106200ac5298a3f065620b438e8509078e2a2413786b5037e2da42ca85970dc2008446681c7026e006c2ca85970025006e4e6807102b6006c2ad815117460c442868119136d006e5b48a53147e0cac416871d0a120f1c13786b500e2056c55089550e2a16542cb86e1176e1674281871717c200b43e0801b003a20b461a86270f62148c18f858702f615ec476401d806226dc1398947010a2d5414b8895114a2e8c1bc848b003900c65b48a53147e0cac416871d0a120f1c13786b502b6167409c8995091600745d18563052e21d441c8965112a0cc40c180e8805b1f6448240218b2a165c370882b07c1007e3708717105a251c13f808508da049c24b8621118a10fa00ec17309aa2efc4b2833101d222cc5e58bcd0db6047c5aa828480271b841f0400f8fb20364482400b8b12002a006c83705e600ec1aa400b800e20b4006882b0016036441d82090416193c0018831110a0f7c0e388fd123a24642d782e70026003c38b8809100e1f0400d87170c4e20b443e86b706e20f1422983b9074e17bc2f682c7003a13f40cb87b0803b070c1a2854a801f1c5c404880701b2193c3e0801b0fb220c441d820912321c5c173820b110a227c313882d105620c40e385af123a193c144852510fa1adc3608371023e0f1414a890d0376114c0ae87a105320b6c34c84f70426106c00780c2802720c441d8209001a20ac00580d904160f7c003891d0c9e004a00dc61b10d9004e38b802b0f82189c416852510fa097c159400f923a06540df882d0a0619b412f86b710fa01bc1b8843306de153434782150836039c249881e801b193c1f0400b8c9e0f84415800b0fb200340078904801b002c3ec800d1209003e001883b0412051c08b858910610036415883b076a21ea005c82b1076000c41b800d001e002a006c00d0015003e104891900c6051c105828901aa045c212827712d620c408986cd00de1c5c4b1400d907620ac1da887a800f000c41d800d01b2216c00780070112121441580130e620a6a009c20500660a2441b87230e75001e00181b510760d2400680d910b6003c09a800707660ec410280130e620a6a009c033051220dc0098131003a019413580dd0169004e41b81ed0262108c07e815702c601cc1678246801f20ec006885b01b200cc0018289001e02240468485011e20ac009883b01b20832009c01b10760d2438c8012803720dc398829a802701143d985c2801f003c41d800d10b60364398829a801f003c20988370066000c14487b1008a193c3ff400f800620dc41d800d0762036409a8349006606d4144882b00360a84009833305160eec01680ad001e007a00dc82b1076006c2c988dc80370104418401386920a240da8033075a193c10582090036004c15288cb0059006e32784571196109a006c83b026a0d24001800d003618ec1db8055007a20ec398808d040a04d41a48033036a0a24118824112ba252c111894903de015c05088d08037006c044882b0e4200ac0478485001a20ec09a8349006606d400185891062008419780310396164c48b4031851200cc3d880891056011400487310e42104c24287d9026a06d4409818b00621c84065836680631044496805703de234428b84eb0745009e05086050179008641584130c9e082420788850c3a06ac01b81cb00fe1a8a00dc83b026a0c1a007c3951181003641b8055106e20ec09a8349006606d4001828900561ec400684130e42011432786770ce608a40078089090a00c409780f902ae082c209843d006e20c2007c83b026a0c1a006c83b026a20ac0448306800f006c0068021000e03643414007801a006c0108589106220ec09a8349040a1cc43ed8033036a000c144863b076e003c17d87b306c202240468485011e20ac0048683100e001c1a4873100661c0430885f7121e03fc4358653007d001e4ae892d082200e412281ef04ca015c0d581b1037a23440ab81cb0bb21c6c04f893707b60bf43d0800708be0c92006c01b006606d400182891076009c390800d01b225ec01a80d90e4225ec1a48033036a193c1058049040e03141e986ed08561a9423f82e90e72049a01ac047125a099c05580490c9619344a7400d804e1c84209801b107604d41a4803300060a2400680270e4200ac209801b0fb620ec09a81b500060a24327820b0412056401a804d05720c2c3d988190d5608a40278089090a01240d2880710121a9437d86a90b1220c403d88850396044429a812503ae07e43e3844701f5013e41d8135060d003619787b50f6600f40048589001a0114044808d090a023c4188807009e04d40da85f7125a00e40f781ab126e)) (q (ReplayFast.packedGroup 6 0x165c00b40099056002438d87ef105a071404e81d108de1754220862509b212ec4a74011905620dc3f7883b040a20b41448011106e1cc43f7882b107608141da870712fe1c6c3ec8171105a165414482e7011a018c15e801300de129422688bd059614bc29e80a5033e1a4426b82db015e06fc41c401180220b040f080770fd207dc2e1822706f6004c19640119076246441b873110760ed4102873d065e19a40148011004e08bc10d400f801a05c43f7883b076a002c102800303da0a3415488b501e20d5c1b08149028e10941c5800f001a000c41d83b50016081415480f10292051c21288b5068205c43f78007105a0a2400a808d0226018405884d3001615f43f7873112fe001c416883b001a0ed41a082050552205407888b512a6016200ac149028e10941548919012e00ba007c82b0112017c0e38117019e0ac40fb823b073900362c4800b001a20dc2be8c35000620ec102834103da0c746128acd0056294c0038a3f065620b438e850907021ad455088310bce022c5f08a8900322734300895500e2051438a84870036003c001800b1062003441b8acd000e309400a801917c200ac5298a3f065620b438e850907021ad44e68071107608141a081ed063a18040a28a891542255438a808b090e006c466857d051a00741ea835706c2007c15d89b70b160f3200ec7ef0e2e190c3d889270842153c31381010d0a12da007c00f003a120200fc289032606244d187510406033c13c8290803b0de40c887170c861ec41d2401b8afa30d4418883b040a179c1448acd16aa22ec08489a30a26003a00cc0030016003441b857d0b2a024c41d8205051222ec12584130f6201e423385aa802b15f441580931076081414488bb049620ac2ca859700290036418883b001a2a243988007105a2a84005802b0e3a28fc0018acd14a60a6c2c980d911fa006c398829b01b220c40068593000e20b43f787d90016007441881c71076010c00c8022803b016c015882d038e0224398829b01b204dc3f787b11256153c25c81d0803727344aa87150192022c0158a53147e0cac416871d0a120e0435a89cd00e2121c41881c701121cc414d80d9026e164c2d788070fde195428187d90bce20ec5f08b550212006c1a0834b05261c4c61181bb11da215c400877b112a15c41bc8081003a1d9c21f401d986a003a00dcb551062071c41d8043011208142f3828917c2079c00d83790102007461a800f184607b445d85a901822184397806d0e310076418883b077a0066121896e801b003461a808b159a00ac5298007147e0cac416871d0a120e0435a89cb00e2121c41587310caa1f6400585e710762f843f7859700b6004c5aa810900320d041a58c230a02003c4c5801680332b340158a53000e28fc195882d0e3a14241c086b5139601c4415859700262d5408487310fb200343f7805b186a000c005808b090e195441d82050bce0a245f081e701c2005c0078c23107620b441585970026165410282891176092c00a4017905a004c5aa871b0fde01c439885031542165438e8a3f14a6020418887b100f2189c1ac8101002a26dc23787470ba6061200ac71b08261ec431386e10cfd004e09588a2801b001c416800b005620ac010883b040a0d6c00a8023056e19ac2be87310a061f643f7871b0b26004c1a58293001a0c8438985010bbe1d843b380ed087d004e41d8003000e20b4005820510562b340158a53147e0cac38e850907021ad44e5807100420d6c00a8023056e1cc414d8593176e15f4404802716aa042440385970fde19ac611808b090e140c3ec85950bce0a245f0857f03ce247400e87a100260a0c15f81550dfa25941e5801f002e006449a401f80562b3441d8007105a16543ec85030e62000c00588311056008c3f785970afa009c5aa8289040a079c2bf891d06b6005415b866b0b2600743d080130e360b8416f8025005620ec102857f123a2edc38d87ef0afa20c42f3882d17c21894252887d00de029c18f8ba30396264c0e28bbf003d00964a788bd081a00940e5809100961bc42d7818d059a01bc41c85a505da12a2012c82b07da062c228857504020dc200fc0b91165004e415871b139601c4550882d0e3a28fc5298013136e174c00f401d805620ec00582050afe24742be8007105a000c14488010d7a00743b084b103960272011c83b06b615f439887d9040a00ac1de813d05f2003438985010ec21d8c3b386330e3615cc27440218e62036414d401d906e027c2ae882280370a1c2d889350ea1004e040831113c6278426f84e101c21374263811b0c3608042748574801f2edc1418155057e0172005c00b011220ac209811d0f6203dc4a7400d8e621da4389400b8016001c41680031076003c41b83410036221c48e8149028e003445a82a9084a02fc04d8013068200ac3d8828d03da0a240b8865f003a1fec1cf892b0a9e20ac011806f01be071c26040138b1220c2006c5891076003c41b8341001600ac00d87b102922474001828d03da30945b48a53000e28fc195882d0e3a14241448acd01162f844188aa107021ad43228013106220ec00788370682002c15085c3001a071c291859302f5004e61a81410fde189c00e882b139a071c291895500e22a2438a815b0042170c5db892b0046105420587ab00d616842dd80e5109e033400984ad0172) (q (ReplayFast.packedGroup 4 0x20dc3ec873100020224021805f10ba17040e388250cd224740a38919037e06e421281e103ea1fa40fb83890ede18f43bf8009105a1c6c35b887d097202ca004c0170e5e077427282930f7e21f42a286650e4e087c087833b048d000600788370fb200343f78007105a1654001883b0b9e002c102882b0e3600441a582930a0200040078007105a20dc398883b0006002c006882b00220d2c40087d90e261c6c0b887ef005616542e782e7011a0af403784a5089a1adc13e88bd0a5e0b2c3b387650a7a00242068569033e08ca000c0010b12003c003882d106e1cc441d8003001600344158011069620043ec85011316173c149833d068e308c0b88595076a08142f38acd123218ac48b809500320b7404780150b922e8c26c84bf00250066001883b000e002c006800f105600441a3833d076a05c448c8917012a072c102862b105a20dc398834b10021f64280898b0b9e308c01585950bce2b3433487f7004e2d540048533002a2e8c009401786ae0d8411d823711e100060f7882d00020b0403b81f706f610fc29782cb0ae6048c0bc40158b2e2392009cc350caa2f845db808b005620b438e8a53147e0cac28483c7139625541b686b500e2121c08485f10dfa1f4c415883b00a221d44b286e30c320cdc0a982751892225c4598bbf1326) (ReplayFast.packedGroup 1 0x20bc0008005137100060008591106500062c880010b1220c2000c7ef000e20b4001883b001a173c1da800b040a0a240158171001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8048008848000000880000000000000000000044020000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8048008848000000880000000000000000000044020000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8048008848000000880000000000000000000044020000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 77, 86, 90, 175, 179, 207, 210, 215, 219, 231, 234, 243] 0x8048008848000000880000000000000000000044020000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 89 ≠ false
    have hv : Q7.OrbitH7.ext p d 89 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
