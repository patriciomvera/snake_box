import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1c23746689d)) (.fork (leaf 0x1021f42e83d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xb5d64234)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1478de))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xed5d3254)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1a625449883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xd55a3246)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xea1941a825)) (.fork (leaf 0x1d22a453889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xd219431825) (leaf 0x107607262)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1da39471865)) (.fork (leaf 0x19623c45883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xc658523e)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c22844e899) (leaf 0x160eba296))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xfbdf03de)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1422644b889) (leaf 0x146685286))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xe0dba372)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x17a2d44e895)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x15787e))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x111e1c436)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 17 4 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 6 3 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 21 5 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 13 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 27 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1be35c6785f)) (.fork (leaf 0x14622c41803) (leaf 0x13b846))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x11d88a)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x5)) (.fork (leaf 0x13e25c4781f) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xf4de2258)) (leaf 0x1a233c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x10f1ed)) (.fork (leaf 0x117195) (leaf 0x14167b284))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xdc5b124a)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xba16c2684b)) (.fork (leaf 0x1da2b45282d) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x10d613266)) (leaf 0x1aa3144a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d239c718c7)) (.fork (leaf 0x19e27c4788b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xcdd94242)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xba1540e815)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x101dfc260)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xe214427811) (leaf 0xe6dc6250)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1de39c678c7)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x117e2826c)) (leaf 0x1101d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(inc h 12 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 26 5 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 8 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 15 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 29 5 (by decide))⟩,(bitC h 43 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1c237c6b89f)) (.fork (leaf 0x2022043e871) (leaf 0x13a844))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xb9d6c236)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x14227c4b81f) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf0dda256)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x10e1e9)) (.fork (leaf 0x16a2744c895) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xd8daa248)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1622b41882d)) (.fork (leaf 0x1762b4558a3) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x10a60d418)) (leaf 0x1ea3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d239462865)) (.fork (leaf 0x15a2744888d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xc9d8c240)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x15222414809)) (.fork (leaf 0x1c629451883) (leaf 0x14c868))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xfedf63ea)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b22e44c889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe3dc037e)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x2b9))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x114e22442)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 18 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 11 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 25 6 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 22 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 14 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1e639c728e3)) (.fork (leaf 0x15226444809) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xc2d7e23c)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x5d03a)) (.fork (leaf 0x1822844f89d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xf8dea25a)) (leaf 0x19e32c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x143856))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xdedb624c)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023c440871)) (.fork (leaf 0x1822c4568a9) (leaf 0x1558fa))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x10fe18268)) (leaf 0x1be3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1a224447889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xd1d9c244)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14e86c))) (.fork (.fork (leaf 0xd619431823) (leaf 0x103e003fe)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1422744d895) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xe95cb252)) (leaf 0x1da374668cb))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xb1d5c2b6)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x11be3026e)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 27 3 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 16 3 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(prev h 0 4 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(inc h 30 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fa3746689d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xb7d68236)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x2023f47d8f5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xeedd63aa)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f23a473869)) (.fork (leaf 0x1aa2644a893) (leaf 0x141852))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x124818)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x620bc1682b)) (.fork (leaf 0x1722c454889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x10960b414)) (leaf 0x1e635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1da3a472865)) (.fork (leaf 0x15a2744688b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xc7d8830e)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x14620c11803)) (.fork (leaf 0x14227448821) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x12f82e)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1722644a889) (leaf 0x147e88288))) (.fork (.fork (leaf 0xba14426845) (leaf 0xe2dbe37a)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x14227c4e89b)) (.fork (leaf 0x16e2d459893) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1de1bc3582f) (leaf 0x113e2043e)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(inc h 2 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 14 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 23, 119] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x2023846f8a1)) (.fork (leaf 0x18628c41803) (leaf 0x12964b276))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xc0d7a2f2)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x4e01c)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x12d8aa)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14267d284))) (.fork (.fork (leaf 0xb212422809) (leaf 0xdd5b324a)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xba16c2a853)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1548f8))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x10e615266)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x11518f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x10b13d) (leaf 0x122814)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x102dfe3fa)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1161f5)) (.fork (leaf 0x17627c4d88b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xe214426811) (leaf 0xe7dc8250)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c728e3)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0x1ea1d432835) (leaf 0x1378be)) (leaf 0x1be36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 26 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 5 (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 15 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x2022043c841) (leaf 0x125643484))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xbcd722e2)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x2023e470881)) (.fork (leaf 0x17e2844f81f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x12c828)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1da394668ad)) (.fork (leaf 0x1aa2744a815) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x12589a)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622b45582d) (leaf 0x152874))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x1338b6)) (leaf 0x1b23544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ea394628a5)) (.fork (leaf 0x19a2744680d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xcbd9031e)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xda1341680d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xffdf83ee)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17627c4e89b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1288a0)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1762dc59893) (leaf 0x63e))) (.fork (.fork (leaf 0xf21d432855) (leaf 0x1368bc)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 7 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(finish h)⟩⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e6394718a3)) (.fork (leaf 0x13623445883) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xc4581300)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x2102202402803004)) (.fork (leaf 0x1c22844f899) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xfadee25c)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1f63d479873)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x145683286))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xdfdb836e)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1822c456831) (leaf 0x15687c))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x110e1a432)) (leaf 0x3d86c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1a228448889) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x123816)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1422741081d)) (.fork (leaf 0x1111a7) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x105e04262)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17a2844e81d) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xeb5cf252)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x11a804)) (leaf 0x1722dc53837)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x11de34270)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(prev h 5 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 21 3 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 13 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 27 5 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 16 7 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xb6d66234)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x10ea1b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xee5d5254)) (leaf 0x1da374668c5)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13be70280))) (.fork (.fork (leaf 0xa611421803) (leaf 0xd5da4346)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xde19c17827)) (.fork (leaf 0x1722a452889) (leaf 0x150870))) (.fork (.fork (leaf 0xea19431825) (leaf 0x108e0a264)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13065927a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xc758723e)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x11620c05803)) (.fork (leaf 0x1822844e891) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xfcdf225c)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b22644b889) (leaf 0x144858))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xe25bd24e)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x11361f26a)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 1 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 17 6 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 6 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1fe37c6789f)) (.fork (leaf 0x14624c41803) (leaf 0x128649276))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xbfd782ee)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xf5de4258)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ae2644b893) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xdcdb224a)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x10de14266)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1de3a4738a7)) (.fork (leaf 0x10d18f) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0xced96242)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xea1541a815)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x1025fd3f8)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x17627c4d893) (leaf 0x14c691520))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe75c7250)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1b235c6a8d3)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x118e2a26c)) (leaf 0x1f63746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 4 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 12 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 26 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 15 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 29 7 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x2022043c871) (leaf 0x124e42274))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xbbd702de)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x2023fc60881)) (.fork (leaf 0x14227c4781f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xf1ddc256)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xca15424845) (leaf 0xd9dac248)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1762b45582b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x10ae0e41a)) (leaf 0x1ea3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x19a2b44888d) (leaf 0x133e604be))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xcad8e240)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1c629c51883) (leaf 0x1646c1580))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xff5f73ec)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13e2744d893) (leaf 0x14968b514))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xe45c1380)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1e62d459893) (leaf 0x2bd))) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x115623444)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 18 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 11 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 14 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ce394718a3)) (.fork (leaf 0x1922a444809) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xc357f2fc)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x7506a)) (.fork (leaf 0x14227c4e821) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x12e82c)) (leaf 0x1be33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1ae27c4b817) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xdf5b736c)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023f44087d)) (.fork (leaf 0x1622b454831) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x110619430)) (leaf 0x3d86f0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1a224446889) (leaf 0x1408d0))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0xd259d338)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ce2dc53827) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1318b2)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2023e4748d9)) (.fork (leaf 0x13a26c4a81d) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xea5cd252)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xb2d5e2ba)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x138840)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(prev h 27 4 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 16 5 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 0 6 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x2022043f871) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xb8d6a236)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x14227c4b88f) (leaf 0x148860))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12b8a6)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1d239c54869)) (.fork (leaf 0x1aa2744a893) (leaf 0x13d673282))) (.fork (.fork (leaf 0xca13422843) (leaf 0xd7da8248)) (leaf 0x1161bf))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1d22e454889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x109e0c416)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ea3a472865)) (.fork (leaf 0x19a2b44688b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x120810)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x12222408809)) (.fork (leaf 0x1c22844e821) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xfe5f525e)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1722844c889) (leaf 0x148689510))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xe35bf37c)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762d4598a3) (leaf 0x2b5))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x114621440)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 11 3 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 22 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 14 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2023846c8a1)) (.fork (leaf 0x15224444809) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x11e80c)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x5702e)) (.fork (leaf 0x14227c4e899) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xf7de825a)) (leaf 0x1be33c658c7)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x2023c4778d1)) (.fork (leaf 0x16e27c4b893) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xd214424809) (leaf 0x12681c)) (leaf 0x19a31461845))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xda1ac32863)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x134838)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x14224447889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xd0d9a244)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1171a5) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1035ff3fc)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x112a23)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x129822)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xb0d5a2b2)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0x1021e42c839) (leaf 0x11ae2e26e)) (leaf 0x1f636c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [101, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 0 2 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(up h 60 [64, 44, 28] (by decide)),(inc h 30 4 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x20220438841) (leaf 0x126645274))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xbdd742e6)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x2023c460881)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf3de0258)) (leaf 0x1be344678c7)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da3345686d)) (.fork (leaf 0x10e195) (leaf 0x1428d4))) (.fork (.fork (leaf 0x102145) (leaf 0xdbdb024a)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xda19426845)) (.fork (leaf 0x1da2b45582d) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x10ce12266)) (leaf 0x1ea35462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ea39452865)) (.fork (leaf 0x19e2444788b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x121892)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xde13c1780f)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x130830)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1762744d893) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe65c5250)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1da394668c5)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x11762726c)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 19 3 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(inc h 12 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e639c718a3)) (.fork (leaf 0x13623c45883) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x11f80e)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2402803004003004)) (.fork (leaf 0x1c22844f891) (leaf 0x14b866))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xfb5ef3dc)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1f63cc71873)) (.fork (leaf 0x111197) (leaf 0x145e84286))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xe05b9370)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1da3345688d)) (.fork (leaf 0x1622b448831) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x11161b434)) (leaf 0x3786c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d239c728a9)) (.fork (leaf 0x340580a012223846010) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xd45a1246)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x7a0d416825)) (.fork (leaf 0x1622a453889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xea1a432863) (leaf 0x106605262)) (leaf 0x1e635469853)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x101153) (leaf 0x12a8a4)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xb4d62234)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0x1f61ec3583b) (leaf 0x11ee36270)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 21 4 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 13 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 27 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(pinD h 17 1 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 1 3 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(up h 61 [53, 29, 125] (by decide)),(inc h 31 5 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x139842))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xb6565234)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xba15422815) (leaf 0xeddd4254)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e23a473869)) (.fork (leaf 0x16626c49883) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd5da4246)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622a452889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xea19431845) (leaf 0x1328b4)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ca38c62865)) (.fork (leaf 0x19626c45883) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xc6d8623e)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1422744c821) (leaf 0x160eba572))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xfc5f13e0)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1722644b889) (leaf 0x146685508))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12789e)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba3544e895)) (.fork (leaf 0x10e1b1) (leaf 0x1578fe))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x13583a)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 1 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(inc h 17 5 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 6 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 21 6 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1be35c4f85f)) (.fork (leaf 0x18622c41803) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xbf57723a)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x85)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xf55e3258)) (leaf 0x1de37c688cf)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1181ed)) (.fork (leaf 0x16e2644b893) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x101147) (leaf 0xdc5b1360)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xbe16c2784b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x10d613424)) (leaf 0x1ea3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1d239c718a7)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xce595242)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x13a2540e815)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1025fd260)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1762744d81b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe6dc638a)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1a233c668cb)) (leaf 0x1e62dc59833)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x11862926c)) (leaf 0x1be3746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(prev h 12 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(prev h 26 5 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 8 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 15 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 29 6 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1c237c6789f)) (.fork (leaf 0x2022043e841) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xba56d236)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17e2844f88f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xf15db256)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1101e9)) (.fork (leaf 0x1aa2744c895) (leaf 0x13e675282))) (.fork (.fork (leaf 0xca13424845) (leaf 0xd95ab248)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x720dc1a833)) (.fork (leaf 0x1762b45588b) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x10ae0e264)) (leaf 0x1b235462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d239452865)) (.fork (leaf 0x19a2744888d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xca58d240)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x19222424809)) (.fork (leaf 0x15629c51883) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xff5f725e)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14968b288))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xe45c124e)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1e62d4598a3) (leaf 0x2bb))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x11562326a)) (leaf 0x1f23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 18 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 11 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 22 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 14 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ce394718c3)) (.fork (leaf 0x19226444809) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xc357f23c)) (leaf 0x17a2ec598ab))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x6a054)) (.fork (leaf 0x1c22844f89d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xf95eb25a)) (leaf 0x1de37c678cb)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x144681286))) (.fork (.fork (leaf 0xb613425843) (leaf 0xdf5b724c)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023e440879)) (.fork (leaf 0x1e22c4568a9) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x110619268)) (leaf 0x1be35c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x14224446889) (leaf 0x140850))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xd1d9c336)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x131832)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1ba2844e89b) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe9dcc252)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xb255d2b8)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x11c63126e)) (leaf 0x1c23746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [101, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 27 4 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 16 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 0 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba3344e85d)) (.fork (leaf 0x2022043f879) (leaf 0x12263d272))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xb8569236)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12b826)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1d239c64869)) (.fork (leaf 0x16a2744a893) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x124898)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1d22c454889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x109e0c264)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x19a2744688b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xc8589310)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x18620c21803)) (.fork (leaf 0x1822844e821) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x12f8ae)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b22644a889) (leaf 0x148689288))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xe35bf24e)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x2b3))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x11462126a)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 2 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x2023846e8d9)) (.fork (leaf 0x13224444809) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xc157b2f4)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x5602c)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xf75e725a)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xb214424809) (leaf 0xdd5b3364)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x20238440861)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x10e615428)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x12223c46889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x122894)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x4207c0e81b)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x168eca592))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1035ff260)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1181f5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe7dc838e)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea3cc728e3)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0x1021e434839) (leaf 0x11a62d26e)) (leaf 0x1b634c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 26 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 60 [64, 52, 28] (by decide)),(inc h 30 3 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be36c6789f)) (.fork (leaf 0x20220438861) (leaf 0x125e44274))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xbd5732e4)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x2023c470881)) (.fork (leaf 0x1be2844f81f) (leaf 0x1498e2))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12c8a8)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x142854))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xdb5af24a)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x20230440841)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1528f4))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x10c611266)) (leaf 0x1ba3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ea39462865)) (.fork (leaf 0x19a2b44680d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x121812)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1005f93f0)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1458da))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe5dc4250)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ba354668c5)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x116e2626c)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 12 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 15 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e639c718c3)) (.fork (leaf 0x15623445883) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xc4d82302)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x610a212422843084)) (.fork (leaf 0x1822844f891) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xfb5ef25c)) (leaf 0x1de33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f63cc718d3)) (.fork (leaf 0x110197) (leaf 0x145683504))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xe05b924c)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e22c456891) (leaf 0x1568fc))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x11161b268)) (leaf 0x3d86f0d81ae3484b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d239c728c9)) (.fork (leaf 0x1a22c448889) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x123896)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x14227c1081f)) (.fork (leaf 0x15229c52889) (leaf 0x14f86e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x105e04406)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1ba2744a81d) (leaf 0x15069928c))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x12a824)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xb4561234)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0x1f61ec3585b) (leaf 0x11e635270)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(prev h 5 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 21 4 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 13 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 27 6 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 1 2 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 61 [53, 45, 125] (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021fc3785f) (leaf 0x12163b272))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x11b806)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x110a1f)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xee5d53a8)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13a2644a893) (leaf 0x13be704de))) (.fork (.fork (leaf 0xc611421803) (leaf 0xd65a5348)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0xee19c1b827)) (.fork (leaf 0x1d22a452889) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x10960b264)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1da3a4728a5)) (.fork (leaf 0x13a2444688b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xc758730c)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x12620c09803)) (.fork (leaf 0x1c22844e891) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xfcdf23e2)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1422644a889) (leaf 0x1448d8))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xe2dbe24e)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be35c4f897)) (.fork (leaf 0x16e2d4598a3) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x113e2026a)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 17 6 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 21 7 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x116a2b)) (.fork (leaf 0x18624c41803) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xc05792f0)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x87)) (.fork (leaf 0x17e27c4781f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x12d82a)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x16e27c4c897) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xa212422809) (leaf 0xdcdb2362)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x154878))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x10de14426)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1de39c71867)) (.fork (leaf 0x11218f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x10213d) (leaf 0xcf597242)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x102dfe260)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x10f1f5)) (.fork (leaf 0x1b627c4d893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe75c738c)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ea3cc6a8d3)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x13783e)) (leaf 0x1f637c6d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(prev h 26 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 15 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x2022043c861) (leaf 0x125643274))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xbc5712e0)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x2023f470881)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xf25dd256)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13f677282))) (.fork (.fork (leaf 0xca15426845) (leaf 0x12581a)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1da2c4568ab) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x133836)) (leaf 0x1ea3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ea3b472865)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13466127c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xcb58f240)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x13a2340e80d)) (.fork (leaf 0x1c62ac51883) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xffdf825e)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x13e2744d88b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x128820)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1762dc598a3) (leaf 0x2bf))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x13683c)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 18 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 7 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e6394718c3)) (.fork (leaf 0x11e23445883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xc3d802fe)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x79072)) (.fork (leaf 0x1822844f899) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x12e8ac)) (leaf 0x1be33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x144e82502))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xdfdb824c)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822c456891) (leaf 0x185703604))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x110e1a268)) (leaf 0x3d86f0d81ae3184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16228448889) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xd2d9e33a)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xf616c1d81b)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x105603262)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xeadce252)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xb355f2bc)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x1388c0)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 27 5 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 16 6 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 0 7 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x2022043f841) (leaf 0x12363f272))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xb956b236)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x2023fc778bf)) (.fork (leaf 0x17e2844f897) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf05d9256)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13de74282))) (.fork (.fork (leaf 0xca15422843) (leaf 0xd85a9248)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x151872))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10a60d264)) (leaf 0x1ea3746c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d2394628a5)) (.fork (leaf 0x19a2344580d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x120890)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1322240c809)) (.fork (leaf 0x14e29451883) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xfedf625e)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b22844c889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xe3dc024e)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1da394568a5)) (.fork (leaf 0x1762d459893) (leaf 0x2b7))) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x114e2226a)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 18 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 11 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 25 6 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 22 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 14 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19224444809) (leaf 0x13c848))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x11e88c)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x5b036)) (.fork (leaf 0x14227c4e891) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xf85e925a)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xd216424809) (leaf 0x12689c)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xf61cc35863)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15587a))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x1348b8)) (leaf 0x1be3646b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16224447889) (leaf 0x13866927e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xd159b244)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xd619431843) (leaf 0x103e00260)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14685c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1298a2)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xb155b2b4)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11b62f26e)) (leaf 0x1f636c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 30 5 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1be35c6789f)) (.fork (leaf 0x12622c41803) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x11d80a)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x20238460881)) (.fork (leaf 0x17e27c4b88f) (leaf 0x159eac292))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xf45e1258)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x115195) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x10c145) (leaf 0xdbdb035e)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xea1942a845)) (.fork (leaf 0x1da2c4568a5) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x10ce12422)) (leaf 0x1ea35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1de3a4738e3)) (.fork (leaf 0x19e27c4888f) (leaf 0x13f84e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xcd593242)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x7a0d40e815)) (.fork (leaf 0x16a2b4528a3) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1308b0)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1762744d88b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe65c5388)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1be35c678c7)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x11762744c)) (leaf 0x3b03e0700d91a83204c058))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 19 4 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(prev h 12 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 8 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 15 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(prev h 29 4 (by decide))⟩,(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e639c71863)) (.fork (leaf 0x15623c45883) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x11f88e)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x640a813024043084)) (.fork (leaf 0x1822844e899) (leaf 0x1606b9296))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xfbdf025c)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13225c4a889) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xe0dba24c)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1e22c456831) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x111e1c268)) (leaf 0x3d86f0d81ae34863056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1d239c72869)) (.fork (leaf 0x12e25449883) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x10ca17) (leaf 0xd4da2246)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x15a29416825)) (.fork (leaf 0x1722a453889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xd219431845) (leaf 0x106e06262)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14785e))) (.fork (.fork (leaf 0xb215429845) (leaf 0xecdd2254)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0xb5563234)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x102a03) (leaf 0x11f637270)) (leaf 0x1c23746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 21 5 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 13 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 27 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 17 3 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(inc h 1 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d7c5474f9b9ebe2a327cccf6b14e13d967b28a609f2f3d9452f4f679ece294a7adcf6714a13dbe5218f6f1eb628d27cacf6f14613e4e491856a9f23249c25c4f8f9246126a7c6c92708c53e2e49282a09f131b1c4344f87868e0cd27c2c53b0a7a250a7c1c6b110f61b7a7c0cc031e7630127bfc7690ed6250a7bec7e506a60ce27bdc1ad12593de65348a6b1d0f126404289329eaf2bb479c8aee9ea32c2c5868f53925a05342ba892e9ec32bec4bf8afc9ebb2c9c5948f5982f624b27aacb191e822c6a7b1c4e3018624c27b9cad915ae2ab44bc8aae9eef03e45614f759eea2b4c5618f691eea3db47af8ad31eee2a0c5498aa51eea3d7c7b58ad31eee2b5455d8abd155a2abc5508a911ee62a027b4ca9712ea2a627bbcac314f225a453d4f759eea3ddc7af8a951eda2a1c7b48a771eca299c7b18f551eb23d747b08f531ea2375c6ea89f69ea33d445024f539ea6284a7b0cf6114393d767ae8a2a9eb33d6451d4f559eaa292a7b1cf6314b13dde7af8f6d1ed63d947b38aa915562a5c54c8a9315062a1453c8a7314c2294c7bb8f5b1eae28cc51a8a2f14463a1c5104f779486040c51e4f759ebe3db47b58abf15822ab45578f71154a2a4c5428f7394e229a44b18a6a9ee32abc5568a9712e22a627b7cf6f143e3cd45104f6f9eae288a7afca891e7e2a2a7b6cf6b1ed229d27b5cf6b1eda3d7c7ad8f57148a291c51f8a33146a28bc5118e8514413db67b38a549ed73d945314f699ed23d9c7b18a569ed33d945324f67949a3cf45274f6594b63cdc52e4f639eaa3d7c5244f559eb23d5451c4f599eba3d645144f5d9ec23d7450d4f619ec23d8c6ea8dd313e93d8e7a88a029ec33d4c5084f5f9eaa3d6c51b4f559eb23d545134f599eba3d6450c4f5d9eba3d7c6e98dd113e53d7e7a88a009ebb3d4c5074f5b9eaa3d5c5124f559eb23d5450b4f599eb23d6c6e88dcf13e13d6e7a889fe9eb33d4c5064f579eaa28547ab8f591b9a372c4f64f599ea227ea7abcf5314113d567aa8f571b9e37344f74f579ea227f27aaca0b1ea724945034f51924227e27a7c009136e002a7a6c009136a002a7a5c0091366002a7a4c0091362002a7a3c0091356002a7a2c0091336002a7a1c00512a6001a7a0c00512a2001a79fc005129e001a79ec005129a001a79dc0011296000a79cc0011292000a79bc001128e000a79ac001128a000a799c927124624fa798c925124224f2797c923124e24ea796c921124a24e2795c00b123e0022794c00b123a0022793c00b12360022792c00b12320022791c00b122e0022790c00b122a002278fc91100153c76487800a9e3724340054f199212002a78bc8f700153c5647a800a9e2723cc0054f1191e2002a787c8ef00153c36458800a9e1722bc0054f09915a002a783c8ab00153c16416800a9e0720ac0054f019052002a77fc6dd000d3bf636d80069df71b640034ef98dae001a77bc6d5000d3bd636980069de71b440034ef18d9e001a777c6cd000d3bb635180029dd71a840014ee98d3e000a773c69d00053b9634c800a9dc71a5c0054ee18d2a002a76fc69300153b76348800a9db716340034ed98b16001a76bc589000d3b562c380069da716140034ed18b06001a767c581000d3b362bf80069d9715f40034ec98af6001a763c55700053b162aa80029d87154c0014ec18aa2000a75fc54f00053af626880069d77133c0034eb9899a001a75bc4cb000d3ad626480069d67131c0034eb1898a001a757c4c3000d3ab626080069d5712fc0034ea98906000a753c48100053a9623f80029d4711ec0034ea188f2001a74fc477000d3a7623a80069d3711cc0034e9988e2001a74bc46f000d3a5623680069d2711ac0034e918886000a747c44100053a3621f80029d1710f40014e898876000a743c43900053a1621b80029d07001c21a80049d03001c21980049cff001c21880049cfb001c21780049cf7001c21680049cf3001c21580049cef000c21480009ceb000c21380009ce7000c21280009ce3000c21180009cdf000c21080009cdb000c20f80009cd7002420e800a9cd3002420d800a9ccf002420c800a9ccb002420b800a9cc7002420a800a9cc30024209800a9cbf0024208800a9cbb0024207800a9cb70024206800a9cb30024205800a9caf101c0044e55880a0022729c401001139461f680089c9f0fac0044e4d86ce0022725c2af0009392615680049c8f0aac0024e4585520012721c2a70009390615280049c7f0a2c0004e3d8512000271dc287000138e614280009c6f0a040044e3582ba0012719c15b000938c60ac80049c5f055c0024e2d82aa0012715c153000938a60a880049c4f053c0024e25826a0002711c1330001388609880009c3f02740024e1d8136001270dc0990009386604b80049c2f02540024e1581260012709c0910009384604780049c1f01bc0004e0d80da0002705c06b0001382603480009c0f019c0004e0580ca0002701c0630001380603080049bff017c0024dfd80ba00126fdc05b000937e601580009bef00a40004df5804e00026f9c025000137c60028023000d37be0028021000d37b6002801f000d37ae002801d000d37a6002801b000d379e0028019000d379600080170005378e00080150005378600080130005377e000801100053776000800f0005376e000800d0005) (ReplayFast.packedGroup 6 0x136472b898304de09e40d9904f11520b4c2c890bb1d563a947f28f2f0dc21b0c3a487530a1a3f8c84686fb206542ee495892909b2413c411859120e5395e494892b125a42d485b90b9104640fc7f78ff11ea6395c16990bb211a3acc85f905b0d8e4092864c93104de423a863d0a3126d40ae6fa8df7005e24a4018892b125a42dc6f98dfd214242d46ff80351bf23cd48158937217224b485a9035125a24a4402903b126620843638fe104ee42ca862c92d218a260c0d983c7126943168328934a18735446a9888b111a3cca860c533105d41ce3639072a17f225444d883f210942f682f8934a1771fe4859900ca17324b40a581b3078624d285bc671126209bc81750b584ee045a859d03f1fe23d4c81084af022d42c679986af0f5542be4b38110a15b20944a1881b215724dc19990a512661df4854c8cd214f230c4ec88c8a14b0cdc4d48332a1470db449a509b992e32b284ed09d213542466868f471a1d425e6d19096a14324d483c836d126d3ba63618ee910dd41e649a90791bfe00c46fb8dfd005e37d44948df31e6a3cf46fc9071214242444954f1390c22314789858ea06741d4764886ea0f73b3c4395091903e424283ccf351e7a37d46f98df91bee00bc01a8dff1bfa00c483890a120f224b484984b5211e41ec49a5079a0f237d46fc802f20e23cd479e8df31bfa00c440f90a0a0f724b48498929206224ac846851720bd41e649a802f12523cd479e8df51be637e46fb8dff1bfa00c483890a1125624b425a909b20be09bc83c50859252423429985312106421282dd05920b641ec43590751e654286496892b1252044480a896704e609f449789310bb619c449a90a12066240c1fa865d0cbe13742c885db20823f9445f5033925e176c84e50a1925a24ac4948273126219c413e8967125e176c80a90a11206197c2c8904120654286496827d12ce405484d509f92621384480865ca13b24bc800881513be181c19983371d9a1e244d487b91fb224ca84dd03321331e043c48332a097412c6d65097a09636aa842d081210941ae8358932a12b21e443b8942a1271a1c13a8930a1230fe483c4efd9df23bf4387508f9262090c4ca901ea11b24a433884d90a05422e7778ef10e1d42262b88868a10f1ce43938712a10b24a433884d92106140c75985310a663ccc4a186bd110a21ca841c8ff0d0a244a840c943110e21c283fc6bd10d141f649585a71da2169283ad075125541ee35e8ef910d541be75b906e9da73b5c76985a2a0df41bc7994ec99d9224aa822c92f208a177c8005079896a417c498867109b21a1c827859120824172815d02b125141de26a8484a0eb3b6476a85a2a077202c3fc8334a05740ac821903b206941ce82087b4a0e304246ff8df71be624d4496903f1fde26147a983c9201d41be8348efb0e1d41b63dd8ef31d6e3cca835c30d133e0c3a834ceb72051419e7998fe30dc21a9c38a5065925a0f1c7f750639aa20e546a950619b320f9c6cd505f925a40fc7f783c91ea60f0c810878720bb1b1c3da505b8e3e1cbc38950598e22278c38750578fae250a825cda71e9636a2819c92f20661eec779904aa06f40dc4945045925e41048224ec99d923b2c2d1505587f224d2829c5e70bca3cba828cfe5117d41063c39040a09f196c4ec8660a09b1d6444a8712a097411c80086071d9a412675e8f32a08f17842ef8f2ea06b40d449450458c021ed42f085df0d823cba821c9290ce21364280502b8ff240aa805cebf0b4940de81890370ce2402a820c7851e5d40fe0db892ca07b180c497503b926219ec0ee8240a0731d5c3ac8942a06f24c44948243022219ec81ac501139213fa7c5c6cb1f1540ce36087b4a063202c3fc8336a05f24c433d8ff6a027404c4974ec1926e1edc78289430f6a3c443c288c71d823cba816cebb1fc63ccc77b870ea0572014405893305da0cd2814cef71e65409e77f8f32a01b1b1c80650258e96278c3a45007925219c48035023848624c27e7cfcf126540867f28f88a03f08fc498501d925e176c300501b8f163cba80cc5db126d405e7a583eea02b023425b892ea027176c8005011849224c2807c3731f114036402880b12663f8419a500ba00e24a4088833709b2202c28050098dc21aa4388500792521fe42708500a00b3ccc7f186bb0ea1400e496814b07863dea779c7b51de61eea800c601125d3ffe79c85d30abe15627fec92f028a08527fdc5731e5d3fe62d885b71fb13fde0e782489feb1b143da4ff38ee21ed27f8c8a91fdf06c44964fed8c4e3f8a7f5c74d13c21d427f4c8db11be0c227f3c929010209440764fe5907620f47974fe38eb61d547994fe185e21ed27efc4550eb61c527eec50512513f6e406881712853f663e28fd89f9f3f3c3d38fd98f923cca7ebc50912513f5608d811d1e613f4e3b787731e5d3f464978215130e084a7e7c9330f4a3bdc3d34fcd9f923f2e17782eb1e593f2615a8f869f8f0b6416d8f309f8b37246ec4f819f02303a7e1cf8118193f067c08c0a9f7f3e046044fbd9f02301a7aacf5516493eee7aa8b229f733d545904fb79eaa2c7a7dacf5516393d467a88b169f673d4458a4fb19ea22c4a7d7cf5116213eb67a88b0e9eaf3d5c57c4fab9eae2bda7d4cf5715e93e9e7ab8af29f4b3d5c5784fa39eea2ba27d0cf5f15253e7e7af8a909f3b)) (q (ReplayFast.packedGroup 6 0x37f483890a1022941c6815893507f237cc6fb8dff005e24a4018892b20e224c433884d92056240c837892f21b2208c01a8f35125a24d486286c7205e409485690930a3e42f2856c6c7204a24a449884d90ce2413c32e859120a641cc37090d30df61d4a83dd07b10d141be49886810bb61972838cf351bea37cc6fe802f125200c4495902b20e224b449a83f520dd40b63388658a0ab1f6c3ea8f32a1b340ac018892b005e24a486c867120aa24c286cd0d9205a40ac01789291bfe00c46fb8df3006a42b483a8ec9217224d481786c710d542b6497909d20aa24c2840c6ad20ff0f94184502f925a3fc41e49045930606ca816c02f125200cc8158031125637fc01a8f3d1bee37cc79a902d0ce24154498502d904624ac8169044a13b136448186810bb6415432e4ffb8c42250a816c92d104624a485c9055126213648628903205a42342968f3320ce1af4829865d2126144c7f89024a05b24a449884d9125a2004404902d20a6197432c90930cfe1a142c8903f1fe23cbc7a990e71e6614b42438fd6a1cf1af44358ee7910222144a1502d9252136473b9067125214b44118fd71d5641ca86ccf351bea37cc79e80351bfa00cc018802f125240ac838892d022e24ac85a900d04fa24bc49886711206176c32e865f09ba164486c836520823cbc81686e10d823b9c2558fe30e2941be08b90b5201a09f449789310ce2176c481865d0cbe13742c88fe521cb410445f502ba056428c49b502ba14640aa81bcfe30e253ba65b18b78a16f2eb410f8baea0db14b47998fe30d7a1c5c77c8872a05737d46f98dfd214240ac08a8031125637fc01a802f1e7a37dc6fc8f3520da227485b893507560dcc4548ee9125e40dc2b8886910e21b0c76d90e4a06f37e46fb8031125641b485b8f351bea37cc79e802f006a37fc850902b1bfa0454774892f125a24d444e83ab078e22a41b9903720de3aac75290e71e663f8c4df86bd1ff61d3a837cdf31bf240ac6fa8dfd214241bc08a50379e6a37d46f98df91bee3cf401780351bfe00c4850902b1bfa04548368ee9125a24ac81b9093125e24a48189043126240d433d82410bc64272774c92d125624a48188ee9205e143c837502f925240c44968ee90a5a225444d90b7126a22741b983ab11520f142988533205e24b435e907f10e63d4c442903f128609bc4129083126140be799902f210209bc49890ad126224a48189035126a22741d583c5216e22a41b9889b112a42fc8418ecf128621cc85586c320a6427a840d03f1ea642044129083211d3ba6846893104de423a836cdff006237dc6fe8df51be600bc494803521423cd46fc8033205641b4774892f022a12cc8774ed390361fc2877c92d125643bc7648ed321da40f484990e2a1df19c433d893104e6090a876c92f0ae23b4c83a86050bc24382875c92f0ae21802774c115125224ac81790b920ea41f47649031206a24b482c8ee920de3a947978591126209bc847506fa132207c82e506d9bea37cc6fe90a1205604546fc802f125200cc018892b006a3cf46fb906d125e41bc338867b1262090412185e30d124272874c57321c142764978df51be637f4850902b022a3cf46fc8f3509664272837c929206240d483790990966207c3dd506d925240c4817906d2069422e3578f32a0db41bc84c906d138e3aac84587bea0db207c83650c98f0a1b1475ac7bf138e1ee2815d02b1d69422e8458f329dd33ba445490d09d6b428c49b4ee78d4e3b9c79984ab0f693ae64948eb91d6a13fa86ec241126140ae815892f006224ac6fb8df9125a437444e90b7126a0eac1e490c90ae2403a864c92d006224ac86e89351bf237dc44e83ab079242dc815892f1e7a3cd486450e5a08e43944e28604a1cf129c2568f331fc61af43a98ffb90d21b847fd505b873a2502864c3730d8e403c41088730ae6432483950dda05637fc0188df71bfa37d46f9802f006a42844968f3d1e6a4374498905b2019439649785710c0218242568edb21c1434e8698928a1c724b481f89851fdd43867f290df90da2784438505b926224ac494905b0cf6042c121505b925e12cc496905b1d923b4c81e86052126178c80f505b90464112769ced31255411649784b3125642f43449045205a4104805cec3201540b64978ef30f761ed479986c11d7a411c303500d84e6045a86ed02b125e176c6ff8df71be6437434084b30c023d4c085903ea1bb40ac49785db005e24a4018892b0ce224b485080331bfa00d479e8df91be637d479a811704fa09cc84f893506ca436486e83c30792403481686c720de1efc753905aa05b00bc494892d1bfa37cc8508df5022e09f4815892f0bb600c4495867104e6427c1b28935006600d479e8df71bf23cd481683c321a140b649486c7201a140427f902d09ba416c3df50dd9bee37e486850db8ae6408286cc92f12563b247698608a1af164486ac5610ab1416e810857320814036363903b201a1e24258905b0f7d43468688934a1a7143428e8502a1831d9c86050d1935a0eaa867c7d3128543367f2886ca19736147a48d86a0b7431c7f28872a17723fc489502f8ce219ec81789311caf265c12050b786d224d2864d0410f7e431e7589026a05742840188033005e37f46ff80351bee37e46f98df51e6a40ac863892d219224a4495892d216a42dc85c88231e7a) (q (ReplayFast.packedGroup 6 0x24ba8f2c605125d478e303892ea3c3180c49751df9e8a1a6a8eec5ad1255476e1848932a3b33cec35251d79e9222ca8eacf4b11f1474e7a186dea3a33d3420151cf81da24a28e6c5011251472e27f8928a393140c49451c78cba24c28e2c6591261470e79f84d2a3831ea44994f91a02a3e428dfcf53124e15da8decf3d08f946ee7a3882ea3730c1c49951b7861624ca8dac30d126546ce1888932a3630c3c49951af9e82163a8d6cf3700e146ae0788928a35303a449451a781d624a28d2c0ef1251468e79a802ca34306cc496519f9e82057a8cecf490799466e0d7892ca33306844955197832e24aa8cac19d1255464e0cf892aa3230eac49a518f9e7215628c6cf450505462e2d4892aa313168c49551878b5624aa8c2c5a51255460e7a6890aa303230c49b517f918e24da8bec8bf126d45ee32f8930a2f3232449b5177918a24da8bac8c1126d45ce1228930a2e3091c498516d9e6e12128b7c66112613da632d8930a25f195c4984f659e9e10228a5c04308b624aa7d4cfa922962b8456c8ad71eca452c5708f7315ae2b64571853515862b1c559912f152e3d8c54c4f65824624a28a5d14b1eca2b0c7b4916f229645b48978ab515363e6c88b8f791f2e3d6c8958f95145a255c517516fa29624a45578ab322da44ba7b4caad15663da4897516d952e02a454c516b839e45a6138824aa2cf331482a8cc6a2cb24c4338902aa2c706644955161857a0b0c796515f926e176c87b515d817e02ec796515b8d8e3fca8acc92d02ea051c7bd51579252115c8465155925a05140dd903ea2a7240c4808332a2a309dc028810ca29f0dc4796512ba25629027b2cf65159541868308d9ea29b41846ce514b9eca2b327bccf7914d9445e88b8a7ca29303140ed910ca28f07e44c081fca28b31cc16e8c74a21b3cdc177910ca2872eb430a8baea28333143e58cc6a27f2eb430d8baea27b14a4087513b9f960d2c19d51399e863cc289bcbe91eae2f9a89acbbb177a2eb45d78ba113322e62899cc730eba31d2898c601125d3dbe199896f06793e8e49480e912d6039a7bbc66b0cb13dc614b83089ebf0ddc49a51059fc644147994f6d836a24b27b5c8d5119e250a7bac33913420cca7cfc7c70f86250a7d0c92f096640027abc27d12593d4618e87cb12653d5679a84449c7b389471e8f2c9ec324bc2b8860f0c0944b68968f611eaa3d447d58b091eae3e847cf8f751ed63db47af8ae915ae2bac54b8f711eee2a6454b8ad915ae29a453580cb09e224a27bbca71150a3ddc54b8ad701ea29e27bbca9315022a445538abb1eee2b3a7cfcf9f15423e8c7b98ab69f433e8c7b98fa115762b447ba8aea9ec3447c599512d968e2d148968b351ec22cda896cfab160a3ecc7dd8f67a23e2cc27d5cfab1ece3d94568912d1f422af27b3cae71eca2b2c5618ae515b225ec56b4f65a25a2ae455b8f71225f3e7454e512d9f3a3e7c5514f9d9f3a44b48978f651ece44ac7b7512f9ef229ba896d11714fd44ae51e8f13147d44a65fa8f4517ed449e6178f431861449661e86e7187d448e67f83651a0144866b890b91ae541868308d9b07ae3662830d061126d3e666dc8f4d1b753d766e08f4f1b853e867cf8aa71f42445c7b68a829f3f3e7c7ae8f791f313d7688b8a809ef329a47bc8929010629aa88fcb27223e2c9c7ae89310b2a2ca288fc92b165205c449a511d98421b24611511b925a06fc0258feea2332eb41188baea22f29e480a8a7aa22b2b5c56c91138a92150c799511198da32046418c7318ea319c4d38c5ea21f1ca43908872a21b01e4038510b88921402714c92d035a38a40d851099e7e3cc2883c4510b5944163578718a207200c3fe8942a1fb1d7c87e5101892217ca87fcd51072e354a87ec7631e6543ee87c8629207143e6315862f1fc543de49b88bf13ce231a87ac215125d43ce2d3892a9eb33d642ca8930a1e314bc799503d83a2074c79650ed91ae20c446450ef81820fe419b50ab8d8e1efa85fc507125142f6495816520cf24ac09d81bb033d40ce0e980709e2701644965085815602bc79650e786f60de47964ea78f4a24ca72ac7bf218e1ed2859c211042638ac836c21b1e6141ee04080e8a12715142a38942a0bf21f443c887710f63ccc29f854112853c166a8887f1aa53b967728f05128543160fb895f03f542e61da8934a13b045c7998f431fa937d6499832107b20a641834df98a9615344a14df7891a1402838c5bb0b6e250a850c5b90b7e250a80dc78d203540ae49885910bca196283cd079126e40ac1fa8934a0f324d483c892d214241c48158031125600cc01789291bfa37fc01a8f3d1bd237dc6fc8df31bea3cd46ef83f9126219c426c8903213a24bc85c90c5205e417c44a889b212624a4370883b0d8641ec40587f90e0a0cec3c486a4a0f7423483d906ca127414c32e8659212619fc34285970b36164481f8fef21663cbc7a98e55208642342438ea70a66145c289894321ce421481283f51e263cca82fc929125624b41fc89310ce2427449790b9205e240c26c905f12521364495867110761b0c81990670a5a3f5c75b90c8a0bf414c32e86592126164479790b320864234752851720bd42ce402880b0ff224cc19d86c72166207c7f050619b32366c83088dd126542b630e8617128543667f18f330d4e1c5a850cdf51be6) (ReplayFast.packedGroup 6 0x4b1689789d1238d4b0e2258f54a58305a47965081a10224ca95fc26f04954af62c985911e5d4aee2268f54a57300dc83d50d58b22435295bcf331fc61af43a952b58d564762959c17902ca24ac3358f5922dd4ac6253861123c54a5e0599296a55f21ec43e8f32a55b05e40b2892b1eb240b2743ce8712514aae49581bf007e47aa822c92d208a3fba954c2b501624a428a7c36f229d41ee494825920f54a9e01b80b102c6468a952c13d23254a8e340892ea54319fc33291c6a53f24ac1df8141253b465c4c49162a53706ec0df8f30a53302048ed4f7192660f9c4998fcb068e3dc294bc26f04aa0584125529584ba093c8375293925600fc0df9194a52300e40be91a2a51f13948b6528d86b2201c499528b858a0b1c7965289810224ca943c83710723cba942d0390c2e3f8a941c8370d8247628d5c929235625848d3528180fa473a93fcd2d1a813de668f8cf51ef149f66658cdea41f483c65d527b994232ea93ccca1196949de63c8c8ea24b44946315275989e318a893cc4f18d144a68949126a40b2ecc5e3520d97662f327ded20317393ee65c38b9c9f7f2e1c5d14fa59f4a2de288fd11f16a9484659d8b54a433447c5a7521b96762d3a90ed2171aaa487469f5217a24648746a15123a246485c90d8d20a247448c6975217a42e3de490c8cf6a42f485490b8ce0a42b484c90a8ccca427483c9098cb6a41f483c9088ca2a41f44dc9078c90a26f447489b8c7aa23b449488e8c64a24b44947df8fb91f7a3062892d12518a13efe9058fbf241a2f7a905d20924162f22904d20724122ed2903d203240e2e7a901d203240a2e22901cfa524062dea7d2cfad1f4a2d927d6d11f1f5a2d4288fcfb5223e2cf27bbc179126205940bf8f77125543064008f47218149ce79b80ab00ee079c03850778f0e122c79b85d5095e41da874ce731cde43a286bcf391072179486b52718d1e15b2937c68f094149b64138468a4d7209c24f526991da15e2933c8ed097949964838892a4c7241c3f05261920e12ea92fc9051121497648285c2a0c3241424e4f9984fe09a2890c3ff05393e761ff82669f573eac7ce51179f562b1c88b912115bd3ed67d58fb51f322b22865d0cb20c1489e8659226a447488c913525b9a9e358292ccd4d1ac1495e6a78d5ea4ab35346af52539a4e34ea928cd271a71493e6758f5aa49b330c66c524b99823362924ccc319ad491e6608cd6a48b325c6575243993232b2920cc6f190948fe6388c84a47b31bc643523b98e2321a91ccfa718b53e065e98f80a46f2f547c0523597562efa919cba9177d48c65d58bc0a45f2e045c9512da25a2dc2916d12d16dd3e765638fb49f573eac7ce8a9e9f572a6c55a4fc59b623f127d4cdaf1f893ece6d88db49f7736bc6da522ba4562d627b3d22b16ad44b6915912d16b53ede7db8b3ea45748ac7b38fbb1f663ea47d58b06a4573edc5a152299f6e2d027e2cdb31f89412e6d2904aa0c3365c83052279b2a41828a6cd93229948966c8914ca19735bc86552239ada432a895cd6b225548866b4912a9f2b359c7ca521f9aca3e5290ecd2b2247486c68e4f5b99fa3d6a7cbccfb1f2d424667c90912246341a848d0911a29486e90c921b19e6448c681521ba122344290cccdd242f332490accb32427327c908cc8d241f31dc89bcc61223b44946264fa7983e3e9a7d7cc1d1f5d3ec660d8fb0a24f305c7dc51259f7a44948938c15223a3092893d127186544968928c409f032f947c04fc397c63f0a7e0cbe11f8144a65ee8fbe9f7b48347de912917b644dc5f55129a2522fe2906cbc524172ec4904cb9b240f2e14902cb7724072d847d2cb4d1f5b447c59c4fb595ba445a88fd121223e3ed47d68aff15b63e9288fd11f165544865628f9995362ac27cdca2f1f353d765168f9a9f8b3f147ae8f991b7d3d767ae8dc69f8b3f148908f991b7944867ae8dc4a197432c6c191211af1432e8658d8ca25744ac6c091211aed44ae8658d8a9f2b3e546bf91211ae93e568658d889eb73d6c8918d0a9eb7424468c4f979f2e448c6844f97a122345a7bccf79224634127bcd0911a253e9e7d38f79223a30b27bcd12718753e9e8928c489f5f3ebc7d3911d18553e9e8938c389f5f44946234fb19f623ebc88e8c289f5f449c61b4fb1a24a31127dccfb91f6244746134fb1a24e30d27dcd12518853e067c08fb9226e2fca7dcd12918013f0e7e18fb9226e2fc27dcd12917fd3f067e08fb9226e2fba7dcd12917f93efe7df8fb9226e2fb27dcd12917f53ede7db8fb91f522c0c7d84fb7a23e2cba88bd1171f6e3ebc7d38b00a22f447c5964f9b9f36445c7bc8f971eb63e548955201a29624a28ffcd7b115235f28fec8390ac6174c8c7509d89664054255909ca16742cc49750339e6e022c81951fb9e761bb436186a4a3f33cdc2448484a3ef0d943f18338a3eb3cdc050808b00e147ce22786e50e2d417e06081e504e20fe40c0824aa1ab3ce486a50eda1da24da849c87710f2424c82f50bb9e8e1f744174f4f9e9e42ea6fbc92909ba37da807c369201d420e7a79082a3e33d5c3454ff7926209447fb4f839e863e0a6fdce011bf6045a8f7c9290a06270c7eb51ed926243744c582449e9b0d347a683b707e2100a8f5c92b033625f40ce500ba01624aa857d0af0229413e8278930a3d33cfc04f51e78c12)))) (q (q (ReplayFast.packedGroup 6 0x401a84fd09f1eae3fbaa09c07f2369384e0888e13021950468998c7ca81f0d2c17892f2a81b139c96e540ba1724642878c52d21e13fa614b8fe8a81307d471881f8a80f047c0908940a80b0db449b54039c36385c0f95401807605ac8b15051a0a224da9ffd38f1f694ff67e59304a7f713a42c9846125754fe6400880912854fde9f4939d23b14dae8ff936a9f6f4d745a5892d12562cdc9ab8fb716a62d9a97bd1ff25ed485e9468f5d1f364cc49ae9216a49f4a349274f799eba4a347bc521fa3fe487a891d35d1eba4a347cd93312246351a848d28d212148a69ae9228a2534cc48944fb1a6623ec2904d35d1f3648245e64fafa6623eba91cd33124713d9e9ae8f66a7eb4d747db511f9f364d7488f522ba6ba48aa88ed35d26623e6c88e51259f364d7499891249f7b4d747cd8fbca40f4d747cd9206a4273e6c998935d242544de7cd935d266244dc64752199f364d7490c520ba6ba3e6c90553f39f364d749048bc69f4b4d747cd8fa49f5b4d747cd8fac9f6b4d747cd8fb49f574d747cd8faaa4074d747cd9203174548be916922ea41f4d749988f9b241d488e8ff9222a19747fc8655227a3fe489a895d1ff225548868ff9220a4a73d7492952519eba49427cbd28d1f2d3d6e9468ced1eb54fc67ae8d22a7df3d7469253ed89ba137c79753eb9012460a9f4c6b7053224ca7fbc93104e23fda6ffd1631bfe464a9f3c17302ee3cb29f2c931126a0fe486e80c5018e453a9f1c93122e225dc80853e18302060c79653dfa16e2eea9eec6310c5a3cca9edd1a512aa473a9a0c6c326814f663bc877b1e5d4f5e1e181491ef54dd646b9374a7ab029c08953d39c8a3cc29e8c92b23ba273c87953cfa336263481f529f9256010412c929ea79b2eb41178baea7970acc15b8f2ca79324cc04083e523714f1e49b85db22f94f162ed892ea78712ac3dc51ed926209448f653c192660d2c83553bf95b214d456b53bda55e20c486f53bb87f23f229dcc9310bb624c4837868113a2195a9dbc93102f209bc8b853b58cf246129d9c93104e202948b953b19f364d745a58fa4a75f09648d453ad8dde4eae40a87f0a34f24a48d3895f23494ea60a093a8a68f0f949a353a980820efc0d153a7a28a319c6258c52a74b2d749ab85b9125544b68ff8d4b26d2496c9139221273f412c9129097273d4e7637086e51e5d4e8e4108815214948b69ae922d27462d24999939d22594e8e7b3912ca6674d5c59a4f5d926a0dcc68d535d95f6050c57e4f9b9f364d7449484591eb94cc6998933312654a366788cef251a4e864058928a73f36dc7e2539d9f6e48aa96fd2df12654e6e495803707664e660a09162a72f02cc9825395809241e48d152a583764a929c9c92925724cea9c8c6a70d7247629c7cad902462b5a77acef510e14bae975892ea71b014c9c54eef9dee3bbc3df4ef19df63bc43df538b806e468a970c9290a5e114c9709389938247229c3c5310a66250a970d2e112514e1683c804723454e0e38b871908b242e48b153818d8e21d29bfc93102f2434e139908ea5cf24a4286851d25ce434a9bec03b23454dee72583231e613bd677a8868a6f314e429b8942a6ef09cc49653039fc64c0c79953279fc64c9a9bac83123014c969928718a6e712cc3055371811649ca9b7c3ad12814c3e498826f261d4c2e3da930b0f7e3ac4799536d89661ed29b5cd4b24b64bdc9b4cd5b1aba418c69e8d44a68f02049a3536796ba072c5af53659ea6479a9b1cbad0c3e2eba9b0cb4b2435445e1ef91d09ee7329465c8cce9f573eac7b99116a6bf452c22b91a8a6bb3d748a58f9aa6b7314c633535996ba16d45af4dfda39e37f48d4535796ba070c5af532fa65e24ba9aacfd91d6a1eec35f84a91e654d4e2578f2ea6a31f2425487baa69f34c46a2534d92661adc490829aa6973eec7d4534997062e2a9a3c14103e94d161399022a6872eb43118bae9d9b478c7669130a6831aa48ec533f85820aec796533d83ca079c796533b83b2076c7965339811247a299bc74d13be1d3a76dcecd1db621aa99acc9d19494cce608829918254a36677928d19e14cc660886b718254cbe25587bb1d7a478a996c7bf1d621ed2995cbad0c5a2eba994c55b231d4c5e3069316a64f3ccc88286af264b26f438b5323a02a4c62990c92f0c1e4b2a98fc4611fd54c768c78f2ea63707248ce531984e6043298bc61312854c5665e8cd2a627334c673531189623cba987c179203d4c3602a92a6a6171aec3df8efb0ea54c1e9838fd90f754c267f18f330d761d4a983c4ab25d14c161a58334a6071ac438a530191323f7a97fcd3525fb35246ad52fb86c23dba97ccf511e614bde9119221209648947dd90971f514bd63088f32a5e70ce44d18334a5e32e2c5d052ef8e26276c38a52ed891e45b2975c6110956478a974cfd91e661aec3df4ea19252114c3898e9d1d424b9e4e090bea5cb122c8b652e381660d2c19c50b19db63b3c8f34fcf92663f3c7ec849521614b86229852f217d4b7e7ec8f330d5e470296ec4af22d94b6e494880508ae24a424b867923994b66060827102193a767508e9d23914ac6958892ea5af080c1048f7aa5ab02b40588f2ca5a719ac95e8662a5a322a48c852cf91520f1c3a452cd9d3e4622965c57123cd4b264549190a58f179c95e92bb20a54a167f1861d2509) (ReplayFast.packedGroup 6 0x24d2a9bc20f041a3deaa9ac24f257d54ce494880508ae4732a98c93711b61dc48c0552f857e4bfe1e390d0a487314c6369111247632549218ca9248e32f49278cd324aa528497f92f6aa5b24dc480878122f94d265dd913522864d22a95c3e503e954a61b98934aa4f24c49db896d261d54965ae85bd16bd548e35d87c50f7d5486639876518e9547e85b8bb6aa3b21a44f4886aaa3753f469e8fbf176e2f2c7e08c5318ce31f46498ca51972333ca4194c71a92496c7dc9205225249d493b927924fa34cc6a28d5d2442432c825934b212e453490f927f9aae35647828d2924fd54666a88d53111a53eaa8bd1dd137a461a96fce7d1d024b7a9a8d35125d1545633386731285544e7a18f32aa2301ec079550f83f607dca618e8723994ce603d9338a1670224859550d843a085c4a0550b9ea64c72a84c5d30baa3cbaa83c573231d54163ca916caa0724dc3c4917caa030fa41e9917ea9ff14fc2a290c2a9fb2f64a618bd6a45748ac5a58b52a9f73544a128d52a9f3137c961531da50e4c72a7bc3f505da4c12a7ac24f018205b48b554f387d2235c8da4e3783ea38dc0fb54f1852a0e3aa77c08104b207d4a76c99303e54a8e7ab824b211e073c95154398fea1feca1c8e4523b54e360b7938c9f4724a41aa80411f4553ae49681651ef553a627284e91e5d539e0e081bd12815396246916ca90f1ed44f287b69c3f1fb437383349c37386c70f948723d1538e1fc81790495538665494df9ab6537665e8d4919a65284a224e57926202cc12a89311cae408aa6dc361267e429297ac92f0b964c8497a91e6a57f073c95f54d989b2198a7fac7851fe9535e3c48fc8a9ab336c19b90a5068624cc64d905b24f6495466a94a1288a35246ad922720964d2c84b92252256355c6a28d3129a7520c86ed141199d42164988251210a437282bc7cf20ad534675b8ebb1fad533e7ec8f330d7e1efaa66c34d1281532e49880c126fd48c65d6822b175d46c649991b112ca46ca91ad23524622eb45d78ba5173226645cb54c98fea1ddc3f84eb3a3923acc8e6525384a23ec60ee824aa7df3d8c8e24f5b9eb64fba928cf5b24a13f067e08fb09ecf3d9c5b5522ba4562db29f7d3ef24a5531e9f78d369f4f42446658ce49f5f3ebc9988fa718b953167d78c58a7e33ebc62b5091a1224fc27cbcce91f2d525e0629496a987097449582610cf624a2a60d43f126202d41399022a5db39cc97654bf87f209440598179257d3dc646d8f70a53324cc1f29298a8670fa4a19541984e65062952d2a512554ea612c93a8a71b028c9c653af889624a4226844f275e24aa9a0c6e126814f5e0ba93d6a6eb4dd449b54bda6ea24da840c6a921014a869508930a5071e14941528f8b9e123c947529185724a427f3c92906963f9aa5dc3e911c952260289488a81b1e0ca065425874250929e7d3cf12594b169628930a97317342af8591231d3e3e7438f8ea74b4e945af5211a4524842940d281125152de0448112a96b09c449754b3904220540608338a963236c8bb54af86ea0ddc79654ad8ba245d2a55c0c7066952a62298716a94f235c49b54a583e6050449554a3926e1dc49ba54a199ce3e5aa4fc773095e1eeaa4ec0552345526e129824d128152663b887baa92f031c79654958ee224daa49c0b301e552462b1918ea01b0144806548f86c20cfaa46c0b9017a3cb27b1c0b71ec624a2a45c11312b60452927d24f24a152260518163271551e6a3c91411265521e7088e1503f152166679483a7e2338c848548196ba42845af547f96ba07345af4e1f9c32387c0fc4e1b9c2e386c0fc50b39bde379c4978271216551f64948fdd137242faa3dc5d90bae3cba99ccdef1bda379c8369338a8f333141918cc6a8ef2b640948ad6a8df385ca3754759ed2275c8e25473997a4c4e9898f96a8e331cc3ae8c749ef331cc4d38c74a4fb49f47bc546f9c3607daa36c9310cfa19a48e35199925646644ac9192a8d724c49f380c321a551a61a38932a8cf24c489789cb22f5519609185431251518e2e484b125c94f6e9ed8928a5db3f4c97654619256115c33d9184a8bf391c798537b998a4dec663545d925e2e5c8a1945b97422eda9dac92b08ae4ed2a2cc0c525154ffe4948aaf27fd515e91092ffa7de4bfaa2ac03d037e068a99ccfd5267141b610c906ca57324a41a5892901624ae2a29c931016647b2800c92f0962178480054518efe1e0c797544f975a2ebc89f862512854dbe1d7936ea26b2ef489a8b97174151362248f54a5134d8c9a18f32a0b735446a990ff20b54f765d693dd175d412676691e320921ee2803ce87200e1fd4944544b8142028c7965425873e3cc44459424a867236ca19544999a6356ca23cce71a923e5ca22d3ef1a6950a649581692851510e1e38f7aa88319bc44b9182a87f13bc2768f2ea87b04344b5810ea87740543da54398ff61fd48da5437902a1ed2a1ac933236625848db543392660d5404091b4a05b24c495e902ca85739c4736942b126150c63409130a85f0134857542d8cda125c8e64e8781063a1aa14c92b077650a2a15c66b257a4712a14c04122c5509e09c81f4a84b3cf479954238d8a4762a10c92d2342256c7b6541f826e507612c81f4a83709840fa541992623d5c13b93c5258942ae40a90aaa82f09dc7bd5415a57a45ea803c92908ae)) (q (ReplayFast.packedGroup 6 0x587489451099aa2354c86183a1073e4422b12c87b0d7a21cab11c2770219576e41093189ee73dcca4153dd975a2ebc9ee8223044244e2896cd49225a496c6988d291e0a576ab10d4c71a91587e82d826d1c253e367898f8cac3b57c4902509198e631d4a9090909d373a6c8e6561b911a5092b04cb37125624b45a593572c115046a0895a4ac33319cb065617a676092ab0ad58b216e2edaac2c92b00825612744ce891e5d584e5e79542ac23171433691c6a8f751ec3409466ac1f2d9cad0560d98fa56928fcc4a323f158065db9600ac170b8ca865609a4363ba2b03c1e103c63cb2b02d14b00821c42b01cca519713fde49880a51fed44164029104ac03319c5e58fc118a557feae98d52abfb5284af9cccf2be557eea5095d4a8933204923959f249e32a492a8cbd289157e60fb897d03f157de7748b8cabeb3d6caf9d48326d557c67748fb8abdf15c444690deabdb453484b55eb98aa319aaf4cfb92acd579e65c951b98fa56946525313997a4c4ca8d55e5ab4e3d0c944558b971a562aa24d44925ed578e7a19114a803500449555e18076458aac5cb9728ba2e84ac555df99725212aeecbcb1f81576e6ad9221273d57660978940a417482c89455d7a4a23e5caead255288a4bf697e92f6aba70e7c1d08f30a1a724c406090d2a20b3f8c882529180a2028c94850fba9d23cbc2308f54a1f343e487d55d18072468a8b5c0a504a245aa947cf2f095e4a3a8a2d1451895573e1a891d0ab9b49d493b55cb8d52508aa56c93711b652b2ae4cfd5215d407e1b68936a96b24c4ab985cb296a407a921ccb12282490aae3c0891e61571613880c1203d570e228852f23dd5706137892eab7f0d2c96d5351903e4d42adec6bf1d6956ee2b291dcab7343c48f753c38f924f0aadbc5d92b5d56d65e195669d373a6c7ee55b386ba0d0c19b55b19d7a3f8aad7c4b129c956b6a61824f22dd490e9239243249e4952ad4c0cf2b514ede49881cf276d4d2e865914d269556ae70e8f30ab5303348b1524398be31548888c672b3e50446549242a333530c3389198ab4f2eb4abb8bae9f2b4abc43990df0d7a15c47995243997a56946698ca5248548762b890dea20b4bbc22991049f373cfc7995331a8fa42fc22c9162ab2b41e4aca528d88a63a548e54f5d910622244a1535d8e9e26fc3a9521788c24b0a848c7611e6555463639550a697412c84b934aaaa3207c2599486a4ff34f46a2927ea48732e4a508ccf288a520c6a48d311ab635149138d57209644ac9a59225a44a425aac1d5831b42490a9b5cda126d5546e6d095832a3553566d094d4aaeb560caba955121213e06ac18da11f0144b66d0912ca76355d4aa893b0a5ef368497b54fdaaea5544ac194fd242d47feac195752aa253f48ff935d1eba4a349988f9b243a3e52891d5832aea5544a7e9122a4ef560c93b5209aaa255d49045245ab06491284dd5832135447eaa8911ea24b5544aba91249f7b5544aba8fbca40f5544aba9206a427560caba955129fa484a90cd5512431482eaa8957524154fceaa8957527e53e96aa895751f493eb6aa88fac9f5755447d54ee9aaea3ba2901d5752aa2480a917d575245d48b6aba922d17022e52907d5832aea5544a7e920ea097368482550979b42425aad2d5831925568eaba8b7eab4355d45be559fab063252acec257037a464aacdc80508b24732acccfe3266d565e40f84610e913fb63638872a1f743ec7f69038ab2b01148d15593866a25cc19e559186c20304199558f807654ea89bd15d06654476aba95832aa2447493b8f79226d4e7e6d09227273d4a5e99e9296ab1b42dc5cb5199925604ec8cc8e3303f5562e5dc8b831f71562646b80811265561e1138940a41b48347e05585877e458aa95c1412a553de67bc8c5eab073224ac18c890eea322aac1c93305e2322aac0cba7226955fe7ab8235238d55f61e983e922ed55ee7ee89bb1fad55e67b18361214955de117822b1e6155d65b9957316e94f7e4978b99174a4f7aab9c1df126217740eb892eaae302cc1a78334aadf41b48a35547900a551aab6d41b209d515e6699456aad751146a455698dda1bbc79752c182de4b02ab3d205225155965c190b71716516aab1c33b134a0ce2a93c1d713b224c41fe9526aac324c41fc9526aabf0d840538336aabb0d84053833aaab75544561938f1f5955661b68934a8a33cbca2891d8aaaf3ad47c887b8aaab1ee480a810ca8d31e243c0877128d20ceaaa9c37122b94ffe3fc880b067943d683690f49f6b55447da93feaaa32a5c7b18a98aa3f2e345d0951eaa9f4fc46355457a942515aaa6c34b014e0ce2aa5c14129dd55262e685cf1e5d4efe09f81f69f6b3ed47d593bf1585551e2258716aa8b0eec8c84fc386b60d1419b54cd868653328d5c929023a46aa90acfc1176e2f2a8d7c617235d48067a9886aa7071c5c9c19200aa7f54fc8be53e3839e4f8a70cd1db1c3246ca848d4fd21224d749988f9b242a33927e0d4fd1f813e06a7e9235174e3e045dd9239179e49047e1909b27e2491c635924f1902495464a94e125ed44a6a7e9128aa8753f47e15237a9fa48daaa0d4fd1f014476a7e911ca24b53f48925137a9fa44daa9fc9d522f154f60598928a6d734f4a638d4926d6496c69892f71a523c146ad553b817e01448d151ab925200f48d5553986d2) (q (ReplayFast.packedGroup 6 0x5b667a98f7aadaf08b41148f30adab4d84b69d3332c1d5b4633e917aad9f358c91056cd838a4f3ab65c7430e7e21ca8f2d07121e547868f091e513ae24ba97dc2bf25f55b263d18c9aad8f0d7c19b4e1b80f6386aaa2c1652a89552633595492389516e5c5945b2bb94d8690893612b415b167f29422aca738a4b29525387ee029492955c9ab9239067208e4305ad59ae10c966aa65315bc994564bac963542b27c17d02ea3cb48ae964ea26f0d8489b56c382ea3cb2b35c13f21893a8e02a92a8a4a705e413992529d3f16ec8388e9f1d463e7cb3556c18ba219aca90534190764d02a5bc11b296d54868e289cd22f54fbe11e93eea47b317c920923d18e631d4a908c6b0ec24fc494496bf976e550ab4dc61f2a2655dab39c3fb12695aae7dc8fb52c11593656c8ad702565932aeccfab1f6a2b0cb198aaeac9b51dcb2695d89e9b3d34b55892f2ce624d41fd969a9e9b3d3449a5659acb224bab3ed3f12cf95af64059592ad7724a4229852f239150b649484df28594c4e33e91e6ad4712cc8f14f4d86da24d449b8771125e24dc49683c3078e22a4b5585db12564d5c5cb8b3727ea48ac91693751ac634a40a083b32d36240466d836f1e9a312c658955122821b1c56193c31f564844b078b91174a48d49a492392a5246049a08fed2a620fa45c1838f074a0dc4b048b8b2c365a8c8ae8fb92a3e4f345e1920d2a8653149898c9b0f2e4e8c3df56a392560ecc0a0892f078626342ed96a3049e18e432a8645292e06fc0d381a922c6092c99d8f35254e24a4acd8e87091a07cc79790e90ae60e7cabb91e6ad73513c90a4f4d925a0f0c495892f126e22a4b5585db26ea0ecc4c6969b12020dbc0a0959d078a0f0415a952906e246041f4838f1fda0e748ae95b31282096c7a656b788a64722b5ad33b29c5556e4948aaf2ab55ace640959ead5724b4498893507f25aaab58d56722865992b57d0471d863e82b56d6651f7a450cab356ab925624c40b090d2ad4724ac12796a2ad5358b490d56a790821c4277ad1311dea479ab52cc5f22665732989cc5f226649046358c812b3e491c92793129deb3abc77a56a38282464ab50c34f2b2559d67e59674ad3f176c8c0569d926e172ca98539984b24e6277ac8711dea42c4799569baa52457a842d33b21095a669448f3d2b4d5a5e47d866f22f5573e1f095ce9f673ecc7e256958f76277c3dc4ed392023b4aa60c83b107a5302989d5a326255766aec8ad8ad270eecb175627a41a589c904562f808258ba769c4eb1da55a466678f96a7c724c413793e2a3f347e47975363a6c64452a47c0a7291d395e498816d1cad5a3ea628c6aad1b00f48f5568b99a23e5a8fac1e923e9470624991c0ad132b646fc8ad69f773eec7d45687a92e54d2b42c03b21cd5a0e629945da8ba5772a16c929100a112ca16568193be4f0ab3fcfab243559f6635967b9902568ab3cccb124f159de1769675868e564ab31c08b235943f687e9662abaf32fc93d95d6ace70fd449a521f9a6635146ae922121963ecc7e295ed243e418c6ab5671989659a2a69d27b29a559be363951cac2b2e0c5c58fbf2c2959b665f8cd2acd7440c8dd5669a24e44ccb06514d9aae4532b33c4ed2cb559965c192072ace56349f956638a8e46ea7d7c7c90f79582ea8682e72c1556de26e95b6ab0f2eb45d791192b0d485e37284d7242d48de91b8faeaa8355047d75239a46e48e2922d54124713ece8258fb29f77412c7dd559fab3e491296fd59f1955568eacf8ca89ecf3d9cad1522ba456568aaa1cbd12a8556865b495a0a6634cc44945509aa1224daa3dd47b12615846b088930ab5f1dccad755c3ab8624a2a5ac5d1296955e62709578ab3b5674495559bab3624a2741ce8325bd53d61fc94f4aa5f54bc49a52ed9cda4bb29fbce751cee4fdaa5fc1cf297d5986a618264ac6758cc498557baaf624a2abfcf632afd4fee37293faa7af4f5c49651298bae20d42b990d49f27050c7c95631ac62562aa8fd51f2b1548169029128a8af32f4a2b565f87320e6c7ea565d837e4422afecca5197e334c93d95fcacb71fd49d553d5a80e4f52a17c11d285d575e6698ccf2bad59662b99430acaf01d48fa54db9c9e0e3a889c92923964b7c8894f5d9eba354ab23d15d2c8e536aa18c92f096650c2aeacd3d255e5752b2accd3196232f2b29cfd502215946410810cac9f022c086558f856e563a938d271114540ce03c9032aa6b0584a9a53f3a7e644a2ac7c1632b1d59361cd83991e6157feaff8d50ac97220c6a95649976e4832b18d6312a3d591e045910cac17582c8365645996232e2b1bcfd9255e58dc79954e1a48e4fc49278c6b24aa320497b959f29c13f061768f86a41348247e0542da85a24a2b21c92f0ae6171c8f255fb99a657ea9f1c931049e4f8ab20ce8d1e5d58fe76c886aa5fb495497e51c18f924702b1ecee91f7d58ee66995fca40b3ef485b9204abeb329465e8cb92be95426a849530abeb334c66794a12be94d2e910921f269558e6910914cac6f1afc35991d2ac6b464c4aa91949f6f3edcad055a598fe5692b19c4d90d025842b18d627176d58be1a782d0ac5b2b0c7d5509795b204ac56b514da196487c825914d1f66425c7e251fd8ae647f2aead0c31a525752b15c6af0eaa1c5aaeccad7025a5762b14d3872af5589e8a18b98ac3b) (ReplayFast.packedGroup 6 0x24a4338836d126e1e246b1890119b6276447f88fb1b1e0afcb3994bd078e32c48a094a31a52593c8c095312a5e0da41b889ad07d223345c1817d02f20594b618d3d1f962e3c5e18b351c1a38247078c9b246a4d845c58ba7226a584c91b949f1586015c1b086c7022a0cdc0868e4d04ee09b413d81a5125e2d745a5921b1dd2562caee94c5278622546fc8ad92cca31548888c6d2b4648ec65e909b249a334c92794a1288a4dac6a4948324b6333c97b8cb91ab6329482d9669069a312a9e1d3c308ae41f48c291e502861efc1c7946f284a5b2a7e1c36d126e3f1c3c48d631202336c4ec82bf2ce60f1ca948e3f1f863f1c71f952906da24dc3c48d631202336c4ec88ff11f6363c15f96732a5e0da41b8817d02f20594b618d3d1f962f0c59a8e0f1c0a32c464d93f52282528c9158d292a6246049168b8307d223345c79355246a52b485b955117322e945dd9613246e3904ab295dd2b925314ac18c4b069e38ea7e1c05706c2029caaf90a51f860d3c1a88c9b18960da469e952f135a05e40b296c319622f0c59a8e091c1e3814a1e81152a62460413b826d04f6069408d811d01b20fa482d940903ea4c6c798838105be4672ae4cd511aa60e041cf888d03ee41b479e93509c834fd4b078b4b16a552b6aa8892ea837530ca0d5355a6b25494a40881126a94c6e9fa922b245a2b0c7d59361172248d4922938f2282363c49b892f172e5a745d2918117064d2446b8b8b2c2634a45d093f12b065774b0a8bb72762561c557827b01ba04427e3c36d126e2404b3982bf06c20ccc05f80bb229d3f3e46d8fcea3cb1f1c8f255bd9fb256f479955b992521364338907d125219c4adc54bd857e52f271bc3f92321512e49b85d111b645da70dd06d1c363cc296ed2dd103e1b1c25787950f81549e402845720b1536633894d89edf24a49f6902ca97b0db449b93e9078e1dc4a5e8f590b26015ca94964f278e43dc497905306d209dc7bd86c528463d4c39d8868ac9f59cc9474e39926e176c8bb54bd86da24dc3b894bd1c72593ca9490f71ede0db4b2789370ee254a4a9391791c7226741e3944b02f20fe48c84f6f84ee015c1b89529051a4fa41b0915d021a4054045914f1e6a414ca1187371fe9512e49484d9126e19c43b896df103e1b1c8ad8eb50a1e1e3c3ca8fdc9d470714798564faa4e38e4a5e836d126e1dc41e3967313b20a34868952902f24604b27949fa93e24dab27c05704ee0d84b2755279c7252f41b689370ee2549ca588293051a54a41b88383071243dcab9966b218a41b40278ea32522512c7ea8f2d011642d2751c7712815533e9ac9525299d549e49b83c72ce62404a93834f1d460a4c4ce914f2a520dc41c1837f071202b4a988f6f066e4bcc1af8e0f1c0a38dcb3590c503ea086c10e906d04be3f1c98d89409c7759cc480955ea81b200ca064e39a97a0db449b8771078e38e4b3995291c760e9ca56917921ee0fa4ab98371071239041b68e392ce60dc4a94893721ee55cc3b8917907d252b471d94bd078e59acae4836d126e1dc4a948e392ce6502c87b55c980ae512c1b095c89c8324a4338880508ae0fe4a4f805704ee45741b08e1302220434720808b229e4e54798906d1e8207dc74383052225527e4948457100a19c43b89157206a5b7c28b850f0f2a1eea8f2c7c31fb211548f25121a2ba0ceaa58c9370ba252c2a05d3fb2682414aa0dd4ed28354d3696a833aa1db24dc3b890ec9c7338e44948457100a52f41b693e9078e38ec9a6805704ee0d84b27940b20b14d364948457100a19c449b877122ae1364b5d85310a6643440bc81652dbe1a1428b850f26aa1eec83e87c7113622544a1540d91f6234c8c14e39a97a0db449b8771078e38e4480940d00ae54a471d94ad06e20e0c1c4944b2a5a55cc862821906c2572271cd4bd06da24dc3b883c700ae09dc97d955f06c2029c7208e3906024d3489082fd05f6022c7028e0f02320364a948383071207d42e89530a81b24dc48084eb1032532437586e920a6206449b877121ee45dc7f2940d0f2a527a7b7c35b1f863dbc71c92d4a97b0db449b892f0bb652f4a94952ca97b0db449b892f0bb652f4a949530a97b0db449b892f0ee252f476296732a524f1a7c5d6d703e53b161e3836100ae3904762828d06d20dc41c1838922ba44dc19b90d12a8a0d3c164834d02f25b0c16b8e051c1e3e2a762c3c706c2015c720836d1c760dc41c1838922ba44dc76290a5066e43449a6817902ca5b0c14f8e051c1e3e640fa8e371ca659827c5cf8b03ea38dc1518f9d2cc13b161e3836100ae390449b877125f6029caaf8e3906024d3489082fd05f601d47048e0f29163f5406c9408a97b0db449b892f0bb61dc4a1884b3297a59cc1fc93c727723b14a748eeb103e521aa5ec92f0d020db449b83c721a205e40ba96df125252f4146834f25aa0d8419b54bda97a0f1c1b68937125e43440bc8bc3172e2e0c0b28b3527ea48ac5c78ba50d025b7c5578fb526c22e2c89a9613174248bc91a892902ea05f46b18d290bb612cc8f18cdb228232c46c78c4b1c760da41bf92d51a7a35449fe924519362d2c90d93f12b065774a8f8bb71dd22eb49a193672a4a5a6ab6fc67109b2413aa5ec92f06da24dc2ed877129795b7613b9002a51f3d648684fd39fa64a3ab61c17d2d855b6e7168e352841))))) (q (q (q (ReplayFast.packedGroup 6 0x57a63639133125624b49ab8b4b166e3ed4b0495e92b6e12cc561966515b22b5c2a48df90256152c2a695e50eb22294a6d8c5f27ea48ac5a9960f17222e0c5c58ba7226a5854aa195dd298a31ac6408c4b18a6319cb0692df245a48d491b92412b3e45047c48fed249215cc2b78ee7249e2e6488a920ea9b74e743a954cd920224d4b3983711ee95006494880513ce4d0449a892b07660dbc46d814107d21954127916308b2566c6fb8e870f3a07d40e7933b125e3cd4a008f2f20b23c2c8744e058caa2f0a7bac93507660dbc8ae8141056a5514ac78f75066e0f041e28f2d1c1e381416594cd29b657e29c1c92d104224d4b39890111ae279c1b788db1172363c69488cd07d2276447f88fb270624a4b78892b125a24d40b296731202235ca9788db2c0a4e0c49488051e5220844f383b32dce4d041b781411172363c69488b5119a0fa46b189d911fe23ec22c8df723e624a479489d911fe23ec74391cd239640d47b193ed0c823b8c6fc948b1e72405470191e31e5a014485751f3a3e624a422c913318be2cdc9fa922b125624b49ab8b4b16a6583c5c88b8317162e9c89a922d246a2ab47da96092c2a550c91b9241100a3ca44108d3d02ca336c8e9824f17865774a628c6b1902567cb778ee31dbe14c46fc94ff15862b5cb7996650f46326c92156f3a39a3d8c9f6948b1e725bca8e9c92b2326070c494880507d207d40f98993125e19f430d91e323be479c75685450ae615c49f68f33239a1af444586af23a547ce1c793e9059a47cc38b90591e5e1ccc396889f10d25a6c45085730ade498493291c1111e3bfcaab56f1ade23ca449a8ee31dbe14c46fc83712de95bc6b7b881f15b224ac496893502ca54bc8998c5f166e4fd4915935716962d4cb078b9117062e2c5d39135245a48d45568fb52c125854aa19237248205041d99163049e2f0caee94c518d63204acf825b23d606fc49488051e563ca4b7393411a7a0dbcace8cdb1ac62b0cb328c5518ce583496f915d2de25be4892952f03a6022c886946f193657fc9215125925e2e5ca27912524ee329c65f924d249e483c15a9545078a5352b78d48b202a5bc4494892f0cfa40742b993ed239256b4a728e88a41f317c633960d25be449493b8ca7197e312c90791412c755be6796928b2a755bde1b88934adeb4574a4596f3a02a478cb78d0af0116014479656ef925211644028aad2266317c66d8ad92392472c7b184d90f461e545618c9b198e5994ad18c552492319c927960d2bfa5a9462582b5059e0cda9c1c92b126a059448083b306de4e649cd8e0791b60964410814107d20dc48a792d500ea07d47078e072ac6035440f948a9efb4e6c495825907664e640a0838f06e2453c9f492d500ea07d470783331efa1b9c9c15605904224ac49a81652ce6235c1d9836f2dce236c0a088b513ce23341f488ff11f6278c3aa875920721c8c38e88692d363b3c7f18f3f2c0a24ac0df8dff232a09644948805092614fc22c91caac0b574c447838f06e249949f488a1113e47049cc825927364b54b02914f1efa01d470781f4a3834fa479f892b12522014249853f239611648f591c1052a4a6ab76cac3271e48626fbc929100a37dab75c36912695ba630c9284adcf0da449a56e598965a92b71d5d3111d5b86494849328155a6e45a8872a73f489c9cf92252ce63eeaa8fc4a522d93bae170919ca7430d4c9d04ea38d864ad2aebd5a32492575a9b3cb5d16be24b49b38ea29f3b4054291810ca94b530c33894a4acc324dc2ed917c9ca7389c71794209f33176c8be4ec59262076c8f65113aae647b29ccd39912554e6e495825927354e560df804f20894b1e1b69505a2b624da88bc3bd222d55561769502ab1b0ecc49a5579857e55e29d9c93104a2073c9d94fa39252020412c8fa2a4132abc4948ac3271e5992af4cb83125e2e6485b95e89dd33ed49148b532c1e486c77496151706481c904958d24193f1e7b180b3209d509695e96c0a81724a44028457239545d649b88d722e9560eac1940b284a3f1c1b689372832015c4e883612aaa015c1b68fc7126e50641b0943d202a24dc2c8859327b21b1c9a087b9257a414ca825555aa661b1caaa5425a84a24a4338836d126e502c1b08fc72b06506402b95330d8e555649b87712a520dbc1b8917922ba1e54aaa5425a8163f1c1b689372b0650641b08057287a40543b886c70f72509449b877126821d1439b92bb258e5724a82d50522ed4b76371965a9c6f05e471b540b86da24dc3b8940b06da560c7e392dca6374fec79752dd926e1dc48bb92dd27f65722ae7c3af07e2097cae7558386da24dc7e38f632a52457c497958300ae0d8413b810d0ee21b1c80a808b22fa45e43da87b9229e17942f387911e6a3cbc39b94229c6b04fc71a838ea83b0504a0e4e3b827e07caac1cfc706da139427489372b92414c3b89340a2eb4a1c8ba55c9926e3f9487b4e2da0fa3cca71ace351c5a06e2ab2c31b062552b67f29506a6ab20f48c754258d8e3fca8f2c4e125595b667ab96d8a787405485a56cd828a5b32a6cc6810bb653628e9c79523a5562e84d92469c9b059494d81b8a93f4e34796540d8ce65032b27d2d5066952f69ac95251e6557d633e8f9ea2234fc4629911118ce568cb0695f49f8709dc8ac4fc79f8e38fca948fc3155a3ed4914922b245a) (ReplayFast.packedGroup 6 0xdd479654d5823603f408080ff01f637ea9e9c933069601dc93b93db236a38749e9528182364a02ac8c2bf2b2149de499834b00ee476aa37c07f03ed4b869708f32a24b01fc0f956f593761c52a09c93307ba0c7ca09512f89561edab5ac2512d6946361368125231944861b091209ed33da44e9912eaaaf24ac12c8141273226248cb51c1adb249964c4919aa4c33d8c270833aaabb0d2caae52439ea63dea71cce39126d5bce091852aa1eb43d449751d3926e24043c08e399c7227ac9e34e03a50e24da771c5d1241f23648c055e986da24d28fac07723e9575eb30892e9ca32054363878126595a7eb4f8936adaf32fc926924f24aa488c7d992252442393e6ad8d49288a528488cd64519a938ae8f78fd723923a1c9d091daa78b3d5c139827712624f14a334e279c4e07cc7198e2b279d37ee7148fef1bf63cc2732c7d10fb2250a9b1d6ad26c6559a72cc31912814d562c89354a9b7450464e56f1ac6257728f9c81520b950eea1d8116a5d33344a414e2f9d0e476a713ce271c5e4f3a946d0df10d23c3c963c8a51285582e10c960aa01b24b4798929b1c565082b05c21b2c160b941748f30ad1b5a3479851fb9e261d2280dcfe51e5e406c8fd52aba5563cc2702d32d1fc55bbe49481bb25363f5403e93daa93f4584a4f4e4d828a3932952c165254940d60dd81451ed93dd603b93daa72b24b40b283c7272958e612b81faa4ff34f46998d4524fe3574b1c54c98dc65322703c92d078e015c7e155fd86ae445ab6ad229125a2d2c5a996d4ad4b2e2c9ef8ba7269153367b18332a80324ac1d9814125360594b1a52a587664a927becf2d22ba014c7094f8b87b63e2ab18cfb524522d4cb078b8d240658c4774539fa4424e7a94fc3fb07ea43dab0ac36f12693c068ae9032adef115c44c85aea91f0d2ca4754a98eb652a2b13d2072c4d4fce5cc93f29ebb3d746a8536b926a4dac4ec877122694e0e40f84a90f81588e0459622ac6b58d4495560581ae036c8b15135aa520db48c0536b925624b449a8165120223fc47d967313ce22e445a8d8f076654bcb73936b125624b449a81652ce6240446b952f22660eccb738c5f06de2cdc9fa922b26ae2d2c5a9960f1722236c5c18b8b174e44d40a0959d1172363c69488b5119a0fa466d8d6311fe23ec9169235104258149c196f71e02250c4529615114a2084495892d11b6235c45a83e902ca4a7c7be88831fd958564948aad100a3ed4b0496152a8648dc920940117865774a628c6b1902567c28d8ac3299a312c62991411f123fb46338ee71d9e3c2c441960d222a0e3c96f966506e24fa492496a522ba1c6492795fd0dce4e8c64d56f7925a24ac49a816512020ecc1b796f727324e6c70356f795b24e0c4969605104224ac49a81652ce6240446b952f22660eccb738c5f06de2cdc9fa922b26ae2d2c5a9960f1722236c5c18b8b174e44d40a0959d1172363c69488b5119a0fa466d8d6311fe23ec916923512522ab4b7b88051f6a5824b0a9543246e490440f8ac322ba3ba4a628c6b1902567c7ba8c4b18a6319cb0692df206a24a440288b91b1e235c69488db1ac624d4480967308b25bbc70291c8a06b458c1278bc32cca5a948a0880f2492250c92788a52bfa3fb464d8f0b0f3e42943738718a6d74dac495893502ca0ecc1b796e711b6050446683e911fe23ec32a824f22c640d449494012b36201422c8e87239207d49c38df9267608e48069015258d4dae5e1936b253e0ad449492d1100a1b1c7c48fed204a4cb43df8ecf0f2a4a34974536b925624b449a816511ae54bc8998c5f166e4fd4915935716962d4cb078b9111b62e0c5c58ba7226a48b491a8c4b247249041d996e706de050469483e919b6358cb0993f118d63204acf936b23e644cc62f8b3727ea48ac495892d26ae2d2c5a9960f1722236c5c18b8b174e44d49169235189648e4920961327e231ac640959f1a7a235c69489e7119a0fa4b78913318be2cdc9fa922b125624b49ab8b4b16a6583c5c88b8317162e9c89a922d246a48e4920961327e231ac640959f076605940a0959d1a524e6412c95cf2736038401e919303ea07cc81e892f172e536c7d596092c2a3ee4aee8c5318ce5834afc8e591cca446472796d71ca2416cab3838f198a5a9414a8ca72bad5bc65568fb52c125854aee8c5318ce5834b78913318be4fd49158b532c1e2e445c18b8b174e44d4b0993f118d6320496f8cb119795bc6b7895e922b55bc68998c5f18ce583496f924d249e312cb5291410d8e57f464d87970f7d47ce4948aaf04b2573c9cd8fb523265824b0a95dd18a6319cb0692df23e6536cafc892f043a5bc28f9d1f3172e57e488c91412492493c9c7920ea6d724ac496893502ca0eccb73952f26ae2cdc9fa8b4b16a6583c46d814107d2358c9b595dd2c2a58247da8aaf155a029c9cc82592736038407281f50672383c8a7536ba266317c6258c5318ce583446b913318be312c59b93f5245624ac496935716962d4cb078b9111b62e0c5c58ba7226a584c9f88c6b19024b7c916923524724904acf8d2919b64504924924f26d61b1c4f387970f7d4dae64d8ca5197e334ca50936b2906333c6588cb8a06b24ac49a816506de4e6c99d941d00ea453a8f9d03d229e3ca603a941cade340f40fd55d79936575aafcc36306ba539aa6dd5511585)) (q (ReplayFast.packedGroup 6 0x22a47bd57678ad216baa48d5292a5948367de90b72419490e92194909ffb08647fe57659cca331abb1c387071a07d2bb0c4531c55561649581412b095d7e84d94e0aebb20ec36193f6aeb71244abd575992564af444c8569276945667899158aeaf1bf437d9184aeab51dc9ac95e326cd5d4e1f483d322fd3a2649681bf1d115d4649785db28615396495859129c9458e7f293c0ab73115c8c252cb925e187c9655009925224ac33884571bee2014a9390090d5e4af4adc559bab3654cc8b1574f8d8e229c4394ed19da23b5c2f951e582f24794498574d93ba1c4aba5d19b030a3deaba4c5692e5d5d1e7a981471e5a3cdc95e8f2f1fca3ffaba2c2b125fd5826aec9608a84b5094498574392560eec0dd91eaa26327448c44f098e923c243a855e192560eec8a781412bc15b76496817d00a25b72afec3f12bf93abe8f38eaf22615d0649a81792a5d5cfe49492db0cf2125c4e4940aae7b1afc3e687bea81f1dc4a078932ae77014449657398d8e21aab9ac92d1eda257481f4f9ba6b23e6c9b3565facbe501a7b4d1671e7a4be2b99d3af1259417e1fc916920be079c94593fca33b467449b5347a5d63f8a8bac9370ee245d2acac2c72b29467694388d922fd52261639488aae30ad4ab84e439c8646729c9c9dd0e2d585e1279616a5c70b1c7e551ab87820f144a04fb186ba0d04ab153af9ec64ebc1fb816d04e63ec2ac8c75b1fd54ebe1b983f9275e3d8ca9a53af849e192c32a8937125e540c9d7915f2cc245fc1f4827307660fe47b1864302da092cac884df06de4cec163836925a241042b98f88ab235644499816d125246ac1a5930525c61b9c16282c710424e4c36392eb26423f8c7f587531e2622a471493d3229d4e4e4949393268d4ebe32584ed126e13bc7f2952ca8730fa41e7917eaadb24b40b1827700a2455297bc2951ea246e27f3c6530c9245faa9ed53d1fcd3d5622e8f549c9f329465f924d249e495472792f6a63316dc8de53adaae64eb2b03c3931ef54f068bc89d522f95cde2b285b523b94aee7f192af0ae221d283dd4832cf359e466855c1925a3d4c2b895c11ef5596eb2d8931126a0fe4496817921a54eb61e8917cacb754a4377890109de596c3c093ad0ff241ec95d892912661b1c40a8f3501020f94b9b80a7125a4f0417682eb065e3f2c7f095032c0e3e7480a85d1263204e4ab653c18dde24043c084ef275a1fe4494965b20f624cc1f2808125761fec36388151e6a4f0494c9439051e581c0408e711cda39bc05393af1eaa43ec22e892d2e663d5c13994191ed25cd2b9bce711cda39bc9fd90fb1256452cac6955712595cd69a3892aae67029ca1d8fd51e8241543df507b92021e047388e6d257a24ac49a8929126654a41b6917d2ae617449a352bb8dde13bc78992bb125624043c093ad0ff224a4b2d89330ff63cd47aa914b126a41ec056914ea577164c95d4ff792624ecc4c78ff6ad0312ac3e487712d025262b98d4ff1eb95cbe49592bd23093ec61278fb0a31b08948c6572d926a5514ac1892a9c973914725838ea107229c84154c990365322b95c2b52a895ca6245957aa107209484156f5adea1c629a3c259268d5c9e495813d037658d2b92d3851e5951be1f2946eae4747148e3892d1eae015c7bd8f5902ce24aa961c6e525854d0e85b9343125d5c8626c8493100a14b4b8fc4570ce2142ab8ec82105a640928f9d01523e55c6eb6d8e53071d3d9e7b38b5d24564fd459b8b3513222d7ab74d0b9113d466633691989cb31e4c9f491b91bea39629e9d3d312513a7e2db8e9ead6b02ccb5a5627ac4e3ba2adcd5b91255599e3b99666ac630d8441086c72049535607b94d49f4b3e94b1854ad9cde52b2b7cd6c32df15bc67d296f0ad8b39d4b6253b78ce24edaa78c81529e13c8679096e8a6ab17949aa56ddadba24b281ad0351259529633694a49d4720cc7514e379c6e24d2b60d6c112613f0e7e1892cad9b5b3449652dd8eda4b72b6fd6df12615516aa28934ad270ad4b495697ad2e24c293fc36f1269487e90f927eab971dbcae54f699ed224c2853d0a7126d47d617991f4abfb098cafe52a5a54a24aa7cecf571f39503644d940ca8eb51d4498530d85824c329f7d67327dd5486a908930a6831de49a0565783a6595a9c6c2c3271956de3b995b6a3ef4e848fb52f9a5f23312b3bc3f5056a59da872ce711cee439449b571987ea24d2b8bcdeb1bce4d9a998cdf11bda4d9a7eecfdd29864cc2b8ad29b2c69596e3b6965aaa3f121ca8f529da53a24aa823c937208e4142b89c36f12693e5e7cb8ccf19a2450464e9278ae2320c48bc4f999f3224da777ceef1e65575e7a09166ac0f581c81e95d6ae1f12348164e1b92660a5c83f554992624af4aa45409926602048ed91b52812391470d50c18f9a20448604f7d86c23df272bc93107f2395ab86d28b29ed5c2e15f955cae130c7ca73570780f2074c0fa57059dce3cca9dbd4c3276d5c0e3ad91bcac833b0cb20570186920d04a7354f19042029cab155d3aba653c4798552b82820f94a76952aa24b086c89252f9998e51e497c56ff9ea24d9a955c16512554666338919925554e5e1fc9396adfb174446c917eadf724cc14b9298ac7703f40794e89809e3fbaa72c92b0abe4ed2ac8c3f92b2156b61b080571c2546a60c8818f235147461f891d0a03b) (q (ReplayFast.packedGroup 6 0x567e641959ea477320496f54c5a98a48eac0cd4c518d94fc69f8923ab02f4fc463655439772550aaeecbb92bb93d9e7b38b8eb02b3d9c5c8522d9ece48b2915d22b171d60169158b909f7f48ac91653b1a7623efa7dcd3b11f7148469d88b8c9f6b3ed490852299f6a48a27d5cfab2421417e052905ea41b0584bdc4fa59f4a4832767d5291d9d3dd66f18f74a67b376c99e5163a2c624dabdec8212f794bde97b8932ac4f3e94b1356678dc6599ab6ad6d512615fd640097f4a887510c49657b5af6a24b2b04c369126960361b68934a5ff4bfc49a5711ae2224dabcad79512615e76bce89369ffb3ff449756fdadfa24dabc0c8d72f015ddebbb8928ae8b5d1449a5281a50224a2a20c8e32881503e3c0940eae575cac49a53499dc624daa56c5df295940ce05d9032ad8b39c4b62553faa7e24daba6c8a92e994e269c48928ab2b02fcaca53adaa524eb2b8ec8a92e394eae37193aaadab137ca1555d990625a7aba4c92b0cd65d22bfccbc316963d9c4978b972ff25764aa096d526915ff65a58f671f6e5ff45e195412c266034b049804b027157c0e185aea8c71e1ca31581186e2601abd1d2352f45603eb099540af475e8caa05349a692584ac06cb9127bd602e01c8177056e54eac04cfab2451601e4998fcb2df560165c88b8d2b01600e4978b99216e5e42c00c92f172e450cbc857ff8b8a39cc2c8855f29595ff69168b9124695fee82093c6a6932e445d29348aff32e5c497922d246648d48a18b83171d44c6898892aafef1b1c3df56b187d20f5485352abab064aaa903d2072d615fd63ab8541237540ce1779032afe70fe4b399466aa2f545c49557f191520f0c81057ef857e557abeec3612fb93b3e1b48ecf201d5fb61b689349d9f3b3c7f657eb914a220c7f65643925e590c2f59506afd340e44a188a50ea55f9e410948aa38324b47ab8f5323815f9614a8e4b236d5f8e9d1930aafc30dc4b7c57df869e0ad419b530b9d324c2a9f9c8a71e9d50ee088882128755d2e0a19507231e24bc7a982772e955ac6b5893f2afbb015cb1157dba4623da2a7ecf371fca1b1c79790412b964fdc93b541f8102507a89cd477212e44e488a5123a24653f46ac57d984da09ec9b74f65878a3d9286ed27b21b94c9e9ac9525264d5f5e31b936aafab0f0c43457d387ea59cca2557d1ab0624cabe7c32323715f3633b91dea4cb24b41e5814b282e09dc02b9264aa8b24d41e19544af9724dc3b890a6ad8b39dc82096c4ad8f0afc1f996c6af9303047b1904eacf3327493d9678af8f24c4052937e9eeb24a496a8f74ae7315c4b9c4e999d321d22be2c93109b24ee2bdfc92908ae3aca958c92f0b8a1a0495857c3a6ae24b27c1c92927fe455a751c92d29ce0594a1052758f1224da7c3cde11bb63f2c7c355a5ac1a56947bc9274ac6f559cbe0d7172a4a5792b7dc93306aa5beaa0bc92d00ae0f2ca0b5079a0f23cb29b0c9370f0e38e2b16d62d26c151661b69459126e20c4be0893728b23cdc6f082bf06d21b9c15a8fe31fd658dc22e8e931d4641047c18de1058e3f2c780892e9d470b1c7e582b50dce3a8c79797c3126e20c4874969f108a5efabe1cf01125d5f0649988d7214e1dc449b57bf90961c527c1c93721d221244288714ac6f3f8cb1b82b51fc627847998f8320aa1ac47a18de1058e3f2c49b88a9125a3c4c37397bf125605949de8f5323424a6c039838b070e46dabdfc899264a5bd49d0892900ee41aa9bbc8992605516649689a51bc224c4a2c817926ee423abdec4b30f6d41fe499807920fd462e1f483d3214d44c6898918aaf770bbc17b94a712655ee61399616a62724bc790931320713c061628f0125155ede18d831529cd47461f1825b0692474297fc16525fd5ed602b90649eab111c7aa50bf9fca24da9c4d389217d5ece4958e711cda2264226972eaf633eec1fe8fb2af5f187c10f892ea67b4cf4b3157ad926e1dc4a5857aba4ca3deabd4c45f1d9e3952bd3c11d007a03cabd2c9352f4a3edab5ac2732d695e96338892d299724c41fc94caaa23046ca8857a3ad4a584a9c1c7c92705510e0b29442ae9b3c4c16a9024abeb24bc8f386832be94a163348675128551463629450abaf575c97c53d1925611249e85765aeca3312a1bc6c7286d48fe1a5964ea47748ec91f8f7918d5486e7da921a9ff712cc40f852a9e431d643ab8f211ff64a12a0bc92d0296505aa24d3f1248231ac84d9448a95352a43ad84532e995e865a9960eaf3f0dfc6a84eb79d6e3e3abcec8312a595e6e1f2966aaf3301dc8d657979d963b6486f56f392525bcc8e756cbad96212cb7a5171aae6176c8b84ed38dc63b4abcac1cf04a245cabc9d3391e614f5613593d4af232e945dd578fa12e5792bc6cc5f22665862a6cd2bd29b13e6ea928f9aaf17115c7155789892e142abc3c67511f64faabbfd77f12695e168789776af07176c8bf578187d256248ed56078722581abbfc3c705625512bbed52911520e44439577baa523d4c1c9886caef33a4c9574e33a7f25aeaac8c45f2b2138c67188e3323254f069e08936aeef19b4bad50b3a16624baadcd5b912555dd6b348ca49d333a643a9562590625892766c92f0d0212cc766577393d63fb299ad14126694dce3409372aee3070c2da892aaedf331418c8cc6aedb24dc2f2952caed73c4c4548f7aaed3) (ReplayFast.packedGroup 6 0x637e49586c70cda24d422b8f571e2615948ee97711db25dec9e753b59256639449b8d630d8e19b4adc8d2931ba363c49a98db18be2d2cc598b352cfe115c8998cb130122d4cc199815245a3d5c78994e5318243cc83e8edd22ce4ed462598df22861a0ca31939d31da4bbc64e926927d6626cc7088210e8252cc3c482eb05de5b0c9eb8d3d21de0cc47ce87b91dee3ccc82b85bf1e1a48049e750ef9042336c9d190ef014e2f0c55698c6b1bf24ac22b866d20fa6304a7298e5126e1b1c49a98db1eae3c4cc6f878905d60bbcb6193d7237e26b41b8928b22ba4b44bf154b39042450c8b389371ac6637466d8d8f18be2d2cb3f9133196260245a99833302a48b4ac982c5296605d47bb915d11f6558c41098e0a96752cca78956317862ab405d975527ae63129f5c66d11f623549f5526990021d5c38951bf8d8e3a3c39c8735273a395483b886b1f1a46fc9348466b1bf24bc9da866d1256115c83e94e531ca24dc49a98df31da63ac1b88f00b1c71494c7152efa5de1dc43928e04b1db202c1a59036a76b19b4495845721e63b749da814331ca24dcadc89351e260ec415a8297068e54a41b8836931d61e24a818fcb214e462c78d92a9119e17bc1c791cd2fd64fe2c75d8dd2b25638e28f8ff531c563a6245939cb1cf203c7b550298d8e3814bfb932d20521c5ac72c36d1269381638f8e04b1c741dc87d58e18d8e5fa4467861323aa3b9c78a912f1e65637627098dcb1bf1b8c37086e70cda4e749f6848b2b26202c1a591cca26f24cc3b88fceb1b724acc6d8937126a0afcac189332a5e05d40be8fcb2af263741b79136b1bb24049d558db86da24d2c6cd3f92d6d635e89c96acb1ab0fe4a9050cf8f9a433ac69ce1d20d56346baa916b1559623638d988cb1171c9c3a3988aac3331d4b0c58cf8322061c81f58b7b16e459ac66c31d25354e9eb4793a6b1634d6488a4e939d2e3a4cc588fd6b19757dca2e58c998a662aac63cf812eab57dcbaa9210b18b34f47c058c3a70a3cc27e9c4611fa5630674b8e9321e56206afb9880b17f3af488051e592024792c5ed5f72c7962ee2b9966eb173440495758a98cda3a5474998a9220d62de2d99764b16b4a447ebce951fad3b1e74b8e9323115cb61e3972caafb55f4ba98ec7208162ce2938ac2b16317bc8ee58af82960f2cbd558adadca223444591152d59586662f9618b1576064c2558a98916142ab27c93506e2593ac53c5652a2d5e2640297889c6735446a9964b2186222471958a5978661fab6bcd8f193a3294b6b919d1a514f5e49a83c327ae628e94590d0b13735446a9964b313622249fc58a19c2e41aac4fcfe522bd393e64e8e4ea20f3a5c49592bd220d627683e9036b1373d7486184910a825c7aadcd5b91255626603c96c2b12f17eca8e55b98ad256e2c4ac36d1269624e74a8e932f1162461b68934a8cb5194bbb588f8ad25bdac46c73d311731d462f967cad6f3a54b5b4fd79d263f5ac44c93710625bf2c43c9af25a1435641a90d4afcb5f9449958858112046c08b52838dc24a0a9d5c78127554b064958f2d25824e6a885ce6f1ce2442a937d26f11d5568e4978b99216e5872a7fd4ff2186151c7ae53a7acf64e9cad15883a16e516ac40cba130ff42dc90a587d970660f286ed0dd290561ee0be892cb0f30a5c16851b7aa5254b2a1ad1b3286a46dc4948e87101619b48e64fcf9f9e24cac3bc36d292161d6335941aae4f24ac1d99726b0e751dc9b3578b8ce25e2ab94c66d2e5161c6c008b832d4961be6299816af1319b4bc4545584b205041d9816528a961b649494650922472ac1ad835126561ae0398325236e3874a455869903e4db2c33c6c30f0a6192bc2d7851251619640f936ca06f5efc81b58638dc2115cbdf8e2b1d2a43629d5c7f92755618665e924d249d617e62a9126a1eb1a0cb085679ad5a5b9286ed0dd2cf145ceac1930d12554d1649880a5268940464989011131e45ca941c6ab2505571e49795c721e961760bf892c9bff24ac1d98dfeb0b70ad4b505859926e410471c53c7926e1e149e35857ad666124acf5365925a446c0df8f5726ca5082c2ac4d9255a24b2c29c93329ce5c0418b91b4b0a302b49fe584facfe57c29dfc219277d6136b588f28b09759ecad198499ef2319aa17c361285d611e0b6824f049561168f196d923c156e649588992b71610ea61825923996106aff812720b55d0649a83f92e813ed67da95a11696486abd5d7ab12595c664189719126d60feab393672be160f6b1e92152bba60ee85b9826a25b32f4926924f223232e4b6b94a11aa2354c896888d3073520c7b48cceb06f24b402b82731c5160d61a59298b067583c9998faaa25b531c8965831a0824f02b14d629125160be7b5917eb05b57c49998fb8a7c705849f14efb87ca53ba7d7c4a91f5d5d2649588992e91442e9f6867122153bde77b8efb0e2960aec0293dea3ab47543eb87d31e6560a640f9486ae931134ba454378f0650dac13cb972be146be43e85b1235d4ad69ce92b4b04b24bc5cc90b730472e84b5f58219e5e3b0c49697f12e55607e2e883f52ce646727d5cfab2b422d2cb3f581d966a59fabe1d2112bee5f0c59a57a3a45e5e8ac07cfbf300a48d4c00980eb0373efcc02923527be603aba5d74b1259490e41a9242a23f602488f55a39906568a96fcc8325bd)))) (q (q (ReplayFast.packedGroup 6 0x41dc9ae87b720e640843ab87591d7e15bc7b598bf256d5ade64e967aa79737946f193cb2ce93b7e9f482972de93b66c728ed908ba24d40b28f131d2a637433686c72c2a54bca94837122ba3b7c1b8915d02ca3d5c78986e70e72403c7a998cf2df254ec177985120765ada76fcedf0d8e0ecc45492d123820b1c9458fff1f963cdc8208f2f23164fdcbc54edfa01e3a648e083a527455e2ea7e978a9db3115cc6e98e51eae19b4789893502ca0ecc76c889511361684b7396152a5e1b1c76f893531ca059476c86c7113622547ab8f130766115ca94836d06e23b3ca98932911523c743a087270e724b44bb598e32e560b1c945977b1f9602ec4439033125e3d8433e90151f3a4fe44a18117064a1c5c2a693e923761f448d84edfa0ae54a41b6837122ba63ac76f9789074a4a2cbd591c12ef6403c78e87410e4e40cc497867d31c2200438b8ef92fe95e2636392d1274662a2bfacf330f9e5fd2c75c6c70dce3a3c39c87350de23e344398e5508ce1e243c3904124ce4c14a5697bf1f233ccc7c88eff0f6d3b66c72893502ca115cc6e8f570cda3c4c76c96e731d65e24a9486c71e263d5c0b28ed91d1e1ce439a900f10e63d4c72a93cf30264102bc4d8ed06e20ecc0b286c72c2a3c4c7ab84571db2457475382c7074a3f2cbd591c11fde558cbbd900f037a070c0e0818f03160d8c1ae8727311e445c38a894127d20f641ce838e9d4f54bcaea87892b2563aec7283b302ca58547898f57056a0d1c9688371201e3d4cc6798eb05de5be276cc5650b5e070c76c8ecb21c63fbc45486c710d563967ab8f131256115cc7289331d4e18ec96d97890a26029c09181170222405441092ed257a1b04a434ea7b1ca24d4753836d126d3a9e4998805092e24ac22b866d11b61dc475386a91da23f3c74b98932a2e157c9f64ed19256159476891dcb1cb24ac33698e5126e4ed426f84dd0c8218ecc6f8e972a2e157c8209162b1bf24d4c7298df276a190c5e184d90c76190426e84df1ec624dcc6e98db18be2d2cc59892b08ae44cc658980916a660cc3368f8d08ca4974b5e892b1ac622546948cdb1b1e24dc8b18fe52b921e248208c9d1f92157c99497ff189647748b3982b30363b742e096132482072caa7909b221259ec9238cbd249e334ca50944525fa0da469e56bdb1ca4ed432084dd09be24dca72904122c54bbeb0692deb1bf24dc495866d2b72236431e8e8d0b2241048bb53b5b1ca24dc49593b50c7a3a342c890412a5245f2b9bd73712554ed633695b91a52639449b892b276a637c97796bd28c65ffcc4d8e951d2e1174a8b8fe51e5e41048c096c50bde1c14b8f589b8d0619f4977892b1136225485c98e5126e1b1c49a98db1e26626c3c482eb05de5b0caea832b06623e747f087b9101e3dac98b988d1285626e495889b0d0619f4c4d88952eca450c336845731b624d4c72893731ba4bbc76f8c4b0d8e363c5a598b3166a59fcc048b53306660549168f571e2656fc1638e93126a2d2c91698b330122d4cc19981512562cd4b3f98db31ca24dc6c786c725de19b422b98dd112a3b7c62591430d06226c33e9765313656fc162817902ea2f0c8ae970520520da469e4e93adce34f4749989b126e63743368821101e5c14aa6832925b63274a594e93b152638481487272ed620045e19529229e5dec38b86452a623be49f497531e6649dcbdf56bd8cda24acc6d893531ca24dc9da98df2b7234a497790b92d7a3a5c22e95170abe410474982eb05de5b0caea82c7229d3a4eb5e845d31ca24dc495866d1d2e545c2af904108ae24d4c6e8e952f123a4c16390cf229d3a4eac9913506963a4ac46cf1523a95c16410880f23ee55347b5931712865efcb8291d4a053226cc4d88952eca450c62589371ac61b1cc6e8cdb1b1e317c22b9133196262a4c70872710021c5c81493e90ee232747c09755306a2ab2adfd0b91ac6637466d8c5f226632c4ac9836f06e20da41a595bf22ba34f45568c9d27465d54c548f81115238dc5e155d58d8e4b441b8930b31d345749d150cf92563a5ca8b855f08ba24dc79b8fe51e5e429c8c5975d24ee3a4ab5ed8db0cda24ac22b893531ca24dcc6e93b5112a637cadc8d2925de3b7c62590b92d7a0b1c86782ef229d433ec72893712564ed444a98df126a19b4adc8d2921724bbc22b98db31ba3b7c62596bd125e0dc478050578d0a19fc292851f0f6e415c8678f32b1531d4c98486fb09225c7cc73cebb1d5a1edab5ed1672266636c62f8b4b245a62ccc048b533066605491a982b2472490449598e5126e358c36398dd19b6363c49a8b352cfe32c4a94836f06e20da4a988d3d193a426c923924f2d7a1e241778fcb2d864b4498580bf27455af6c04982b19b619b491f8aad2eaa6094aa7967b197a334ca50944525fa430cb5e97be9dbf42e449b86c71e260ad4b89870b068e54a41b895930f120bbc7e59503226a5b0c9548f1b25a247249858edf31cd4bbe49598e5126e358c36398dd1b1e24d4c6d8c5f169662cc59a967f226648b4c048b533066605491a866d1d1e1ce439a86f10dea312ca94836f06e20da4a988873193a4bbc370892b1d2a62a4b8f855f31d14bbe72a90412ffe60ac977980930561cd43738cdb1962459c72a92470f12493c91f8aad2f7e5d54aea9825311a5282977d2392482426ac46d88d2629) (q (ReplayFast.packedGroup 6 0x57ca946d579256654baafdcd3d22ce430cafd5877b0ee174480f8934aa0f22a41e38752b0ef61dc49a526da57a623a92dc5d1126d62065cc9881125d44b690893332bed5126c15981b2c265122c52d67307f2471ac5ac6c7126a0ad41d890d1229e4b44bbe80bf316a3b3c9d18e54a73f5df48c84f47837e574ab96d72d1269586639387472c31607e7438fd6a00709bc060824ab1ab2ab490d4e4d9c9a3cc29f7d5f7304962cec5985d1203e24d2c50cba130fd38be499870b068e0a5c71791ccb1a74574bee8f2cb1672d2cc59980916a660ccc0a8f571e2632c489998d32ce6628449b8d8f31ba336c49a83f907e20fcc5e193ef0c763a34c2e97ad12663274c6a9357200619f434194631ac6607c76c8d29037606f40df953925f234f4a66974b1fca22943a38b372ffa45fc7b58c5f2cfe3d1c92095f720b6426cac092472c26493c92a939f1ab63524a2294a119a632f4b3d988b2d1e312ca2e958f24bd400ec6a98a131a659cc49a893727de0fe4c6e8cdb226632c4a948f5730ba3c4c49790031d1a24dcbd68933311255f46b18d291a7a2f0cc59980916962d4cc19982b2c264554c0d8b9926ae32746c795032a7e60c43c385911db2533459b81bf0e8e59fc97c8c5f2bee49045d0909b314a491cb47924f2cf632f48968cd3194a5284b06944518ce3524629925b18964e7c14b834724da356a92fd033229d49b670c95feb1ab24d4c50893727de634cb398e8d0c760fe44959165208254a48be53efb1a659cc49a83f307e20fe4c5089371eae19b478993ef31aa471426f84dd303e49b433e86832f5a497c0b283b31db254e40df81bb126624dc36391631fca60c43c4917f2ea6541c874857311aa4a340a18f472ba6539c7098e1d063e0c9cb21906b202a385c08b525fa4da6284c699673126a0fe433691c509be1374495974b926e3f94bff9830a4db24d41b4892f314224dcc699673126a0fe433691c509be1374c0f98d527de0fcc1f88f571e26458cae48fe530621e24499943924da05941d98ed91c3a4a6c14a97b723665c041cc838f07465d2a936d8a1126e634cb39893507f219b48e284df09ba3f948bf88cf21ca60c4363981f31aa3d5c789892b29ca115c44a8fff0abe4ca47a991dd220e4f3c76e8f8d03961194233926d24be499c34691f11e3e5d3c7c88f3f1d025b8a70ec0891c26045c1938e1c9db34f3c7f78f532fe16286c6983f51269387670e98a0b1a75b9cc698ed90c7a3d5c78998e502ce24d449b97ad193a24ccc6e8cdb1b1e18fc5e18e8d26ae44cc6588b4b316660245a99833302a34f4c448d290766358ca978c5f2a520dc48be983121ca1e1c2c88ec33042533459b97fd2fe2312c964967f248238a494595f721365604b09988b225a3294b068c6718a640cca2e54cd926e458c8108ec32081634e1b689349db33b6449998d306da24d2c69d5292a613b6649a940531ba336cc72913319622d2c91698b330122d4cc199815246a3d5c7898ed91ec6136426f84dd0c82190c5e195292ea624d40b2957906da0da462f95552a6254fc6c7919d1a7a3f2464e8d63208234a43638c4b248a490484d98d311520f141d297f11d9e533419a8f530ae60d741a493cf305606ec0de96131ed2416ca7058d386e20ecca9497ab21a238a488d974b2ef64a2cae98e13010e01cc19298d3022d3b66c6e98e51eae19b4789893502ca0ecca94836d06de0dc41b495310d8e3b641c3838b31124d2478d88fb0f1247043c486c70cda3c4c45492d12ed6490c945977b208249dc8498e851c55470680788732382424c1d2923f2eee5de47154ed9b1ca24d40b283692a5e1b1c1b8836f2a524d5cc598b4b30122d4cc198ed9166e59fcafb98dd19b632c46948ebf0a26149428f845f08c23f843db907326ba3d5c0b28f130d0224bc8aa845f06d254bc62f8d630d8e54a41b69531193a34f46c7836f076644cc5a598b330122d4cc199815245a22a49688ff12ed64704b9582c7037e5dec8c78c4b25f24f748848eff0aba3e047998bc3252e5e129aececf26ba21cc3738eff247e5ddc7994ebf9a52639449a81651e2654bc62f86c72a520db4a988c9d06e20dbc1d98b4b316660245a99833302a4d5c76c8b372cfe57dcac098dd19b644cc658922d246a19b48ae8ebf126a0dbc1b8915d1a5263940b28f132a5e1b1c1d998dd256e3d5cc72893502ca3c4c8aa836f06e245741b4952f18be358ca94836d2a62327469e8d8f169662ccc048b53306660549ab8ed9166e59fcafb958131ba336c8998cb1245a48d433686e70e7243448528ecf201e0f141ae8f691ea617ec9e78b99304a06f40df8ba1246e490484d9247249e639c3228bc330fe5a3cb3d8cbd19a65284a2292fd1aa25e7c88495ff20b60df474a8453310a0d2488b8e2b031a0bbcb7c58e7aa6a471295bd2b702ca0dc41d992d120664a2a95bcecf201e47041d293a31d4e3a6495b834b31ce5dda75fc92f172e450c33e868328c62e84b5f92372482426c75f8f1306d2358c3638c9d1a7a0db46c78371076605947ab88a9114a4b44bb58e292e56446c163928b2ef6312c97c8fcb3116491c65e924f19a65284a2292fd1aa25e7c884837d111249dcc6c4ebf9d9e403c8e08573074a4e74aea93a31d4e410474c92b710160d2c7428eb2a6bb1b1c33686850cfe149428f845f08c2) (ReplayFast.packedGroup 6 0x4b44819928aa9d7403c7a98edf29d62d2c8aa81bd037e0f141d2967f1ed24294afb835d2b02584c91b92412136491c92791172b1e59d288bcc4b2a9e59ec65e8cd32942511497e8d512f3e57fc82d837d0692445c70c818d23463f2a74bc92f26424bac8a18e9726ae05941d996152e662f0c9fb97ff0ae62cdc7db900f2fe22d2cb3f9805301e5cacafb98012482312ca2e96132136314cc649619197a44629fbc37109b22b0cc048fbf09be3f947b186c72266317c6b18d2919623274499939d27da4104aea93f723164e4415a82c7074a4a2c88a8f3318963f2c79e927716965c6c5568b531ed24864b0795f7300a3e04aff808730d6386274bc92f126e4bac99084df1fca19b449584572f165ffc9ce93ed208246049c88f331d2e17c48ee4ecb9aa25e7caff837d1c315a5e96984d904ee2b0cc049643126e137c7f28f631b1e62cc4998935251a1b1c62f8d6330ee336c64e866d1e2624ac59a84571f565a5c96984d9158660247df8b351f56601491a892b08ae09dcb21893709be3f947b18d8f316624cc49a928d2266317c6b18d2930ee336c6588c9d1a7a19b478986510caa05e4872974b3062540c765982b0abe4eec5a58ed923ba441c625967f0396459c884923931a24904c12975ead2f2f0cb4b893302fa40cc8a75697af16519cb4b95bb11fe0dbc1b889ad319a403c7f68f531dbe3dec1d293a322024e8c1a38fc91d4e0bc4af98e54a203312c880892b08ae44cc6948cb11a7a19b49ce95f32ffe157c8b3944923ba072c8845101abaa541c45b90411fc643e42af9100b19b09dc36389331e2622a43a0976b25a23d4c163928b29723f2cba3808b2c4641049fb832523161efc8d98e19063a37eabc5c64f21ca4af2addc92b2f2e56ea969d643126e62cc4998935251a1b1c33692b325a624bc99092eb2f160eccb0a98cd22de3a347f283712e6e24d433698b312664a34b2192b325a624bc49b932125d65e2cc66916f238e23ec47f8371172e450c5a5922d24663a347f28bc307664d5c6c786c72266317c6b18d2930ee336c6588c9d1a7a22a445292d12e560b1c9458c4b1f964914920909b31161ce4454892f31663c4c22b90870b3a46849348f532419622e59b8fb727ea6014c009613311632f4926924f2bf63cf422f97611586393cb3f96832c315cde80785732c824e7482093f723164e44aea8f33058e4a2c74a84531f9653f47155683abee5a0a906d31723cd6336bc598b325a64c844998935251a4bac7f1892f0d8e3c4c06098cd126a62cc959978b018258541d992d1058e4832c66d00f1ea615cc9ce8753274609ccc66578bac8624dcc5992d325d64c844978935256624cc94686c70cda24acbff939d2a520dbc1b889ad2f1624bc49b892b2ffe4e74c59932125d63f8c95986c712663c4c060973704e65aa449b866d3166198c47f89ad06e224bc49597ff08ae4c849758fe325661b1c49988a525a25dac15a82c725163d4c77c8fcb219e4bd2b54d00f0ea63d4c9d183a51ef55e2e8b78e8d257a41049fb918b27223cccaea8e95058e4a2c7e5978a9df324bc7a9977b23ce221477c860d27f21c5a969d8b3126a4accb21893712664a343368f1325a60eccb0a96a92d0e45bca1a866d316661dc49a8d6312664a3462f9643126e363c96996152d0e45bc5a5922d17860dc4a9483b326ae4acc36391331a52336c6588c9d1a7a3c4c454902f25a25cac0df81bb058e4a2c62592f91f96421c59b8fb727ea6014bb0944922864b5c7c091ad2bee02b4c6a51ad92663c4c886808b235a5e64c0f5435a01e3d4cb2086e10f0a09dcaea98cd874a53aabb0cd512f3e44241be92771d2a5d82886cd29193a24cc69e9109289254dc886568786e25a1a76fcf131ea64f3ab54c93525a60ecc9ab98b32566590c49b8d8f12664a34363913318be358c694987719b632c464e8d3d0cda3c4c73d8e7f2656430cb5480c12a695aa65e1916f1d1a3f945a5922d06e23b3c454902f25a25cac0df82c71896575c7e59087166e3edc9fa980528923e042b8860f0c1612ccb5495f6a10f1ce439387411266115c2ce92bd210e3b7c3c2880b23161efc70c98cd28694b4ec5989352566590c49b8933251a1b1cc3b866d1e2624ac22b92d330c624ccc3b893725a624ac22b98b325664a34363866d1e2603041378ecb06de26b4c5489ad06e262cc959893325a20b1c7e58f00b153403c7a98f7b074a4e8c7538e99068e62a4c765863a2de471c74692bd0b2223ec47f8fe51e765b143c293f72316460446798631256115c3638f130aca5e5c8c490b9112a1c141b88ecf0e824b4483982c725163f2ca7e92e71c5637e413b915d2875618e13b8371135a4574aea82b5058e0e949458fcb1ef653f4bbd8e2b30c63a548fb8e54a19f24dc499845d2082433ab9bc9371d1a194c95e8fe521c93b2e49589371e263b2c454902f2b825cdca9494b91d1a194cc184ecb925615943638ecb2a2e3a3432994cc9d973b2cb1f52d39256115cc5992b30d8e19b478986e71d1e1b8439a939d2be643447f292bd25a64fcc79c94e52652157c1b783c1078a5df482797c911f61bc444a91dd31d6395413787891db2387c91f81c706820d248e489411e964e1ab21c36d1269587eb0f9518abe724ac33686e1273a157c8835119a49a3294727924f223232e4a8c94a128f2))) (q (ReplayFast.packedGroup 6 0x40fea10903f115247eaa9ac4b10f6949b6b3983f5311153fe22f852f1ff5608e4978b972286608ab98d7310a8253fabccc92908a65e627e1c0c11f915476b5f9143304951362c9944cb0ef01dc83555d5a51a575285dd379217551cea39967d9896317c899967c9d2f18d49b552fda51a53e2926caaf2dd951269c78ac32dda60b28ebc89523ad5ca6629978ca88323f4a2052d9972e5872c50c683207144b6b39972aada748a45a996d3243244b4c5058cd9f3648128a9cf9b2de1554eaa99152a1eb23fc87a51af8ae246ba96fc3f52a5d544e9ac95252a255e1649484d91cfe5e12c24d23b30924b7ab77cad90a922b5aa2cd21b310146865a5921aa693317cb479348af3315249c45725a67e5c929afcc5518ce5042b68c6652da14aee7e995ccaf5f2ebcbd78bac9fa739e473d9090abab575470e893712523f4c49a816512561dc449992bb06960204c2e866b0ad205d43c480a72b2655349458899230a452c9af91a501f607bcbcc52bb8f0224daaeace1d1dc546fe1c5838724ed3f4e4948e1d126a24dc7e9877112660d2c3c491bf2baa5334ac94fd39c3a3b8e49b88311dc5575649b85d12f394d26899967aabb3576449b540fa50e5f2a8dfd1bf1252029c70e8937281e54a49a451bf925e387449b88d9237e24a4053892f1c3a24dc46c85d12baa0d2c49a92e5311220c4b4f86c711fe23ec3c48e1f29e23f4c454950710e63a643ab92bb212a19f49754fd392520d2c70e8935126e236449788312d3e1e24a7880a73112387c3638f131fa6468473d94591d3146869de857123423ccc7a196eea37f24ac418969f22521e1c3c297492af93f5e49b85d126c24672aeace1d126e1744a518932a5cb0da449a532b98a63e8c62556d3ada63ed2a89d51326cd62d66259671224e4b7a7ced3211f3a3d82a20c7f728815cb649a82b12e5938761b68934aecf19ac44c97669fa724bc2e284ab0c226112a1bc4b1286d5c7e332867d0c1a477aa47c2bf291d624e16392a6ac874814b72584f92562cd49ac984ea51b4a3426e84df2c86624c49b85d11fca54c2c49c36d12694aae49a92ab2a5d4a36946892f0b8a590c4029893092e62cc9908fd925d63ccc357971f1fa624dab8fc8db0ee21eb27e9c36d12694a3694689370ba2590c9a0866d1e261b1c3b8944b2a6220f47e9827726d6201424b92db2e3e029c091943aa51b0db449a54cd86e23c02abec937106241047714e8d857e42928d0cf131ea646827cad63d30fd56e6c2e81652b71590e49998b30cda3c4cb2196731f2a24dc2e89889126a5fccc528e8d30ba3d8c26c84dd2afa458c7f2978b299a1e243c2904122fe24ac45496411e72437c1b7928d07660fcc1f88933208a09dc0df81bb1c3a4a6cae982952f6e06248d996f9064e588a946c5ed23cd3e56b2183f512695706ad28ca4ac87590cae08f9506da24d2ae0d64309ba122c2e78f371ce632c449998b30cda34a4ae089371b1e41dc3c39463126a4a34561951f2566317cc5a8c4b26564b94b0a83b306e2453c94594892baa3f5c8df52e59e2632c4b218f370b9e122c69495c1126e363c7398e6d09ba518c83b8ac30f0e547cc598935256624cc9468c5f0cda62d4625932b125e09dc6b186c7193a34f44958b351f564b94a94837106de44d44d698312df24574c66969b2876395406b8fd6a5cb13742e7878725ca405483b8ac33012518c497951f31ba336c899866d104220743d892d9287a331c5e191c72e52512447d94fea657637466d89351a7a39ec861932b07660dc4767928b25a14cae5cc98091f7e4cac9198e7b1ac624d48998c9d12562cd49ac8fab169660149ef967f24724fbc920954f213659ec65e924d249e4bf4a2294a119a6575caca914eb0672d4cc1955c186da24d27cac93711b21e1c41890a6a5a71164b7c528da51a24d2b21d8b32c861b1c96989370ba2236441890a722fe1e1447d88ff1f2a590c96989371062236485387852eb219b4c5985d1126a0594ae082771d2e2d2c91693571ac61e246c786c7226661dc66d8cb1193a24cc9468c5f2a3a0ecc0b28f1311524b447e18f00aa3b5474b208edf2f92070c9368b371f6e4fd4a9a8fc9300a2f0c8b78c4b246a491426c93ed24822b0c2b9909b2cfe4f7c92393ef310244427cac92f25d63e54c5985d125d624bc49a975902ca20c433688a90e725cac98b90df21d23d4cb20976b04e64fb48b74f95aa3a3e542b9845d20814c5e452892f10ca4abc8f394a910024c5aa2cc8a921a20dc4a2c928aa63b193c98e5697908e213cb7a55c190623c4c73d8e7f10fa4ef47f6856f2c8222a49f695c122dd3a5e78991551ed162eec5d939ca4db19b493652d386da24d2b21d6430ba2501449a4e2f8e1a38babc2ce812f09590e694987719b632c464e89331a7a62cc49a8d63251a317c8999643126e363c96984d909be2b0cc048e9725a6136456198091f7e590c49b84df1fca3d8c6c798b3126624d4946913318be358c694987719b632c464e8d3d1e2609dcb4b935702ca5854b998bc306e253ac1b88bc32c2a0ecc0b28277158660248998d631a5232c464e8d3d1e2639ec73f8ecf218622a496898cd2e56446c9458fb71896575c88692d7289153aea7583710766059413b89331e2663348078f53319e40ccb7c54eb966e3eacc02923529d60dc41d981651266) (q (ReplayFast.packedGroup 6 0x57e2c53d4f7260a54a4a8152fd926a24cc1a597ef056a44cc6258c5f1962327496b8b97125e450c56198091f7e336c70e8d29166a3eacc0298012472490484d92fd26b22d2cb3f95f7304659f4925924f314e0db449a52fd993a24d4499834b2fde317c15a913318962e5c4979143158660247df8b351f566014c0092392482426c88c97ff0dce32c496b938f0b8a358c66d8e1d1a5254a41b4836d2aaa60c469e94f10b264bf4c498aaf1fc648447f5982308ba59f48b39739249653f2c53c92f0b8a3d8425893210d0639fc73d90c30cd6358cba5844d0b2641f444d98a7262a5284a2292231f6648949108d5b2ad6582469e54fda62a49428c5cc5322234444919571fae9612c48395739a2ce430c98a9440b1271b1c499834b125e12ac7f087b70fb6020483552d7925e171449a92d731261dc446d9134b12724d41b68936a5af4b5ca9786c7014e24bc49a89332232624c70e92d72a5e446447d88ff126632c41a58c9d18be2e5c4979143158660247df85c51ac624d466d8d29056a0b1c62591332e7224d416386e725ae446447d88ff126624bcbff971f1f0246a42c9952906e2453c820918b1f9653f2b8fc92f1c3a4b5ca9791192ffe24d415a913318960b1c37388fb11fe24cc658834b193a1b1c62f8b9722862b0cc048fbf271e029c6b18cdb1a522cd47d59805300248e4920909b06e20da41b6914f1f9634f479b807729e241acb8f8cc70f7e1edc9238785208212ac92792bd25fa5f9c55792552422488cc1194571f755ce64958b372e4e4d5c9728f811f5634f4b9c9805115260049b28b4b06e20db48a792392cfe3f2c03b92412bee426cc1192472cfa493c98a94a12ad649649118fbb244a48846ad8d512f3e0df48ed5893a1a24c149d182ef05e23f84258974d31260f0c45486c7125e5ffc9ce930b06e64222c49c92b3126453a7c0c935058e0d2ca7882ef229d46a6972892f2a5e4464bff8935058e1b9c499834b0d8e029cb9c88a906e2453c7e580772a9a41acb8f87bf20824bf47ba91a901fe03f47f757398dce1b1c49785c50ea63a643ab93470cfa6284c7088872e714466a028934a5af24bc2e2893525ae44643b888db2269446649a836d126d5f9e86195190eb61174043811b2fce1d42b0cd2251f75432e86593f7a4b251148318d3ca22f52149108d3126d14b5e49a817502fa029c49983a927f95c7e363892f0b8a1f643e897e90cfa4c849a390551fd641c474a971ea25734c4895510d82f23d64a9051d598be44cc9205457a44a59f4a2b536d8d824db2a6fcc4b2d4a2e2cb09967d249648cc9278ca524aa5e349118c531f66537c7ca51898cd641bc2729424a9bf4894b8b933124424be4a6f531798964c5a919d24b1972493c9199441a4aa5284911956b21cf3ecc6ad95a0ae1b584c84d967d1d8f491ca47d3151f53493ca5092552ad6412e9118fc59ab63eecad0d2212449629e4959167316e629aabac79b0f424c92909d21319a255d27d3cccf1f4d447e88f95a0a4af2d4cad054c7a98e495aaf6d4c71a955116a229256a25751146a55483997e3352925ccbd249548ce65e8cd49f7f3efc919522fa45e48ca91acfbf246948b69169234a447363c91152279b1e489a912cd8f244944f64108f57227947fe8ff8f6727ea2d4c90d95a117165604b09954f2cf632f466994a1288a35245d0921518a6319cb068ca51972333ca418d311a8a357489595ed245a48d491c93f12136491c927925921963f148258db69f8b3f14b398fa8a95b240449b58ed868e63b2719ce33125160bec178936a07f0e8c1d2971d21495cd6b9a903eaf17191cbc55451a8a23cba74bd2bd1d2d627ec4f8936aff75fec49b52b59cea4ad2c28cde130a160c6c188936a38f471c49856d18b8a5b4287ad0f512615d567d59754a36f0db48db588f8cf2623ac57d8af12595d267369748ab8b57144984f759bc23dd299ec0b92679480e9089202a89b137ca26510ba21624a29f1d3e3126146be2b391aea76348449d851d187724742739ce732959387eb398e1ea74f4e9c9a452119f6a48428fac2ef24ed4dc61779370abab544cb7854ebacae453a9b2c92f1ed24be43079364a9ff1a0426c94fea37f0474a45c04b287542d685a948b1e2658c270ece1d1269583e88f960eae33426c9245879877e61e2c5bd1670b6262dab94cc4b2e51387670e83fb07ea24dc2e888d92e3245fa8e3c8ff0d0a471ab99c81f20495ece40f87509c3b38741b689370ba2528a70ece1d12665ecca449733126e3b8c3c491beaf675ecc2e8901eaf6724ac2b4866b2f6624cc1a580a71c3a53ac49588990ad219acb0495d512660d2c0538e1d23ea0bb4a47931329e21b1c96787510e923b1c3ab88a72e1a05f4873570d86f20dec87396f92e1a5cec8a59441208a462485090f92ee2238443c91d4a9d724dc771979d2afa1e2419a8f391e015ccea4491f521cd5dae7f5976b0ea546fe8df914e9c3b38741b69888a6271b9c37195929c3b24bc2e28e1d06da528a70ec0a7125e38741fd85c512660d2cbf786c706d257541b689371dc620c447f88fb0f12387ca788751204a1d6c3ab9347262619f486f857131c14d1e99093469c3b24bc70e91d2a41b24bc2e2920ca62f314c888d78d19494c4e43c8865262547ee49b85d123393b1e3ad8ec70ea14b3649584552599) (ReplayFast.packedGroup 6 0x488c7d992252442356ca8c8de71d953c2670e92d7301e49cc94b8933126a0d2c1b6836f278259ccb275597a106207c36385d109d2118437295972f663c24c4392d10eae59cc8bf92a11ed54a5e49a892b134a0b141639297178624d416389331a523f14177914e9f8b24d440f86e72b220b1c16289a5056a4b9469e8d631962327462f89332266312c5a58b3727ea3edcc02922d248a490484d881f0d8e0d2c66d837106da4b54ab19877198e1edcbde9247095260ac92790c32c263f12c3bc9330696453c03b906b12560ecc0b29877063a0c8c1c29714b0ef24ac1d9816512660d2c8a7807724ee41ac97b838906465c52939d80f126a407c939883b107a4fec9a95273a4e6603c40f86c7126a24cc80f85d130ee0bc47f082eb05de555425796c32ce643449fd88a907865fc4b9997a910e561de939980f126a24cc80f939730ee1e1c3c294252ce64c1405680b1229d61de49a927306da24cc9e09673260a02b4058914ea4e7603c49a901f058a4fec93992d51e7261dc41d9352b0ef24d496b980f24e60cc4c3b5273926a4b5cc079273058e2694499834b06720bbc8a75273a7f6407c939883b107a4d4a939c32b30ef24cc80f86e7103e56449fd866b0d8e17441a598770f0e1e1482092bd1e723ffc2b78081251641ac82a87b7202a12a493990050a3e14748b758778dce207cac898772eba60d2c3bc81f0d8e1ed42578eb527f624cc1a59353257a3ce47ff856f25164154c3b5353903e4d4c839580fa5ae24d4053980f2fba53dc8b9914ea9ef603c49a836112665c2c15f80a729ee407c2e890a52ce654a4a81580fb01e24dc2e896c12a5254c2a75d25920955b0649a89332d8224aca4494eb05de453aa75d6c1126a24aca4494eb25ad5b0649989352d82522495882ef229d4ac6a9480a7256224cc9829673301e24dc2e88935272e5b04a18878507e60d2c19d8e1d0766059497286c725ae09dca1c9155126a24ccafe948902ca0d2c2e892d704ee029c454911b206a0dbc8a7807724ee4f4c83582952daa3cc4ba3831f30a650828aad6311fda21a47898edf310a45540c58f46a863029c95893052ce6603c49b85d12a5245f2b60c93306964ac4c0789370ba2029cb609431189644cc5619809166a3eacc029235126a24cc6588c9d2562603c3638c5f25ae09dc9c780a71ac6336c70e8d2910420d8cc0082f1065a0bac1778fe1237e1efcb61901521a222a41e083c32e3a5d3485a8d3d251a621455795ff2422560491c9241213652fcae78bc3280e584c190967d198a3b1ac00c66b126a24cc958980f126e4b5c13b80a730021e1c3c292bd29d660d479a817d00a24e1414a9041310a3cc42af96cd2a2d600605392b112664c14b39980f126e1744a94917cad830cdc19d96732a52540abfccd532dad50c649a8933252250c4a7592d6a86324d4177914ea563603c49b85d1256254a4a9852b1a5ae24cc49a82c724bd3f16b3e9255262a488ca50956b1f89603e1b68934a5af358c49a8cdb1c3a34a449785c525ae0fe4b3983f517865eb44998c9d301e4ac434084b32cb23b34a18963321222d2cbfc91e31ea62abc91496c112562cdc7db935725ca059490d98052bee34f4b93980128ba3da4b09932b231254a41e393c722fe53a42f49722a313317c363924121364d24924978d249e3294b3694a12ad649649118fb3244a48846ad8d53218621948c4580f926a4b5c1fa892f2ce65eb4499980f2e161714a949502a313117cb9956c1926e4ee4b60918909ca20ecbc55415a0025052c07c93525ae0fd449796732f5a32c456185c51ac6336c70e980f126a4b5c1fa892f0b8a59ccbd68933069638746948cdb1ac60fe47488c4b2e3e53c4a949502b01f24ac59b935725ca522469e980f126a4b5c1fa892f2ce65eb449985c51ee1603e1fc8bc330123eacc0298012c263274b3e8c4b18be603c49991332482426c1fa89372ce634a45a59529229e59fca1c95552bee49dca2e979f23153dc649b952906e2453c8bf80771ee15b4626e9462ae3f24bcbd68c9d18be5fe4899924121362d2c33586c719622b0cc04938f126e2f0c2e2971f0b261b94a1596d522f65b447458aaf0d063c243a890252dda1d5c88f8f6b300a5f0c8bf980128ba217c433961318a64d246a98d3d22215a4e65292329d2324d496b83f92ce624bc1fa97ad12660a5c748893525224b5c1fa96732f5a24cc05389a510420dc489d4e918cd61b1c49b85c52e3e11342c9942b22f65b4474586831d223c243a8875d0eae1d6c38086ff2d263dac8c1907d31c15c7e49b97ff2e3d4b5e49785c5126a4b5c34094fd25560afca97893302fa05d49598f6327f953f649792d70966171449a86c7103e5854a7e892f0b8a4b5c49a86c72cb21a0437393472f661184c5354fdb12a54a41b8953125aa24cc7f09304b14f207c259907328094b5e49a92d7314e0db4bd658a7a5ae029c49785c5126a24ccc53893525ae24bc2e282c729fa24cc7c0893525fa059488c92d7125e1714bf793211ec21a0c25891a906da24d28d4d74b0b2646a446a952922fd5fbe49a92fd02ca4b9416386e712660d2cbf786c725ae24bc2e298931fc6541c7f5928d2a52453c7ba95012aaa49dcaa6829529a953f6499892b2bfa0ecc0b2834b2a52453ca80955500ee49dcaa6906b07120a54b1a929b063e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b946fc93c30f6d3e36363892f1f1a11948308f8f0f0e54d2bc8cac3155a48a45c1922b12525a94bc88f712c1e578ebd795e29dd7072477555cbaae624a440295cb2a1d5b26b648ca49f5b2e0c59a8fb5171624ac9d88fad2fc95a4e694924b249e34f4b498ca5262a32e49b454319a5237c46f792f928615f9690a93cd170660f490a94a5a686544ab1cc2172c714a5649983e502820dbc1d984d9125e5d442ed8681252a41bcb3084b30ae6540c6ff904123c63cd47968079294a5f94abb4f8386c214647c1571f926a4ab4a974f7f9f365992c29ccb11a7a32e4a4198529e8f24d41e381791e8d4a265d68baf227e4a243128f7e9ee348a45c1922b2d4a5e447b8960e9d234f349a19518af1f57c4774554397062b0c7d58b8b172e2e844978aad245248acb5289292d7e550cbc78fb8aa2f2e0c5618fab17162e845569517242a57747a195a7212e3ee28c4c6f323994cae2b98ef4ac7b2e0cb1e983aaa2f3eac5c58aad12522e8490a95dd2f5e5782708ce1112654aee65292ba9d8f59cc97f82bf12693856a018e1502293846725829523654aee6949249249e34f4a20966d2576442270ace151c2207ca746d67312020d84746519f8742467a774cac3155a24a4b24978f1dd148463b89178a32f24cc14b83471f8a453aacdd22b24693b9e56c8ad7222a152c7735193a98619c48c9570787ca530c3389706b087610cacd55cb88961bdcae59052b1233274694980f1aa622341d08f692492493cb36cd292cda49ec9b4d4a1290a55ac698925926d26242700ce01232d487e6258c53243e61228dfd7152629487e6258c5318ce487ab49cd3d1a523314663947922821f6ca8c8c9d2d2560061a38fc4ae8f0afcba34f47a2c24342928d85328f24942c29cd29294255ac9278fa9222e39fca8c574781820d8485255c5839e40cc9f095c4a2ab612499a55c786c245748525335a4963ea49ef93352629487e899960ca7cb05b412793e4a3df19a48f752e99a52492c93c924f25d24964698921f26d2351493e934b198a331ca3c8d570fb654628ddd1bb218542ce4978271039e37b46f790b3130e571aa18d5ff291d4d8e5c18aad243657c49b18928b0775afcc1d9542ac9f593c7d4540f91ae503a70ece1d2ce65102b84ccdb2cea3ea464d9708a88f329498a8cb9288d3b2e9af8ca4a377592cb988f5d1f3e1ffc3b1880f2375467e10c919eaf1f5bbcbc750cbb07a50cc90a92191bd65bbcaf25251a94234a4924948524a2432aa37c21b28dd4d8e9b18e7d1d9548eeb94923aaa4f1ad444c9526a56320c4b30504bae2a4862af6cd332bda3c14a63904aad835214b6057db970660fcbed9484ad83588478294eaa2e734ccaf654f7ac9248cabd4d5a32c055c5684b96ef2bad580e9af9602a1cf531c87350499d0239e4497904109564cbc4ef9048abc344547dc56a790865a9a886d10d2bad5ec64948f5d2e6220048e450cb9a5234c4af693692442489486597b09f830ad47e05707ae0e57827e2c93305de41fac43cc9d27be3294899960ca8bf1b1ca9483711d9e3fb494593a31ca93b9e2a68ee6a86760f490a92191ee3425cad35727af5e5f6a90fd259243d3b2e5c195672f1e481ac3bcc9d24654f7e658924b1972520c7d455a1a9423d6ca6396212446356cad097b0affb5ff449b531f8966207c2b990730dca4c7ac0ad81527bd60aeb949602affb1dc48bb564fa62a565e64d967ca54f55ac88b5447a88e445a9f3d3e721a55d5e2b297569e134894bd85297b1965ca2919cc5f196248ca96bd3152e2e4cc497c5117a4b253ac9118d511aa63eec1d0911724493db6ba68f6ca467314c9a48c6724663294899960cb123488cc4851ff96ba2d7ca3f9367038e57f28a6d56b1ab648849249485249e34c4a638d452299448e698912323fd3e167c28f32a6674ccc7da5873abe261ccc165709a6924c5293bd133247557f618a831b1281443695d9278b07f3274499948525d23314663947924f20c74c1f96e4a5bf17f43da542f814e50ba80fd01f126a46dc1b6925aa22f3da488b580f996248caa20d2492cda4944a2050e7a446439ac48d5a11f653876924966d1f5161963639864a6674cccbd0560f9f564cccb07501f926a407c70e85d10ee2236c89a4e1d926a0db449b501f926a24cc1a5901f0ba2387415f98911c3a24d4499901f0ba2603c33592df05d60bbcb61952f24e6443296fd80f126a407c93992deb12324aca94989102ca0ecc97f930d2bfa0fccb39837106de453ca819753269a01dc93b835b20d60a541c496352e124a6a939c83d10764fec9a952df9c3a24d4499980f203e1744335910d126a0d2ca9792f302fa02b48a7510dae8224d4b3983f521ca44343c39424a21b24d48be910d25bd3876a94980f1c3a24cc49a92731256207c36392d7203e174494b8f09126a059417795552ce643448a7974d254d3c266588e1d25ae603c9399297126624d44958fb722664b9469e8b3727ea0ecc0b2881f0d8e317c80f85d1069632746b18cdb1a524e5c5e18f092b2e410479c836d06de593c96a9673287245fcbfe9241213660ac49a9273125605949cd9876b057331c3db9247095212cc927982b2c263b2c49a892b076624cc1a5836f2c9e59cc1b681652e4e407c2e8829700823dc416894331c324e14a2f4ecbacfa4c54a50956b24b2) (ReplayFast.packedGroup 6 0x532c7638c5f2ce60ecc0b281411202336c6b188fb11fe34f48998c4b1a522ab49148b832b3624a48ca86c7126624b4a6596732c2a059448089290c72030413994f52c2e41f479a82c72a7620848688459207e47348e48eb31d2a3e328cacbc3248a490484d918d0dce0b1c92f892f172e5e44b09967d2496493cb5c8d511aa65cc41d0888d1ed24c54a50965d2ad6472488b867119722cdc65295172e515ae69258ac3125a34a45c18aad12523ea499a93152e52331466397152a2e1f44b078b371716115c8268ba12d71463664e9133125a532c8518ec718be2ab49148b832b36312c922924121361b1c658893306da4744b399615076605949ab890119b6358c47d88ff158634f4694922b12524344968939f078a0dc4767915d1dce4294b07835d17165a945a596132432553cb3e983d2496314cb949155194a416cc2981bd04ae4632b2ec45908ae114cb2e9194a19744cc62f8aad24522e0cacd8c4b248a490484d892d172e5e44b09967d125e2b0c69e8d2912523874652972916964ccc5c58ba1219541f60b280c104e6585c16390a4a14724b4a65890119b6358c47d88ff2ce62b0c69e8c4b1a522ab49148b832b3648ac4948b351f6a5a9491c90a31786584c9f8907d100220144058933193a426cc4e9593057e5334b3e892f172e545cb948ca530c224a483e8805193a59cc405892d2996240447f88fb19b6428c5e18933313a564c15f8b35299a2e5ca8b9729194a24bc62f88011ac62b0c69e9133189634a45c18aad117a2d2c90d8cb1269632e46a88d532c963d741d095ef1dce513c9d28f692fb6448ac30d3df1aa2354cb25888d1dce513c7dc95672dca49eca4194a12ad632c4c309116b13b312c55692291706566c9158b351f6a5a9491c961327e2426c6b18ac31a7a24b4694892905da0bac1778cb12d8654bcc4e507d98962ab49148b832b3648ac59a8fb52d4a48e48518bc32c264fc4494892d299624ac33884571202336c6b189d911f623fcb398ac31a7a44cc694907d2682560c6fb8c5f257a553cb59836d2c9e58ac65887712282491c5a5924f243e137c9f68fe52652460488a8fad2e5249dc98a94a11f5255acb98911728165b2465c521f955a486c8998c4b24522e0cacd922b1f6a5a9491c961327e2553cb599247171624a422b8d3d1a5247247599731264e3ea4c1e921f2629593e49690a320fa0db48998c4b155a48a45c1959b24562cd47da96a524722f0cb0993f1299624acac18c5f2a9e5acc9a089290ce2115c6fb92bd1202336c6b189d911f623fcb398ac31a7a34a437386e5273a3f949948cb10ee245049239181249e593c7b19251193659f498a94a11f5255ac6a991171dce43cc65c564f9a7a34a449491cd23921e8cb98964ea1e73eb498b52518ee21e5c9d197f6a0fb312c55692291706566c9158b351f6a5a9491c90a31786584c9f8892d2996240466d8d6311f623fcb398ac31a7a34a44948933193a426c1b68cb1313a3a3405f80bb229d6276b3e924b313a493c6a88d53111a3b9c1d08fad20633da4a23d729288d62769258ac3155a24a499a97291f5246fc7d6534b98962ab49148b832b3648ac7da96a524722f0cb0993f1193a426c5cb95171696632490d924b249e4954b948ca51972520ca50956b1ab64d2c6ab8d451a6260fcbd797daa14724a449694cb125619c422b890119b6358c4ec88fb11fe59ccba086450ca605e406090a3313a20044028933193a32c4363836d20620dc4819928b21a24e8c81d88a92a0e0bc498586fb20f940c68998c4b155a48a45c1959b24562cd47da96a52472317c920909b171624a449694cb125619c45618d3d125e2e5caa18ba12cfa492c8188d511aa6592c44483a121625a24a278f691f724c54b24982b24a140c68998c4b155a48a45c1959b24562cd47da96a52472317c920909b2a8659f492586c7125224ac22b8d3d1a5240c47d48759114a225498a874f21e66304c5b589da14644cc6258aad24522e0cacd922b166a3ed4b529239125a532cba08c5f248219545c58929125619c422b890119b6358c4ec88fb11fe59cc69e8d29239a4724759973119626274993848d0ee245045a5921b2c7a553cb59924706da3ea498a967d193655d43d1879923025fdc7588fe4b13b24ac494892d299619c432986552146627485c86c7196223ec47f845723925cc4759904d2266312c55692291706566c9158b351f6a5a9491c974118be490406081791202336c6b196731a7a34a44998c9d21360db4818837120664a2c9d192d11d323b3c9844eb18e4a5132818cb83155a3ed45c58ac3125224bc5cb9543174259f492593351f525ca498a97152eca3ee489f9648b13b24a449584573139428e49694cb04e603040bc8653125224ac338845711f623fcb3986e721a222a4851949b10022014818903b0de224cc410963105e243cc83e905d2fee1cbcc608eb1218e3ccc43587d321423b7aa4dc92d2ce6532c0bc86e721a20f141e088a90dca19540608929125619c422b89d911f623fc8e691c929361dc4246939d1fca5fc42b98fed2302402c4978f0b119a1e546fc9695202a42d2a4dc6c7125224ac22b86550ce23acc8e491cd2ce6434445480c10ca623ec47f8901125a24cc1f290a527460d74b18974d1d2a3e340e7900304a6526ca868f4b2a1e050c8c291dd112a)) (q (ReplayFast.packedGroup 6 0xdb4b4997292a2e59245e18fb907f22b6456b94772e2a150ca8c948e9e7f24a449694cb31ba336c6588c4b155a48a45c1959b24562cd47da96a5247224ac6b18933193a428c5618d3d226634a42ed8f3f06e240cc94593b109be1374bf6905120822d2c874857324365fc4c7494cb1ec609dc02b83612af204341d39536b1d3317c920909b31d20fe41f983f11786584ca6f967d22a63542c74d0d102fa453a9d8c92d1e7e0dc449990332516532c2ed892931ba336c6588c4b155a48a45c1959b24562cd47da96a5247224ac6b18c9d21462b0c69e91331a524ab45a5921b276209dc02b83c706c254dc08680bf229d4ec662f924121360db49d883f907e60fc45e1961329be59f46a891531aa54ec666d86c71ac624a44958671193a24cc86888a927625efc255880b2b260bacc748fe0a76344cc6258aad24522e0cacd922b166a3ed4b52923918be490484d921b216e24ac5618d3d1a524ec4b3e924b2d26589c8998c4b155a48a45c1959b24562cd47da96a52472317c920909b12562b0c496924b2d265ca47579477025202247d690b501822f0ab13d24f2e522b64b1393592e4d454e87f9693073e593444591532e514ec69148b8324562cd47da96a5171624acb1e96bf2a2651dc9d84eaf958634f46948aad1252544ca8c9627237e3ea279fc92d2996176c49498dd19b61b1c6588c4b155a48a45c1959b24562cd47da96a5247224ac6b18c9d1266428c5cb954327e2426c79f84df09ba5fb48288fe516961e24820978b21d215cc73993292042229c4528eaf12524f1426e84df1ec6176cc6e867108ae015c1b095790e861cec3a38729021a558cbf99015101619f43db91e10e263bfc75c889b0b3e3ccc76091bc9d5f59f4b4997292a2e37bc5e186431d5d3cfe64e8c4b155a48a45c1959b24562cd47da96a52472550c9f8909b172e24a449694cb31ba336c6588d63214634f45a58f3f166a2ab449490a3125a532c4958b4b2436327462592291706566c9158fb52d4a48e4aa193f121362e2c5cb8ba10bb6637466d8cb11ac619c44998ac31a7a34a41fa82ed2e3e59f49a58d511aa60e7c44683a1111661cc7cd8f69222a3ba498a972929423294ab58cb925d25b94748920aa6971b1c65889291256115c59a8c9d1a7a34a49a580c1229a5efc25591f729a21eda79fcf3f1252428c49694cb125619c4ba0916528ea164ca9497fa9e7f59f492596932e52545cbc78def17865c5c79f83f928624d9ab93d5252e71453659a95432cfa312c55692291706566c9158fb52d4a48e49f8909b172e24ac5618d3d125a34a44948def2e52329465c9483294255ac8a692e928f25c54b7295132e4e482a6f7cb35155a486c5c18fb517162e844958ac32f1e5c5ca9295132bca37bcc399648af1f2ab490d8b831f6a2e2c5d0978ea14724b4a65913318962ab49148b832b3648ac49488ff11f62764851814102ca0ecc7638c5f232a201465887712282565c8ca914119624d0449694cb21463b1c62f9673076605940a0890119b6358c47d88ff1a7a44cc6258d29155a48a45c1959b245624a4b4095b71d2e2d2c99996a524724904aa393412b6e3a5c0b289d911f659cc26f93ed2fae3f9487485731ce64ca4bf88ed5220a4342aa3d54723de432c16394f506da497c5e18c9b2e19432e5cb9133125a532c8518ec718be312c55692291706566c9158929232a56dc5a593332d4a48e492093411d2e5a048a08cb12ce658541d9816526ae05044808cdb1ac623ec47f8d3d1a52551c37382c72f722f0cb09954f2d66491c1b691ef21963ea464d93152c5648eaacbc92f300653d491c8bc32482584caa796b3248e565c6a88d532e625974845888d09be13744e597ed1fca4dac8e591812dc21e743ca8fe3218646ecbfb93250b6e1cd48de5597a99659ccb0a837122ba45046588ec71202336c6b189d91a7a34a4acb82c724be326cb3e931506da3ea2acbd1410ee232c46b18d3d312a0dcc7d49181262a4944acb508b92522014b9891ef09263f728f7c9292e6259748f791baaa8f4d04968900f1d9e15cc7f1939d1e5e551c7aa908aa20b1b9c8824ed59daa3c2c2d08f9324e25ba2865c90119b6358c865562b978624a4402892d17062ab49149517166e115c33895332c562d2caba93332512516a8cac92d2996428c7638c5f2ce658541d981651202336c6b188fb11fe2b0c69e9133189634a455692291706566c4948933193a4654400880b19620db493182c724be24bc5cb97912472490484d97b91786584cb3e924b249e392c69e8aad125235446a9964b2e620e84446944f15b23da4b079315171652845d0956b242a60ac88b52638d8e24cc1f29615076605940a094cb06e64b449cf959306e20bc4177915d214e517c9d18f0f297639e473e87bf11ce498c3ef832305fe586c1c74e4ba4962f0c1f2892d26ae05045618d2917062ab44948fa9266a4c54b948cc52e2a392cb078b8b17424632bdcc0c12f715ae664e90caa31b2d2ca195195993a24cc49694cb21463b1c62f967326ae240466d8d6311f623fc5618d3d2266312c6948aad24522e0cacd892906da32c48ca93af09be13745e18fe5248a463492086e7058e426c92f892f172e5e445a59613266659f45c5924b2d722e849278d511aa60e7c1d095ef286640c28caccb1125a428c499836d193a) (q (ReplayFast.packedGroup 6 0x637466d8f3f22820db455692291706566c625958d29ee24aca7a8bc3248a48ac59b8fb52d4a584c9f88b8b21464d5c1b893411a7a34a45a5921b307a314cc0c9857313e568cb3498b52492493c70e90531e6a497c64d8ca51ac65e44b72966c9c3b54a487b579186de634ac4fd52922bd53de496958d1e7e428ca658c4b155a48a45c1922b2b06317ca7b94f517866254c4f8b993006584caa79133125a532cac18c5f155a48a45c1959b189653d45e1924524825accc4a892908ae19c46fb90b72682201469e98dd2282336c5a5933317162e8490a972924ee5e44a7a94cb257a358c49486711a525efc816902b20a64e7479a8f55218638748d08ca4a9ef24b479f836d299624a422b86711bee4d048519791166a2ab4494892d29963cfc9a084570ce237dc5a5921b31ba336c8a087712266560c62f8c4b24522e0cacd922b1f6a5a9491c92411716428cac6836d313e6094aa796b317322e8495e8d63216e201469e8d292a665efca7b85e520a64e7479a8f55264e430caf896492e5249dc70e8ca524be326aa7bd2bd100a312cae491770dca3d543d193272186326caf894f6a343497c64d579189be426682995c8ab1b24b4a6590a31e7e24bc2ed836d2a5243dac4fd341125256dc2ed92bd281a19c422b8805313e5ff437284df221623343ce87170cc6628633e98a09e7f428c49694cb2266312c55692291706566c9158929126632741f28f3f02824d5cac6816506de42647b193af09c2137c26e97ed1786336c922979104ee0dc4819925f2df20144aca8cb10d8e358cb0b8c5f2482426c8d086c702ca06447f890211ea63b7c81f81b8a3432cdc7da8b8b2d4a584cb3e96932e5246847ca561784ee05941e395ad1c9a37c4ae98f0faef63deabc8cc9d155a48a45c1959b18963cfc49694cb21324ebc5e19245172e5e44b0993f1213624a426f84dd1fca5fb4851892f0bb645fc2708cdb13960594ac69357028224cc1f28ac32ff64f1c6b18b4b21d215cc9998f0f1f125fc45c588a7114a585c49694cb1252426426f84dd1fca24bcbf690a32ff615cc7c48f390bb65ae41f989a52a062e5c79f93af178613841b781652b1a0504890873b0e52202c9b1845726aa16843895363966e56749b1561798be59f4b0b8b3708ae5e2c9aa9415278a4ca42d0867d22364fe482c8efd27d244541c7971b24324dec1cf95f1307a5a64ab3972925755ae664e8f3f125a532c84c93af17862e5cbc89613125224ccabc967d21465fb426f84dd1fca24bc2ed917f09c2336c4e581652b1a4d5cbfd93c71ac6585c8748573166e3c3c9aa94151f125fc422b85a11eae1a0c33e88a525a2446c9fc86e70e261d6caeb91092d7142664998f3f06de24b40b290a32b1a4d5c64e94cb1a7a44cc6258aad24522e0cacd922b1252426462f8e4b29ea0dc4819925f17864574b7c8f3500a256549228cb124826374363909b19b658c41fa8d632f1e24a4c6e8cdb2266317c55692291706566c6258bc3248a490484d892d04ee05041f28d29245619c48b28195208254ac892943b1d0e57fcabd85492bae491c927925524463ecc91292211ab655aca5093152cfa584cb528b4b26655e3e59b8fb517165a94b09967d2d265ca48d08f94ac6305941b7925f2b2a0dc481996f92516457413b814107ca0dcc96890a51f123fb4b188edf0376063489295d29c97327484c8e4b166e550cb3e892d29962e5c851892931ba336cbc783f507f2633abc7c929125a532cc6e8cdb193a42647258b372a8659f45cb90a306da633c494892d2996637466d8b372a863cfc0a090a32b1a0594ace8c9d2266317c6258aad24522e0cacd8b972f2248e4920909b125e24cc1b791d126ae34f4694907d06ba0d8c5a5905b2f1e358c91958cf9786358cb0bcc9d2a2e5ca48998c5f18962ab49148b832b3624b4bc892392482426c65896929c970db449689292146532c49786711c960fe48b294750b2654a4bfd4e4b925224b4a6598dd19b60db45cb8b83155a48a48518b4b26662e2c5d08d6328323274899909918be312cacd97912472490484d89331e7e0dbcac69357158634f46588e4b02ca0304b0b82c72a76014496898cf1ea6403a725cbc32c2659f472596931aa2354cb94839f286542664998f3f06de24b40b2958d02820f9402b83c7213209dc1b8903324be3df4aca8e4d1be21b1cae9977b2885426679f892d12660594851958d028224bc5cb90992eea42641fc94cb0bb654a41b083c700ae0dbc0b2958d02820f94a0c92c51fde38a474496d906e2063c86f915d1c2a574abbacb372b3a0fe45e183f326c724cc79f836f125a0afc1b8915d1ac63274bc896131896545cc648c53155a48a45c1959b24724fc484d90a306da54a4a6585db2a060d848e89357158634f4694892931ba336c19d83411696416c9b19775301d4266a6582bf2a520db47cc836106de0dc48ae90989e7f32746258aad24522e0cacd922b166a3ed4b52923917163cfcc1293f121362e645d0892f216e24a449694cb31ba336c6588d6321462b0c69e8d29291e32746258aad24522e0cacd922b166a3ed4b52923917163cfcc1293f1213624b449790b7173224a4a6598dd19b632c46b190a3158634f469497411786545c62998c92496493c1b696932ce2559c7dc8ad915ae5bbc2a197391696613aa47d67d2496) (ReplayFast.packedGroup 6 0x1b94a7c910b0f2a3c4cb2897f6ae1324b4c3394052b1e0efc9ab81411fba2b0c8998d29155a48a45c1922b125259cc48088ff11f644b47639713126a358c972955919b60dc4454898d074a317c8cb8d3d2cea5ee465893410d8e5df464d8bc322823b3c8078ee71696583c90c8b8b2d4a5e8cb1e987d24824d2484d924b262a493cb8494a1211655ac9f691170ae65ea2a02c9352c125012b05d60b05a1501649698671fba5014b018cdb056a2ab49148b8324562cd47da96a5125224ac3388457158644cc6948d3d1ac65564658933d17865e8cb099595100a560c6fb93412282317c8ea92bd06e22d2c90d98b12d1e5acc92390991e6a1b9426f8f551d6651d4861892f2e120fcc1f88f7f193640cc8a74f7f9a52491c9278c5f24522e0c9158fb52d4a584c69e8ac326925a4c98a935f294255ac92c92231f6648949108d5b1aa2354c87f839f111659347bf5595925a619c7ee892b280a580c99e86c72ab20ad41d889290ce2115c49983e5052e0d1c7e2952906de0dc48a7915d2d863cd4aca80512bb60e8c70491b10f120cb4a8196610bca414c497939d2d8a4e4413b9151215e1c1c3848e131c6a405479887b925ee3a1c8e591cd0a923aecbc58e2ca3633824499829707ca1b1c1d8892b23623864ab188212db21e149e38ff50f7e24bc80a8f5104ee37eab6cce190ce2414c95e8f2f22f65c6cb6c8f3126aa050c70855dbaa521b1c1d8952f27463f2496887892a063b3c2f285e7273a4c2a704c5e70f0e45f299ec6c72ab20ad41d889290ce2115c06081792e820fe4968971306e63b3c1b8933d277659d49d187892a063cd498586e120a54cf649988051bee4d043b8915f21ee4af4829892f1e6a1b94a7c910b229e4c2c7898e87267a3824aed5603b1ba24a2a02caad24522e0c9158b351f6a5a944948fdd12562b0c8999867125a34a4b39890111fe23ec4ec9713126a358caac8cdb06e245741b482b51a7a5014ac1877118be580cc338fdd126a0ad449683712ce65c4c8ae892b280a1dc4ac18929100a0da44d6955913b219c422b81790caa526c96891cd1d661b1c767913526163f8c3ca8821266e5a547899322ac072f0cbd19613248232c48a091351696494490d8c9b3162426c9a49247262a493c7d494a11aa2354cab5888b073e223477391171f365994b015405925a3f74c33893506d20ad41b896732e2645744d695292ab2276447d8901125219c422b89331f9250147e68f87214a1e240be88210d8e429c82e90d125a21efcb4d903f28be3c5474c8e9529761bcc8e588e91d4a49ac75b5873970624bc5cc90b730e558c61a38fcb067562c655698b09c27384c1968e189fbb3c444965009a2a2453a788d4cb12695a8eb51892e9d9b4204a114e8189b64eaac33d867126962c67d694773161619e1b49866b1632e0c5568b351f6a2e2c495983d31623a04a895405aaf23a34b8f55e19bde3a049a19649309f2cd45568929309e5782c58cb83155a2cd47da8b8b125624a47d698b1307961cec3995669e7f14bcb8158539a5232c4925924f1896314c69e96731d8e5ca4652915530a632e46a88d5328f2520cb48888d254d619e49a98671e7e24dca02892d1252532c26c8ecd0f12207c36387bf20ba4cb480a84af0a2214847888805201205040b283b31fba1e54a9490a69e2324a449694cb126e6374363881f0f1224bc1b8827712660f947e58f3502fa014416395952a763f948538f112c6224a422c84d90ce24234abd88091f1e49bca5d5631925605041d996312ce6540cab985e528de3ff49ce95d3259e5decbd5570388be5c0a766c929125a532c79f893731ba336c3639405103e32c426c8c4b155a48a45c1959b2456619cc019239125e358c7668805268260a43b884af0a221efc804915716963edc0a0935702ca0ecca7a8b3724363f745e1988127de568c3cc879518a64fc4b348c9b214e6064c2b98ab1fca5a4c74b92169d9b358c494892d29963cfc49b98dd19b632c4c33892f06e2312c55692291706566c9159803247242dc5cc9405126632741f28f011d9a24a4c6e86c7103e136422b867127f65c3cb3983f922ca4d4c83990410a225d747154ecd92562cdc9ab83b329ea58c47da8bc32ce62e2cb098ba127e2485484d8c5331925a4cb3895a31696486ab87c92908ae564c405908d0a2a1464854952f21a222a481255339252136433893fb2a66414cb8750a982f26174b6f58679e7e24dca0298670f126192804c929100a24dc841892b2012115c9fd908d281a22547f290a9270d619e49a8f3f126e24b4a6585db280a1a0449484d91a7a312c6948aad24522e0cacd922b1ac66194aa8986731ba53fc3c38933193a336c1f28b4b26662e2cb5292391d9a59cc1fc89a507e6629495694d91786530c4958b372c264a940a0935707660dbc90d93f11bfe464ca948371307a426c8849295246654ac892912106063cc4b808399071d3b36aa8893330ca1e1c494892d299653fc25998dd30ce176c3408ecd06e23c04ac9880b23c6207c36384b30f6e61943c3892929fe619c2ed84d90ce24fec93992bd2f7e3cbc8749329204d478e49583b32c613b3640f86c70f6e3b34b2c91e326a64e7475e8461242e4014c2e952e9e7f0db449a5405a80a24d2af1d5e324315016a028f3f1269467e0a081bb233d3cfe494892d2996)))) (q (q (ReplayFast.packedGroup 6 0x21a449b883125064b443a393ed2ce638249c954e5926e53943c28ee2aa172d2c5568b3524360da469e8cb1245224b49999805246a312cba38bc3248a2264494937f0ce2115c66d8f5d126e44cca9392832a163274a728d6315862e0cc5896a518a6584cc0c981727e25accbf2951f29d65ca465296caafcb44cc5569229125a2d2c9999805246a312cba38bc3248a24a47ae937f11320da449b928329ca2e0cb52961327e2115c338950b15862cd490d98b118a66064b599527193a605cbaa8d63126620c469e8cdb125e2e6485b97e5057e0d8470396970bce1e1c70491812ce6591c17593ff30a95b2e65c9206aa3f24dc941912927da176c22b86711d921b1c41888992d2e1e1ca8f95d92a6a3f8c39b96cab0ab216c82c5697a50620c444c867108ae5cbc2b093ed27264e743a3872b2d2e3fb2a85c89925064fecc2757678ad2176c941892d0ce2115ca3192bd2ece413c0e198b328424b0e961950aa33b24dc2ed93612daa4672873c9370bb64d8481654eb993a5ca465296452d1652847ad94eaa40f32745568929290a41ec6628cc728f25c54b728f5126ce481abf2d68b170632746588ba12fca5ca4652964519723c14a50983f21cd505e15f892d1252381ca0b96dd30aa42a47e596731f05613e829984eae8f24b4060827329c6093c7ae893726fe24b4ba396eb1ac63c1469e89292a4e24cc8058ac3250632c464e913318be2ab49148b4b2666601491a88990ce2115c66d8c4b166a3b2490d97552b0248e4920909b29ca2e0caa189291eba4dfc49680c104e6538c819893710623db44548fed10a621347f39460aa8724bc5cb9543174259f4af0968b1bde5ca4ad08ca5197241eca4296e52e2a3da4998923124155396a7297492af93db60bc83f92eb30dc4c5156d1ada25d62af0cb8315862d2caf0892c9bdf2d2c49693152c8a33146638ca50fb637bcb94500b926e24b494180c104e6538c0bc88990ce2115c9fd881f20a61b1c9a990d520163d4c0c78f6d279d5d1e1fc97472fa156c64f59176a9d73c14a75537f9262030449a83f926fd5bfe899967aa1cf3d6ca75d62129d659cc87356af925e1e14b579040b10f327462998c9310d4cd69258aad12524cd47d49671262a559c6628cc728f25c54b7f8fbcabab553cb3d968b266a3ea4b06931518ce51e4aea8c52a1d7336cb45924f2c8a4f7ca508d511aa655ac4469117196232e2a08d4171a7a49549118fb3244a48846ad9621290a32e4a088ca4a9b75214a6d907ab10f319cc434e9b925219b496d936aa6e71714307857126e5611649785c50c2212ac02b9844a26f24a44999137092e201474d5483914a4fe2970d78525c15e6695e9393107a4ca29c9d2bd25863cbabadd4632ffe53e695e8f2f273a53e2bacd2832eb144de4998805226d3b264958e7f1cf64ef444c8ec8a1e324a43aa8fe321e25d6a79fc4531e7d3a7690c97c29d433a844944f0f925a09dc02b86c71e1d3a862298ea11d3a4e4aa32cf43125e17140888f9d28ca5e64799507ba4f641eab22d64529055a2e658924aa21b5a44886968aa43b21f490e5751903e24bc25986c70f6e1a042ed975121d65a8cad8931ea8672b0c5c18aad125250ccc1e95e3242945a612780c122d14dfe9bf892ca94b4f34a52563797062cd45cb8fb9125e24acb1b96649ebb0db449a584fa6a6402c86a4e819d02556449b5873aace61cc7a1984e9e8b416c7a28f5cb02f605cc25548d926252349bf502386d224d2a02c8212fed3fe67fc8f9e9fbb1e448ec5047a86e411a740d8671d020efc0a08fdd1252501449689352ab2059481184d9232e20149a0881f0ee2456cbfb84af2132485c2259529242243dc3ca86333085465e49698671d0224d4ac79196a04724d449883f920454db640f878526d93a06740892912563f74a029867126a0fe449884d922ca582449593fb2082207c494867109b2115c9a986c72fee39d437096c50e0e1c2482196bb20d23b2483a90ccb00324cc14b98009d033f74a029867125a24a4740892b2e56136433893fb1c5e24d4363881f056a0ec4ba08e3711525df4767902508be39543b887891f8624ca717ce2f268254cab95d4cb12693f76c33892d2ce624a4a028fdd2e5622a4972893506e20dcc0b297132efe0efc0a0881f0d8e3b3c8078fed204a5d34230845f27ca240447d89d91caa1dc43c487850f0e410449996412cb20f9414b8fc92e0e0e3cbe497eb20ad408e49a837102ca5cacb89893127ca093ca4b81ab20454f9649a82b512624f94a4b937d26753f76a029867125a3f7449593fb125219c44ec84d92a52115cb398e2f2e421dc49a095c31bee56f49a98e9726513f7649a94cb125938be49a86c7103e24a415a83b12e2624ac22b893307ca0a5c1a38fc52d865d14968939f1d9e403c812845f1caa1e248208e2f2015501649a9539125a619ca02958f2a52465c7ee970906da457c497925f19362e0c556910b166e3ed45c5922924565a94c12959b246e0dc41b798d323aa426c5cc94f51786545c62f93a7229e3cdc0b283bf02824a4c9a08d3d26ae34a449498dd0ee2450484c8cdb2d6243dc26f8b4b2b96486c10d95a32bfe4d7c6528d632881442e4969867280a563c8cb97091fba5564a94836f06e2453c8af915d125e022c494934108ae19c46fb92bd278a20143b8909922f2) (q (ReplayFast.packedGroup 6 0x52c2c0dc2bf06c224ccb1c892f1eba24dc9bf94cd30ce1744494892d1c0e0f1c13b805730360ecc93293951d8e0594bd597b51ea654a41b78f0f0d8e21a48bf97532aaa45748908f0711aa233c405979122ba1744494866d09b2471cb1493871d0e4e24b3192d2af235e44b0b81892939606e4948f5d126e4dfca669867125e24cc15f83612c72358c64e8aad24522f0c4968b4b2666606c62598152c264fc484d805704ee0f1c7038b990ba219b46948cdb12562cd422b921b282e34f471c82bf0d8e015c1b09639126e174449484d9284a59cc74695c72a5e041407c82eb256644f4b874e3995865d545d0987f31925a2c9278e392ce65b549038f6309ba42bc8b18fe519621e24820978b24c2157ca5c9329101647747a9986d233616f4b9c5207925224dc2e896732daa4594a9498309c7324cc15f836f2b8d505e703892d282e0dacb6e98d2a84b24dc83b9165284a50ac41d9830a50f09cca71563987f20304852578791a2225cbc35747aa524552a07c9372b6e503a8aac93711ae5f2abc6ccb12f1a4552a66d37f1eba5334b39988918962ab49149747166e3ed4c02892b125a4d5c5a5921b2bee5604a6683f91786584cb1c8f5d126e4dfcb3992871c721dc464e967d246a48e49f8909b1ac632c466d8929170661f4b948ca519724b9469e883129d648749039485158653fc8b35639a99a4a1c7ae893726fe59cc97288310bb61b1c8bf8929109a216c42b8873221e1cecb7a5287a99a59cc7ae92872c72312cba3892b125a4d5c5568b371f6a2d2c90d94cd07f22f0cc408c5324526014afb95812c26606491a923927e2615c497937f2ce605946588cdb1eba0f1c9ca8277206a4be49368f0527d6491c5c18c9d2b466324893931529423d6c6b19410ac73312cba3892b125a4d5c5568b371f6a2d2c90d94cd07f22f0cc408c5324526014afb95812c26606491a923927e2615c5cc892f26fe3d74b1c892f2dba4072b1ccd3d27d649b46b19638a50f43b449954cda6fe3d7449b8929299a137426f92872fae176c94193ed25ca43a42b9884d10a64c748bf57d792524dfca6684df09ba5d1c7ae89372506414cbeb8c4b2e8e24ac4969357155a2cdc7da8b4b24364dfca6693af178662046299229300a57dcac09613303248d491c93f130ae24a426c892f17322b0c6588cdb1eba55e4b949277240a24bcb6e901ca40b34f49f58d63193a53ac6528cb920f6521490296e4afaf24ccbeb9174a40b5c5490254cda6fe3d74a6692cd18be312c55692292e8e2cdc7da9805246a24ac49693571696486cafb9581247244cc920816526fe3d7449b892927de4b9469e883127d648746b18c9d213658f49468ee33112435c3c488ff11f659f4acc88a92f7246fc49657b9ac2a43441b8838b0dce0b1c945892926fe19b464e8cb119b63d74bdc8fc51786202ca2e8ea12e5253ac8b38f72ac7b4b3462f8c4b155a48a4ba38b371f6a601491a892b125a4d5c5a5921b2bee560491c913324823d749bf92e527d6327484d8d63126e4fbc418921d1a7a336cb1e967d2fb632c49f58c9d2cfa358c49b8831243a34f4496935702ca336c8b4903317865bf4c3e88a92e5253acb378fed194a3d4c65c919f30715f6e5cb97512fb6611c5e154cda7d624caaccc92928c620c490e966f1fda15cc849939d2eee5662c23c0c104e6611a74dc9370ee23a6ca5850d7ac26608ca7a8bc2a7df4b3462f8c4b155a48a4ba38b371f6a601491a892b125a4d5c5a5921b2bee560491c913324823d7449b937f125224bc5cc93ef2a9e5acc86b892f2dba407286bcd3d0d8e358c9f590d7251a3b8cc4487892c2a46fcb8e94cd2aa5435e49681652c7245a45e151bf82ca533486858879962492c5568929310e3ea48df8fa4a7d724dc41888d70ee2429a80ec92f06ee40cc80e52cdae8e24ac49682bf25fd40de44c892908ae41648e497bf206e1ac439d87311e6621cc42792ccabdb59cc6b195ecaa1724dc704902cae8f2ab4914892d16964cccc02923518965d1c5e1924519b64dfc7ae893712520da469e88312a164d5c9f585db2252528c64e90d7250648749f68d632f9a3d7449b937f12525d1c1b4950b125a2ab49148b4b26662f0cc029235189649149f5928322524fb487388fb11fe59cc2ed94a3126619c4c4b88a920665bf2be6cb9730e25d44b09967d2fb6412e946975aafb72b0c64e8aad2452601491a8c4b248a317c8999241213632c47ae892917062e2c5d094332e5253ac6528cb92fb6412ca4258978d8e20c449484571fda59bcc4b887710f2424c2fc904f23921664be693f8adfb24b40b29758a1af24dc2ed94a3126644a4496816510620afc1e390d72dfa3cec9e396732322571c0c98e2128415bf649683c702ca19c449b93ed21ce59cc8c881932f6a50847ab8f53209e400495e53eb925a059449b88311a7a2d2c44c8671189624bc5cc981504ee584c9f890d718be44cca9392830d8e553c6b196b32c72174446c856927d64a34b7e8ee311fe1e1c95e96f7038653e486a8f5328424f3c454974d1fda203c43c909520e23b84c5c5639993a44ccb3d8933125a09dc0b28cb119b62e0c8e890b717162e8490a972929d6329465c83e502825214b1c8cc5198e5dbc19091ab206a446c97c50d7925a09dc0b2893710620afc02b97b50d8e510c0c98f5321ae) (ReplayFast.packedGroup 6 0x486cafb95812472490484d914321ae59f46b18d3d1a52336c8b28b97174261dc496984720ed61de5e19633242a2b0cb948ca530ee35446a998ad312145967ae937f299a619c49692e51d3641dc494928d12661b1c81992daa6d724dca31974b1ce25d6ac12cf5d26fe5334c33892d25ca3a6c64e8d3d20ee4d5c556922916964cccc029235303644cc62f8d2919b6312c4978b99302a48e4920909b304a59cc1fc89a507e60fc45e196132a9e59f46b1936b12523d749bf8937299a619c2e898252ce60fe4b6a91652a5260c29b5cb37243657dcc408ba12e524dac6528ac330ee354487f98912c9a590ac12cf5d26fe5334c33892d25ca3a6c49789330d8e24a4946907720664b6e0b292db017e453a96dc371207e628a83bd4cd30ce4dfc7ae89370ba224a4495907725b659cc1fc96d526321374ba552dba0ee2d2c5568b35243624a44959229125a4cccc029235299a619c9bf981b2266317c7ae89371a52336c62583690d8e5ffc6b192db09b2137426f93ed15864e74ba58fe520824d04b6286a72eaa23fc47d86552d3e3274ac08bc3119e48e4b0990892482426c49b9341193a59f4b45924f1a7a2cd4495913318be312c5568cb1304a35446a9839f2bde0e847cd8f692de2511a96dcf5d126e4dfcc0d892b06d2358ca66986720ee5ffc49686c712524a3469e914316962ab459a921b24524cccc0292352266317c3368d2919b6312ca3192db2eb64e7464e8e710f0a5b1441d86a72e965a7c47f88fb119e5ddcbc295812472490484d90892f7e5ecc56192032a3a59f47de892b299a619c96d8c9d303659f4496937f06d224a49468f5d126e41dca31975b1ce25d2c47f88fb2eee358c69e8b4b2266317c6948cdb18963e9449594cd30ce4b6c49983691a7a4dfc494892d251a3d7449b907728c65d6c738974b11fe23ecbbb8d6319b634a4b458fa904ee0304a718cb1262a3314663976f064240cc126825323563db27d2cbc330493ef69ef8b971f794c6649b85d12daa518cba54fbd994a3ef4b249728af671b1c494866d26e643c687897b2af7f24a45ae8b5f274a52f42df93f92f7d4226b449115114a4222bc2caad12525d54afb8ac32f0a52f2c12c93719624db456195d5ad163ea459a892b155a24a498a8cc5198e5c543ed95d4a0ef2d2c5568b35243624ac914892d2666601491a94cd30ce4dfcc0d913318be336c7ae8c4b125224bc5cc98152472490483b8ac32eaa60945d0954f2d664c64b3983f9178661fc6299729309258246b197ad193a32c4b495319b03644cc62f8c4b155a48a44968b4b2666601491a98152472490459a921b299a619c495892920ee2b0cbaa98252a9e5acc5cc8ba1125e4dfc7ae89370ba234a466d83691a7a358c98c84dd09be3f94a988c9d2cfa5a2c9278fa511fe23ec32a8bc330fe5ca4652964527be52846a88d532e6255ac1cf888d11162b6488b8f9b2c8649ea7d2d867126e3f94a988ac31f494c667ae893726fe606c49583691ac624a449694cd30ce4a3469e913318be312c556922916964cccc029235302a48e49208b35243641dc5619755304a553cb598b99125e34a466d92db193a59f498c88ff11f65ddc96b531996962ab459a921b125a48a49999815299a619c495892920ee2b0cbaa982530364b6c7ae83691ac644cc62f8c4b300a48d491c92412a9e5acc5cc892f19b63e9296bd68b1f5232c496b57779252115c3368d511aa65cc4bd8888d11165ddc7f193191e653e9664e967d2d1634f459a8c5f1a52312c65896932e523e947d492d7a5ae621a7d2cb3512562ab44948d511aa60e7c446888b222a3e6c7d2507792565334c33937f1eba24dc2e889290cda136483b881f27f65e64b3983f9314a552429187850d821ed2bccd37f303624ac9fd94cd30ce24b440f8f5d126e24a483b978509b2115c2e88369251a1b1c7f2973311525e643639733114a24ac9fd8937125241dc7f290832e7e24cc40f97850ba219b428c85230cfe455c7f0880b10024c4cc179591200a3fac31e9756af334acc86886e72b2240147f597990aca5e5c3c291d90df244c29b5c92d1eba24dca66986712524dfcbc284d9303617443368d2919b6312c9b583f91786471c950987f18a65ca4c2492e51a7a38cc74d8d63193a3294c07536b82ca0ecc1b4928d0d8e4b44b99581b86c2606c15f8f5d126e4dfca6698670ba224a43368cdb18962ab4914892d16964dac1e3805729624ccc4998c9d15866014b1c92351786491477381651d8e4d5c97f83f307e258447b184dd09be358c9728d3d2a521b1cba5917f2a065fec59b88d51f6215cc90d90cd10d257dcac0961327e2426ca9b8b97308a3e74a2e961f18a66324b6b96ad2ce13b9e49682bf06c23d749bf94cd30ce24a4336936b126658e4c0d83c7126e17444958ee72ce63a34abc928f2a5e02ec8b796c331663cecbad4ee79eba4dfca669867125219b49b582bf06c224ccb1c981b125624dc2e896d524ca1374ba556adad5a229c7735537925a09dca9b810cac2324b449b8ec702ca0afc1b089290cda4dac49996392962015c1e385d12c225c8c7ab90652a520dc41b7950322ba558cad6810d10164a6c1079464a4cb24dc2e896d528c65d2aa58c4d90cda24dc2e88681314a4acca97581b92524dfca6698670cda3d74c0d936b926e24b4ac1877126d6))) (q (ReplayFast.packedGroup 6 0x3d6cb658937106248746b18d3d29fe459cb608cb119715b2e56196caaa4f54e462f8aad24522e0c6258f47178648ac7ae892d16964cccb5296132a9e3a04494892b166a549c90d8d63193a5bfcc2783691269613e69e984f158662c4b65cc9d2a725ca4652913318be2ab49148b832b36312c7a38bc3248a4904915892d26665a94b09954f2d66336c7408cb12d9653aaa9cc937295e24a47ae8e8126fe55cca9c88312a3e59cc9b0917f10b6213442b90e9221e4e74b7a551f9d023d74a579539126a0afca8f92ff1259547e494951f125552be9bf8e812ae652bc9bf8e812ae6528c49a892d30e605949ab937f125e07440e9928b1ac63d1c5e18aad24522e0c91598032c2642dc5cc8b4b26662e2c5d092151896314cc0c933f2e5249dc13b959b248a4fc4c2b893719b63d7474095731252327465288310d8e3b74c5789349dbb34f483d96e52b46486c59b8edd2ce60ecc868961525a25be48ae8f89207e064476f4edd913219c422b893710624a0c8bf8e0911964af4426885b10ba16bca338fed2e9e416476e9482a95f528c4995873955a48a45c1959b18963d1c5e192452456600cb0993f1125e42dc5cc892d16964ccc5c58ba1242a314cc0c9857267e5ca493b8d6326fe074c66d8f5d1d0224a44958b352a4e486c64e8ca5309e2b0cc398935125e5b74a5758739a7a41ecc3996e4b15f24bc0e996dd295d4cfe9bf8e812ae6528c499892d26fe55cc740892f126a015c13b8937267e62bc0b294431ea620c4363886d126e20c4a979673109a45fa99fc92f12523d74495867108ae0d849bf81d103a64cfc49b8e812d2e24d49bf81d32dba52bab4bd697106213747048ec92ce640dcae382eb27fd5d1e9728d3cb09f24dc941892b08ae19c444c93fb309d3d1e9bf81d903b624d494589291d023d740ee81cf1e8e24b449b9283125e5e1c11d82392e8e20c49f586c7243a24ccb1c93a331761e243c3903b2c0e22a4b8e966f1fda59042b9887710f24fb4820939d08963d54a8393090eae62847598f4f250962ee9bf8e811eba08e411d81d903b624d494581dd2e8e4fac49993a3039e24b449b892f10624874363932d2a6a3f8cb0388a93176541ab03cf5d26fe08dc0ec893503b64a2c11d90d0ae8f4dfc7ae8e8103b2076c49a928b03ba5d1c499892d018209cc0bc83f9214a581c0288107229252ba7a3c1db047607647a3892cab6324dcad8917c9ebb24b4a658934b03721349cf537fa6fe24d2970d0c125c141ee64e907b29d54ac69588936a6ff24a49bf981b1eba637449b581bb03644cc62f8f5d126e4dfca6698670ba2336c6258aad245224a44968b4b2666601491a907726ae609426c84dd09be4ebc5618bc3248a4904ae486411fca54c464e909b1e0e5bbc496907726fe6094a6698671eba24a426e893709be57249728fe50ba254c449986c7251a59cc81992daaddf61c497593212c26553cb3e985328ba57dc90d9219166e2b64b7784572ffe13cc86c5853a5ca32746b19852a41b2194407920ca1b34fb49ce90d89e0f24b483b937f304a5334c338f5d1252137449b84df2b924b947f285d12a6224cc363928d2ce624bc81992daab93606c8998c5f155a48a44968b4b2666601491a8c4b20ee4dfcc1293af178649149208f5d299a619cae497ad193a426c9ab892909ba137cba58b37243657dcac096132cfa24dc7f297fb0ae617448bf88cf11aa358c26c8ac319b60da48748f891e0e229cb4496f12e5232c4b4955c9b03644cc62f8aad245224b45a59333300a48d4625907726fe60949d78bc3248a490449484df09ba4d5ca6698671eba24dc2e88cdb302a584caa796b32b9232746b1967d25ca435c69e8d292266317c55692292666601491a8c4b248a4904c0a96132a9e5accc33937f1252137c7ae89370ba21374ae48c9d2cfa5a2c9278d631fca60c4872892f1732136456192bd26524594b9496d315b22b5cb77854319625ce28b2d5c91ac632746589692a1af2cdc90d98812e5232c4b495825925a41dc9ab94cd155a48a45a59333300a48d4c33937f303644cc62f8d2919b63d7449b8c4b25ca3a6c64e982521ae59cc47f88fb1ac64594c3892392482426ca3b892d21ae59ccc239076a8ef2f0cb09954f2cfa51dc7ae937f125a24dc74d8c9d155a48a45a59333300a61c4b09967d2266317c62592352472490484d86c712524a3469e975b2eee1e14370883b27224f7c85397b3194a233c561972921123a74a2e5477966e486cafb945d30a546f649b84572eb61e143709391214e4cdc7f58f33119e22944079071237a15144a151659eba4dfc86b9673299a619c49692e51d3624cc3638929251a41dc81992daa1af5334c33937f125a24a47ae8937304a518c9728e9b193a24cc9468d3d20ee4d5c556922916964cccc029235303644cc62f85d10cda34a466d8c4b1ac64dac59b921b2bee560491c90d7248259f484d916507f20fcc1f898a5178658cc56194772266317c6258aad24524cccc02923526ae24a47ae937f30ce4a349b58b37243657dcac092392482426c6b18d5121fe5934b78972919625a4aa3bd80f194a5ca4b789477212e51741f28141076617ec92f8f352ada574c87051659eba4dfca669867125a4b9474d8c9d303644cc62f8c4b155a48a45a59333300a48d483b935712524a34c12936b166e) (q (ReplayFast.packedGroup 6 0x24dcc6e8e9b1ac6327465296e71a7a43ac4978f11301a24a47a3892d26fe41f48ce892b2dce4a3469e83b316962ab459b921b24524ccc9ab95f717865174b9489371d3632746528d6321ea05946258c5f300a61c4c11954f18a661248999143172e3efc91c92412d66637466d9787106241ecacc921d2dca4b4437397b3158607bc83398d6a1d734a4875507d926a3c444948f47125a5b9c94686c7233a24ac1d9893731ba4dfcb0a81d903b641f4945971d1c6d4676c06913318be312c7a3892f22862ab49148b971f7e24b45a59333300a61c491c9241126e3c449bf9573125224d48ce8b352da234a4bad8bc32c26553cb59978509ba4c8447f88fb0c820da469e928d0d8e5ffc9a3978d273a354cb259337241a1d42bc2d80d2266317c6258f47125e450c5569229172e3efc4968b4b26666014c38923924825d6c5e196132a9e5acc4948f11126e24d48ce96d11a522cd490d98dd19b6518c74d90f51ac63274b3e932111f65e14a2e9729194a5ddc1b48934aeef34f4946977727bd5e36c068f47155a486c4948f1109b22b0cbaa945d1896314c6b1893731ba336cbc65785925e3c447a3937f2ae62ab449495f72eaa5e145ae8b5f1586430485086810c265a8a990c9291e2224bc7a3937f2ae65b54ba5575b92523c444978f472eb6137426f86552e955d6e496892f126e3c44c068f4726fe55cc494975b06d224d2badd28d2eb64dac41d864511fe23ec99092eb237946768ce892d26ae60348998c5f18963d1c4979143155a48a45cb8fbf16964cccc029871247249044948f11126e637466d937f2ae64ebc5e196132a9e5accb4f84d909ba137c56197ff2e963f949f6939d20821904a9893912642327488a967d2432632cc29569fb01a44cc62f8c4b1e8e24bc8a18aad24522e5c7df892d16964cccc029871247249049d78bc32c26553cb59919d1a524d5c4948f11126e637466d94631d3643d46b196e7193a34f4946967d0d8e5ffcbad936b273a1e1441d88fb2f664e44b4f97771586233c9ef9089194a486494b53af925a24dc4978f11301a3d1c9bf957312524ebcb73928d2ffe5d6c9b58e711076191447f88fb20924c848ded3472379467649b892f12523d1c788937f250615a48ce85690cda24b449b89352b724a0c497957304664ebca3192bd311e070c825892d0786438ca108f13258546768ce88ff2ece193c73993ecaecf3c44c06893512525e1c4968f472ece22a41e1928d2b315d9e336892d126a56e4bb3510d99624432788cf1112596036c0694af1256458449a9583125945868b0937f03ba24c28b0cf4726fe55cca5795292a616036c0694af1e8e458449b877129ca59cca2554e5a95e4584955892ca2c324d48b094af1e8e4dfcab983732a61458649883f7125a05841e3937f03da07ac8b083b3232152be49a836d12523d1ca57893126fe55cc49683c729ca4e544958f5d2ce650941b0805704ee481c7b1810d040a0e9c7bd542592621364a124f5d925a3d7415f893326fe54bc711836f2b8d4e56a72892d078e3d7415f893712664dfcab9939502ca3b1c97f83f307e254a4aaa94391c4a0dbc02b82771e1e448482294432e02081c0ff839d202e5edc18f8e4ca5ff24b415f92fea9cb52bc4948f4712624dfcab9892f29ca59cc93294e507e20fcc49b9673193a52bc5e18c4b155a48a44968b4b2666601491a924530e2584c9f8909b125224c47a3892f2962015c1b08ac3172e0f1c7ae8cdb12664dfcab9816526ae5844c228f6309ba137c6b192e52a5234f4aaa97fb22fe1b1c7ce974b1f6215cc46a8b372c3e21a4436921b2bee517462998c92dae5ab4b34526592564994b6a84dd2e95539664e94af1786312c5569229125a2d2c9999805246a4914c38961327e2426c494893129ca3d1c49794b106c22b0c8a18b970cda3d7466d8d29057e24dc499937f2ae655e497f90a521ea24ac59a8e0b1ac654bcb8f845724364accb6188fb2eaa19f41b5945d196234f462998c92f624cd2a57d74112593d7649b892931ba24c4ba0892ca9cb24b47a3892929ca3d74a578ec7311152beb6889369ebb5d0449854e59e8e4dfc49781cf126224a4a728ec731115396495889929c95f16be28ac2b0fb61f49ab8fac9e9b0e2c7a64f47a6fe3a04ab98f471eba6254bce4f47b12a24d47ae8f47126e3a0494194af26fe55cc49492e5106254e4b39936122fe232c42b885b109a43a47f6974f27da61649ce88a528da112c9fc8710aa7354e48998c5f155a48a45c1959b18963d1c5e19245248248ac7ae892d16964cccb5296132a9e5acc74092e527d63274b3e968b295e358c69e952726ae2e2c66d89292d963d1c5e18aad24522e0c9158f5d2a7224b45a593332d4a584c74092e527d63274b3e8937295e20c490e8d631a7a549c9ab913318be566c62592452482553cb598b8b250624a4bc38cdb26fe55cc22b8671113244a49f6950b11fe50cc49b84b3103e4fec8395433958650cc7ae893712524dfcab98e8125063d1ca5792e5106244a49f6950b11fe19c4496952702ca5e1c0e9820903a2625c94588a925a2064ca105433972e2e84a199729194a41ecb7298ed115258947f6911510ee21e48499219305a4724ab3913f27f163b6499816521a238941c586e7058e38f4c768fcb20fd5b2e59b921b30fa5ca465296452942) (ReplayFast.packedGroup 6 0x537492555dda94255ac9254f059e0a34a2916cf672459609ec5e987fb0fe609caee53e7a7963e1c9f3560d996258327edd3152c8a45047ed560dac1a591465c8f96a39b4734baa50f9973224bc85b8fbe9ddf4cb4777533398be57ac99954ab856e52aaae0d85f2b81567e8a0959e9d97317c76552b5a0c634f49a75333a2664bba7edcc9d2a353cae3e694809e473c8c7958fdab0a3376cc285229a4524ccc4965833925a6024c1956cf9aba5b3a913cd5b244d492e6ad96cea447358c91156b3ad66492a84dd09b2495491eb599246a4935acc924559fab3e4922ad2d5a5194d5836b068ca6b0fb530c12891c4a133426449b55c5ab8a24c2be1d7c330f938267048936b05b60b44964e779cee4ad29e5cddf279550e6b399438af87583cbe151d5a46e475289bd7a323a95da67a99768a39b1c0c37f91cca1fb1f0c40787ff21f9603649b88cb22f1484e6589212a6374a0c98d4fdb9fb61fcc3f8537f926e1e1441b90a6a167379c8594f87818a3e1a907c9370b96483a7a3d4810f9e52f2788c7890f024eeab07d60f12595d56baa8f1107ea24d2788cf112eaa59cc7a389372f5a32749bf980d126a49b4694892931ba336c89b8e7b1cfe430c11d8bc32266317c6258aad245224b45a593331ac6601491a92452482426c87c8d3d233a6054b09967d301e3294b94945912523c44c06893731ba336c7a3975526fe55ccb39893524da34a487c8d3d226e39ec73f90c31ac65eb464e913318be08ec5e18c4b155a48a44968b4b2666601491a92452482426c8ce98152c2659f4b45924f24aa488c7d992252442356cab594a1301e3294b949359284a620456192192e2a32c498a545992562cdc9ab9458a33b24a47888f47125a43e494697552ce65eb49bf823b2ae6467489b8277126624d4363820904164dcc92f96d526d5497e495892d24be02fc02891512e3a5eaabaad37f233a075449497551256115cafb893712523d1c788866d26fe55cca1695311bee3f92afbcc9d301a44cc62f8c4b155a48a44968b4b2666601491a91372eaa24ac9ac8b35243657dcac09239248246749bf81cf1786584caa796b312523c4449b8f470cda40fc22b8ec91a5234f46b18e7b1cfe430cc6e8cdb2cfa4f7c652972931024dcc5618cb12ba95d56496937f233a44dc49a83b302ca5854a8482c7207954269688ecea07f0da449a5137a26e24dc9bf81d5233944de4948f471e2219b489b919d26fe075481f5137926644dca16934109ba5fb47f29508a07f24a47888f4726fe55cc49a903f047659cc1f983f124da2f0cbaa980d2266317c5569229125a2d2c9999805246a312c788937f2ae624d481f823b178649149208f472ce65eb464e909b24da34a4494919d04ee0fc41f998dd19b64d5c0b292e51a7a4a3487886e51ac654a471283a306de45fcaaa8e09306240d446a91391e8e233c788967326fe08ecc0686c72ae624a426c90832e664a8445293f925c23daa89ccac322ba44e490c97c31f625604b09967d24665bc4c18974b2ff252e2b78cb372de25ca46589692a4671b1c812900f103a203c2b98f45310248ca878c9291e223d1c496937f2ae660348ce8935207e49b4b39827725ca4a3469e816526ae44cc62f8aad24522d2c9999805246a312c11d8bc3248a4904bd68c9d2136637466d90f11586358ca9483a3275a45fc81a88d522724864be195812c2659f499b982f1c124394bd698dd19b65134a7c92bd2e965fe47ff582f966e5bc4b948cb12d255d564958b352daa50946b19755305e4c62baad80d1e8e3c44bd68c9d155a48a44968b4b26666014561892924365d54ac096132cfa44cc62f923518964914920909b1a52637466d919d17322e84c3f9729194a43e469e980f1aa2354c87f964d31220e7c44598cd2dc943e61b48934a6d74dacc17c4dd2e955fe6c4088652e525fe299bc6c7204a4cdc40e880f0f661ebc3ac8fe3305e43e4248853f238540fe8ce937f207e0b1c162903ca07f24a47888f47125a0da49468f1112526374363919d26fe38941b7915d207e43440be903ca1e3603436389291e8e3c4433684d921e146768ce836d126946767a3937f2ae6467449995292a61467649a980d2266317c6258f47125e450c5569229172e3efc4968b4b26666014c38923924823c448ce96732f5a327484d937f04762f0cb09967d125224dcc6e8cdb2c66137426f8d631fae5d2c4958b3726ae486cafb92e528ba5ca46589692ac6724a4c068f11126e46741f883f3155a48a44968b4b26666014c38937f04762f0cb09892f1e8e59ccbd68c9d2cfa44cc62f8c4b22862e5c7df92392482426cb198ac331ba336c98c8d6312562cdc9ab92e5243634f4afb926d28ba34a4b948ca5301e354487f98912c9a59e28cec935301a44cc62f8c4b1e8e24bc8a18aad24522e5c7df892d16964cccc029871247249048ce8b37243624ac9ab95f73046553cb59907d17865174b948c5330925a2c4948f11126e637466d937f2ae63a6c26c84dd09be358c5618fe52a623274652964529423d6caf7893723f655f432791fcabdf34a4b738d3d27be35446a983a12bde44e4953967924f53a6ec06913318be312c7a3892f22862ab49148b971f7e24b45a59333300a61c491c9241233a2cdc90d892b26ae57dcc11954f2d6641f45e1945d2e52314cc2489291e22))))) (q (q (q (ReplayFast.packedGroup 6 0x24dcbaa8935056a4214495892d02f23a04876967329563f847568eab28fa532c06093a127d60cd449987892c713f868768935125a57a4baa82b50d8e3a04b3994cb01824fac7f089329e574abc1d8939e9fc34e8c7f054abace61954064908ea10b4d5c49650eda1da24b2722d4f31c8a5e02876d0ed126959864658936ac47588c1959656abfb0a54afe8312a1db43b4b3095292bd224dca5f892f126602cc1fc9085244e0b1c16296b49f0f1e0449b57118f025c42b30d0ed1266598417897552bd20fe415a8347126e1e047c394ab269d5986740975521da24cc9ab892b2a4a2d7c5ae97712bd20fe415a89372e2220c446888cb29960304b3086c7274658e4bfb8e552a263cac859974ea1db43b482895e90ee224da828c0b3297e24bcaf483f92a524212876ce812bd243b2bf6d5e90ee224da8f2d513297a046c35e943a9de742747795003839e400a842d17d1f32444ab1cc6c71ca24cb441096389bc7376c6f19084a00705e480154a5b17a5292bc1d783126d37b649b878d0bce45f2b3dd1332cf5571e496901f2b8e24d280fd01f2a11571e1e395c700ae176c6f88ded23ca5fb404095c71202176c828940107d21e048bb51e592525d5474091e507ca5e74c1b941912565a140dd83bb03c6466484f541989c22404a0c8e28a80324041e380570bb637c46f694012832389c7148f5930f941462ed95c7120213b42779050a01b37c46f68de904b204ec0b2900d03e541463f59050ab8f0d84ae397ad1ec624d415f90a507ea51a42ed95c7126a5c2ca949554a8d35d54740946925615eb649a95c700ae37c46f683c7057e5eb4b3b8361057e58e41e395c700ae176c8d389290bb64ab474092b126c21e14a34902d1ca638a4495957f03760eec8c957adaeaa557417782eb2d865004a0c8e28a34f0afcaae95292aa9571e49a8e8d014e571aa13d33b284e3cb28a1d8712c2560ee499828f30695f1eb3989012f8d52965c196bf294a60ea8cecc5f23395f1691498332f8a2aba9c2c2c702fa4e127dfcfbf246a450c5c1922aaa23029ca884e019256096401e8e01234d4676625924123393cfe90d967f155e3cfc561539992560ecc9cc5559a43659fc55796df15853a06a848e80a03f434c80f8930aa135424aac8933126a59cc1fc83f52f5a24c2a84d559126654247b189351e2224dca5a877111b651ac49b892909ba137c968546b926205e449652d19fca429a788c36d1269556649a83692a1224d4baa9559056a3c441fc8f8727964b44a35892c9e235d547888297126a0ec47e08937068e24a4a848f63056a24c426e84df0ba23f94a9892d12ce650e4a9f917f2a0651a47f48e19104224b494697d311523f140f88e11071e0e9cb6d914eafa75f4c3639024adb75b6cc6152d1a5a224b2788cfc1126e54247b19559126a5d544188f111f8224dca848f632ab224d4baa8ee324da535a788c93107f23c427e0d5091ec6556449a975507ea3f02a84d50912625a749f39559126a542449883f92eaa0ad47c3930f27c15a7649696192d393c469e58f112b8a483c49753e7925a5564a8489312eaa24d41fc82b527ce24caa84c9352bd224dc2e895090ee2236c89a5509aa120da449a5509926a542449798312ce60fe48e289292bd224dca3185d128565d2a8e2c92b2eaa24b4ac789353002453ac18c93325a224b2a84c9292a1224b494697552ab259cc494866d2bd224dc49a83f9125a60c4495958f12660a5c2e891c530ba62947ab8347056a5f4ca9483a306e20dbcaaa9439223640d48ae96311c3246cc8ed8f3110423a1c72391cd30f23fac22c9188aa1324cc968892cb06324d4af489370ba259cc494866d07f250ac815952930614b46baa8935076255641a382b52b260bbc17893cb2fa61b1c494928d269e5b0c05f92d12a124e8c3a5932d1fc55566aac949107f224d2a48d491125a24d41b8836f29195246a48836d126955664989559292324dc2e89490afa757a4be989312e8224b2be9c9370ba25f4ca94952cafa75f4c49b9755126a0ac41b095c72a5254fca3480bb017e453aae3d755126a0ac4b3993cb06e2571abe9c9372eaa24d449987712fa65cb449652b5a4964ad4b675815a1a624c480f892c9ef34e9c7bc967a9f67434c498901f12593eee7dd96731f6558065d79600a0c757ac8a2d5c1228a546a913c781244d3c2641088152fbd46769ad91332b1659f498a919cae7b203cb9e52278f124c12a39d6bf28e6489a869d0d3125958661b68934a6e306040c183f901664ff49b8928a9f0b5ebc8b35379a6f23e129ddd67f304d489e49a924f244d434e49a83f902f2407c8694f47acb63f92bded0552f793cae7958f46abcf44cc64e95e7307d411e49b87812cb6411a7f0cfe127754c3e1b68934a7c34f2c06093e1296b24dc49a8373296a54c2b4ec933126e1dc446d893507f20dcca98969d214e55cc497930f018e03149a7d14f1269489eab59445244d41e683c96f8ae8f5d1c9a7519da942546c8ce5691a13632e498a924f290a5a448959618a44f492c9138f08ac335d0cb0c90631a794d3eb10925924464d3c7d9519d997252147ad9742ac33531cb0c5743ac4249649118fbb269f4894782d24b2d9e3c149a75619a446492cb0c5685926a5d5449581652d0a5d0abe0d2152f82609a7cbc9352eaa0eec0b292d0a9bb) (ReplayFast.packedGroup 6 0x24cc175915ca6770be493a550990421f9c19b4f67969624b480f8b831ecd434e86995089f673ecca845225abd24892b0cd619126d5d16b9d8936af2b1dc449b55c7ab8e24dab33d667126d6256c4a8936aab3556449b57c5af8a24da913d227126d3d1e7a38936a6374c6c49b56afad5e24daba8d751126d3a367468936a6db4db449b5353a6a624da74bce97126d6376c6e8936a7574eac49b5283a50624dab62d6c5126d5fc6bf889369da73b4c49b5781af0224dabb9d773126d5d76bae8936a75b4eb449b5681ad0224da841d083126d5326a648936acb7596c49b53c5a78a24da739ce73126d4a8e3b88936a037406c49b57718ee224daa06d40d126d5b7eb6f8936a6834d0449b5589ab1224daa79d4f3126d40068008936a7734ee449b53bda77a24da864d0c9126d40ae8158936a0df41bc49b5073a0e624da820d041126d40868108936a09f413c49b5013a02624da929c785126d3fce7f98936a68b20ec49b508f917624da762c8cd126d514e3b88936a1db1e1c49b4f2b91a624da9e0c5e7126d51ce4188936ab0f234449b50db91f624da91ec8ff126d602e4ec8936a45b20f449b56eb8bca24da7e3cb4b277558b69fa922b30065a94c32962c9e13029c784513baa36577aa02c797280a44ea7cfcf9f2fed586649a973b8ee25cecb0c95e929c6176c49794bf12595ceeaf494e32ce624d449681792e7622a486882c5058e5ad2b9dcb4b125a5cec7e354e3a7d63a027e3c901126a52fc31c86530c8a3f1c128901f170605e447d88ff2ce609cca7181db03b25bac94590d107820f14916893504a218e432986451f8e09cca7181db3016453a916cc4b1a7a57a49f58d290d8e1dc48a0892f172e3d9c9168cb12ea22b0cc1996a525e248e491e90db126a573c66d8821101e4e8c19b8c9b068a562c7a2958728e5436ea9a90daae7724d4ac1892cabbf32c48a095dea7ab24ac01e95569d535fdc3e187c7126224bca0692bd2bea436e76d939d0dca436aafac931114a229ca8a89430cfa413a76dd7f70d8e24bc2ed875326161d642b88edb2be962165a59832a0a7051c49658158d8e3ad291fcddd1bbe0b1c91f51ed8b22164c9a95303a6024c0a7fbd57303aa5e72a60d4c11fee24bc8f685db06da24da8f6c9311ec65304ab983f923da24b27fbd4c12ae63fdc275956112593fde1b694c11fee60547b187e90fd655cc49b84ef20a6621475487ef31296216496837104ee3cec499834b2f3640cc8a790792df237ccc4286c12eba3cc47a8d3c91ea21efa7f2c9371fca45e28bed053126d5866b0c837322f953063f587ef06da24dc8be892d298224c427684ef1fc9399e7e5983aa98309441fc817929814e2e9f4879f25313f767ee87beb0f761eca65892cb0f761ec496563b82de00dcb1d938aaccf2404b33965b312939ae7358e6727a962569a090989caf383c7944efb82823beab46c16f01624e2a9c2c0b127095e9e05397a6a17b09640b290bd2d1961eec3d836d126d61eec3d892f0bb646dac3dc14130f6407c72b8efb312a5ceab88c93712025c42b9dd3eb12655c46b888936b0f757a449b987b31ba24a2c3dd4cb1259395e72b987b1d020b1c1b7837125aa5cec9c54e579d02395ca94836d229e24dc0e989010f024f04c26560f95864e3cb0753a5925a4e9479590ed2ce62d74af480b3126e240449a94531d8a05e40ec928b211e069c86853a59e5643b4b3993a5268a57a449b8f2b0166494c5ae8b5f26ae24aca92977104a243b4b398f570c8a4a8ca298ec52f2a5d1499d8e3d125e38fc19988211fb14e969d295730c9a514a9d2d3a52ae224d29d2cf2b016643b4b398b5d274a514c6f0908f03b2069cc518934a74b57a449b90ed2ce64d14929952926ae24ac5ae93a5200623ec47f92bf034e440cbe552bf9e5643b4b39825101664d5c495952524a657a449b934527f62d745af977104964afc9ec9350a2072d745af85bf119a250c881903921a2204c85d86e7264d4afe49a81d903b64a2c87696731e56094405992bf125e54a49ab892b2a4a4344b7588a926554d16af489371e5602cc12890ed2ce609cc9a2957112694d1695f9345125e19148b882732bd224dc79580b324a654a49ab892b2a4a0944876967316ba4afc12594ab126a24bc0ec81db2fda4a2c86896eb229e22a40d48f351dea15cc8f2934123f1494e9ab892b2a4a2d7c5ae97711e5609448769673266224cc49a81792bd202cca5f8937125e494c8898273268a538c32281d903b64a2c9d1922727fa4cbc0288ef32979444e79580b321da59cc3269112a4a7494c49a4fd989663f64a4c4de19e5643b4b398de11bc555c60bc892ca007400c49a574582ee24b2801d00312564d5c49650039e5643b4b39952526b224b4801892f2e8a55c4929892caae355c405997df1042602c0ee89370f1207647e5930712655d164968f2b04a202cc13994e2a0073cac12890ed2ce6400a929cf2b21da494cbe3d7c7126d3cae7958935125a05e4baa90ed2ce65d12795c92d04e63cac8428e512bd224da842d0851256549474092af297a3cac40a86c7126a24b40bc939f0dce3f843c0977b1de25daa7f0d5e9126d4e7e842892b2eaa24d449681792a4a3a0495786c721da59cc1d8939e9e571b1c842892b2eaa43b449a8e81125a05e4a929673056a3cac49682732bd2)) (q (ReplayFast.packedGroup 6 0x57a47955019abd240629e0d5e927815256af49494acc357a4b305473abd251caac3d5e92b0d529eaf494a6a30357a48c050dbabd2436a91ed5e92479602eaf4980aa95b57a4a5656ebabd25baa92dd5e924b55da6af486c71d0251cc7f6976910d962f6aa78cb131795deeae695a49d474fc4c37941ca27744ec4994fdb99623f6aacfd59f21353c167ad96209e472e0c4978b99216e3c8a926d24d12513f6e8998fdaab4b5694a6d5621ac42496478292249cd7317c625913326b65aca7d1caaf2a9e5a3c6258fa31cd542f6495929b217962f65c1982726b644ccb595173a2e6492a72dd45516695706625985f2b82569464e95832dc9397eb1b8c4b226657329ddcb4b306624ac59b93ba9cd739ac80f892c9cd72e0c73553bb925a2d2c9ab93baa34b452c22b91a49cc7538ca9896b129d939a6a4a94e3125a22a47d986c71cd2398c72f8e5b126a54a4a9d96b1317a3a8ca76977b072e3ecc87f94711e924fac6948935292a538c4978b9720325d1445488a7125a2d2ca3f83692a7644d48db8d3d1e5660741d68e691cc6397c0a094e7201a390c1c7581d92562cd4b0c8bc330395d164968fb317062b0cc04922b126a24bc9f597452d4a2e5c97886c729c6048c7a49495286e568cb3990db247a3b3c66d947f126a0f045cb892f158660247d98b83245648d462f83ad21fe51c47a48d292282538c410880f1e12513c62596bf23aa553ca0e924f24fe336c6588c5f126a05940bc817d02ea24ac5e192152cf64d6c98a94a12256577ca8d8c9b1f96553293fd6e7232249fc7a98d3d058e5ad4af896492b6a4cca767d05d2fee3e7c3e387c30cfa3b3c0b2892b2a2a3fe48ef85f7201d3b3e49a83c1075a464476786e72615568ea4a95291f3162f649a892d2a524264a4a90a71e560da469e8fb32d6254eca7193eb1a5245045c18ac3301248ac5a598332d4a51fc4538c5f21fe51c47a4892b166a5864b3f8bc3294a62f4c3f91372d1e4cccad196f318be24b4a3f8fb317062b0c5a598332cfe62f4c3f968f301248ac89b97a3126a0da469e836f06e254a4a71949522820eb487f94711cbe396c80c8f99236e59cc66d93332412035c06e80db2df2074c8198cb103ea451c64d8389233a0ad4b0556f3972e607284cc815295a37b484c581d9f662e0c5619809245660ccb529613226e4bc462f811d228259fcaf8987f2d1e4ccc90495672bca39eca275437902a52b4a1b90989c87390c7ea4f539cd2398c72f8ac3201e3d4c5a58ea330395d165a59832aa77538c03a89352a520dc41b789ad229e4b04b618f352b06599c9a0928b25aa45f487b929f23220f14a9d80df2a120cdc1ae89352e8a2f0ca068fb31706525482e90152fee1f0c3e58c5f0d8e4cb465893eb29c6573cb338cdb226634a48a0952906d2429cb588d3d0f2e326cb7994952a525ac4363932d299e390459a8e0f12595bceb7994952a525ac449a974517861b1c99694cf1f662e0cc41982730ca2b0c4968b4b1c1e6072b79c92d1c1e2cd49fa922b2de6562c92796a52c264e9c98a94a12cbe55ac94893f7229e489403a905b2495597e7d98b8318be32c49f58d29292a4504625967d262a5284895956b2bbe4fdca8d922526b6492cc418f45247a3e6282dcd5121fe416ca8c965f044a47a2707d4952fee54a4853879719361e443c7893506d234f4ba28bc3281a3ecc5c187c30d8e4cb465894e32cce336c9a09133228209640a09489229e3cdc03a8f2929da07ccab993ad1c1e24bc5cb97511d524a7c91e8ac30c82616c7b3988525965a9497897a3260e3f8cb09919d08aa1c3c90a8895289d3aa67548936a49335446a995ff074237aa999ccdb266649249279255244a492cab594a119624c5295ad4952a525ac2895cd2922564fdc95a9224acab4504b2a541d9962491aa76c14104b253b4a0e4deb9bd609dc0538fd529155c668a09718a277326c89d5455a8aa3a02b5bc93530a2453aa6dccb929b55ace9778fdaa48f491cb5991412d6d417e62f93332bd63f6aa6ed25529b9426e64e8cb12135500ea0193dab10724bc5cc98829e474bc4b2453d1a03e24b2735cb3512563ed490d8e6aa5b32e0cad3906d25b14e9649982eb30755bcebd1913324813fee259881f1ff613e4b795649a42a59245e193a52be1461e8c393d110b25142a14c92b04b204dca1454dda9ba4892aeed24f24aa5772735d2f12f8159ee977967b26b63274ac18c5eabbb57749124e5da4964892730ce611cba39aa792cf251e4e3c8a9b8c25126e2417a73dce7b1cf243f2912d2252bd2488a722d4c309fa473ab1dc0a32c7542f685e892aac4702b4b115427a1a6509a700ce0112515626ac48e45126d5f0ebe1892ca9270944a494deda95a37b2b46c2c72d195db6916976ca1cb4d148725145a28a3b2a831d0631d953efe7df90f89cdf3ecc4968e6f1cda39c449a8f3529c652549fd86e5125609640a083b3253a54a48a7914b2d623ca487d8e97275955662919558a1331b1ca4a965b1e8e42647f286ed1fb939f640f86c71cfa117c22a8e9f204a5c0c4529378a94b2e0ca524e9f9d3e203c83852dda9824b727ddcfbb014e3a027ddcfbb05ea030449882eb27d624ca7ddc0a71d023eec17694971bba38349a75497a92e24c480c933a9f7757a449980a729c603044985225a44a3eea99dd33b26ea) (q (ReplayFast.packedGroup 6 0xd2c790939d2fd23c9c847836921bd3c9e7cb8f272fee3e7c7328f03264a4fa49e450919f2e430cb2c893125ba029c800892f2032479c5e18ac330123a347d98b83245659cc5a5983330e2584c89b892d0102317c86d8cb106964e3c66d8b972122459c7998f431dde164c7478e851d1645bca6186711bfa2abc9268fa32b4e5124be192472ace417ca508f5b2bd65cf478493772b825b94a6d912aae7b1b1cb9e97f726163c5cafa4ed79dae203c3a0872523ae42b2af5cf9718be57ac66d9275292a616c64e96e522893bbe36390411e5e42fc777873527213bbe7778e5523b21ce49c05659926224bc80c965927723e5c4988e3b22e624d496e82bf069659ccaaf53b9a7724394a745173aea224c2a63cf972ce64b7415a9851229d43762b993411e5d38ee4999551125d4b7696e892cad6732c4a0e96b32bb94a067cb83e501024a046fe8e3b1e6145168a290dd24f2531c93e917324494b7649a92dd30f624ac40c84eb1f0e599cba2892f203e52b4a648ed327f624cc9d0900707ca5db4bfb923926a64394bae95732f9e4efc79852dd9f2e4b7484c89332e8a24bc80f83e52a9624ac040943d1f2e5db449a83c72e8a24bc80f94ad028a04fcb3598752ae6073c872943f2e4550f696e943d2132599c79892399f2e24cc14a8f87102a0d2c3638f50a87b3e5c02b9745125e09dc044943ca1334b7449a958330f624aa96ecf97295a24d496e8f97213244cc6588c5f2e8a2e6480f8b83125e42dc9178c4b15866024915980324724904c6e8aaf2c1e4bc4b5f954f248e205413b938f1f0e599c49a8933193a02041f2834b29da2cd4aad8fb91e464d6c735951b197252fc5e19567221a57347ad92792fee4bdc83693670d8e20543718f872cce5d144978fd12ae63fdca96912b10ce3e9c74c95d6a6cf34f4b108fa728f24d9c5a592129c7741b471d56679f2e37a4ba2892f126a0dc43718f872cce5db4363965b12660d2c04093851f9637ac9a990812d893f8e7f190bf26515d16a5690192e8a4d148234e259f2e3894a0f5099a13224bc80c91b712696046c088f969fa33f4480a87b4a1333e5c84c893306aa020413b97552dd64f0480c9573295a55a47c3965b1e8e45e4a2891f3014e0fa49f48ffd23b646e485597cf063a3f54798804b065e046284cd75527823d1caf49098aeab46dc49a543d86c250f27cbc9351f2e5d54496892f04ee59cca658e8129c63cd4b6e817d00a24dfc4269768a9c724d449694cb29c65d5449789332066453abaac935125a532ca7197551ede24acac798011e093dbe49a892d29963e5cb398e8128e64f1c80c8e0907f244a47b74f97926a24b4a659755056a1b1c7cb91d330ba3a04a3985910b264104c0d90a69f2f5d5449a892d2996538c4998347056a24acc3d958f2b263f2c1bb8935125a532ca71892b30f63a04baa82b51f2e51cc7f68933068e564c93a884d214d474e7408935125a532ca399755056a538c499834723a6564c93a90a727960bbcb6186c73035474e49a892d299624a433894e312661b1c74094731f0e61ec8e984e1295a37b4ba297112eda2054b2d95692f3a24bcc0693c52b0e45f480d8f2520663cec42a884b10b2461c8c284592df2414c7af97352e9e4282782d14f1269583664e90632bd6591486e960d1e0945fe977959ea6ff3a04a39937f22fa45fabcece812f3a5db4baa8933068e24d40be81751f9624cc74089352e22596c80d83e922fa4fa48ed8f3b31315f3e499807f2f9d606e74089352eaa0ec4c0d58299e7640cc7964e63abd2398a737d5e91cde60a42579894aa7757a4a9d52b5abd24ad2a3fd5e91cdd5ceeaf4973b126d5dc6af49770a75757a49d55667abd2599aa71d5e929c55866af49618a68357a49a05691abd25a428f6d5e923da24da916d5e9245957d6af495f5126d5e56af49794ab8f57a4ae34dedabd237b2b88d5e92e215e0eaf49782ab1357a4ac4519dabd24672be3d5e92f8d5f16af497c4a44f57a49134f47abd23d1aba1d5e92e855d1eaf49746a08f57a4823580dabd2603298dd5e926354dfeaf4937eab6357a4ad856afabd25abaaf6d5e92bd94556af49154a81f57a4a075751abd25d429f5d5e927d53a36af48e8ca6db57a49b64e09abd23822928d5e924a224dabfed5e92ff94d4eaf49352abb357a4aec4e97abd23a5aa98d5e92a616376af498dca50757a494153c7abd24f1abe5d5e92f955b16af496c4afe357a4bf85361abd24d82769d5e91da55e76af4979caedb57a4bb65781abd25e02baed5e92eb94eb6af493aca3a757a48e95681abd25a02841d5e921055326af494c8acb757a4b2d4f99abd23e62872d5e921c94f16af493c4a2ff57a48bf50a7abd2429a8bcd5e922f139ceaf48e72a54757a4951501babd2406aa96d5e92a595036af4940cadbf57a4b6f54f3abd253caba2d5e92a59540eaf49502a94757a4a515001abd2400293ad5e924e94ee6af493b8a77b57a49de5375abd24dd2a82d5e92a09457eaf4915e9c0757a470150f7abd243da864d5e9219140aeaf4902aa0df57a48375073abd241ca820d5e920814086af49020a2fb57a48be504fabd2413a809d5e92025494eaf492529fe757a47f95345abd24d12847d5e9211d42feaf490be9d8b57a47624f87abd23e1a87fd5e9116e24daa29d5e928a543b6af490ec9e57) (ReplayFast.packedGroup 6 0x2b0c59a8fab2cfe4d8469e89311d9a24cc4978b83126a560c5e19659158660249159137193661c4b0993492e32317c96e8cdb2032531c694924f1a5224c47668933125e326c96e8cdb17862e5cb409655294244acab595df27ee418c912924b21865464a9293cd2c394d861b48934a98f4a8c9ba4ecd926a3e5c498834b014e24bc80c8ecd0102531c9b095b124ea494c95e8e1b11325014bfe97832cc2561cbc093e9234a3e5c766892f12624064a6395b124ea4b741a597fd2f065e049f4808129e6029c70d95631042494c9b08f41260146967ea91a520b239148bd94750cfa1a0c27b903927b61c54b97856127394c0644c91290d8e3cbc9ce844d26024c0c82a912eaffb51cca6354059f2e4064ad892752b1251ccbc14e1b9f2e24c41a5892f1d9a020480c94c72b62525493a8e1aa98f3e5c4978ecd12624b740539019298e0ad4496929106e2601c95194052ff9531e5cb9659158660247df8bc3189649144978ecd27a22e0c91594c730e2584c9f892f12f8254a49e3502da1da54d29e3cf9708ae44cc62583e51a52020449892dd19620d2c66d901917865e0c704950321ee4f1c95e902d2e1653c48da938b193a519c27b8c5f2cfa19f434190592136226c44a924f2eca399498a94a122561b1ca4287b7197217d4b00951aaf832d2c4969133172e596456198091f7e2f0c6259245125e4f446948b832456531cc38961325e224c496e8cdb155e4934be0986f1d4659ec9278d2912624b746588cdb28925ebc9e69343246253ec7b4931529425114912924b2ad64b9469e54499f2e2d2cb2c892f27a22e0c5cb892d2892312c49892dd2b9e029c658834b271e2b0c66d8bc32ace617cae08fdb1972528489595a5290a5b9466294792b8e5b1c8ff92f91cb64472a63cac3169660ca766d65912622b0c76694c712593b36c4289311d9a164449790130ab639ca809cf972cb224c40538e8d1f662e0c5e18ac3301248ac89b98712c265e8c5cb92f1202634a4b398ecd1e724b8c1a5892f0d8e15cc91691e1248e5dc4be587972fed491e64e924706d234f2923d67d12624b7466d91331962317c625954f248e493c5e19227242a4f3491895191ed25372913cc5f1896553c8998cb126b64674b59947929f5404e4988ecd225224ba766cf972cb22b0cc04893125ba029c7468fb3170648ac0408c5f247a436cb398cb10696336c5e18b97125e24b45a5983330e24bc4bd191372c263b34a638c4b2266553c92383691a7a404c7cb8931014e3a34b39892f1d9a1d6c91386e71fd60dc49715013a0264004b3d8e6b2bae459ca5094551eb63e5c62f8c4b1f662e5c5c19659158660cc978892f17862cd4b3f97c126b644ccc04922b226e24c4b398cb1271e4b7466d90191f0a3e5c6258b9717065964561983325e224bc5e18b352cfe5f049ad9133126248f486d8cb1271e4b7466d901927d64a0c44c9167193a546c65c94852bda49f493c8e5f155e53e422b93ed096243b48b695d909f661527c2cd2922563e1464e93412ef658dc55794f927da56ba7c2d1331f662e0c658893125ba336c5e1951b1972577cb488f85307d489e7cb86c72ce60d2ca848feb244e54d49ce4ecd9f2e2f0cb2c8ac3301224c496e80a71d1a3ecc5c1922b169660ccc389613226e2e5c978892d0d8e020462f834b19b624bca638c4b2a9e3b34899901326b63f4c8f092e521864ef469e8d292d65459ea3986c7198a331c8b387d10fb221f42b891af258e21d2971cf97069653c497193a2a1bb43747cb51e19f2e24bc25591e11d7a43763dc87b724ea53c27e9cf97125e596456189310696029c7468fb317060204b398b4b172e60cc9788ecd202624b4a638bc3301248acc389613226e5e8c2b8916720020da469e5001a26632c496e8cdb203240048ce90c32d023272809cf9730662f0c90a97c12bca59fc59a82592f4d3b367cb89312cb224b47d98b8315862d2cc198bc308ba54948208ecd20263f4cc13967f166a52248a74fd39f2e596449892dd014e3a3422e8fd31cf2317c5e18ac330123ecc5c1922b169660ccc389613125a531c625954f226e336c497935b21ba51e4a8c96091a7a5acc69495d9109a216cbb9873926015dceaf49772a1bb3e5c7e989312cb2531c0538e8d17862b0cc048fb3170648acc1998712c2644dcbd19673125e4374b048d3ca1bb32c496e8cdb203240048ce8d53193a218c86e91e7214d404e7cb89312cb24b74053967308ba3b3473c8de5125e404c7ab86410cfa3e5c789892f014e1b1c22e90412876047cae783e52ce624b4040923d21b60d2c80c96c32fe212c48b6953523c25a543cc88211e12203c39a8f1725ee250cb298f49112a0f1472c8fdeafe324b4bf890d11ef6388494551e789621e5cb4a54c79f2e4a44a63500198be5a3c6588c4b233a4d6c64e96b3294634a26f2cf971bbe379416293fc9d9b3e5c82080812ce64b741a58f3730a20bbc79790bf0dce3b32809cf131262596449686c72026400480a91e71e7a11748208f2f217e5fc479d90a7273a5d7473b94232dce3e5c1f4892d01020d2c053879723ea46e4be78df52d860c7418c8f311bf65f64b8d56e78f7e1d04b739020a3cf3e5c49789312032479c496923d21b64244858861d0c2e3b5c7909291298d3c867cb8931014e3a3491e90db200224bc80c91e70d8e)))) (q (q (ReplayFast.packedGroup 6 0x61c4b09967d2136553c93a92dd12660d2c3728e032f0656240408b4b1256096466d8ac32f4e4eecb3f8cb12b4e4d6c73595e729423d6cba354299f2e48dc97889312852460426c84f7158652a497751819f2e48dc49789312032596497894a328524604ad8892b292a24cc040834b24a643b405382591f423e5c978892f12622f0cb2c923729462e5c7d98b831f6e2cdc9fa922b30e2584ca1491811256317c625954f226644dc5a5825925ba336c40293a109fa24cc83780811962507456197a7280a4eecb3f95a726b639acaf394a1294d3e86a5492ef15861a048378fa128ce59047fd52ef9f2e50a48998bc32cb22cdc9fa8fb3170648ac7db98712c26317c625954f27764d6c977913722fe2d2cb3f892f125648dc49894a3172e460496e90192b62096466d9495126632741a58081262e5e9c6588fdb19725794a50983f294f3d6cba35181925624b47cb893506e646041a58933294e514c85351819f2e24d496e94892ce60dcc7d990192b2649d471f918122aa0fa4bdd89331c4a3cb2a14cf97126224bc91b89352cb224ac496816529464b741a7804128520eec8f592a32ce6436c8969545115206a495495092a2259d449995e91db624daa84d673104254247dd833ca5473e5c4988935125605941dd804123d6406496e95b12a233e5c93a8041069e0964053951125465a8419d929b12660fc4afc829101020f74ab254a3925a3e5c498923729460d2c8e88932a94724d416394a3126656141b88fcaab0b24d4b2c892b076656128e8d47322a956167cb958512624b7449a96591256528c49991d10102059497895a92c6a558c1b195f928260f7485e97b723695616b2c81411255528e4989237125e4064a5152379f2e4bc45cb9659166e4fd47df892b12622f0c694892d1ece3edc49a92e502ca61c469e9613246e0964ac2939928aa312c07093f126c23ed44d297511f2e24ac496901f04b20594ac28c4b18be553c899814117064d5c7db8b4b166e24c496e8cdb17862b0cb3f93bb26b64bbcacf924f2c8a0f940f98cb1317a5acca508d511aa65d0c1cf92d8ac8b317c625935b226624c496e8cdb19364c5cb2294a122765d0a7dacfb51f2e4d8497889312cb224b449a892b02ca4e6407283b3028258d4b0295a927364b74b39950923225adc0d381a92ea254144994fb5acb224ac496892f126224d40b292f11f6a24bc49890192b3a54a487b559d9f2e24b4b2c892b126224d40b283b3203e0504b1a81c125e24e6407280e104b25674a2a939b25ba573c49983e52d6e0d8cafc832d2bfa3e2a96cd2d92ef5541608b90152a094d864979659125a4bcc49a4fb59f2e24ac1d992dd02824e64ad480e52ac60cdc93a96732a523e62978cb4b25e14bce7cb893125ba24ac80c8ec727aa54a449995552e154f5649890192a5243da978cf97014e3e5cb2c892b25e224d41d993d512594bc6978965912564bcc763892ca5e73e5c49892dd25e60d2c4998bc32cb22cdc9fa8aaf1f6a6014c389613172e3efc91b921b1f664d84a628c9b069e312cc649719126a2e0c66d8c5f22664d6ca8d964529423d6c8958f972cb24bcc1a58933126a24ac1d992f12ce63d347cb893512625964495834b12660d3c9d083b30dce452caab892c9e9b24b40b28f4d232144ae694912b06d2534c69e96e52ad64fdc912924b2d5657fc9e69566a2973e5ca53914b2d4e5f2a979cf9725e64b0472b92f3126224bc80c977126e9395e1c59834a5834bcc498892f24ea4b04bdd95d8a5833e5cb2c89351c7e0dc496052f3a5e63e5cb2c8fb3126a38fc93a892b1cae24c449a892f20320fa489a4e579cae0dc449a4e579cae4b02979cd2912624bc4b398bc32cb22cdc9fa8aaf1f6a6014c389613172e3efc91b921b1f664d84a62893525ba336c979833518be0ad4b478c4b22664d6c8bf92ef249e38c492a83e51936546cb2294a12bbe44aa92acf9712624b74b2c8fb3126a4bc4b3983351c620ad4979892b02822f0c59b93f5155e3ed4c0298712c262e5c7df923724364d84a62825924aa01eca0152559a5224c496e8cdb18be5a3c8998c4b26b645fc92792ef06d257fc69e9255244a492cab59655294138c67cb82c7125605041d98259126602041f281f3229e0ea471893d2a5e33e5c49a9659125624c4497901925e224cc1a592b9076605041f292151f2e59644958259254a24b290ad2151f2e029c7005215a42a029c7cb5215aa52453caaa93d2a5e324bc49890192a5243da9b0cb832cb22cdc7da892b178624b49ab9826acb359645618b97125a407c5c1936125e22d2cc195361925a407c5c193612cb22f0c90a93cd2686544cc3f924d12623b34499892f203244fca5392a32a52460289fd361125a407c5c18bc3242a4d0c9e6951330fe24bc5d78bad0c4a596456189311d9a24cc49a913f310a48f486d9019169659fc59a945525ca579422893a9100a56dc73d8943114a41349ce86e50ae64082926cb4b249962167668933125e24c480c952921ed4d867d9892d1d9a24cc49789312032596449a936127524b94ac18ac330122e0c9159529253e2e5cb2c8ac330123efc5e18c4b248a44cc69e8ecd193624cc49892dd19b632c48a09885228646729d4cf9702ca0ecc0a08259069e0ad4951804127524dd4a88929b052658bc724838f07d244d29b0cb4b2cb2) (q (ReplayFast.packedGroup 6 0x6052c1ad2dd1f2e48dca86892b126a0afc1e394bf12624ecc80f9583126602041f293a5306a0dc496a93052ce60d2cb63934d06b626b487282952b9e0e241bf90c51dd641b2872cf97246e52fc498957321ca54a41c48e0930ea4af4a9053a5a74a3e5ac28d2dd1f2e0dc449998511cce4342a86c9351f2e54344998ec7261a48dc80f93e3292a6132a86d01f1df53bae775950cabff57fcb59584d9f2e54a49d6984d229d4ece9d9925b126a54a4a98955d12654ece91b8f9725ba24d41b493b3178634f4a9482bf15866024b2a8aaf2c1e60141b080a7271e50bc5c190b72b9e5a94bd1961325f659cc1f983a7271a2cd47d6955b298a634c02995d1234642bc625811f01aa610406880d330de558c93a8f99173260b4ab3985f1f0e4eb4bb194711a525acac69d237126a0dc41b798d312594e3691b8f97126a0dc41b79529271a527c81e96571e5249d4b5852fba46e4b747cb893506e20dbca9492fb24ea42949c6949f207a5ac479450a5a5ba3e5c1b080a7126a0afc85289331256560c4965055a46e3e5c1f280810696415497b9792acab59544958e0712693de67bc97189c0f48dc7cb92dd06c2029c4968e072fba015cac190af1266035cb8582eb2df1595649a8371246e3e5c9c6836f31a624b2b8ccf872e325954aee4eb59f2e0f94040834b25ee1b1c75a529f86464ce2a7acf97246e53d44988935253e24ccbc190192a124b147b1954b268a48b4a74834b1f6640cc9f68e3f07ca0204363892d06e2453c13b96f91e6a01447979041096250ecb4a80d325ee4a02a84d237253e24cc49a9509058e40cc8a755099f2e4b7494f89332a960d2c9a29673245a24d4a849851229e3cd498890729c7f3e5c71f983aaf074a7c499892b1f663bee7cb8efb246d552ea7a8931253e24ccaa590a724ea5e0cb39893506e23c02aa5cf97246e53d494f954b12560fa4499834b126240649e88f97246e43fcb39929f126624d405390331bca24b29e8d50327a24b147048f63253257a4bc5529981024a64a33917b20d60a54a61941b239e37f409f95aa9bcb4b7491b86c71bca0dc4b61928b25c6434482e85ff2fa9399e0be8e672d85552e91b8f9707d224cc7d9954aaabb4b747cb82bf014e55747469554ac774b747cb80a71bca0d2c9458f2d2c764292c32d27530c93c067cb92dd246e0d2c7809592a53f24b4a4a9551253d5f5645497d4a53f48dc7cb929f29ea24c449a90192556407c1b895cf1786029c13b8ecb2b6e1b9c94596231e6e074c03a965701163c4c9a0832b0226398406d812101ae1b1c8a3821d04023d94a86936f2aae57a47345557aaae1d3ca2694f9257a3f8aadbd23729ea24c449a90192b6e0dcca9d8e62ab6f48dca7a8931178624d4955929f1d9656dc49593b726ea4d1491692bd27da413a9bad2371f2e53d45e1901f126224d480c9375253e2e0c9558b352c5a584c561980924563eac89b8ecb12564edcadb80a71a52429c8af8f191d8a494491e8c9b22824d044028e97209e4fb427a93291d063ccca5e8e9f304e2d2c79f51419f0e3e5c96e8cb12282562c927923d014e317c49a95cf2d1e3de4b2a969129424c5c8118f092fbe56cc69e97f706c655ac3e192591e8a3972765d2371f0e3e5c80f8b831586602491580a7271e317c49a901926ea34a4557960f2d4a44dcb09952906d244d4b588d3d1d9648dc7cb8f87203e2e0c56198092456583cb5296132f464e3c1b882b52516588c0e99033009644ccb358f29193632c497c8fad23393b2e6589251228254ec7318c9b12562cd47d68b4b2d1e3de4b4893171d963c24a679208a53f53d44988935203254a494f52ab92624aacb3993d4a9eb48dc7cb8935297e24b29d9cf9725ba48dc1fc93b329ea45ac49581832e764dc44994f8799b64b7649a8f97246e4b7449894bf125948de7cb9237126a3e1c49696152d693e1e7c3892f30ca1b1c4968f97246e24d41fc82c70306434486995cf275604fc6ef8ddd1bb637c46f480a51f0e094413996f900a20f141e0943b280e03447c553ab926a3e5c9d59237125a5854b5a53aba75624b47cb8051246e5a34a65961912554eae9d592dd126a532c49653ab9f2e24d491b893327564e5c177892f1c7e4e8c7ea80810696524c0528f8704a20f94a138df3125a09cc363986928754eae49a923727563e5cbe393a31faa24d449994c1246d4eae1fc93aaaf8f3e5c49a967327565f1c49653ab9f2e24cc91b8935014a379416396b512595306a6093ab2a794e8e9d18f87275a3e5c91b80a5202209cc49650119f2e48dc49a83f912660d2c128901104964b740c181811bca3cb414a8fc4a7473e5c49a9237014a09449d1928712594e8e7cb9673246e24cc49a80a51f0e07640ed834b25164e8c14a86c71ea13e1e7c3979512653e1e49a8f97246e0fe405992751f0e48fc6f2892d1f2e5ad491bc92d125e24d491b965925e548de498892f246e4bc4a1486e5281e3e5c498892f126a56c4b3994a32cb224ac49694290dca1b8496e834b2a12029c989948927fa49d479c8f2f0d8e54d2a07d40f126556c6a5192372cb224bcad892a3125956c6a1486e5246e24bc49890192b623bb49788fbf0d025abca3d4fbf9f2e317c5cb9659166e4fd47df8bc3189649148999241246e24bc49890192b62525464e8fb3170648aca1490ed1f6e) (ReplayFast.packedGroup 5 0x2d2cc198ac324522abcbd284d91f6e40ac9a94f87ab0660d485b92371f663e5ca868f87126655048199129173248bc49a94bf17863d9cb0991d5193a4e9c84d968f19623becc288b35252239ac98b94a119723d6c91b950d216e60d47c38ac3196244a45cc893516965b74b3f8d3d307e5882aa0d2371f2e24d4a5f8bc322523d9cb0995409ecf3d9cc0155419f6624cc77d95831f2e543485b98351f0e48dc59a8b4b126a52fc5e19129173248bcaa094c5193a4e9c84d968f103e32c449993a506e241e47cb8fb3246e24d41b8893307ca4e94363950301020d2c15a96fb30020a5cc0392752d8646e4ae893850f7e3d44ba683232eb23cc49d693bea0f339ac98b94a119723d6c819827720f25be4c288df32dba34f4b109485307e4be4aeb96cd1e7d44a67cb9237126a44a45e194bf125944a6894971726ae24b2b8bd129125648dc7cb892d26b2549499897172a0624cc1a58935274a0dc4819827720aa3cb4b7c8df3213a1b1c86e51299f6624cc8948efb243544a6c1a95832a1a327489494a52f8a609c7b396a5226e584c9d3909b2a1a560c7c38c9d274e24b4b728f97126a4a44c0856e5adca44ccb0694731a79486eab092371f2e2cd44958935125a2d2ca5f967f24362b0c55786812dbe4db48f657c5a46e3ecc7cb8935126624b45a58fb7297e5f147209673166a53bc09b963aa94b0f944995129aa1a60d47d992371f2e560c7c38933069624d48948d29274a3bec4958b3527ea48ac8198e412d4a44dcc1394a52d1e51cc69e86c729ea43744968371229e5be483c803918964d6c91b929f1f2d4d6e899935b2bfd53d691b85fd095653d2a39d237126a24cc81996dd229d44a68948fb31df624ca894cfb3246e3e5cab08b35125644a4a3990192a0624cc1a58935125a2d2cc329209206640b4a7892752aaa59cc6f2502d8d8e40b499692751f2e558491b8671125a09dc49a94bf2a0624cc1a5925320824af49f69475209e59cc70f85fb1e025134bea9158a65b48dc99692df29e961967cb92dd2ac244a43639503126602041a589350d026194a7a95631cfe39e4bde94f3263643b4aec5851a29e24d2a81cf97016202b48a78934aae760d491b8f97166a3eacc418bc3297e24b2b1dcf97246e096404090332c755d66b399758a03f584cb3e9718aac33e5c91b8931039e24b4ab08934a16f42dc91b58359f662e0aac1cc5f2a1b24b491b8f97126a543449594bf1262560cc1a83c7057e407cab995292a0659ccc28501fa46e3e5c80f89352a1a24aca5f89312b064e94499983505de5b0c1b892d52e4a49d41f2808106964eccbcd8eb520da3cc40fb83892f9e))) (q (ReplayFast.packedGroup 4 0x602cb8c8fb72cfa52049d48b351c8160cec1a8bc330664cb4ab99809125a60d47cb923730a2558440f80a713be208480c922b2066326c5e194951a524d5c13b94b724924b9469e93a916965e84b52532db0a252549965833b1062d2cc1956a5b06a6144a8696a5226e407aab9d851246e3e5cc1a8bc312562cd4ab9892d1f565a04a918821103e029c13b94b72a263f1aa91d851306a55ccb408b351f562f0c49594952a4652f4c138b4b2cfd40ce8198934a65b1b1c9965033a46e40cc77d8f35229d3beeab098511df64d048be892d30a21b1ca4a91351f2e614491b9033014e1e5c3df9695104240548044efb9f66558477d892b27f66144ab0881f292a5fdc9a093530f2e48b48535851925a48dc499903330a260d47d992371f2e4b748948935297e2f0c7c39883169648a455793a501c660cc561881f126602041a593850d8e0f94ab79409052a49d47a852dd9f2e48dcc1a9561225224d4a5f8bc31f0e620c5a598331586207c7db893303a24b74a449385166a4fd472086c724ae4cc4a92935920aa43243db91ed2bd2556296ed8351f2e4b74ab09237126a24cc89494bf17863e1cc418b4b306640cc9458ac31f6e4feca8193fd305259ccbd253a5a46e24cc49a9033274a5f82bd2d8351f2e48dcab09129126a52fc5e18f873106) (q (ReplayFast.packedGroup 3 0x34f295ad2b525ca3ecc59a98352a1a560c7cb923730a24fd491592350d8e40cc64d8bc3292a34a4b16961323aa5a3c7bc95192ac26144a868d511aa62224446940d1bce442499c90831cf95466a8c938324914ce691b8f9730a252540538277267252dc3e588212fed3ecec289561292a3ecca9496b09f6748dcab098511f663e5ca9d94eca56b48dc7d98f9730a2558449592b52a7653b2972d2e5306a48dc7cb98512ac260cc561881f2066326c5e194951a7a1b1caa8947f302a3fcc7d798830f8e1f0c3e584af267242fca8c90a71e5624b4c1a90b72ac25434c289551173248bc5e18f672c2647548418d291cde) (ReplayFast.packedGroup 0 0x4ad4c2893eb2ac14ad695a8f97246e24b4a5f8934a56b24d449692b506d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4004800080a000000040000000000000000028084000000020000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4004800080a000000040000000000000000028084000000020000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4004800080a000000040000000000000000028084000000020000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 86, 91, 99, 101, 174, 205, 207, 215, 231, 234, 246] 0x4004800080a000000040000000000000000028084000000020000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 49 ≠ false
    have hv : Q7.OrbitH7.ext p d 49 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 123 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 58) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 58 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
