import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1be35c6785f)) (.fork (leaf 0x1021c437869) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1b235c2c857)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1422644a889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xd8daa248)) (leaf 0x1151c7)))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1d239454869)) (.fork (leaf 0x11e23445883) (leaf 0x125643274))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb956b236)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x16629c51883) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf25dd256)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13683c))) (.fork (.fork (leaf 0x102145) (leaf 0x1da394668c5)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1be27c4d897) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x128820)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1da3ac6686d)) (.fork (leaf 0x16224447889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x120890)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xde13c1780f)) (.fork (leaf 0x1d22a452889) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xffdf825e)) (leaf 0x1ae34c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 11 5 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 18 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 22 6 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e6394718a3)) (.fork (leaf 0xee1cc33837) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ea3545a895)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13a26c4681d) (leaf 0x144681286))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xdfdb824c)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x19a2744680d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x11e88c)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x2402803004003004)) (.fork (leaf 0x15e2a4538a3) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12e8ac)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1388c0))) (.fork (.fork (leaf 0x105147) (leaf 0xb155b2b4)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x2023e46c8b9)) (.fork (leaf 0x14227c4e899) (leaf 0x1478de))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xeadce252)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd159b244)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1762bc5588b) (leaf 0x151872))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x105603262)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 13 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 16 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 9 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d639c728e3)) (.fork (leaf 0x1e61cc31833) (leaf 0x10de14426))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e2c45782f) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f63cc59873)) (.fork (leaf 0x13e2744d88b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdc5b1360)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1de3ac7186b)) (.fork (leaf 0x19a2444688b) (leaf 0x13b846))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x11d80a)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x5702e)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x12d82a)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee39c63867)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13783e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3cc6a8d3)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe75c738c)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e23bc758af)) (.fork (leaf 0x340580a012223846010) (leaf 0x13666527e))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xcd593242)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0xda19416825)) (.fork (leaf 0x15e2b45582b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x102dfe260)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 12 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 15 6 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 8 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 23 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1e63ac71863)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1de39c578a7)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x144858))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xe25bd24e)) (leaf 0x1da334658c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x15e27c4788b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x11f88e)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x12222408809)) (.fork (leaf 0x1161a7) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xfcdf23e2)) (leaf 0x1ee37c6c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e23a4738a9)) (.fork (leaf 0x18624c41803) (leaf 0x12163b272))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb5563234)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1822844e891) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xee5d53a8)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xd55a3246)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xde19c27847)) (.fork (leaf 0x15a2ac5282d) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x108e0a264)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 14 3 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 21 7 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 1 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 17 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 10 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 25 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x116a2b)) (.fork (leaf 0x1e61d439833) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023c440871)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1b22844c889) (leaf 0x142854))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xdb5af24a)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f63b4758ab)) (.fork (leaf 0x15626c45883) (leaf 0x126645274))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xbc5712e0)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xde19c31847) (leaf 0xf45e1258)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xf61cc3585b) (leaf 0x11762744c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1a233c668cb)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xe65c5388)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da394668ad)) (.fork (leaf 0x1a224446889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xcb58f240)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x13e25c0f817)) (.fork (leaf 0x15e2b4558a3) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x1308b0)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 12 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 19 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 15 4 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 7 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1e639c718c3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xe0dba24c)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19e2444788b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xc3d802fe)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xfbdf025c)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d239c728c9)) (.fork (leaf 0x12622c41803) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb355f2bc)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x14227c4e821) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xecdd2254)) (leaf 0x1a233c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x123816)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xf61cc1d833)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x106e06262)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 21 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 0 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 17 3 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 24 6 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf21dc39857) (leaf 0x1348b8))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17627c4d893) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12681c)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f63ac658ab)) (.fork (leaf 0x15a2744888d) (leaf 0x12964b276))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xc05792f0)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x72064)) (.fork (leaf 0x16a2b452825) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xf85e925a)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1021f43d875) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1de3ac738e3)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1161f7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1298a2)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1de3ac738cf)) (.fork (leaf 0x16a2644a893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xcf597242)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xee19c1b827)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1508f0))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x103e00260)) (leaf 0x1c23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 4 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 8 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 23 7 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021e434839) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f63ac5d8ab)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14227c4b81f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xe35bf37c)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19e27c4780f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc758730c)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722a453889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xfedf625e)) (leaf 0x1ee3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f23a473869)) (.fork (leaf 0x19224444809) (leaf 0x12363f272))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x11b806)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023f4768dd)) (.fork (leaf 0x1c22844e821) (leaf 0x1498e2))) (.fork (.fork (leaf 0xd219422825) (leaf 0xf05d9256)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1f63d479873)) (.fork (leaf 0x13225c4a889) (leaf 0x141852))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x124818)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xf61ac2d84b)) (.fork (leaf 0x15a2944682d) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x109e0c416)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 14 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 6 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 22 4 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 18 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(prev h 25 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1021c428831) (leaf 0x10c611266))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xd219c32863)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1b22644a889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xd9dac248)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1da3ac7186b)) (.fork (leaf 0x13623c45883) (leaf 0x125e44274))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xba56d236)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x12c8a8)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1ec3583b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1be35c678c7)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x17e27c4d81f) (leaf 0x1458da))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xe5dc4250)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e23b4668ad)) (.fork (leaf 0x14224446889) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xca58d240)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d22c454889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x1005f93f0)) (leaf 0x1ee35c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 11 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 15 3 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 7 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 22 7 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d639c718c3)) (.fork (leaf 0xfe1dc33857) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822c4578ad) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ba2744a81d) (leaf 0x144e82502))) (.fork (.fork (leaf 0x10c15d) (leaf 0xe05b924c)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13e2444788b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xc357f23c)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xfb5ef25c)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021fc3783f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb255d2b8)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1822844f89d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x12a824)) (leaf 0x1be344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1aa2744c895) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd259d338)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d62bc5588b) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x105e04406)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 21 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 0 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 9 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(prev h 24 4 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ce394718c3)) (.fork (leaf 0xf21d439865) (leaf 0x10e615428))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1da3345688d)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e638c59873)) (.fork (leaf 0x1762744d893) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xdcdb2362)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d638c6586b)) (.fork (leaf 0x19a2744688b) (leaf 0x128649276))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xbf57723a)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x6a054)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14b866))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf75e725a)) (leaf 0x1e635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ce31c53867)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1d239c728e3)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x112a23)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1468dc))) (.fork (.fork (leaf 0xce19431823) (leaf 0xe7dc838e)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e23bc678af)) (.fork (leaf 0x1a626c49883) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xce595242)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1035ff260)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 4 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 20 3 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 15 7 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 8 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1da39452865)) (.fork (leaf 0x1021e43a869) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1da3ac568ab)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x17e2844f897) (leaf 0x148689288))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xe2dbe37a)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc6d8623e)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x15222414809)) (.fork (leaf 0x15229c52889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x12f8ae)) (leaf 0x1ee3646b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13224444809) (leaf 0x12263d272))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb6565234)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x14227448821) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x12b826)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x13be70280))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xd5da4346)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xba16c2684b)) (.fork (leaf 0x1622b45288d) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1de1bc3582f) (leaf 0x10960b414)) (leaf 0x1fa3746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 14 4 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 6 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 10 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 23, 119] (by decide)),(prev h 25 4 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2023846e8d9)) (.fork (leaf 0x1e61dc39833) (leaf 0x10d613424))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023f44087d)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f63cc698b3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xdbdb035e)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1da3ac6586b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x126e46274))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xbd5732e4)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x4f01e)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xf55e3258)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ee3bc73867)) (.fork (leaf 0xf61cc2d83b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1de3ac678cb)) (leaf 0x1121b1))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe6dc638a)) (leaf 0x1da3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1a228448889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x121812)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1422741081d)) (.fork (leaf 0x15e2b45588b) (leaf 0x14f86e))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x1025fd260)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 12 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 19 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(bitC h 23 1 2 (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 15 5 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 23 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da394568a5)) (.fork (leaf 0x1822c4578a9) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x146685286))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x12781e)) (leaf 0x1a23346588d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x19e27c4888f) (leaf 0x13d84a))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xc4d82302)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x14620c11803)) (.fork (leaf 0x1111a7) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xfc5f13e0)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d239c72869)) (.fork (leaf 0x18622c41803) (leaf 0x139842))) (.fork (.fork (leaf 0xd212422809) (leaf 0xb4561234)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1c22844e899) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xeddd4254)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de39c6786f)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd45a1246)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x20230440841)) (.fork (leaf 0x1622b4558a5) (leaf 0x1528f4))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x10760740c)) (leaf 0x1c23746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 21 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 1 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 17 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 10 3 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 24 7 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d6394718a3)) (.fork (leaf 0xfe1dc39857) (leaf 0x110619268))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x13a26c4a88d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xdf5b724c)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f63ac5586b)) (.fork (leaf 0x19a2b44888d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xc157b2f4)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2102202402803004)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xf95eb25a)) (leaf 0x1aa34c62895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1021f42e83d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1f63cc758e3)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x2023e47b8d9)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe619431843) (leaf 0xe9dcc252)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1de3ac7386f)) (.fork (leaf 0x16a2744a893) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x122894)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1762bc558a3) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x131832)) (leaf 0x1c23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 13 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 20 7 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 16 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f63cc5d8b3)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1be2844f88f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xe45c124e)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x12223c46889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xc8589310)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622a452889) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xff5f725e)) (leaf 0x1b235c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1d239c54869)) (.fork (leaf 0x19226444809) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xb8569236)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x15629451883) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf15db256)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1722644b889) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xd7da8248)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xbe16c2b853)) (.fork (leaf 0x1da2f45682d) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x10a60d418)) (leaf 0x1fe37c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 14 7 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 22 5 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 18 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 11 3 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(prev h 25 6 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021c437831) (leaf 0x1338b6))) (.fork (.fork (leaf 0x10213d) (leaf 0x20238440861)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f63dc79873)) (.fork (leaf 0x1722644a889) (leaf 0x13e675282))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xd95ab248)) (leaf 0x1181c7)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f63bc768eb)) (.fork (leaf 0x19623445883) (leaf 0x125643484))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xb9d6c236)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1662ac51883) (leaf 0x14a864))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x12c828)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x105145) (leaf 0x1ea3946a8c5)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1288a0)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1a224447889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xc9d8c240)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x13a2540e815)) (.fork (leaf 0x1722c454889) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xffdf83ee)) (leaf 0x1ee37c6b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 11 6 (by decide))⟩,(bitC h 34 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 15 1 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(prev h 22 6 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1e63ac738e3)) (.fork (leaf 0xee1cc2b837) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1be35c4f897)) (.fork (leaf 0x1622bc568a9) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ba2844e895) (leaf 0x144e82286))) (.fork (.fork (leaf 0x10615d) (leaf 0xdfdb836e)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x19a2b44680d) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc2d7e23c)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x640a813024043084)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xfadee25c)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021fc3785f) (leaf 0x11de34270))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb1d5c2b6)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c4e891) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xeb5cf252)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1de3ac678af)) (.fork (leaf 0x16a2744c895) (leaf 0x140850))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd1d9c244)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1622b41882d)) (.fork (leaf 0x1d62ec578ab) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x105e04262)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(prev h 13 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 21 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 0 4 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 16 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 9 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 24 4 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10e615266))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ba3344e88d)) (.fork (leaf 0x15e2ac5388f) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e638c69873)) (.fork (leaf 0x17627c4e89b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xdcdb224a)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f63bc758ab)) (.fork (leaf 0x15a2744688b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x11d88a)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x5a034)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x12d8aa)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee39c53867)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1378be))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ee3cc6b8d3)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1101f7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14685c))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe7dc8250)) (leaf 0x1da3746688d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e23bc738cf)) (.fork (leaf 0x16626c49883) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xcdd94242)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x15a29416825)) (.fork (leaf 0x1762b4558a3) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x102dfe3fa)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 12 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 15 7 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 8 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(prev h 23 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ca38c52865)) (.fork (leaf 0x106a0b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1622bc568ab)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1448d8))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xe2dbe24e)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19e27c4788b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc658523e)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1322240c809)) (.fork (leaf 0x1171a7) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x12f82e)) (leaf 0x1be3646b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e23a473869)) (.fork (leaf 0x18628c41803) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb5d64234)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1c22844e891) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xeedd63aa)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x114a27)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xd5da4246)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xee19c2b847)) (.fork (leaf 0x17a2b45582d) (leaf 0x153876))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x10960b264)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 14 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 17 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 10 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 25 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023846f8d9)) (.fork (leaf 0x1e61dc39863) (leaf 0x10d613266))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023e440879)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1f63cc71873)) (.fork (leaf 0x1b22e44c889) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xdbdb024a)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1f63b47586b)) (.fork (leaf 0x19626c45883) (leaf 0x126645488))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xbcd722e2)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x87)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xf4de2258)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ee3a473867)) (.fork (leaf 0xf61cc3583b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1da3ac668cb)) (leaf 0x3603c0600b11582a048030))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1be2fc4f897) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xe6dc6250)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16228448889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xcbd9031e)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xee15c1b817)) (.fork (leaf 0x1762bc568ab) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x101dfc260)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 12 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 19 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 15 5 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 7 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 23 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1e639c718a3)) (.fork (leaf 0xee19c2b837) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x10210418821) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1622bc56831) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe0dba372)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x15e27c4888f) (leaf 0x12de54278))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xc4581300)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x12620c09803)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xfbdf03de)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d239c728a9)) (.fork (leaf 0x14622c41803) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xb212422809) (leaf 0x11a804)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1822844f899) (leaf 0x148860))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xed5d3254)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1de39c678af)) (.fork (leaf 0x16a2744a815) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x123896)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x152874))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x107607262)) (leaf 0x1c23746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 21 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 17 4 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 24 7 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d6394718c3)) (.fork (leaf 0xf21dc33857) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de33c5788f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17627c4d88b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xdedb624c)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f63ac6586b)) (.fork (leaf 0x19a2744888d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xc0d7a2f2)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x73066)) (.fork (leaf 0x1ca2d452825) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xf8dea25a)) (leaf 0x1ba35469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1021f43a85d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ee3cc738e3)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1181f7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15069928c))) (.fork (.fork (leaf 0xd619431823) (leaf 0xe95cb252)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1de3ac738af)) (.fork (leaf 0x1aa2644a893) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x122814)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x620bc1682b)) (.fork (leaf 0x1d62b45588b) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x103e003fe)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 13 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 4 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 20 6 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 16 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 23 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1021e42c839) (leaf 0x114e22442))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3cc5a8b3)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17e2844f88f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xe3dc037e)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xc7d8830e)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x13a2340e80d)) (.fork (leaf 0x1d22a453889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xfedf63ea)) (leaf 0x1ee3646b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1d239c64869)) (.fork (leaf 0x15226444809) (leaf 0x13a844))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb7d68236)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14e29451883) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf0dda256)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1422644b889) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x124898)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1da2b45282d) (leaf 0x154878))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x10a60d264)) (leaf 0x1c237c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 14 6 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 22 4 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 18 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 25 6 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1e61dc3a873) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xda1ac32863)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1722844c889) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x12581a)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f63b4758cb)) (.fork (leaf 0x15623c45883) (leaf 0x125e44486))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xbbd702de)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x85)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xf3de0258)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1de39c678c7)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1be27c4d81f) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xe65c5250)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16224446889) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xcad8e240)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xbe15c0f817)) (.fork (leaf 0x1d22e454889) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x130830)) (leaf 0x1ee35c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 19 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 15 4 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 7 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1d639c718a3)) (.fork (leaf 0xfe1dc33837) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1622bc56891) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x145683286))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xe05b9370)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15e2444788b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xc357f2fc)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14c868))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xfb5ef3dc)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb2d5e2ba)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1c22844f89d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12a8a4)) (leaf 0x1de344678c7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd2d9e33a)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x106605262)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 21 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 0 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 9 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 24 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ce394718a3)) (.fork (leaf 0xfa1d439865) (leaf 0x134838))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e634c59873)) (.fork (leaf 0x1762744d88b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xdd5b324a)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d638c5586b)) (.fork (leaf 0x19a2b44688b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xbfd782ee)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x6d05a)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf7de825a)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x102a03) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1da3ac728e3)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1141f7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x129822)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xced96242)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xde19c17827)) (.fork (leaf 0x1762b45588b) (leaf 0x150870))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x1035ff3fc)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(prev h 4 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 20 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 8 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 23 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ca31452865)) (.fork (leaf 0x1021e43a839) (leaf 0x114621440))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1de3ac578ab)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1be2844f897) (leaf 0x148689510))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe35bf24e)) (leaf 0x1da374668cb)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1da3ac728cd)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc758723e)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x19222424809)) (.fork (leaf 0x1622a453889) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xfe5f525e)) (leaf 0x1b235c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1f23a4738a9)) (.fork (leaf 0x15224444809) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xb6d66234)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x110a1f)) (.fork (leaf 0x1822844e821) (leaf 0x149862))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x12b8a6)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1ee3d479873)) (.fork (leaf 0x117197) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xd65a5348)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xbe16c2784b)) (.fork (leaf 0x1da2c45682d) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x109e0c264)) (leaf 0x1fa3746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 14 5 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 6 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 22 3 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 10 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 25 5 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1e61cc31853) (leaf 0x10de14266))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622bc558a7) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f63cc69873)) (.fork (leaf 0x13e2744d893) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xdc5b124a)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1da3ac5586b)) (.fork (leaf 0x13a2444688b) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xbdd742e6)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x5602c)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xf5de4258)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1f61ec3985b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1b235c6a8d3)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe75c7250)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1a22c448889) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x121892)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x14227c1081f)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x1025fd3f8)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 12 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 19 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 15 6 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(prev h 23 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ea3945a8a5)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x146685508))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x12789e)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x11f80e)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x18620c21803)) (.fork (leaf 0x1131a7) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xfcdf225c)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e23a4738c9)) (.fork (leaf 0x14624c41803) (leaf 0x1398c2))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb4d62234)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1422744c821) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xee5d5254)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fe3bc678af)) (.fork (leaf 0x13e2644b893) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xd4da2246)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xbe15c27847)) (.fork (leaf 0x15a2ac5288d) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x132834)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 21 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 1 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 17 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 10 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e6394718c3)) (.fork (leaf 0xee1cc33857) (leaf 0x110619430))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ba3544e895)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ba2744d895) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xdf5b736c)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d632c5586b)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13c848))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x11e80c)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x610a212422843084)) (.fork (leaf 0x10f1a5) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12e82c)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x138840))) (.fork (.fork (leaf 0x101147) (leaf 0xb0d5a2b2)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14785e))) (.fork (.fork (leaf 0xe619431823) (leaf 0xea5cd252)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1aa2744a893) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xd0d9a244)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1d62bc558a3) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x1318b2)) (leaf 0x1f23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 13 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 2 (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(prev h 0 2 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 16 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 9 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x115623444))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1ba354668c5)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xe45c1380)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x14224447889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x120810)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1722a452889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xff5f73ec)) (leaf 0x1be35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1d239464869)) (.fork (leaf 0x1922a444809) (leaf 0x124e42274))) (.fork (.fork (leaf 0xb613425843) (leaf 0xb8d6a236)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023fc7b8df)) (.fork (leaf 0x15629c51883) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xf1ddc256)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1b22644b889) (leaf 0x13de74282))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xd85a9248)) (leaf 0x38c3986b0c818e30843046))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xf61cc2d853)) (.fork (leaf 0x1da2b44682d) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x10ae0e264)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 14 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(prev h 22 5 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 18 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 11 4 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 25 7 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3eb67d68b8ea0073eb45c650019f5a2e2a7ffcfad17113ff67d68b869f373e6c5c04ffb9f362dfa7fccf9b16f93fde7cd8b7a9feb3e6c5bc4f9f9f3e2d8a7f9cf9f16c13fc67cf8b5e9fdf3e7c5ae4fed9f3e2d6a7f5cfaf16a53e767ce8b029fd33e745804fe79f3a2bfa7f2cf9d15f93ea67d48ae29f473e8c5694fe39f462b427d2cfa515893e667d28ac29f2b2ad47ca8f99154d3f867ca8aa29fbf262c37f4fdd931616aa7edc9870b393f664c4825c9faf261407b4fd59312016a7e9c31b132d3f4649984e90ce13f3e4cd894d1f9b1bec42b4fcb931a023c7e4c33d01893f1e3ca899706660c1a7e2c2c31ed53f0e2d2861e9f83188c2c886089f7f031c4c64fbd99221bf46494fbb98da3de46374fb996ca16645b34fb782da2642728c98d018a39440644fb5905a20bc7b64fb3931e182450886069f1f2b6c56e8f9189d6264a7cfcb571eee2d627cdcb7516ee3e5e7cb85a90216266a7cbc10913213e4e5b289d316cd3e865c88b931f4f04b409c898f0ba226427d6cb831efe2e127d8cb431682273458c4faf960e3ebc7d58f9d167a3ec45798b0316263ebc7ce8fa9167a3ec459f8b25164e2c645878b011f5a2bc27d8cb2f165a2ba44e48aea9f5f3ebc7d88f9d160a3eac57b8fa715ce3e8c56c8fa11f263e5c7cd8f9f1f223e3c7158e2914d13e3e7c78a769f233e445424f9f9f3e2a3a7cdcf9b15393e5e7cb8aac9f273e4c55e4fa19f422b2a7d8cb07162d3ebe7ce8fab1f522ca45958b19160e2c4c5818af51f5b2b8c56d89c315b93e567ca8a911ee62a4a7cacf9515293e7657c8f7d15f53eae7d48fa715c93ea67d48fab1f3a3e647ca8ab715722ac45528aa715422a547718a929f573e945634fa99f462b527d3cfa71f4a3e845644fa79f462b5a7d2cabf1ef62b027d1cacd1eea2b3a7d0cf931f3a2aea7c9cf971f262aaa7cbcf9b1f2e2a6a7cdcf9f1f362a327cfcf9f1f4238a47138a669f433e3c53a4f9f9f222a0a7cecf931f322aa27c9cf971f262a627cbcf9b1f2e2a2a7cdcf9b1f3a389c7128a649f3b3e3c5394f9b9f222a027cccf931f2a2a5a7c9cf971f262a227cbcf971f3238947118a629f333e3c5384f979f2229fa7cacf93150e3e547cb8e211c3e297a7cbcf8f14d93e567c88a7a9f273e4c7ca8e231c4229827cacf8f14dd3e4e53e8f91931229e27c7c98514d53e360048a0f00153e2e0048a0d00153e260048a0b00153e1e0048a0900153e160048a0300153e0e00489ed00153e0600289b7000d3dfe00289b5000d3df600289b3000d3dee00289b1000d3de600089af00053dde00089ad00053dd600089ab00053dce00089a900053dc64c5898713453dbe4c4898513413db64c3898b133d3dae4c2898913393da64c0800a9ecf25fc0054f6592fa002a7b1c97900153d864b0800a9ebf257c0054f5d92ba002a7adc80d00153d66405800a9eaf1c5c0034f558e2a001a7a9c713000d3d4638880069e9f1c3c0034f4d8e1a001a7a5c70b000d3d2638480069e8f1c1c0034f458e0a001a7a1c6d300053d0636880029e7f1b3c0014f3d8d9a000a79dc6c900153ce6363800a9e6f171c0034f358b8a001a799c5c3000d3cc62e080069e5f16fc0034f2d8b7a001a795c5bb000d3ca62dc80069e4f16dc0034f258b6a001a791c58300053c862c080029e3f15fc0014f1d8afa000a78dc57b00053c6628580069e2f14240034f158a0e001a789c505000d3c4628180069e1f14040034f0d89fe001a785c4fd000d3c2627d80069e0f13e40034f0589aa000a781c4d300053c0626780069dff13340034efd8996001a77dc4c9000d3be626380069def13140034ef58986001a779c4c1000d3bc625f80069ddf12f40034eed8916000a775c48900053ba624380029dcf12140014ee58906000a771c48100053b86003847f00093b7e003847d00093b76003847b00093b6e003847900093b66003847700093b5e003847500093b56001847300013b4e001847100013b46001846f00013b3e001846d00013b36001846b00013b2e001846900013b2623280089d8f118c0044ec588c20022761c45d00113b0622d80089d7f11640044ebd8876002275dc43900113ae621b80089d6f10d40044eb5880a0022759c40300113ac620080089d5f0d2c0044ead86920022755c34700113aa61a280089d4f09cc0024ea584e20012751c26f00093a8613680049d3f09ac0024e9d84d2001274dc26700093a6613280049d2f098c0024e9584660002749c23100013a4611780009d1f08ac0044e8d84520022745c22700113a2611280089d0f088c0044e85822e0012741c11500093a0608980049cff04440024e7d821e001273dc10d000939e607580009cef03a40004e75814a0012739c0a3000939c605080049cdf027c0024e6d813a0012735c09b000939a604c80049ccf025c0024e65812a0012731c0930009398603b80009cbf01d40004e5d80e2001272dc06f0009396603680049caf01ac0024e5580d20012729c0670009394603280049c9f018c0024e4d80560002725c0290001392601380009c8f00940004e4580460002721c02100013906002801f000d38fe002801d000d38f6002801b000d38ee0028019000d38e60028017000d38de0008015000538d60008013000538ce0008011000538c6000800f000538be000800d0005) (ReplayFast.packedGroup 6 0x43a6018898f20d6390c72a90d921c200bc01a8e4720e642fc4fe8996a1cf138c4c950e59e0e3c3c2af50e393ce079a870c98d041e033283ad075132613a44ca5075805e00c44c7899120d6390c72a90d920ea00d47239073217e27f44cb50cf841a420286fcda71b5221ec43e8f70a0eb263410d80cca17703344c6509b9ee21b8c3d650d9a1b200c401a909b2176263c0198f7b1c8e3dcc45f906f132a429c4c784e509be413437190751ee23db431185c90c0d41d685384e520e940d64c689c5018d41d626f904d0dc63db42c38f70a1b3391c01780350062263c85d906f21b2390c7238e45005e00d472a8031131e42ec83a80c1206943664c690730d52264a862cd071a3542ce2e788e30e3a42c2869cd6b1f0a35b281ace431c8e391401780351caa00c44c790bb20ea27144c6509d91c622b286acdf721a942164c68215018d42664cb82c1060d42863ad877b20f6418284dd09b1c86391472b8031131e428484c909aa1434284842509b9ee63dec7218e471c8a00bc01a8e571caa00cc01890bb1322426c4c7909d043241d44c8821920fa40cc4eb899b131e40d486990b3218942767218e471c8a00d472b8e55006600c485d909b131e22fc8378f73132a413484e90d2a18b22fc41190c4a167264410c903307c60fc4859907d13ae266c81a8f9720de263c35190d91e1e14fc29d90630de63dc486f906f21b214fc2e990cf1329437e45f90cca13b1a8c28989710bb2424434a50d39322083483e81ad03c9433e86c85651336423c26f90cf209a3db284dc991131a085406350bb806242ec403909b21a642744c750a3a146380286ad0a31bfd433e4cd88cb118a1fc426f90d92056159c86790d4a1b7219c43289a6a137264485d880721a600c44c78e571c8a390c84c820d2135434e018898f117e434a81fc5c90b4e40fa861c949128a269a869d0d3218642ec0188033006a3dec7b990daa1131aec3619080a1b7263c86d80910186422286ec98f21b741ac4c9859120d1435e86b8558a1b31a8c289852aa11342244c790a720d6264c83484dd09c6162c7b886d71ed9422628f85232112435e50b855aa1a7390c7228e570062434c4c788bf13221c7410690d6a1a3263c35190d0a1af264483e903311ca275c4cd8823115625c40d681e4a1a7434c1068990a1ab266c3518513211e14ac78785650ace3dc44d386f3128a21d443050cba0521c743ad50d39c86391c4c882d31cae00c4722802f006a42ec861803320fa40cc1f683f521a642fc4c786a30a2614ac78788bf131e1a8c7cb90bf1ef6429c86590d11ee1434e0d681e4a1a31764866508f92da252435f8982a19f433c4cd89a7211e21dc42f50cf9336432442b88771292269a866c98f0c0a3cb430150c9a192266a865c99b0de63d44864c85914b62172863cf331e5e1802862c5d912e222a2844c51f0a461562861c031131e430c84e90c32176030c0488031131e00bc01a8e451c8e0b4c84490bf20e61acc0f486c3100e12dc84550c18a1e135a861d0c3218200c44c78e571c8a390c850909aa1870b4c85d8031131e00bc01a8e47217e41cc3548992a183426416990bb1c8e00bc01a8031131e42fc83986a9132542fe3fc90bd8612265a844d089132e1fe418450bb938e263285cc64f0b0942de7898f70a16b238c45250b393220fcc81950b1914e297445250af8c4a18a44d350ad9986340c66b8ceca157369c1d58da8a1531ddc50d8774a14f1d645248756a14b1f5c4d350a39bf63e246fe50a1a13a08344c8508ba116263284fd0992136427682b8996a137264483e903313ae239484b899aa13311444cb5097917e1c748415095917e1c742ec88a4a1271cdc3a18770a123196c32c8f6ca11f25144239077134e231431f88f4a0ff1e6483f508d92d6260a845c553144a1552844c6a30a2614a2843c9fd061142164c8871d117e40cc83e88e513ae266c841c973104622aa782cf051ed942060cc81e4a09f173c4565075a0de41d4351904ea0ff1e5c7b6507d82ee264283dcf151e5e3dc283cc307132d41de3be877f134d41d60f48fbf0d6641ce2948a250a4d41c637e899aa0df1fe4836c30b132d41ae3548992a0d3263c3018a330c01419e4a3894b134d419660b81c31831418e3b78a490ed941864c786010eb63ccc814505f8fe2265282ec6e9125e20ea810d0211329416e4cd902b1f9d41661cd89f30739415e228845520ab22fc2e788e320a71c744525051842a07ba824c98f0d461764824504f932e3efc18585130ff214a2826c71b20971b743ac5049931e127c45f8602a08f09f413b8f6aa08b3dc481486f10ee9410e27689949d0326641bd83811d020e9c7b750419322041c1f68fb6a07f3ddc32a858b0b0940f60838394a0771954499891aa07318f4320901ea06f26442d38616a06b23ac476903382e22642818c673205140be35286ab134d40b63b88a470ee940ae414882b1ed940a63c0877b1ee1409e22581a1027a0792812c3510825407e3e6901ea0470b2c1668f6aa0433d3c3d4901f8fa23dc280ec0890365406e2d3882b0b0940664c886211462186a80bc0d101a63dba80ac78b0f1e3db2809c2c9058e3daa808c1bd13b206e27a7c9950f4a3d3c3d4500f856a0adc7b7500d9c3a38b27ddcfbb18f1402e7dd8c76a0133eec63a50079f7631ca802cfbb18e1)) (q (ReplayFast.packedGroup 6 0x3e8e02184a3131d3fc67f88fa316963ec45a08b43169a15a45978b33163a2c1c8e74fa39f4649047d18b07239e2c7c5848fe5236e3e3c7f18f9923963f8454f89bb1541490658c8b1d160e473a91fc20f03e148f64c984e912661664333523b829e263a91cc289051e3daa91bc99b0856266c083914ea46b1a7c274852ca4670c7c836523192ea0c1a917c98d04360144062522d978e18ac5e4505da0ba2662915c35b1ed548a67c6844508cd489e064898c9f8726443118fc2a44b264480c8f270c4e3dc2911c7db0fc6269a910c8db243f22a452588a0a397472c5595105a20a37c290ed1051bdd3e8e7d18b389f1f3e3c56f51b7a36e2bb290dc1830c76264290cc08f043606ca90bc9950dd21fcc3d252158c322642909c3f707ca2692908c995063e1ba43d6520f9b9a23746e7520d99c60ae4672520b9a621f4c69952099ca23dba903c63903263dc4902cf811edd480e629821318a148066138c03181547fe671878319c947f63ee89a6a3f70c1c4cb51f991da0fbc4cd51f7820e0e728fac42b010e06ca8f9c1bb03660e747339134a26f44dc25c898ca3e322e48cd51ef89ce1fcc8d3d029234e3dc28f6c44d03e147ae0ba8990a3d324b449489a6a3cf0c344fa8306a3cb238c89c88a0a3c71f3c3e589a6a3c3023c8efc42b036547761f9812107a9476e39284970eb147662ea85db1ed9475e0fb81e6a3ab068c0d08f6aa3a71f4c4ca51d18bd217ac7b64f958732266a8a7c3fb229d3ebe7b9848c9fd717942ef8f6c9fd31c7445b87609f3b264c3378a2f0cd53e7e4c989311f37163c3334fad9cf23a4c7b54f93931a3efc4e380cca39b47347c98fad1f363fcc5b98f9f1f3a2c1c7f48b0f1fd63ec45904f9d9fd63ec47ce8b2516763ebc5aa4f939f422e728e6cbb1175e47345cf8f93174147367f98b6f1ff6400c7d2cfa117353fce7f98fa51f462cec8e68f9d164d3e965a88fa3166e2cb45978b4f1686273c5a04fa3a39a2c8c58391cf9fce2c2a8e6cfe71fd22c427f3cfe7239a473c7d18fa523963e528e7cf8f15c147368db8aeea397472c4c68aaf09722ac28e5caaf226e2ac28e4cc5f1f0631828e3cc9f1f0232828e2ccad0e4232ba8e1d1c3131a358419f8d5ea387357c4038d609f53370c4608dc4a38338347c58e0e9f5738547c68e169f3b3fa458a8f9d236e3eac5794fe99fd247047c78fa8a38346dc5784fbd99263ef44cd825b19213a064cc834f1d0146fe4c98931237b165c33351bb81fa05ec0ba51b9932205fc0259032a36f2ba40488aeaa36b2d045a191b38aea15bc7b851b199ba33c46798ce319ca335c4fd8ccea35f3dc48d6cf7d1edd46ae24c860aa353169430e51a78dc61d828d2c7ef0fd2269a8cfcf7904fe467a8d1c4ad1ee1468646788b3114d467e11d8234a33b264c2cb899312621ab4336519b91522934451519989c619c28cbc66d132546566d383b51b51464e453890b1149464640c88b9114d463e2888493091946363c984df09ad462e2d8918990121c028c3c50f0a223db28c2c71d116e229a8c1c99111c640dc8c086f722fd460689c876ca2ff40dc7b6517d8e5642f28bdc4e51eea1e4c27790c0a2f3264c4998668a2ef369c1d68da8a2eb3d247a2916e9e4b264c7948f250cd145ce4c98f011ee23cb47998668a2e3264430d8f271e023dc28b7c99522ce29443d5516d933220fc5218840a2d726347868f170aa945a68b1867520ed459e3d18994a2cb19944c94f279322447c793861aa2c719e433e9028a2c30af415d8f6ea2bf021c7b7515d982e30643408992a2b734c469987e5132945664c8911f0c363e5c7938fdc9ec71abc7b19072a2af246452889209f8b0afc7e25155914628dc4555153929a208c48c515185c23a6c173514f84ae0e528a6c81b103a3db28a5c605131d45261678996a28f26447928f2d0c3145164c685571e12450e2b18f70a283265c19b830aa27f265c228830a9fa70c647e9852ea27b065409e8451041e079289dc105036544e639387291ed944de25d8059132144d61d383a91edd44ce1b6836b1ed544c6403898c9d7b3e0475e8ebb04e93c264c685571e12154a897c1e703e227ac34a512d8f4a2652895c83b133144a66d3886d1b51449e80f82e3224b1f843f38f70a2471f843ee87e71ee2448631989a6a23f185c4c8511d93320ea4079837ea237266c12683a722330e7c4eb8398a22f03fc0e381b4a22b093417b82e2a227305c0e68c18a22315dc2bc89a6a21f137c294510d8c8a19044d3510b8c8619244d35109a056215a883cdf3086237d2882cdeb1bda24d44ca509f9be610b46fa50d987d6436283ac61f142e187272bce5720ea00c44c79057132d39164ea81729caf41d40188e571c8a390c84f898ea12f236484b509fa13e2642881c86f10ea269a84fc20d213d44062728994a1ff209c4128f6ca1fb40a43ad50fb979a2f8a87cc5650ace430a86cc2570565395629b85410a5d41d67218e47005e00d4018898f20ea395486c90f520de41ac83990f7932613a44ca50f581962632879c7ad132943c637d88eb20c543be78a8f110a4d43b61db89a4a1d7264483e89d72065432e42d8a4710bd439e83b875aa18f431c4c750bf8ba616342c250dd8b4e215a874cdd71f0e376283ac03120ea00cc01a8e4721d2263c45f90dd132e27f485f90e72195) (q (ReplayFast.packedGroup 6 0x47168e290072002401464151c5a38a3302803d311200e4c4c6245311a61a4c44619530da61a4c3c60f530da6124c346045309a6124c2c5fa53099fda4c245f24fed9fea3fb45e74ff59f423fd45dd4fa19ffa3e845d350479c6238bc7b98053208e00b28d7c2bd0f0a1e1c15d91aea40f18c40c69206a173177440b8f770b4e163c85c50c18f3213747ba865709e6430285fcf771042196485f4f8b8d563e2c3f788cb127e25ea9b4c6c50b654d9e36284f6a6cb23cc2d7536392aa16b29b0c97712a54d7e1108080a6bb0d0c030535b886609829acc4330485441622b8240a383115c1014fa988ae03e27f3c45700fd3fce7f98fe6a36f3fcc59991b71f522d227fecff31ffa470459a50e9a1d24412991d32322094c9e8749326a6af4c8c99353559b4636d29a9cda51b654d466d18db2a69f36046c9534d9b0236429a5cd4f1f314d266978d42a68f34b46a153459a5e35029a1cd2d1a814d066838d1ca67f337c67a533d99c233d299dcce119ed4ce67f78ccaa62b4c546654fbb987a3eea99bcc3f1f754cd66098c28a6673054615533197d62ffa997cbed180147368e68bdaa65b47345ec4fe796663ff27f9cff31fce2c327f9cb09163d4036702900c9fe3380c8064ffb9c0a3822801ce031c114cae9958bc29f4b4cac5e051cda65647345e24fff9ffe2ea2995d32b1f4a400c7fd8ff11fe62dc2995cfff17594ca67ff8baaa01b381c80650a39bf2428a882cde922094c9e6f39104a43b379490e53259bc64872874cdc121d14c8e6df90e8a39736f48e551c39b76472a7f0cdb91fc13e666ae8f989fc7356c7f150d39ab2434c8e18d64a1a7434c6b853219a424c7e686931d99fa4c6e673931999a24c5e8e28cbc9fdf32347f75315991e3fba7fbcc8b1fed480e6448ff69ff3321c7fc4fbd990a3fe28e3cc812001471680291c5238e31fc7de8c94a38f471c65151c5a38a32c27ddcc4f1f75402e626900aa013312c80451c9988e401a802d313200a4724622920318a947268e48c62a62730bc988cc1b261f3014986cbf126172f84984cbcb1fdb2edc7facfa117453ff65a391b69f433ea47d08ffd1fea2da45a28fec9f433e845ca4fa9966247065848b1a9fcb2a847f24fab953e3f92806d00d1f5647047094fab9f56386a806d00d1f5247047084fa99f563862874d0e91baa3ea46e550e9a1d2377a8e5d1cb1ba63ea46e451cba1d237727f0cfe11ba23ea46e34fe1a1d2376a7cccf99238635a27ccd0d31ae93f8e7f191c31acd3f8e8698d729f1f3e3c8e18d629f1f434c6b74fef9fde3e3c7de8c9c9f1f471c6554fefa38a32e27fbcff71fde3ef464d4fefa38e32a27fbd1c5196d3fe67fc8ff71f7a32627fbd1c7194d3fe68e28cb4a00340047fc8fbd192d3fe68e38ca4a00347146594fbb9f7640049018c5ca0034724635500ba01640049018c5aa00347246345009a01240049018c58a00347246335007a00e40049018c56a00347246324fff9ffe40047f88b6d1ff13ffe7d08b98a36f46dc7ff8ff71fde2daa8dbcfa1172d3f967f291b71f1e3f8c7cc8fe123954c1e2cd8992a60b20842c7865524d54c0e403833f1319428678a90a0a60340a47b8875f1e8a1dca880d10120e5463e8ec91391eda12cc8c751218f9e1f2c890901ea3171f948914fdd9f2e215412d8fdd23163f7a97fcf770266040407651fd9a6234cc8ad91fca5fb04ac8eb52fb932a24bc90852f99eea136c26b51a99322188c8d452f7932e0b1419991e6a5eb3e2c4b2897aa5e722fc8295131861a0ce489852f19eee0d5407880eca357263c31391aaa5df3dd40448078a31b3dd48c652ed9eea143c8c652eb832a083c228813d03e14ba67b9918ea5cf3dd404680789f0b3e143ed880ea11b265c400830e9f1b3e34846510f8a2a443a972c80721314b8e7ba90c0a11f3e3484752e1916623344534fc19f82263a96fc38d072206ca80dcf7720354b765a1856916814b6e17389f305d14b6617589c705c94b5e2958a1f0a614b560f389df03d54b4e4c9866f144219b2968cf7f075203f40bd80f302314b3e3608f8d11de20144c15035a06a43d281fc82b207d4b367be80a6a597186c4c852c98c422642963c39513354b163358992a58719a44c94f839f061b2a960c61d13214afe30f8990a57b182c4c752bb9ef21b527c3cf8711e94ae641e8998a56f21844cd52b590b6266a7c4cf8912c54ace7c08718a563215c4cd52af90be266a956cf8b08bd4aae1878996a5530c344cb52a79efa1432952c7ab13294a8e3d38994a5433de411a529f8122262c27a529d8f52265294dcf7b09a14a667c2880ea52f0dec4cc52959eee03b2949cf8506994a467ba8078a51f3dcc016528d82e62642945cf8104e94a261c08998a50f0dfc4cc528586fa2662941c39713354a061cf899aa4ff0e744cd527d8736266a93dc16f132149e60ab898ea4ef05444c752759ef601ca939c14d131d49c60a9898ea4df05544c7526d9f2e3f72935cf770b0949a67c1822ca4cf20fc4cc526590822662931c607131d4986300898ea4bf18244c7525d8c06263a92dc843133149667c5897aa4af3e344c152558cce264a929c83913314946062898ca49f15644c6524d9eea135a925c55d131949262a9898ca48f156c4c652458aaa2632921c557131949067c68466a39f263c2e788bf0c0d) (ReplayFast.packedGroup 6 0x263ca78c781288153be7c389a6a66b2654a768dcf297247fc6848ccf19f636dc859898f174251d47ff8fa5177a47345eb933117d24cd45fd8fbb181e4ce4612933f18724314805934324064d2c663934d19b633c46828d171a5234f46a58fe31afe3634a618de1120a240c45588a10c263fac3b984e129d553b641694daa24b34c48928d32a9d71cf489654e99e1a3c1c94e4f119e323c4494e5471a6924e049a59470a9cf237c7c654e5917e228aa71cd171a5153868798f132259537e4cc88190dd222dca1454dd84a64b1aa6dc6dd257553661fe8990a8e34d346a594c328e23632a6bc99b036a49fc1d29135074607044d254d583fa07dc4c788bf1f81534e14682871ed553460ca81971ed5533e10481e8a99b1dc45228772a99712b43b854c983ee04740f450b3917e42caa63cbc70c622f22a62c04b24f5530e4cd8d9721564d446cf94c19b5e5142a5fc94d085e266aa5ecd5327123552a5dc99103ee52144c78f291e66173c95f54b998f61bac63e548993262644095813f131e3dac3118f79257e1684a4454a9a9522292a27c3a5289d52d646c94b5020e266aa5bd389213552d64cd88e307fa4b1c7488f6b1c9a52ce7258fb6a9631ba442254af982e19ec60c54ad932607f40fb9485131e3cbc7998673117e495492f92f509c241dc8ec86dd0ec152ae09b811d0272263c97988bf295323fc45354a79332206445b859520b952960fd81f51349528e48f8a5d123952869818333205a12b44c65457a6924e049a58d4b269a3f8ca2b549fa26a3e5c7ca5481a902266aa4ec99503fa07dc9d5898f1ee222fca4dc6e30ec23d4c87954999ee2469c3718a150ebd525e98183330ee2525625b898ca9271b8c7a490f2a9234c0c199898d096e1dc481484e7291f45ac94e548d8dd23fa2a45c597131d5226792948789c23db2a42c99303fa07dc8cb8591131d520e9358f6ca903094c88c547f9e62465aa3cd479131951f67b6858924d551ee4ca84e722d64a8aa3cc21524a151de6948d3ca8eb2d9c07a8b64a8e73b6c76b8ef522e151c67f18d7ea8df0854a36c13703c951ae4448883259551a602a93a2a8cf083c8404eb19d622692a32d0291ee21bc43bb5463a4ba3be492f5461916622f44d3545fa3b2228aa2ec8bb23c5473e8e7945b9456452aa2cc98f093a22fc313914aa8af4d446bf94511b1a367c6d75455866e47eaa29cdcd07fa373aa28d3572386428c992900321aa3fc2a27c3a3134951367879244a85f50bc4cd544b841e2632a24c28d050e4752a23c997255227dc85e544597ee302aa21d439148a50faa20c49d287950fe25788e30ee550f645f943b8eb628fc3ae5439895e238c3b8543789c24932878c4b721e150d68148f710dca3fa2a19c4e70f5d50c62c89254a85f0e8c1f3927ea85b3de47b6542b89ba4932a14d12b1e62496aa13c1e513ba07aaa12c49d0eb6508e780914aa84312447d7541f931e16449698f3324be3e9c867541d916e1ba4a0dc7591df61d8284dc9952042407c273909aa833126c2b1852ea82f407c7b886e3254950561ec91dca827265437489412259504624f88c90eb1503e279924ca81b1fc424f9408a817158c83d540989d21aa429454078b9e179c8eb898ea80b1384961540383ea08140f55401931a085491353d78d464f5a9ffd21927f63e5c95853fd931e3dec0c9864aa7f710ac0839218a7f326341079250a7ef250c4ca53f5a4aa3c448cb53f38ac2138c29653f193324ea49da53bda05a4ef29f7c9951282485a9f6c7430e76496a9f5c8cf115e22aa9f4c1b713aa06e29f3cf6d279e3eba9f2c19f033a4e1a9f1c5951102494a9f0c82d1f6a47447d753df83324e3a9eec25b0f8e0b829edc8cf116222aa9ecc69d27af172c34a53d5931e49dc4e89278a7a704f409f8fc4a7a312547d753cf8bc217747b653cd824e3daa9e5c6db0dda4aea9e4c99111aa18a496550cba196266a9e3c76d0ee23d1c8b853c58bae174c7b653c3892e3eba9e0c35506a63daa9dfc5e311c622829dec99b020e10ac91b87750ee2096c1fe92c6a77726644a086e925714ee627285610a5947e68fc83f3276f3dc481486f30eed4ed64cc925b24ca1b942ca8f70a76749947a8912aa763205440b8f6ca75f1b7c95d53ad8d3a176434a53ab932a139c9628f1925394ea6434886b1ee14e9e498891aa74b06ec4e581bc9c8b26447229032a4570d6491553a3806e047c94753a184a64a829cfc0f324dd4e760cf819d1ed54e6e0809294a7330da41b38f6aa72f49cc4ed923aa72b05ec0bf8f6ea7270ccc18853918bb222fc8cd538f841a07dc08e81f0a23344644cd51f18bb247c29c6c92f1032246a9c5c51924994e263f98994a70f0a441498f6aa70b207c4108f6ca707207c79fc6f525753d0e7a18f3f25614e0669f8d2726ff3424689537d93360e9420d9280a6f7266c2158105258d4de66c38d9ca6ef361c6cc4f8f9af6355c7c753759a6a351a9b9cd0f1a454dc66748cfea6df4714669536d997e334a7fcccbf19b147268e48ff8a38f47248e3536b983a30c2985cc1d186d4c3e9848c06a6272fcc603500597e630327f6cfed17c53e867d08bbea0032e945df50079f422ee298ecba517714c8698f93211a6d4c7e98d931f1a494c6e98d931d1a214c6e98c931b1a014c6698b931919d54c5e8e2931719a9)))) (q (q (ReplayFast.packedGroup 6 0x52d4858547b9322238ca4b84b70bce42c49e3873d28f624cc4ca54b591b252d4215899aa087366c6d550b7978e061c5e45503933603f41d49058a33b48b45da931ca77b096ca279118a36f344c6938d389f63264c9618a2b25893fce7f98fb1236d4bee4cc881925f64ef40fe81f72916264c4c78931117246749fa93b324ca3cdc7b89463280e3e9c4c8820d03c94ef697d8999103252f485e92d503ce26441e985e711c6461297dc997297a4aa4199898d13322064a239303217a22dc97d819913ce06540cb8993270e24c4a518431277a540c4c888e3216d4ef60f481fd03ee522c4c793b327ea42cc8148f71132212b49de50b78bce42c2a45c1f72916264a97dc993294e2652a16cfab1f463f92a38ccc319ad427e4cd909f1a3234a4a38546b931e0474a4e512189d245e27e8c6a91fa152de44e889712353cb66d388811b5141864458885123551665e381831791522669882fd1a6552764c78f6f272a00f49ea52639dfa452aa21c781288552f64cb8995297a498c1979079293a24cc4c9549d86324e24a4e8991280e5224145832f132a51640f381eb041e2634830882311b64884858896b12ca22fc458898f024a534c973808d00f64a747a78f2d132626444ca94b722413cb679689910fce462ca358f709e5b3cb4173506186324e24a4e8991280e5224a2c832f13364184215825706324e244ca8999285a507497d921705d61f8485b4f2d884610c4a51546b895651aa890d121259553d6215825705c228041765459a8b253d2a44c995291224cc4c95489932a0c649c4949d132252240f38f2d20c2537a796c99111b616947e192bf131e3ccc796812529a64b9c8218992a91353544c950619336095c2158319271252744c8832f28060c7418a81eb0422513c471942303620b848308992a93b2654a4e89331325410e8219178a8fb3ed4a3e542d86324e244ca899929be507480f92faaa173e5ca1154b7929a26444ca84ab096252dc2d292bf1e6a3ccc796886322f2406c37c9486a0c307ac1088319271252744c894072806265418e831513364184a85899b20c207ac107898d0422079c18c9389293a2644a039403132a0c7418a84ab096252dca6f944f285a266c4c8940725fa04f41e5898f2912188c7ba92bf1f6a3e5c2d0927d1eda0964a6d542da16222fc4c78129024a508c7cb81b1257e3ccc796917909da13849488fb51ed649aca16550b9e4e447ca5b8f97283a508ca278998a0c352fc21094a2a847266c7ca89f124fd52764ca92d5041a53240fe81e5131e264c09c88bf28ea527424e9423288151d64c9898f03fa52142c88f3324bd498e4cb8195032e498aa5ec995297a24cc4c954bd932e0c648ff8ccf132a52e49c494bd1a1232ec18e8315160e35dc5ef8d4519f630b4a3a899706324e244ca819913ce06540cb94a3132610c483081e92a16279c4cb83192712066483081e91326528c726884d10a652ac4c894910bce447c25b91372a1139364f3899706324e240cc906103d23104a51843117de264c8838197032a52f44ca8cbb1aee2f7c6a28c2d1c9a10c44c99491020e52ac09a83fd29ba5342726d079270e3934a688e912a0626445d985e711c642cca54898f116e26646c288c124e626447cb81ad223e12dc89b93f8a4e73e5460192730f761f0c3e390f30e7a1dda939cd1f05c2023c04381a7131a44d460b84b7007a3c9c88f92cb032649cc07a95051ef6449499a94931ee1542e4cd882311b225344a4891b295625944c894910bce41e49c38e4d295253444588e9105d60b84047898d096e3c9c88f92cb2316213ca8590f2a8eb500ca3a899503fa07dca79899320c2263ca4288bf0cf2507ca56899111c252eaa3acc4125aa079c0f5947525aa07ac4c8820f280e238c4c687ff096e1dc49e38f270f0213c4a269020a8eb26445d98211041e347ca0388e3131a2cb46e784b71e4e447c9659475132e4e2418e831513262644471911f1f2e3c9c4ca8997292241e41e98e4d2166263c09290b12a1a21543b990290e7a139c8965475933636544118c0328ea4e24a488992a8eb41e41e98db7216642c49109185131e2e8445d88b112d626646c294752a26456c6988d3322462652a89cfff1f4a53e45de91cd17ce2f5c5f4932f17fa303c9998fbb26724cfc862934326964d344c98bef2a26264425b8c171832457433b8f11134e1fec9e3551397ee441c6bb8cfb1816480461c900b2406331c66d8cf11a0a345c6948d3d1a963f8c6bf8d8d1b3e4d54a898849120636a46f094c0aa27528c21184131842105461a89a5201246547de8daf1986470c66b932319da428c68190031a263fc469390d51a7248746a48fe121a636ac6be95119b12366aa87d44f1f2954362158995116e2664a278f951d22096c7b58773011a40a439e92db0fce43caa85c73d0ee554264c69507811e4942a82c993132a3c442739178aa0752d4a555061932626540fe81f729e64eac4c794850b2222fc33c925520c252b4270849712d63ed448d5491866626344ca89910bce238ca4884b71e4d54064ca86eb130a08fa931c32f29a641e2a2dd45b24c551660fe81f728b153fe8018ff0a9fb2f1c31c8bc8a9f710b420f94a2a9f33ffc5de8bd117a62f1c98e814525ba3eac7f954f7920a240c45054f3a9e6264aa7ad49d132553ce4ca81f7293a) (q (ReplayFast.packedGroup 6 0x3f94a2994b9263233fa803cfe528a6401a988d4531fca4c42aeacfe528a64c346184feda8a63f947f64ff5a8a63f947fa4ffda8a63f947fe4ff3a8a63f947f95309a8a63f949848c0ca6634cb4998532fa65a4cba9abd20f26ad43a690790e8a64f483c99351cba41e472a8e1d20f23854d3e7d5934ea69b3eac9a64fe3aac63f8a7ccd5631aa23e62ae9cfab1af957467d58d7eab9f145428b8f6cab9b1fdc92c55cb8dd62652ae4c5150a2e3ed2ae3c105252957161e188c12161570e7b58fc504a60b82ae0c69f2b4d56fe09881351ed556f61e188c1216156ee4cd95b9820e06eaadbc9951eda568c36e912cab6b14442f293d0ab6704f409f8f6aab6348045f78bf6ab5f22bc45a89a6ab5b263476d84ab2289567e4c791ab0932189cacf55ab8cfe19ec7b855a9865e41e2ad3c6bb0bc61a52838c25b20e1536e37b94daab4b4a8c51f929cab471e443c98f6cab43566c74f8f6eab3f28b48a551af99c646bc672559d896e23ac3b6559b85e20be44d2559988aa25c496a559784fe0a0c7b55595824a475a9dfc971277d479e8f38996ab272d0c2b48b40ab2310ac08381b4ab1f204c9d49264ab1b4e147b686e11089562e10681ecab1336bc6d891291b2e366aac3c98f09265616354925cab07083c0f555819fca514c7fa90fb1fda48b45da557f93220834abec10723d555ee329819b041a07baabcd20d19ae32ec6615577a1464c9486a9560aaeb474445055738e361c7c7b65571917e517aab7c455089a455aab6c71d114d55ae43683b3133555a64cb82812acf0c64843d08720d9473645b88aaaabf266449795658dc244aa996d453265a55945d98fb92abe4732ab2cfa523993ee6a2c8b9e9f5735dc4188d78a8a72d94a298b6516ce3eac7dc89929f5703d44c7545393324c1c5b3520fa41e266c6e794532a3d3f967f284a11f5552e6a5c8994aac735543fc8d52aac3382c806555f9ffe4caaa0bd417132954fe094953eaabb04acaadc3eb07a955669168ba0aaaf266c12b83eb258d4afe31892beaaab04a4a9d5553932a139c3f39166aaa3012472b928ea29f453c4cd554f910221fc7b8554d87fa0fb4452554b826e04e4451539f82f64e7aaa4c781287d551e3b98f2720514f8e9f18998aa8b0ff41f688aa9f073e0c957554384ae0cbc175549ba9362652aa0c98f0c4e473e2e791ceaa7f014ca9d553da542507c12a88e30ed954ee01b928ea49f493c7789248a76b26647b893b50dca3d543b055399332264c2ca92c31e6e4ae2a9bc56309365064a9aca1d0a5554ce2b28567134d54c64ca86eb09d244b2a97ca1f21e554b67a98f4d254554ae4c888e3096e3fac9e355299cae011c94754a1865e4c0c81494a1276d549e1f683d4aa4b2664a6f88b7283a51eaa91c6a9093e41caa90c32f11c6525aa8fc8e31321547645f904eaa37263c464859720d154668ae8991020e1dd43bb913707fa3edaa8bc6a70d5e41daa8ac8bb25e9530693e81af2501457647184b70ed9448e3ad8f4d0eb1544e250849f251e5436094898ea89b264402a899107f6041c09a8fb6a977263c2e78fc0a8fb3db47f585a128f952b635886a903d204744c74f2fa4aa3cbc962543193261aa4a18541f84a24a82a54c03b251d3bfe77f8efb0a4d521637b8f6ca15b3ca490a51c9a26a41627c1cf4b2561427e20c84150825523e726948e9fef265c14594e7865e47eaa55d2c724fe09347428f6ea93340a4a4c54b59a06515e68c8d2928ad51ee8148f710dca1d8297dc42108253f064c786230b223f0450a92bca8db0834a3654bd932e52f4954944726064beca3d81fd03ee07ec0fa8993131e52d4199832706622634a558331064e08340f281371f4e539c41188d9117e229aa73c99b0856041ca278f9505b606caa55c991280e238ca4b84b70eda4f1c88f92cb2956393431294e729164b14496892920ed522e7858f152489543e4cd842b2a1d4ef64a594e6a62b188c7b8542d8c4a4b2aa5ad47b03ee263c97d8997297a511c85e92a91a8a0ccc1938331032a065c9c39273216626440cb8195039e52d44c9942d12662652a16c199294610c46e78db71bc22fbc5ef81f7131e264c7dc8b9f1ffe4caca168b07165a3fcc8008bd717d22fec4c681cf239a4cc40fe8c43199e354c67d8c2d197647fc45f90b321622ed498e8bd317ce2fdc6089201266630e499b900b262a4cfc6018c0b277a4fd4a4585ed0bde36145e490fb2626308c61a90091fee331c66d8cf11a0a4d0484f8823128a252448d89651f0650ec4ca509f83fa310c0fa81fb1aee30b44cd8107289e50bc88c94a505ba444c68f936b213e472485653bd83ee263c45f94a3086226340fa81fb03fa4c0c9de81f7131e22fc218899303ea07ec0fe877f20521df4a4290c70cf619cc3a292f52186266c083944f295206d29dec7710eee12b49de93b7290a127c86354f39b5e36c485593359b2a366a939c28304fe53427c1d07722d215ac7c153bda77a266aa54c2db2231524636c92baa8f752f4954930328f607aca2392d51322501c85e88e3041e263425b93c70ee2079c0f5820f25aa26444c684b71c9a45aca0383d311c642c43a1873d254952ae7cb8431109e266ca87c25b2a1d39367878f07248951ee4cb94bd288e4aa498190bd066626344f38195032e07a44c9938728f6532409c898f117e) (ReplayFast.packedGroup 6 0x4292b66c98f0c46164c92f56cb858a265a974cecf25d158de89c9636ad930c5c4d256c7ab464532b62c4e50ac214ba974d1d925d1517e45c945ea6674ccc6018c0ead872664498912a9e1f14ac7878528ad830664ac14e379c6638dc7e2824f065e0b82b5fc5190a363ed2b5ecb2d160e3fcab5dc997057e56a27dec7250efe233c25994ccaba3266486d89a7126e4ae2904c98d1f8a0ccc8a89208a3e747cc4cd534ba69657427cccf992ba14d367cc934ca01340247de4fa59f4a2f529a7d32b17ad5746ae8934e9fdf57446c75203a40652e47f78cccad73480c66456b7a406331a7f1cd4d1fc55ad64ca91250c6e18cc8fe54d991e25362b59c6b113255636497958ca95752ac4cd56859db25a128a6ced322993eae76a882d1f5552d676994b4ab1f563c4cc55c18a265702a3ac1f728e953e6583945329f14eae9d58992a02310ac04390111cea0b92752c32f132d5a6e3f8969a9f9b3f344cd55bb8582265ab22c8e12c89576e22a95daa97f2534a5f95baa73f4e7c4c755ad9db256b2a6dc71b29b558ce4cb832f04f24aaaa49d493132952b634f94acaa1b1a7c35886a92a1a07a2a76c72329d9525e1979496a80f178ca0353dd885a4f729efc44d27bd4e0e3cb9382a7171944270938aa3ef266c21091f6ab6b1c94ada567380a259ca876c4b121d945863c291610f0e57628bbcda71b5245dcb19560587765812ad2d5a5132954b60cb82c325cd4ef63fe93bcaa5f3d344ca8f532a5e54b28cfc353057e094c8cf4e9993363a647528396ad63194427784d927155abe0cd8fa70d1a0792b56cf91130a01f2800d32920015aae4c68083244d5aa64a68922ad4f22fc89156a58dd222dc3ac56a39266247ab50c36306ca3daab4fc65312355a6e274969aad3b126c3af569b8dd225043d756998b164952b4bc94d13355a564c984e90d5246fab49cd4b1fc55a46417903aad1f12dc88f568d9322236c7935685ad0a2662b45c1352d1301549475687903224bc4915685a752165495c5561931e124cab0556f904655baadac4b12b6959fe4c8967f22b93f3e41188d91f9d5a0e26f92e2ad031fac94c567f8dea54aab3ec20f2021496649f9258a5933bf477892c8acf7084ca1352fb83324beab3cc35d06be3daab26d64d133150463749410acef263491389bd21e959d69a5934cace7047ca9d5671a252266ab37cff51fda43eca2c8bb2a177263491389bf2175434e69c95d3aba635248695085931a015c842566d8a5a284429753158c4e4c52b35cf351ee159a65a18b4101ba564c4c65589ab12470ab33c93b24b1599685590df1335598e671878319c945368a686e12575598667189fb19c94dd69ba8f8eacbf12dc3b85627932204dcb13565d889e265ab2dc5e9104e2282b2cc71d118222aa9fbd3f71325595e4cd83a901fe508ab2ac98d041e489a7e6c8d91f99594e09281291ed5594646d964f9fd62282b26c597117244aab25d44f01c6039c89a4ea39d463dbab24cc0b184156164c7849f2b0946ee8dd8990ac8f39cc96d56458d823e32b21d11320ca2692b20d2c71d3a49fab1fc9990b2644aab1ec8d111c2478ab1cc0392c7158ee4c9893309ce459286bd0d7131958e69478f6aac6f12d42e6963589263ebab19c3af134943b62e692e8a27710ac89d51959b4e36a48ca90ecac63305cad58c18ac5f263c0fb9276ac5b063c0c889a4a60f4c1c2cc898eac57022c948560587560ee44cd8f6f10f65812b14d5d11b19589e1f98fb6ac4b13947b8562393360fb4963562193360fb493f561f876221b44cd561da0e24b62b0dc2e713de0b9295ac99b256e28c495a5619811e0b9ab0bc04d20694be6047898ca9d32654a7492f8ac2b1a7c2748528ac27553c7bd8f6eac23194c4998924ac1f1f9c9d4960d9ef60bdc7b7560b8ca6264ab04c93324a9581e0258f6eac0b3dec7b84f299e524b02b01c6f9257558064c8928d137a47aaaffc8bf115957ee10995faabfb23ac7e755fb811e06caaf9d5f3132557e610d8fb6abef263c9839270abeb1a743509276abe7194c8df4fbf9f7e3994928530781ea4c1c4cc55f1abd639448a88f6e9e0b3bb47a08f04abdf47fc67655ed931a489c81a8083009a44d2a0dc76128363d4c7b855eb931a03440429226a85b264435c942cabd31fc44ca55e7978e2f240c681931edd579619e95e3811e0b828a1c561228539fe91d8e7f24ed490e25b9242abc3035406b89a4abbf3a9c7b75561931e165c45c925ca7b31aec9ec54c39b2e4d449ab90a32986367c6d791c3264a43544b99560abbb04a491d53c38a36175c25993c2abb711349c65485932223ac81b948520c557667bf8f70a96b4e149d75531932a24cca984fabab9655cc95d556391aa1dfca6652a3932a54bc951520fa41e558c7d58cf31a0a33b4a5a4fffa8a62ed44c8898f174251647ff8bbd17a1515e90795631f56515aa61d20f298551469079450a647483c991534baac64d2a7c7cfab2ac63e3a7f0d20f1fc1434eab190d2a653514c99451c7a972471a8e2d45329723f948e28cd89f7b52e47de530da8a63f949868c36a40752e49015339a9724ce27d2d4531f49575ea298ffe9f433f94a298fa0a657514c995531b9fca52e4a29931b1a454c5ea2994b91fca4c5a9b7cfe528a652e49b7530fa8a63f94987531f9fca52e4a29931ea633))) (q (ReplayFast.packedGroup 6 0x2644a9383f11336605c76d8edf0ef61bccc0a91f8b02f265c274869f20f660248fd8fa30bf20c9cb7395f6b02b28643b95813a0525332c08c7ff09661db2b88cf9d2e21603e7bb9022a54b3bfc80f8f711e9a4a92c06c6fb256d40c68b4903120ed602e022928eb013144cc03d1430a6550fe77f943eb00b3d3cbce580393221aec25896d2b0033d3c83d57ff866e41e2bfec5750a4d5fee01d9046aff303c494a5711a58a4b4c9fb9710afef00ecba057f5a60e4952bf9c20b01b25aaabf8c7ff22b94c6619990989d634a1c7588eb7a52e3adc9435317a56a5be4583931726e2598498c5577a20e4c9cabb57ef9062208ca93899aafdb53449c757ebac3e3df4aa756238856588abf4c58f2d855f9e25b97e59e124f1a910c82324415f8e4c884b711c64b2abf0c4a528414c2e9859008afbf3e5c88f57d9931e0104bec57dd9182228abedc9312d3d5f664c780f107be48eabebc8b71032228abeac0f124755f4e12982e49cb739cc72d8ea2afa30cec92057cf893a3dc2be6c10727495f2e40c91cca8d7263c0fb88b7118226649cf946aacc35984667532fa56a2fa4997520198224802be4c9930ef61e0481484e32f8f5e74bd7579f92e2208c49057af8a5a284c298547f9e6e51fa83dc663246a14a477b907a9ea3179c0918990af3b495483d92c49e4303c49cd4f83932a1b8cbc352b597ba066c5ef55b19806303cad857939d9a12d4bc94e599cb23dbabe0c9952f82265c95a899b11b63e0c790979d1ea25b2c48695a30bca5e1491097af0516265c22890789ea33d44bcf92a2af5f1bccbd7579d86665e744c657c5a3ca44e43098772af871aec4c6579d896e5e72be0c65713255efe7a8979f0fe21ebabdec33313195eee22a844d12455ee6b148d9eaf6f178c91057b5933221a492d53cd825e4f32bd9d36b238d5ec67b5901325cd5ebe25a8772af5b1bcc3b957ab85d2272c17552b59e8e3d5495a57a988a251b2bd3cc17038e3062bd2c11d03ee55eab24c1cb17de30645fb9648af47083ca1357a1841e04ac0fb844b03e15e7e7a48f572569582e095820f03361144b0581e4af3b266c981832f11d61bcc95a8f550edd5e6e4cb92ab13f24aa2bccc19b147a114ca36579788a251b2bcad39501e649c2bc9d139299945268a49078af23108c90c578f960e263459695931fe93ff65838ffcaf1b2fe460597169ea33d147a892b4af1712dc3ff8778ae17023cb855789ad6e336abc3c9950fe213a48b357858e461c947b657839ed65e0604682e0aeff266445b925aaefb193c3288f6c9ffb3ff47f99593165d5dee7ba8f6ca49f407c3d887b9249d5de646d8811114d5dde8489742aeeb1cbc3998528aee717a49355771862a41b29b3c12f024e408a94fcf0b1ebe4a7c4a8936712b55b2618996c8aecf0214bb355dd931e00dcaee55d985ee1f84aec55e38856578abb7c25708565792bb6ccf12362338c672971919861e14bb5d6312ed340246108c34a2c3338c8b08ce4aecf0bf496d5765a5363dc2bb1ce831edd39de73b81b2aeaf5d5c48c57619cb643d2bafd13700a61dcabaec99509d25d62badc10525e140269959008a38f4cac8e3500ba656402a99bd32b266d3eee9958fbaa62f4cac98b536fa6564dba98cd32b26315d664ca893322595d5e51d8922aeab16548a15753832a44eaba8c42b010e0b92aecd5d91edd5d3e2f186bb259556aead593a4ae9b238c7f588acae97208c46c88aaae9348ac1eb83d4ae8f0b9c172930320e21ddaba2c99309d25a62ba1c20d03c95d06028928eae7f00f40c9962eae7b112ca36573b931a5ce60479654ac9f238cb275737a5724ecc79b8f70ae6b041c1d0573385d639a41705731883e10b4490572f9f8a3dac9c393a0ae5b066c329946cae571fc424f8528ae5324cc3c6891cae4f162cafb5725931a015ca3c57238a261a7c34a5721a052469c24e943a9e273c4c3d0879f2835587eb0f956b1edd5c7ead58992ae3b2f1c3238bc8ae37264425b86bb1e4d5c66671878719c95c5e6118bef2625584eab59612acd7518cb35925eae2b36ac6d691291b0a4ddab02cda71b5221f4b025713a57a285492f5711a52e4c1e9838992a82f3b6c76f9416ae1f264c270865724a95896b128994a7b3194c9ec5613ac3e584a810c20f1cfb06e473e81b2a49313cc9245625ac4a4082b86d6b324a95c2e10781b2ae1339c40dc56239336041cb115707a9b22364b7557058272433ab81c08321755c0632a86571ed95bfe047833305c13e162b68f84adfb15cc24d8526a657310cb598c40a69f4d3c99596fb17794cae9958bd4adf72f1c5e48bb513ca2ecab7cccfb2d9633e2b02cda72c0a36a2a6cd4d92def23644cd56f5932624c492a56f38a2e4f42b78c9930ca624cc27493070d3e4952b77c9990b2e1ba4929d25314aa44aa791cefd1ee13c0e7818f231ed95bb612392a0add7266c210903ca573266495c8a4124c95ba628c851b1ed95b9e0c0817d13495b9626f924cadc722ac51a88a0adc3114409b81f0adbf26341998e50adbb266c8a783fb04ae5b6e5029282ad33264c49986a90caa5a62b6cc5fb0bfa4952b6bcba12002263c5e88bd328b22ecc98e56d583ee438aa4ac9910426083ca4a92caa1c7438c0f456d393223fac88f56d18a261a52b67cd391a76482c68f9372a09f238c82750a58faa) (q (ReplayFast.packedGroup 6 0x3aa427489929d533aa41e383cb30865acc871583fa876126c8d358439d523b1cc21983f03360f1c4c683cb21c607dc0e783331e5e1fc41e483c7131a3f1c04792271e9e51e69d58f712ffb126cbfe583d87920f1ca21983c9d934c1c1e483c7131a3f1c0cd94a31ebe3cec1de83cb2fde3b24a3c891b02b625ac4459031287617e42509270aa0f0ccca83583d8fe23f1c84d5479931a0ccc0479478a2d326348b4805313ce3f2a79dc8951136246a764c3c907960f1cbfb8195066660ea763c933132545a61e383c92d765342c1fcea907960f1cc1f96b321c560fe38e83c9307e0f1cb659079260642f43fc8fc70f22264c27489333086066c75483c5077a0f2ca6c97111e5e4954a8a930722d20c9c76389932a4e5a5c4cd94a12daa438c9f981f9230e3e7c7585169932212dca4b902929161b048b45823a2ea1db2c1fcea907960f1cc1f96b321c560fec1f89912b6a608c25b871d0fe2264c499984303363b24a5184e91d520f141de83cb078e5364b8892552a2a3d7c87181f72a4641cc25095f72f92143c7da891b1e7625ac2a190310ee15f263f8899309d241cc24d8f2f2f8e5f2437198251e921ebac1fd8230fe2264c499984303363b24a5184e91d520f141de83c907960f1ca6c97ef2a4e246c4cd896b12ca2514b6a89e7295a5c4479790732062126cc1f93ab1ee160d691195a4b047264c27489333086066c75483c5077a0f241e583c72b525b5487196b3065e5c44797906d2b4a1fe478c982320e5610e75483c7284e610cc1a8ea907960f1c0f3899309d224ccb5994270426475c76483c5077a5364c1e850f0a223ed4990983d0a22264c27489330fe260ca990d71124aa1fc4a91951520e64c8425089912bee12dc79d87912b463c6cb695843841e263290dc7f926553cee4c884b70e3a52dca51891b2fc63d7c4b58f3b243640c44d387fb0ee1610679e97590ff2421a8a3d147215a4592c1ed8351d520f2c1e381e7132613a449996b323ae5364c1e8f2f0fe254dc38e97c92f8e45d4c12583f90461bcc48d889b304960f61e389932e5a264427489330fe256d4c1950ad9e6642b2c1dcfc520f160e64c884b70ffe3c24b3f58359d520f1ca1383cb03ce264c49983c507920ef4ad4820f131a13a4b5991d7306a1444c1c97111e5e0cbc83695a50ff23c648398f4f09363dc2c1acea9078e509c1e581e7132624cc1e495a9041e263427496b323ae60d41e389930cae19541e283c9077a47744c884e912661fc4ada95b6b06b1fc4a9b9834b0730f1c1e484e912660cbc83687f9306556a6b6595a8ad335a648c758379e9e3c447b8580b904613a43f894db30153a1e3f895b6acdb59b429784a124753b264cb819905823aa41e583c723ae509c0f38ec91d0e07e43f883c7078a427c4c984e912660f2c0f396b3077a0f24867946713222634ada90732a4660cc25092552bee3acc4d2832720f160d67a797c6b02b60547b858338caa195cadb580bae021254ada907313225accabd4e579cae602ac18d0c1131960be0f9820503d960b69b79370ad1b14f48a1853f2d1960ae4c985292f5e126ca89979d2ebe3d247c158299de2149ac13c87310f2269ac12c77314321ddac11cf4f2987126c7b8532183ce5acca378159131a548c83984a12bed4f4625993d0a8a71ae44d3512f8f0a3dc2b4bc1f31d6f081c0f454cf83e6533aaf9cd092df1605e85190d529fd5c564cd8d951b365c52992d32521a93e3e20a841713493aa61de83c52de23aa41e48f8f078e144c4c68fc72b9225c4c0b891b26334c644cb58178d1e3e3a754d3f7125e4a5a7c7d6f1078a0ef41e483c71326194c34f84e90fe23f94b658f8f03f207cc0fb90bd20f214a47548ec7092a3ac47cf95a29f1f3f94b65869f0ca625c41de83c509d25c444998f2f24aa3e3c34a899707920f2c1e394d929723fdc7e390bd131a02e418e871d302e48ecaf98eb69fcb1a7c32983bd078a13a4b88893324aa1fc47f281f730013f9634f865312e20ef41e284e92e2224cc7978f8f0d2a265c1e483cb078e3f9434f865312e21fc449983c5077a0f241e583c72d2e264489781991236454c44a899b07d6510c84d4fe5a25e066448d891f10465fbc7b4899b132210c40cb81952e5e57047b9929f231a3ed2a5cc4e9281a47e491d4f8f9266265c32983c5077a0f241e583c729b2227c44b85e30bd617a44c895a32a4e52dc4cd82c129b647448c68f0b294247ea995d32b132d5a5ebf795272d2d4cae199913ead2f5a5c4924fd5a26e3f52b37c42b2f3e266a95ad2b5160e59bab7cd6f9160e4ad49958f8f29723f94a2993211a8d441e88394c2a41f5be4883920eab034ad45839580a8af441ca2b5451a20e51429b8d6f926e1471695a8b0726564712986cb07256a4c329a0d6f926814316b7c90c49f432c1c7d0531badf22c1c95a932b26354dbe58392b526dd4c3e58392b5261d4c7eb7c92b5160e4cac98f5007960e401a988cb07256a4c42aeacb07256a57527f6cb07256a3fb27facb071fe93fce5838ff2a1f74ad487d5309a56a2c1c9845331a56a4cc2996d2b5265a2fac60050a3a20e428a86ad10721a96086b7c8d02b03f4ad45f4581da56a2f9ac0dd6f91a0942762f188b712e2206438e909cb033474445651f98fe2128429454138fe2504ac0ac6f3302a4edac0bc7f10d76) (ReplayFast.packedGroup 6 0x58464118971129a5842b95c595108954769b69370ac071b74b0150619e923d1487955239326139c7888fb0a09b1f44ad25771864e5dc2b4fc9332d3d486e89c9810a37b264c4a091bcaab7305c0e58c189d531af492b583db07a3aa44c783c9078e264cba289332ab657244b885170a26194cad1898d2632246aaadc99312663aa427483c907960f1caad83ed1322486c754898f132613a4ba2983d07920f1c8c38997209a61aca91521b931a3f1c90d94e9131e173c4c986a907920f1c98c8f4f2c6e41847f254e98336083c0f2555b932624cc754898f0d5213a41e483cb078e266c411955b1f8e486c98c932b1e9e438c10780bb03ca066ca5b891b2c6e222c24c914b1dfb3bf4293555b9336208c754898f2e8a60f44c68511230e568ca6d563793261aa4a18972da7563dc2826c3c7079260f44cb986b1d52263c45f85212099498e27489331e9d4f664b893d8a2d31c9cb80583d8fe260f298fc6f30edd61aec3589fd30cd5be6b7c931f1a3e482c9ba5711928a248ac1ecea9131e60f43548992b07b265c754898f307a5a541e283bd132613a4bfa971122d224cca1897450b9e0f241e39263307a45a4754898f2e8a173c1e394d92e5a58dcb9683cb078e0f141e483bd2ab6266c4119169307a264c49984e91d52263c2e794d929d254744458fe5093e60142995637ac6e5cacb9694e8ae575cac442888b0b9e5364aff572b896e263c4c9893309d250c4ba28fe52e563db4be4849f22f655a49805263931a0ccc7e3931924c6208c442899b1fca0e141c196371f6a4634048912725395cb6754898f2e8a45a43c995a32e5a43b2a74cea9131e60f44c9893309d250c48b485cf111a5cb47f294e91d9160f64c98ea9131e45a4ba296372e020f1c45f972b89d2263c24f972b209b55a4826572f841e0792b4cca1723515cb6754898f2e8a5e1291ec4990ac64b5aa48c6ef292145a6754898f078a0ef41e483cb078e2644bf78997132613a44999169033646fca18923d2e224a5c204972d132613a4754898f2e8a5a648b4899309d23aa44c7819b237e0f141de923d252e1024b88893313220fcc1e483cb078e549c4cd97ef29b2246ca518f3b12d6259444589452f92127c81895690eb55cb64c6833324c65b2c8fd5263926613a448d94b71116498cc1b4ec99e9e3dc28b4c991132e5e5c4c883cb078e0ef41e497ef1d52263ca6c89710bb257fab4cc7930f22568c7b99698abff1c74aff56c79ee6463ac20c98f093e22fc86657b5931e173c45c96cca44b3f0c4c88f7109564892bfad289250e4fdcbfa56379d9658dab05c6e922cd498e4c7849924c614caa1bc091286d3f964c786270932452a754cea9132d616e5d9985b13213bde77b852c9d533aa44cc83c907960f1c7f290e32d66582cc3797b530821e447e396c6b0833f941e383cb21c6264c27496b31d522664b0596f5260e24bc79783bd078a5c44c3796952daa20641e494d930822634a33913d041e24749c694b703ca10c47af896b12ca45a40cb8ec913225cb44cd972f1d5226644978fe5078e0f2c87196b32c1661044c69467271a083c0f29169132613a4b7a83bd078a5c444b28ec913223cec797983cae5f2544047833324365cbc4ab925127563d3c7219365226e3dc4938926d0c724b02b63d18713195cb64c88999271a222c79d94b7123a2634107899309d23cbc1e494d92e5a61540478333243649449d58527226e3dc4a1f8ef9109e4b02c20d7b51fca0f1c1e590e3132613a4b598ea91332582cc3783c90a1e461c288913930825b1a7a5d8672eb95ed61de83c51fca0f1c1e590e3132613a4b59960b2e223aa44cc96f530de5b541e494d92f5e5ed47a596cb0f263f1cad1986b20f244e44c684b32606608ca054f4b9d52264ca098998ae5b26344c984e930aa5e7404783330aea5952bdac3c5077a0f241e583c72ab656a44cd97b5131a083c8b481e4af6b2664497881928161b9cbda888b116a22bc87c8924ac170f1c4c984e91d5226641e4960b0caa195c4c6972d230e14443c8913930825b1ab96cfe5078e066ca1382130796438c4c9972d1322582c4c686570caa13a4b5996d51d522664497881907925364bd785610ac63d2c7f2960b131a0ef41e483c707965b544c984e91d52266449783c52ab661244cd4f4ba27212dc8a38f710dce3d2c9e3930320f2619cb658f4e9fcb3f94754899912e261c49c694d910321e4c3c891d130b961c632989929fcb0f241e38fe50a264c644c64fe592e23aa44cc881929b23f943c9879123a261727f2cfe5132545168ae8f47228961be4c984e91f3d61b62748f9b92823e6ac35c7f9217961a605d80b92475616e803985ab0cf1fe48364f3f8dc23cfac32d1cb2aed504e27494129e97227c447925b1eaa3d2c3b9586383963dbac0bd0e9243a605ac30d4891ede617e69882f71a65617645b871d1159616e87d9559256961663f89029291958366988d332912583489258578dd244b2ac7c9991db23b742ca958eb0ab266437397b4b0a70bf47b758518dc244b2c01cf973005613e7a59824b09b18c431c8f709e533ccc79453838dc24e0ac25c4310842248aad6d1432b5a12ac511924ab07344e4c1c58498fe2266440888b70dd2506489593f10cba4fcac23cc17184161168a1852ca6433bc477e92cab08744e49e34ea9932e))))) (q (q (q (ReplayFast.packedGroup 6 0x1fc44cb94d9325630b44c984e90fe2265c6ca899b29b2300cc93819b0332279c0cb81951bc224cc48d871d2f7e5b148bd849522f15efe4c9893317de2c647fe96d7303a2fdc605898f324a1fc4a9b8d451742575c9a7932f303e2fec9999201266e30e4805920309d2347c6db90df2f7e36149078993126613a43f8832f29a641e47a78fc52a1a5f1a907cccf2f9247fc7a6933f2c62308461a90092d72336c678981b2682483c66b8cc3198a32ec8e3936b26266464a8698deb24f263c4c9899b324e195c32a9785301661d47a893d12e01649ea6c898f132e264c4cd99251806649c79b8de112d625944998c2d17de2c647fe96d7303a2fdc60597a332325c5c61a900926262cb427487f11a3e509c106871d309e4fccb6296b30d4e079c7a89102b09f26444c79427309e084c4c9899b1266564c3f89537185a13a45f794d92f7e3614bba899b21be26444998ba12bae4d3cc0f8bfb16323ff4b6b981d17ee480461c900b2d7235149979333266e480c6ca8db7065e43249b591c7198a46c466e981b26764d04a2b982123fe0ab46768f4b238a1b8ca638f70aeeb5f247a684b72d663dc40f38f511e4d64ae4c683333256066cc968933041e023c0cc819527f22474bba8431325e3f147a78e4b2a1a60ac3c097c6b25726344c9899b131e5364c9597a2b25f0cccb7f90791d22392ca68592d88aa1134499891ab257263419984e908aa113490f98c520763d44bc2893321065eec45d88b1041e023c4a2894903de5954b5991112f5d5dd639084e920f23d2c7e2950d2ee964a645b86e90b1e21128bcc9932eb25414adb874d22f1432627487f11e9e58c2bdfc4e90fe2615a79bc96512d6264c49987f12a6e13a448189111e6e509c10689912f7e5f1c7b896b30d4e5b140f38f510e3a440e45388b10e9a488c3d751799e3a229a79bc99312663c949578f311e6e45e2c93c98f29b2264c4cd9925243e3d4449999271326266cc05899329b2266c499921f0fe254dc27489251292433c0f389912d665ebcbe395150ace159487c86e3220622c43c487af1f0e3d2430790c8b24f602c48d5449865e512484c592588aa113490f8f511266602c48d5923a26e1dc2b46d5332f5d630ec61898cb24313a445899212d1a54cc49c8f4eb24313a4bd7852f0d4e1d344d3893922596416c8291c6a35b369c6d490df07760ee48d65779916e5de2c8fd3d524f24c1c8955823b0462632c8ec99b0de63d5495b51838dee461a7a6c6f3304a3d4c7a687aeb207594c0f3589bb136640c8c1591b982e3064c31c1c730c5646658c8ba1131e263459695932569645e4cd88690de64adaa57cc17183252bc0e3960cb093046cc24591586665862c89c21b24a16446047821b24a163fe092812931fe594a8dbd1b72ba563f66018c212e2e63f4b18590fa38e4dacc86cc17183258c40e581c72409642e19992a8b2133fbc6cf59078a265ef48f358a5b14a265ac82d8a926d546bea6391aea25f338c6729719225d640e7f599018dee5672c7fd013311163f6a7e90fab1f721c4a994ef79dee14a2c7cc87d31a13ac60798eb0b1ef633c7b758f59742263c4c88bb528b262faaf7d5ef304163ce66b98c6b1e325c4a6c88190e3a4732c5cc333317163be6988d3305e663b617d89a4b09f2ed40b48bb29eab3d54c2758eb81ca592aa9fc28d2a7d63a67da98e79fd6487ac72cd3d2cea5a4cb149106b1c70e141c183a92bbd638661c900ab1bf265c22a98dd86663f148f358db82520494bc155d985fa5762751ce5d1d4563665e8981cb1af229452b88a0a743565c9d058d5824a5d6abc1cfc52f05634e10781eeb1a3583486958cf810a633617e82e2b197095c7e2941f2f0563269038bc8af030b24bc058c799da6082c62c9330cae246ac61c21b1f95559e13c9566b1832634a4e901730f162fe98e90fab17b265c16094e7a9ce265ac5dcd311a66618417d82f32c594a2e15a928ab173022c170583f8fe260fac5bc8a7147222aac3fc71d30fd62d6c428da8b1670ccc8f358b1a1f62fe2c57c08727d13f668a882e120e23f62c56c98d165a564c98458ab8d765a3ac54d0fb2625629e6988d3329125762c52c33323cd628e150829f24ed53fea7f98a19fc2627e90e90d4a6e34db48b09370b13b331466b55d98fce57628bfc9911fd645fac4dc727132244e42d396d2b13333b4c108d12b0af24bcc2b58978dd25dfac4acbc71792579c7be984caaef347c68c9576b127349c869515f85d60b9c124915eb12330d4804588fa1f62fe460555df85d65cccaef588d811e4082987cb19131a2cb4ac9930eaaef34a49a493812cea5a4c9a896291b3e36bc8e19576b117023c9175889849e4a82a5cc69f29714c4640891ccad9f2e844c78d392d9e5224c2f93712bce4db498891c6b10f022c928588587720eec7b75883a0e20b82c1fd029307d620624d875ab0ff2044c3f88d914724732c3fc8d92309421e8438996b0fb1ba449794e0b0f734546938d092d9d61e60429676b0ef5ba47b684b31f5d61ce411897130e561d641294dab0e71764aff572b8dd222dcb9558718b12168cbb95849833a3c828b1d1632061608e04792509e270c6445b894127de484427097851e2549b67b6930189e64e2a924c9990dd222dc4a0912aa6df4dbc98b9371241a32eac1cc98d132260e425b87ff2491) (ReplayFast.packedGroup 6 0x36dc9818333292e4574b5e87810ef65b5cb18981d184a2fdc61c8c0b20163084b5b8c3519b64024bb68cc33036335c9a08ced304255dc6cb882310a25eeaadec9332b6a47fc5d095d7269e4cbcc0f8bfb26663eec99c933f2d221fc4274842b1bc2263c68495a51e9e56dcade98c50122208c88a989526926074b6b8bd12d7a2ef49fd8bb2a693365c60189992156361468f8db717ee56c46058c3920165adc66d976d30364d0468b8d29269259d4abb9107304258a4676969319ae34f46619009186a52bc61055bd8fe213a449995bca5f30abc15682b123124be49fc5853850e5e0a8c4c32f04ae10ac8c495511ee60cbc12b96910fe213a421589332b4a56dcc1998c52d0620c441180912cae614c1715189b1960d4cbc15853a22a614aaded5b730665a0aa7fc98f298653644c99875132e11548e689992eb65a443f8842b233e0f7ca7f87f109d210ac4998257065e09e4ade97832b4a0c047b997fb306656dca7a898d01225a0aa7fcfdf06060a0cacb97831eea41c4a7694ff0e9e5d727efc4552d221c743f884e912665694bae8f4f0dba1d3c3a094ff21063dd432b8f6b294652a47ae91370ee61dc48388fdf1ece46244ac8950a39b5a4440c91cd318a5e12adec42b04ae5e0c01d94a9054a0a8ac05d0711fbd4a164c88bb528b24c5aae3cf6b29a2571aab3d567132d3d8e4b288bb0d5e5732b67c98f03ee047488d949cb233565ca5452d9849a4b62c17d143230e14baa7fcfeb227242c2c72d3431a526392c3ad4c31326263ca6c98751b2e265ca7f835128262662a7fd4ff04ae60baa7fc44d131e53fc08e90cea9ff263c22681992f46263416087f1132613a438e893313222eccada84b7284e084ca7f87f123ce525c3a0912ca9ff53fc838906329da6094b8094bd2eba1cf439f91931caa5a0c7f554ff9806333c5d095d7269e4cbcc0f8bef17f64ccc6168fbb2d7a5b5cc0e8bf7240230e4805920323fe4cfc65d96b719b633c4c0d9341263a263425b95b51a8a564c3f8899309d21c74226841f12662cb41608d1f1b6e53fca098d851a125694c198f4f1a2e52f46948b1932324d24802967531fa30d48048cc319ae33b4c1093812d265b3c76c8ed70ac61e0424d983f292e1dc494d8f6311620bac402918aa9ff264ca098998aef3264425b98252ef2551ab67c7f109d224cc85593511a12504c7a78d131b0a58c469396292d9e367cae98daf1b12470c6cd90e91b56428ca7f524b8956492ab24d0fb1f025924af351d79686037c5a050d59032473290ed0e91fc2428c90e8ffb21aa4032abbc9991b0a42acabb5875a986264c4c794d907160e1c1c78199132e0b042268823305e1c74c3a91d7284e3d441099285243d61d6c3a871d083e0b04b7f898d1046264c3f8980b1ea204748c2921f2ada56f44c8891112d6259494384b72eba4c1c39e901b205a461c3fd9920b017107c22690cf089a0b044c996ff131a602c38e89331322438c84496b3324e5f22c17c41f05825bfc4c6844d12664bec1fd83e507ee0cbcaa189912f020b84048844d033213a43f894132b6a56944cc983305e64b8c7c795b7305e3ddcc7f5285922252f2c7fd4d331fd4a264cc928913a24a12c95d62d1edd530e4c9899b298664ac41194e2a8f326340479823226e51e2c95d4c312e2266ca61992b132e263cbdf93df13213cde27387e72b49620ec419546a41f534cc5e5179a0e26092bdfc8232f6d51e617095f120e23dfc8148772a8a70f7420b9452b25308540f85453863a07fc9564f2182363c82749d13727453ac64cc80d501ae3ac480b52d5824a04a47e2832f29ce0a9c14398daaef31cf43a194e0b24f143cc9354c39336208c4c9898f325607dc4cb899b29b2530cbbc819b284e4b5410997a3131a195cc935779a9b2263c4c9899b132e64aca6184e903ee438c7a8811d024a04a490f89911f8a1c7445388bb11625de4499896b123a25142189031292e41e495480b52b4a54b4b298e931d2252f4b7f97ab131a1f74a29577983ee438c08e89911ea204940948fc50e3a5de44cc94d92d8206644c69427042652f4b3c8f75324f2644ada9926a9871154226992d318a40ecbd297851322536cb284f4da7ee6012c95d92b133653647a686930a2e1a4428a992e9e9b266c411899332561fc434f84e90a52536438e98b70e9a5d72c97d0ff243d538e4b8969eb257266c411992b132613a43f88997131e5364a71992b1742575c9a7932f303e2fbc5fd933316323ff4b6b981d17ee480499b8c2d1872402c901899309d21fc44cb8d951336347c4c794d91b6e6494288850f325e066c499819913ce065c0ca8de1123a246c601894512922594605871d1e9a264c27487f1065e534c83c8f4f1f8a54348398f2f2756530a7a6cccf23fe61d47a6933f230e64a44c98f2f28fa52b44c85929a06260944238da932523614a28849b095a41cc81694ad0a86649ac97c50f0a2253644c7899313366494a138213041a649aa71c98d0666538c27487f108aa64b490f8eeb126660caa71d4e3033624cc0cc89e7032a023c48e93f92caa10c4c978fc51e9e54347979478a9c75e8c4c654519a8a58c46108c3520125ae466d8cf130364d0489293432cea4d44a288daf1b3e58a4b498d3d1a12538a818c9932062545c9625927932261d425b917eb257266c411899309d2)) (q (ReplayFast.packedGroup 6 0x484c10292d503e15de64c884b72fc622c4bbc918b20e258741759303278e424ca4751cd865e53d2b6bd6d730393da64c78997300253fc2f193df13213d362268996b04333bcc1051a3b1e253faba3d38b2d62024481498252e8e41c417095a526061f848d18770b00753641fd980328455146a6c883106a2266445b871d316d6006a7f899309d21a7c3f89801132653fc3299451132e0b044c994c329fe63c44cc976d0fe21a7c274898f1e9a0b0420f87f1132613a4b7f83850e3a4a24bfa93f711823cbc9d5983e9e9b263428994192f5e11347a692fab003538c49986532b924954c0092c4a8a3264ca7f8653298653fc4cb98f113262664bb6898f07be0b0420f87f10d3e13a4bfa83852dfe263428994192f5e3d34b789296aecb41c4bc154f9a02e59dabfec835106662daa9ec2c1089a6292997cfb529c55db6418835129c55f664c781f7024a5f62c3ac1972b8553fea61842b131e53fcc3a8991132e5db4c3a94ff132626444c7811d2daa083449987f109d252b4839849b092a5cb2bb6c98d011e0cccbd1922f2ed961d6a7f899330ea24cc7b187f109d2530c2158de11742575c9a7932f303e2fbc5fd9333185a3eec68f898f29b236dc4cb953d0336065c0ca94a32ffa3d4408e81292ca62ecc7e28f7904a65bfc4c68b2d29f260745fb92011872402c901976526060cbc6678c030e3a47fc25b8c0b292e42c48ae933f0f021dec39e88b710a21ebc4cc8d851b2e3d74855945120623da4793576588563f14b7f898d2b6a24cc7b187f109d2570cbd580912d0651f4c74896b0e3a42c445884b72b4a5d747a78f3723161d3439e9764affb54f40ca819713ce264ca61899729fe1fc4274842b1266263cb6a97fd2b6a264ca7f898f2daa24cc3f884e921c65acc839849b2e595ff64c6808f0666438c91395c32d663dccbfe972caecb450cbb2553d9326265ca7f87f1131e5364a9e8f51239a1c74a4b90b10e7a5d728e6c98f298661d4a7f953d024a264c4cb81291f8a04747a897a3131a10ac6168bef29b2509c10991cd024a04a4215825730a6636ca09835313314736667871d096e525485891e71e4e22c445b8cbb239a35144998f6309d25694ade896b2315473617592db04a60234b29553daf465b5487196b3132624cc27487f1131a56d4839849b2e5b264c7a798331e5e5cb2a7fd4c3085653fc4c889972a7a53644c99875298653fc4c8899708aa47344cc843f07f6333c8ff8ba12bae4d3c997981f17de2fec9998c2d1f763ffcc0e8bf7240230e48059203267e08344c7811d07ce2ed476284e9085624cc6f08db71a8a62b40cd8197032a0744c9688311046446c6cb8eb323120ccc19396bd2c8663d48028c21186a300c9b55189904626644c8842b1062446c38e94d92b863dcc7da959122f646241828e4b25b64d248755189933210ac88d83fb07ce3b14a94918920e20e14c1292890f0640a475c8f7f1ede070473a8e71134a4b6c1809292a3130b8c88c91892b4962b6ac98993132e11548e68ba12bae4d3c997981f17de2fec9998c2d1f76480461c900b24064cfc106898f023a51646f08db703de07dc58c8c0327f662b49878b2d1846575461a91c720123314b5c91b119ae606c6769341304255dc6cb8823324954f64c6808f066648bc9fd976d832e0654ae1536ba0124c4cb5c936b19b6471c6788cc53036335c9a098c72aed4d2673a9394a3130bf489a4eb39322263c04381a7272a4b449ea90eb1c9e3dbaa7fcec5132661d44998f6309d2530c21594d929fe066c4f38197032a07440ee94a3132e10fcaed89991d6653fc0cd9875132624cc4cb95db133264b441881dd032a065ca61842b1bc230b45f7898f29b2300c8c4871d096e35149a4930313fa0c0cbb6953d1fbe32ea9a4c993298661d4a7f8197032a0774499819b132e576c4cc9189096e1c74274992d2b6a3ed422a9691105a461c926809122f6528c0e8842b29b2570c9a483051c8e4f749ea982522ba057c3bd902922e6152c7929214a693264c274987529fe066c4998997325a56d47da84552d2220b48c3924d0122530c2158197032a570c71981dd2bb626648c484b70e3a333c8bd88230fe237846168bef131e53647ef8cbb269241c4c12915d0ef640a48b9854b1e4a48540b595552a2639529a4d1ff1742575c9a7932f303e2fec9998fbb26724cfc6a2842b1266263c1718d092b4a3d3c17b9349312a6074b6b8bd12d7a3ff45de8b192ce62eca759c98d011e0ccc38e93f9244e570c89b82b11c864f547598e8f2b4a3d7475782e320e21dcc8318f6720613abe75798eca3131154a699188a9ff264c27494c3085661d4499898f29b2265c22a9691239a53fc7a881250252076490f8fc510621c74ae2911d25f220b4418812502523f14ada91871f6a5c049268f750122632cb2952f9931a023c19995a52ece4822a7fc993298661d46a294d9132e11548e689991bc22e84aeb934f265e607c5f78bfb266630b47dd898f2eb653fc65d933923fe4be4667933f25be264ca619875132e1154a6c91cd1332263cbad92f9199e53fc65d8d45126637846168bef18065db4ade52df931a2cbc047820f1fe65b5cc0e92df1a124d22c65d5c304a60c0c95058538856095c197985331955db65d095d7269e607c5fd8c0f23fe4cbc9998fbb2672333c99f871d08aa) (q (ReplayFast.packedGroup 6 0x265a79bcf371329642ec858996b0af615c4ca5887b10e2632bb8d771132d53a632994e8b0e72364c39587db0fa265279fc78b1e7d5e860cc97a0ac47588c4cd57939d965e4aa0bcee1282d5d3eba78990a5d33b2c97456859dba5a128a6cecf2299525610694949f573b4c7d554b59d9e52d29b1c34f02420f64a9351c7ad660802a9ed53d132d61261af9848a8a710f4a295413a82626527c2c7eb1f09416682c899aa7871c7c9e154ed8f2253b27edd3071fb53f5e9838fd6b0f761ec4ca4f039dd63c0abfdc1292ff549d601e80d302fe012c93a4ec59d8a471aa35d0ff28d54ff64c695e1244d585e4c680d32c2d50862539420b007163c7925035a22240d28d9c527282e46cac13d8271b51569e3f89615092a5df2bfbc2832fed3e6e7cd8992accf1fd4b335437823e046c7b555d5abaa471abfbc11f2fed62d6c5a8da6ae8f21cc6d458e38366399c0dd4ea9929e3aa275cc9970582642aa4fcc2126155fcebf9898caf1b300cbc655ad931a3b6cad650098fd6269a986d30d20114afe0cc820f23d93c964cc88b70dd244aa90dc6fb24354a267748f6cad631d5439c90b0a60b169c98258cd8f0212bc3bc58c185520aac928546baf0a580c7b658f18fe222ecc7850fba1f640128a0c27922814f861078199284d3b165f795d4b1e31abc92c4f6992ca24ac4915801ae025ca2a7fc44d29fd605e8e18fe1302d48768e1921ca9ff0664bd154c3a9b2264ca6194ff132e60047b494e331e224cc329897129f620c4416882313323b144fe93e107ce0fe488d871d28d6530c9f089971d8a0afc16189fd29fe3da4c7889991326538cc0083fb0e3a208c41889930ca624cca7d94d9318213849c595a501226334b589071304a40a434f8f2eb19b44641d498cd2d9d63064c7811d03ee20bc41689711f6a4744c3b8f732a9a3e8c7b588c12fa951ae4cc898f03ee0474a3598c107524a22b9fcf39134d4f86a6c94c329fe60047b4899329c663c44cc89971d8a27f416182bf27c226344c885e3106225c44c7973f049a0b5438e88a51182447480b820f244d5cfe4cb8ec5057e263c1619653300207dca6c94c329fe3da44c994e331e226644fe93e1131a26442f188231062194c49994fb2e7e023cb2a923f05c64fe406880d329a23cdc89b9135006e3e549ea8f97240e4b02b9fc98d13fa194c49994fb03b607848f0808f2caa03fc171901705ee449e27495a4a7c326442f188231062264c329893329f625c44c786bb03ee594c9f084e127165694048912720e2095cb9f9052a24f445417182fd224e44d47b780ff1f29449e4c8898f1ef600f489393d51e4a4afa9f0d6bf0bc620bc4b8898f2f0a3ed44528f73096223047b593e101e23e8c91d4ec5a98653fc7b498f11332264ca718823105e20b44188653126653ec4b89801132e263ca6c8ec507ce0fe488d871d293e41c41c292891d720fec38e899329b26094c7184e12e8e1a7c7974eb9931a0ccca35c98d1332263c0fb811d042a6304af5911d25a251ac1ee8eb9114a57848e88691286e59dac71c71d23a261dc3a3954ca93f530c7628f6929fe63c44cc9801293e530ca7f8f6931e23b144eb98011326538c41188311332194c49994fb22320ea4b6781db03c247d2a4fc99329c6208c4c98653126653ec41891190752263cb67938f13ce021cba88e752b213b16a6194ff1ed263c44cc899329c6194c499883129f625c4c008997131e53644c885e30e3a2294460911d1d8a41c41c2824d04a6095c943973f01e226341999017041e527a762d4c329fe3da4c78899329b226442f189711d8a1c7445289990ca624cca7d899731c65bfc4c658e38e3a26442f1899329c6208c4188653126653eca6c96bf0d76638c4c989711322194ca7196bf2b4e1a5c416882f0d7622c42f18933104620c4a7d94d9065e5ccc170809127163ed425898032e9e3c9c89a93fd0c9a4d8c8ac58e3ae7e5c6c25b911f1f2e3e54c71930306665f92c71c2eb2552638c3f98f371ef6524c7b84ec5a9fe26442f18f691326538ca6198f1133220c4329893329f625c4c008997131e5364762901120e20e14126825304ae4a2475f871d114a230488e928701e25cfc4c683331d62076ca4f5011a9fe264ca618653126653ec4cb90112dfe2632a4fc98d2bd657c47c98f6f011601147b5573f8e3a26442f196bf304a5c6c25b874720525ac49f05011a9fe26442f194c31ed263c44cc899329c6208c4188653126653ec4b89801131e536435d81e303b60784808871d114a230425b97e3223e5cfca4f4f69a98660044cb82c1083e264ca6c8f69131a0ccc49991a307f61c74047821b25b63cdca3c51a3a9fe25c44c98933132e3da44c683333002468ca6182c128a2107c4c794d91322178c38e88a511824474bb796ff011e41c412692db2be2405c79b8213206a44dcaa34f69b002265c4c793df1ed153ae3a194eaa4e349bc4dc92709e9b1fec3f289a69fff3ffcc0e4f699ed2263c4cb9801234626647a6945305821c74a6194ff28a2264ca6c89910d765de427384e1144225c48c9921f2d7e3ed40fb84b11f5e5f840cc8f270ea61d343a38f71213e43cc830921330495de64c886bb131e2664a2982c10e3a514420f899329b224cc4b89193243e22ec48281f70332427cad292132e364b3cbbc521383320b0420f954305e6) (ReplayFast.packedGroup 6 0x126cc045879931a0344c3c55d598065752c13d8271b4d671e3ff84f10f91644e4c6808932256716ae590f2a4e349c44c759c38fe2443a881ccbb220565de27299aca16f20c41a88f24a75f1bdc9d755e7978e2f24af3898f245a264485b9976a43303ec90c59c18862023c8a84e59a7aa39fc72c59bf83365d0a741c2e726061db273dce7b1d0606d2cdec17f009e3912cddd4d12e8566e637d87ff0ed966de21f8447134966d638e88c107b25d2acd9c99312624b0acd8c20f29a2509acb8d1e932e166164cb83332f3555761ed955cb3470f64aae58bdb17a0a2c4cb56efadde2662c5ec971317a264ccd188312d3e66144cb59a3b17a264c4b892373346660acd7d13504964a02cd6c7f1093e149acd5c32f009e01547e295deb34b24bccd259a9820e477a9ebc6bb27ad669e24f914ab34b4e1448d546ba02a51aa8f6c21523d9439e38e90e6b34760accaa59a19236248c0cd94beb33f022c0d95889857e6222ccec08d32c1663e4cc88b91022663accdd0c5268562f64cb8449317966661259282b32f5b9c8f559958242664e9ca8178b32313848de598f9332164c435916cafa30874be8598d89ce19c2cc5d3c528c558fe98a914aa83724cc84d4f4b8dd224bc7a5941b092e4e14b1f510d8f9e4432a08c7f128215bbe4a096eea5a71b84b26525f9326164492f8f3325a56626b359264addf266446496eeb30f0cbc02b808f0436033acc2d82b2b51660e329893332a165fe215997eb303491c5149244b2ff095cb9a50a78fe2127c85356d18d465b42cbec99911921634410905cac43266c0839620b2f704dc22883d4b2ef06147b74ea19d4265da80ec21b203965e64cc88b9103244aa886c7cb203e127488659779d2e4a0acbac337132d5a8e32996a2a6b31fc4756950126b20c82cb9d0ab1b553fc6969925f28c63fc2821c99b1b2e42ac82159719f12269acb7c375250149b680a926cb2b304eccac596d8c7e478acb5c21b32c165764c6805704366572cb4c0fd2c41659e07e8178a21b44348a55359a6b20c8aa2ac99705165152cb2c49325ad658eb1f9924afa31074be859618842657e08381b2ab731084adc51dd87b647728ced00131b24674c0e5703931a0344b81595d931a0cf4c115747ae8e369acadc98d00ae630acacc1331ed5655e02b83370f060acacaad6cb29cd606638e88b710226062ca9c82929b5654648f8a5b1235653e3c08847304965364c6821b011e0cccaf8594b9842402ac97d1d1325d65269688f6ea7434e847b55947906222829b6d6b726d9651689b9062b287126c2b1852aa427145c90959398f261e448e89938b2830c54193979ab27f0a6415092aab27b244c48788a0b273244c487921e9c7738ecc9c593b949e5e1ac9cce391c7a5272c9bccf130354ab60fc92aca1ab1c7486a59358eaa22aac99c2152d5d5c369ea95f72e1964c6b5984e924a960ae22889969e971ba43ac54578dd21d8ac44c28731114326a6394fd27b95dd60d19426a207333c8ff951ca7e7265c9c39318b09f0c54a2757bf9dae4492c7fc7f1092a429abe4c7e11f05649ec438f6ab2431c74c1f54afa03e18dc8f1541f850e507a883c8ab216217947da52df86665e6ac65d233324940363f8975ca147428c806561d932250e4257961ca5f341cc24d9814b2534754c944eb39d66264a8c4d029231158661609618ab8b4b9c9c3518b8e361c7c8c550f18ffe43c2c76c94120993d9e37d87ff2b393abe601930c9d1f1a7c7ce5513896a5bca8b9d0710df65bfa9eed0293029391e83887b705d558661999618a09b139c8264fdfa2d63934ad25925a9c2506c87955ad9db256b2abbd62b270d64ae17b992aa36340a49db84ad20593f8e69c8fe2a61f230c432925aa69361ec7f1536b8d3614b2c7ac12b2da95af6b5c8cdaa5df067c9775189895e1dca759c4e90d3e3cbac56d077215150ce3e89432ab7b40a4a3284af2999520e9e794829e6323041ed83d924b644ac798941ab1b72d0c8888b40a91f13943e887aeac3b3c049605619884658628c5cf6d2762163c8954ff19e66407ac06c99b129a6032801d0031fe14b56afb9254af03108cbc0584789be44b2c7ed8fd308d492e316862f134d4c864c689912642492a909c7f1092a5852bf0d537203d61b64c9864f0d3e61b28c9c81b1e7d64a60fb811d32515de67f9931ca6db336cb8cccf1303d640e16582cd320551466c58d9b1b62470c874900328a23fc2ac5c11d2b1547b68ea91ecb043631cc10971926da58c4bd9592b85fa0bccc955451b13e3f846d58dad2156360c9bb5479997659228d1c7e131293ac6753824905c53afe8389546a0231bd4a7654939a5634f29a0c04b22695c5e0479676a5270c5494956499ff247fcc6358fd980663f4b249716ac4b3b7476b9624b19363245e356139b4e584c6d4584d978e61345e45099932e0cbc84c541f8596507aa24c99713d25122c38c8270c9e61c29e8c71f0a224f42901c99708a255a299bd33724053eee7dd9202a6734cdc99c4ffb9f764ce2851d0a31ff5400e8519002b037606c9a057e5b0363462c0fd81b1a2d3e967d2981ea69f4d3cc0f500b9876402ac0ecbd3303958de7a79636a54b4a944ca507b8cc241eabd8d4d12f6162cec598996a41f483c4cb5833947660caa91d52313295dde0cd9776a8fb5c04a3e5141a282)))) (q (q (ReplayFast.packedGroup 6 0x259c97389990dd224bc9878f9130ae264c7cf87e90b1e1a5cae84f0d925e02344929291129225147c889931f3e615c34b91a4b4c73c2438e9a62a42f485c7b991330822103c97352179e120d5c4cc86e9125e0d844cd840f106268247c8899330ae485cb429131217a511cbcd87210666263478684b331da40a48164f0986da0dac1ab89990dd224bc1b0899b0822102c207883134121e3448b8ff71e123dcc89992e71f22397c4c995392dde3c34cc283331cfe4c62784da090f221e4c487835713320d844cd84112b4665f44c7981925f93c36d04841106ae0d844cd8f732266264cb77898f25fa397c7c8840f1fee1c7c4cc86e9125e102c418898d0966146c7868ff706da0dac1b0835726064b9473f92a89e1b40b43be90291e1a3c248b786b70d7e4fb43f790da9e1b3c5c78699809cff3f641e683bf016202cc12f8e7f24763ea47eb5a63b4c60d5c4cc8411081e682485e938930ae3e440469290b4c7103cd049a6306da0dac7b58f7306ae26641b0899b0822682448787932b461e44cbe898f30324bf2d31d0bd06324e241ab89990dd2698c1ab8999125e484418c836b10624e2437494e12b663cc445f99629e63263c9c486e903ee3cc47d1923b260e3c92d31c8b70eb14f9e7b684b127cd512e89b84b728964942d30d6b30d3e079a7d2cfa5178e4d3caeb8ba1173e278c5e45a5f9f4e050271cc99b085a2542cefc9950fe60c82a60c0d12981649618c9924a21b44344c74f4b9e962662789cf13132958fe39886e30e6658fa8c5d18b1331487638e921ca9073b34a4153a19f8a4e82986cfed261961de8e898769fdb3fb4cef59739fda65cac04ced93011497e92f898ea84b50944c753f388964fca8c4ced92311640e4ff9902ae572504b955a398ca668e2d15ced53455486e765921aade73b2cb795a13b4262662ce0c94d33816806d00898cb3ef67dc4c853af902a4ebacf0c28b33c165fe1fd997ea7af144c9eb5941b282265aa89c5e12a25477613d91dca61f4c3c4cc504da09a2652806d00d132963b6c7689949d5323a475456259dbe5892b01c78b2c0558463c69610adaf2484529891ab30366044c65469851a51a2ca9c79132a53d8e4968f62a83f0d9ca0f53018f1e4c02898c7f92261474e8e98d30a33b4674b6b4e3d9c7a38e4af34e419c8238fcaf35a5d88560b8a85bc99b216e47dad2dcf9702c64b02d2cc7491975695e4c8811d2afd4dae2b2936aacdb14b4b59966cb117622c4c6503da9b223644cd842b20795c5eb8b898cb4ab5344a365a53931a086cd225a5191b26172d27c99b0856446ac0cc8d93031681e2c59a06a983266c89a94c120b2693612680ff202d692e143828d29a20a1ca6996532eb5692645f85cf2161691e40c9a10b48b263404796deb4872064bed5397a72e263ad20c999102624c49f84e779cf239dab4cd699244962fe4c985972e021aa4b7a585bb0b662fabb1d1eb34365d8ad1fd6b30d4607aad1ec8e32bfd68eea31947eb47325c4ae058659b563784c325171931a422c2789170a4fb266c94089d924f963d622898f4a77b1af49de5415a4565052868c98f117e127c8685a2b931e476445f9a2ab3672874cd952899e3e4a22d1bc647229568d67368e63036939a673a8e69036968ce981979a9e1f1d1c81487431e1d474e8e98d32b4631bc48315a2f931a450c7b884f1248d437686e899ab45b534491f5033809e40cac75c991042a46e2b25d64b31d6038489a4f459e8a3d1c3ae5a2b8b165612d13c99708a2689ad14d1370ee93efe4c6833700ae3efacd1c34f08a20a2ccd15a2785165ffac09c8e330256896814871d310250d2d11ca130eb95bce39291d12de568861079a1fa9a20792d0ec4b511c6418a90dc8d92435686e8f58e531f6d67cecf988a4b433276c93d5a1790620d5c1a896f72ad9685632989311239684e2cb893124c93d4e7a48f530edd53962ec94e4b32366444c957ffaffe265a810c333132d3a6e4c683330582083cb7f9619011e394474d90211edd684645b9154b17f2ecc4c8898f173e48b4c5f5a0f8ece1d8a86ec82711b64372bc5c8eb2f15683683886fb05c9682e1688d30b41311244cb4fe1a08247ac72994aab35f266ccd78f6eaddb08dcb765973b3be624290ecfb5117e413ac4fd89f243a4de4cb98fe0b40f1a74b04596993363dbc89a9968b40b34ecae95a03811e4fa2d00c21b2e055826b048992a37f46fc4c959ff93224e547b780fd2c0167f6083821b037d67ee89b876cad87165cb6159f9b12a3b12c95c2fb325567de0bd80fb23d546fe329869d237d66f64c8812107e666f2cfac6b50d7a478aa41c5a7290548766ca8d8b1b365c546d8921ca8ff4fd4a3f8f70b3e7296445159f1ad6607dc29459ef9ce63994173599793220474ccb59ed9f2e06cacf5c4e90fe21ebacf4c42b05d9679e7e295e29cc3398483c5877a27261dacf2c32f33c7095cb995897b12e2662cf0c7212fad677e7fe9329177a6364bc659dd9336094c1b19622b3b7125cad159d984a6578acebc98f0b963f02ceac65124995c964c683372e49674e7c895a4a91f1fc4a4759d19b2a212c6cb591f931e05fc01e991e9e0f3c1c78695a4b24b1fccc9259cf9e324b12a43c58f290d67368b192c4b39761bcad159c9931a0ccc9c3808b2ced6616b659984ad3b1e04b4e58099db6) (q (ReplayFast.packedGroup 6 0x336a921d24313195e2e37d978aa63b3ff498e5ad1820e6b42d83c71d2b796c1638e9464a4a3015c19b9250b6070b04b7f547b86e60de49385881a0526204a3d55f99322041cafc5b0193321b94434925ab1fb63f4c485aabad3a1e0424d9aaab5ff492c7c35afd932e4e1c8fd4e979d2e3a7c1755afb977a636292dd25b133152aed0d94ab23d55bde12696f6b5f30664ac550d7858245cabe8c4412fa13c567858f1521ad6bde1459af592e26bce41197b6b5e325343c68924b5df04aca748992b5db081410889a4a4a7494c4cc52dfa5be265ad75c4511f8d613e18e984eb5d312dc40288ef20c56b9e17a99e8ae7326341999738ad4f127cb535ae598063b12cffcc0f1849669e45f99a69ceb1ae436089a6b1e7333c8ff98f29ccf399c73a82e6b1d763accff5ae3978e2f2431a863b134d6b86471968eb5bf13a42994e8f9326194c7475adda2866b52baad5af2ea96b6e4cc892f312d44ee89d95c2b5b310c42118920b5af03ec0bd907caf7b69042b09ad4b2c3013c0bf8178ab73041cd0d95b932c2399cbde5277807e05fc93b5ad58d3e6ae2d68dad113213bd677a8776b5a7264402b899102066b461fd8fb6b59f263c24f9260b59b25c4beb57dd90620f04bee5acb87fe4902933d785348d496e92d8a2f24cd6b262cb860cb58f2fbc757516d932241f47349394aeab26644a098552eaa45b2d62d13934dd6b0e3f88f6321f248d2d60d76327496afe2ec96d0a40b5e9c9029630b57b24a44a394a2b577178c46d88a0a0971fc482552bba0563db437b92bb0e7a6092b47d68f13216ae627197aea78b263c9e295859192165cac25425a84a3dc2cb6c99102fe4f5472790eaa61b17ac9e8540f8f32503a819c99102fe40ca985d02b34d55e361eb983d07a949e68fc9278a33b56045f793131ffa4674bc6899326164c34aad96311f02579a81cd03932d96ade24a96a4b56b041c8f95ab393261a74cc85ab19eda55cca895aaf97922f1c60b8c192ab619fc9035aad931a5b2cd13562f9ede4e5401e962eb55729043ad56058cfe5812a6ed4dd13353f86ae59888af230404bc8582199ae631cc108ce4b52f556cd4b59599322266c08383ed33ba021ccac8fe0b55310acae15aa793360f841d1927cb54b44d4b0f977eb5474c0cbcd516793363dbc88d824d13324a0449788192c3e625a8b5d16b1c9a459aa70d4e121e61f7c7b85025883e4092d50c8d911c6266c4c8825320796a7e4cd834f079649f2d4ec08d3351504638e9410b5336a643c8879310321c74a2f890d2d296a66d4c898d2d2a1e443c997010caa3dcc8c75a9ba81a1aa42748a2533596a66c1589972d960cccc5290790e425042a8dc98f093e546ad4bd6311ef65e9c7b75a95932212ac3139018af9f263cbe7945ab5271e344ca5603904a580a83ec99123d6270483e5a919cca39c40da5a8f8bb2173c7d3974313216a362e78fa70bb2264410681eeb517236489c88a6b51304a4b6a5a7d903269f2c8bc99b11b2645aa2dc98f0b9e4c54a2d5a87932624cc27492c4ad031f64b4057bdaec603f47b75989931e26642cb88b934f24764cc45a85841e608abfcc1a12ff16a0e27195ccb34b1e44cd257db8526395aae6c9931f3a458c49e88c72b995b7e4c6808b2dbd69f649896d6b4ff0a4c1489a7f270d6a060258f92b4ff040cd3f5673852659cacbdc28132f55b0e46496c2b4f769ec4cd8693350207840cc8195032e264c4cb938726c62664d3e88192fb569f60f096cb0a2669f44c65a81b4f6266c28993fb131969ee3478685025669ec225820d033207c49c781f90a2626344cb9a810e420a4c1409a83270e408c0449291350a265c289898d13262654b0896192f7a39bccef5a85932e2634195979b1d5a5952d41c5150a2e264c7bb836d25fe6124ae7930713321b7c9d8893127ea5a1492a90290a3a147c3af5a81b4f6112c289931913194d7e1b69022ae2f265c1459098b4f7208cd3d8513131969eed3d8993041a265c349812b2e2e07c49758197270e0ccc83c89952d96660ab8bc1f70a26074c0fc9a7b132e0cccc45971726be145c4c986931daa3c344ca535fab9e3ddc7e299072f7a41e475695771cd6677ecef96ad26be0c92d3fcf6b24565fe2d3ec997032a065c9c3833320f169ee2288996a9971e04a6551c993360d3c8e45a799332165c45c93b2b4ef266c21083512cad69d64c888db1f8569ceadf90ceb4e312a47d7580d93362364c065a6f904623644505a6d9d9e3b2cabac82311b255d2b61d6c3133169ae4a696a914762462c10d8c730421e146715a6985620abc9285a67a9a251b28c9c72723256996cf78f6eb2c71b8c3b1525d931e4f1492e4f3192e23ed4a724fd7905a3ed425996f29f5310acbc15981932212dc4759036a11f239c84750db888666129f6c4dd2f5d423e402908eaafb26441f6957cb447688c3b04e7fa0e21becbd557bd8a265ef4bcd59858662490272fc42322bd63b64c780f302f649c2ae8d5291ed53c36ad1969ea12341fc8a952fd89b213bc926537b9336095c9bd52b58242549ac2dcffd30b55606ac092b5131d698e12b9a5cb167265c7e298b2a42f144c27287f10ac23c2624f86a30a654c3e4cb835713321ba4418892f06c2266c987836d0822103cd048f09242e698c39093871eea4ebc7b6997d131e4bf48488f0d12da) (ReplayFast.packedGroup 6 0x42e41299927368a459a85cc99b13320d44a81898d06665ccc8b3811d2371649e4c683332372012c08d811f324d463ed62820f13196b16d62918f13360d444cc90b90f221e4c8e88913121e0d8445b919ab58b243c48b90b90f221e4c8e89ac513221aecb918992a6d7094c7349750b58b476c3c88793121e42e4d62936b23a2245c1069a510d76463c85c91db03320474d9a9b311d3969461068695023a5acc0cc81f0b58b11344cb536b8a2642e28c7d0b9231e476c489890f0f1a1e4c3c896cb26d6568c4c985eb358a61dcd0497170bd66b1489c9a090bd6236445688c10966484cd28874703ee3e8c4cc9825205a41c4981978126ce5f54d7e5b31a9b264e2cc0c9910bba66029b5c9930f26243c48b90b927d21e448e89871122629449b5879321721e448ed91d1132e4f7ccc0536b89d21fc47b1869f2e464dac91a871d0d7e159c8a19b31350e269c7b08f82b303264435d9980a173476c4cb844d217204748675025ad666a1a85cd0b9132e476c48b8a510f261e4481289910256113484489931fd6238cb478f1b3262438a812c9911226243c3c987910e3a593aa41c8d926214bc608192f0abf71fc424a99f0a173568c85c89972b6a57ea85cc997089a476c489890f0f261e4489c964f132204748675109932613a4b0455fb83321134a368990a31f1e4c3c897452b463dcc8c797452b46476c4c695fb132e53fcbd09213132557ee8ed8997131a53fc489890f2721476e4c797450f2644e43c8898f23b2568c4898917121e29444c991db0f261e44ad18f73131e54f48c7898ca3b7125c45f95ff1f1650ec46f91631f621e6c3ce91dab173458c7d853cf999e335caf752fb85824bea94cc77d0ada4a62b89d713131d3c8ecd690ef1e45644e4c68337322557f62d395fcb01b41dc4d388d30eed60a67779828b10b44d4c42980ca79b0f649e683d4a1d358a46c48da126a643a2d97c99706320a048365367932e049c9b39afcb597087c1a09acab227263402b9912a7d34fa4289898cb13f1cf48b550e9933236146c494f3238643a4c4f90a2a1af63b480b52a1811658ac20682e6af6f15d42b79498a7d326549f4899111d65edcd04808f08464a844cb931905820ccc86b828105224f94bcd99531326194c4999b2f1eea58ac9e78f91317257ec4c89953279e23ac7cb8393221157eeafd95cf105642e4d0394830b4e40dccc088631332263c98392b1226e0eac1ab902507b2093487a8ec1250e02a49ac5b2faf6e265cd04931927ca108c86b93e9132223ac9509387365e108c082970ab65f6cbc7cb882325616cbe211970aa2134424c558991242612d40549b2f223d62e6199899531720bb43c687d32b496cbe1099b2ea7d3108c04797b7132e682498c93e527d20b04bc895771cda4864149821b132a264c21185132c224822bdbd7b7132223644b8882308464a844cb833321ae4ffc38e965b0a26573cc458f7927395ede4b888232f6d38feca98f6cb187263402b98c2a54326549508e3f129a144c4c6899708626c0cd04931927ca3a6ad81d2a11c7e2534289898d0862265cd819071011e0ccc28a89091206296c46c871d2aea69bcd5d96e3229a3eac4c8898f29862664c24988b02462644211821b33ee4822950c94d0a2626344cb833305821c74047843122a2586451385170a2a242448188f7132a654c3f895cf2aea3ddcd04931927ca55dc7c88e6f1ede3decb9654dbb6163dbaa8fc98d011e083cc4695f0b40f681c4c95241884e4902b81c98d041e5c0ab83d7072a3d53164c8818729896cd64c8820d033204dcd9a5a1993220fec0839b3f0436015cd0c54c59322086ca62560b9282582a94bd14b260e230494b4f4185824092d20c9991262204cd208f7114825a1279fc8151e7e3d04a6d52539326250407893070dd222dc9294ef59dea1db2cb7d96f25416d26a2c8990b68f25bc4b49162b68b263404299ef2ced4d769ae8142b6872634047833d217639ccd315b41b4120d842095b3f9322015c1fd95f8b67b5fa4bc25b3b932a1e34a98569d8fe25a729dbd029205a23ac25793b6b6730a0422483d4b66f4c0c9555a71891e69c27cac99b01fe0ea47ca525da9a25d6c7b55535aa6a14ba937c98f24de23041ec956ca77726642c793ba9d97263c7678ecb1192125c92e5b359322266c1f68e9cb667400c22990a2b663233445888acb65f26341999226b65b3b84b8f5b2b9a621f7469956279322015cb135b298f1a5a8ad93c0852b36033c17180db083626927d9c98f11723ecad92c7f12d4d6c8ed0c8fb6b63f2654d8f983cad8f20b47da882f2d8d6c86d4499b0b63f572c89657ef82425fbc1ec88191331667e218999eb63b0ccc15f90789d8f2654763929ca0a304748284e9f9d3e530c4ca5b1b8256438ad8cc991176648b4d7d5b17ab626382d6bc991023a6b5a79acf351e564b02d8ac5670ff6491ad89d5bf2e856c467a78f112629671e3e899c6b15762ac4c85b0f8ff2511a9a0d1370562418aaf5c98d074e0ea480b83331f2657ac9a05b0d93320d3c88e57bdaa6e5ef2c2dd85b26256c2e0438e67037156e6d6b8990a4ef49dc4c7528188625c2abb0d7610565396e72d82b2abbf577c94057e9afd22662a02c9930ca2501274ec991133647dcb758e9d2b716c264cd824b074e49f299ecc0318154cee99d933d2cc2))) (q (ReplayFast.packedGroup 6 0x23cbb0514f827e5542745c28b132d689ea7a99d29d0b266c21592051322265ccb7832f010e0fac1a7937b1d0a26349fc9a2700a63f12cb7c5cf3346263a742c99b085648144c884b7132a0d3caab8f971d0a1aec88f8891132e0cbc14589951336095c1a78fd907d61144cb795a929c6264a742c997065e0a2c4cd83eb04ae0d3c9be9aa70856668c228898f13266a6cbb891fb1d0a4f4c871596f88a2021c4cd834f08560b0497d99e906e265bc73783d52a5a56cac9cd8b12ab24002742c1fb294a6bb419d9228a503112c1ab83d4ae833ed49df5a81931a034cd405987b16a036c8ca50b98582265485c899b042a661c0cd9741057e0b0cadf99df08aa208c16289931266195c32a975709d24a040808fc51ee63a1aba0c2c1132a42e44cd8823058a538c4c9598785860afcadf90b913360b044118995058a661c22a891b1266264acc3c2c12172266c4118995058a661ca718992b30f265415f805733be07a44c996b329a2661c7e5828d2e8202ac84387f9303b13a42509072a173041c10a82bf058656fc4ca90b913320b141608819125e4fec0cd8993294653ec1fd825700ae05e4c0e8e8502f64a0c4c7884b327160761fd82bf05866074adf8057042a05e44ca82c1217226644978819058a576ca5181e503d23a2c1468fad312e212c8a74e8b9d166b2c1fd825700ae0cf415990871cba3ad47558ec3134a3a6475a894d364e023c7519a5c9d334a0c74c8ebb1ede0214ac859399172684a85cc2bf05866074adf821507f6095c4ca82c1058a015c19e90b932725b74c9c96fb132a0b14c968992adbb264c49994a3020e05e4b6e894d3442023ccc39a5d051a39ec72d593983364fea85cd6fb057e0b0cc0e95bf042a265416082c5086242e422a9757132542e60f2819b132624cca7d56fb9062208c91b581d820e265416082c5303a0b044b88995058a20c4411914f08625a8c4c9581da9c6264a7fecffd31b26074b7d931ca11b265c981908d13fe41b2cefc21503c96c8ed9189909d5b2fbcc488c03315157d6afa92d4b393263c1ef970cadef5bdc9415a37893a68da8eac451212d47b64c68b2d2b26401ac94d07f34d5430e04694d2b51b5344d4651e9a3d2430c4905b45b1523ee49894fd993360fac93e54b1919252c2740d39525b252be9ca82ef05ea5b9acb5d39d32d5589e4c882152c4d492e3e7924b295d58ae9119314a0276b1cad8551b8d52546aa80d31d31513f2602b8fc89e470b2cad99466a40b48144cd5a1588621084d0a4e879d0e26527f9cff331b26074b7d9778b62f649c5de981d36322e84bbc593bb2762652da4d00131622e849169b49173d64ee37489413276504a998d331362d409e8029ac7266656c48134f339e663c8ad5adab513353e86c938fa0b03f33ccc0f57e599e65f92c0dccf330354cee67897e4ad735ae499d52a1ad723372b5bd6b72675402e611900ab123308cc484fa59f4a2fea735cfa517f94cb67d2932ca69f4d3c5fd5ac7a69e2ff2802d34f26595606ac09004a62756049895001ab022fe27fecffd20014ca67fe93289fe73fcc800517f93223b3476a8ed111b645faa60c0d32981441646491049cfb3b7473e562f823a58ba7f6cfed358d65660469958b4ff0484d3f563fac7e263a97dc44d25f54976b29925cb2db65b44c754e1a9c226529f3d6e927cd3abe7f68eaea27f44fc4cb55778b961ad434c8694acdf108cb3752998fda4a62afec82b2bf9681e32c9a06ac17582c4ca5b15b62a2632b3ec08f2cf96c76d8e8996b5df1144d775251a4a22632be8c3ff2fa15fe61af97f8ad875b0c4cc59a59da66692d42da851319680e2189a02a3133b5c8c4529f88624a7a978c11b25e14d6e142813f1cad4d06a6c9340ac071c8cb01521b9d9a486ab79cecf2de568ae7689a2aa75f1c6c9d755138e3e544ad96ced9365944162cb93a90dd2250442256df9266426a73ed3150b221832bcdd5a332595dd622a8996a31f2ef4b8e98d8b48725c4d21591186666442d8bd333362d6ab6b6594e313294fce38e93beb63707dcd8d53d9ad7e4f62813d8e11f756c5ed8b8fbaa3b7238c8c2513f850244fa974c72925d16b86d708990b24f3fcc99451f192e220648f852e989664ba2902c1072db95c76aad8e3d2e3a4812c5dd8bb0312062cc77566f886259bad62c997358a2634c939aeb23b6649c81383d927e62644d629aad3412463c3c68997131a0ccc3c987912d960a0414882932eea5e6c4cb9ac5231e649c3c696cb1cf95e6ed58979b1eee3dacb6f988701163f54913805d00be44147f3935b2aee39acb565577aaee4a84a80808b202658ac2069150aa0310342048e732a023a047ec5027a04e266273ec98d0666108c04793e51cfa57c2813d3f31322244c48787930f22238c7f5985caf375e6cbbad775204e4e1abcdd86d35614fce211878d23b66b144c6918f324e68249f98121132e0cccb65953d35d65e6cda282910526264cc9491ed23aa484c0fc95a31eee6724abb8ead33bd4fcebba946f03424fcac93dac5132e26348ed94ff1226243c3c98791324e1e443c9890f122642e4c9c871d2c9d64e648787910f2664e438e9574b273244c48787910f2647448cd88b73271649e4c8871d2c9d42e6215899b0e3a55d2c9cc99b13320d44d62918f0f1a265c4c6833323b65b2cc9c94d92a06) (q (ReplayFast.packedGroup 6 0x660c72d9a5110465bc43c885e903ee11449cb992f11822334cf991e90e5a3e12d91ca2909d21fc4784898f0426266c0839b2329b20fb4bea5681932e44dc7b05205933610ac9024f85b4a23e14b4098711ee148ee08383fb36454d9e9b38994a093263c2cb90489ec32634199808f27f14d9e34f84e926ce3d8435f8a290a761fc4d6f97af1e123b8c250923b09d21ba445b87f10e3a6cc4da38760a47726644c7923b131e4f7c4cb523b92e25bc44119a51023a07dc91d871d11820f64d0f5b478d3e6d1c7ce5b31b66261fada3db472b995a3e4b498f0a82b0a2ca0a4f61a26e265c4c68333011e4fe29b3c4e90c2a084c89b899b0fe24d9c514853b0a923c244c78107364653641f697d58e3a25c49768fd70d1222829b3d1370426265c4c683332a115ff6c36925522725ff2835d2a120d53a760d29268b5bf1fc4d6f5b31932a265c140956930d648d2d28d5a3330555d64cb84492631396e3c99982ae3b300c605994b20165c74b7dcbef3151596e46c965a9de33bc47779adeb5ab15bcd6a52cd810e072cd4892ccb26b1ce4c9a56dd9db23b74d20cee1348166368eb990c9e232654788998c9d7720c47a883d111413a8e41883c11182466a829c8c120a56c9e46083d922a9657e10d995eb2732ecc4c89b17200e64e274cd157358a2492755cbb313222cb458c9593200e4b72c0fd1ff2a3955e6b8c9579303d3ad66058eac9cbb1274aa05709931a020cb845823931a0cccc11541ba8362652d0fc5e911454fb634f93eca84b263cd929424a29f263c45f8fe4b5bf1a7cd6f50bb932e1124b8b5709ae1242ea92bc8d7129e495ad65c44d33bd4bee76992fab2df15bc2718526a5f7498c4cd836125f5541ea83898ca9f3263419994f8a1ef4e1c9b159d7931e1a74ceb4ed39d9e3b4c76a93f721ee3a1a94ac9930ca64422d85c199131a3a6c10783333615498eca98994b5071fe489655179326545cd415101a62662a4b3498c8b52b07bc4f081eaafbf4b1492a940b2f5d5cd61f69734b03b1fc4c2b52dd931a2cb496e9938b6730f6cd9c587b9a3e61eacf1c41f33c548c6c9b966130354f5e09b899127ae04ac4c755579ffa6c645d05b1797666c5a835d719303e5986b308cd6ac2f263419b96169ca326340478e50ad335a644cb4fcb931a014c7e55699932611441459699132a61acad48e8b20d6263c411812b2aae0cbc32989332a6248c42288e8b10465a644ca828b2b520b04a715231a462246cc1e9280ad331144835898f02560a2cc7a96992e5e263487196b313262654ad4986b09d241cc891c993132a13a4499849b092a5cb2975c4951d0d611e4ca8793308d5a66b4c898d033641ac4c798f508a204ac87196b3132611441458995350e24cc27495a930d63cbc839849b306d39160a38e44ad33264c835898f31ea04ac228828b21c65accb4c92eb00a64a3c25095e920e613a44ca569985165aecd10506baaae11448359699132a0a2c1ea983d2b5261aca988992ad334f4c228832f051641e2835c28b20d61144ad483571062264ca718994a0d70d64835952d2b6611441458e8b132a5a649159123303a264446d87f92b525f7c1099a952202498c4c95a959322173c7e15101a1c602ecb598e8b132a44044c885cf352944067b8910109424a3c89b899312663c44b1d85f50bde4062befc995132613a4228835920d654b4ad981e50336265414595a9132624cc89187f921c65acc9d596991e9e3cbc7b896b30176526e24c9072b03b1fe4228828b2d1262f487189932d6602dcc0e512388a20a2c843506b8516114484380b52d321fe47c8906b093e41ca834d3d320f15a661ad8451065e0a2c9758fc520f148967b8931509323bfc2ba929aa5d70cbc4c6808f00a64fe2aabc451065e0a2caab93d320f1555eaab8e8b131a0cbc04793f900a65ce41ec898f051611444ca95a9132624cca748451065e0a2c836909920f25aecca88fc534424bac34980ad2819555e1ec898f08a20cbc145906d20f25aec9e989952aae62f4d2a90e32d12264c05b9a9aaaaf0a2c1978451132a41e49e982c5213241b43fc96bb07b2263c4608e8b1322236caab819b29a2264c7b989332a4648941ec898f132a3a2c4c8903f1266236c16288c109c240ac7b694b72d323ceca485699931e2644b4c97cea44b3d3c91290e32d663cbcbe7522593221aec2e59224aaaf1144197828b20f24f4c745899111b60b0c162906d0ff25aec1ec898f140e264cbb0955707b22644145832f08a226544c9893307ae41e49e982c520da1fe484c88c109ce1384834899305160cbc228899520f23a2c162909912e2660a834c1e5042641a41ec898f1d16264481f89951266236c24b8f6d22460a2c197845107ae41e4162906d0ff22304391949aa247173c9125069a0d2197c79d912328b5555eaab8995132624cc4c88ed72a463c44b96865322ca3dcc25885cd03ca4c1c7b582132fbe4a52aabc45105160cbc83c93d313223a1474588db132a0b1483687f907b2263c4c989331e9e173c9125761ad661a740f34e8584261aec0f24fd988460b041734e8b9336095c1f58e8b069e3f6474291352ec2265c228842b2aae3e5c902899132de238cd7098ab04266b2c1e183733112453cd0f5acb93360fac1a78e8b132e11441ea8e8b132e0cbc9e9845120f15d864c6833d009a) (ReplayFast.packedGroup 6 0x660a95bc773256e4ac47958f0e9d071c74904882312e2194c4ca89331d3225144a484e91d061a7cba59a6d27d25a049ed88bb2d195a064b89209132a69b4add8653104624ccd6c9b0b132d3a0e38e9209132a265c4c793df34d96836d068e82a4132654904968125d25c8cba295a2ae474ba42ec89710ca65c8c289849f0e3a3cc4d6f85352d055a06b4089711ec21e4cb1a93909ec326344cb85d912e21a747b0804b0666023c10d91f11332266c21581072d025db424f88bf0e3a540cce1954d244e53048f956358bb25724b1a5acda9a24fea904d20913326b344ca89990bd217acad19412a413263c4ca899b0856041c3298971241268e408e820d286e65b4048808725da61243c891d124f23a8c82994d9295549e65d0920934722ed44ca943732da023c5968b192b26263ca2c869f0ca60474289820d010e61247f6809125da6b146f095d71ffe6b1c98e98b1240240149998ee3266e351427489331a12266c21581071a3e49e4c2f95a131ca5364bfe52798ca61a7c106898f2de213a4499939524f243ac96a81d3350e393cc3197ccb09326544cd842b020e5db4a5594c32b964032cb6c6530a261a7c106898f023a2654d1c84e91266266ccd4959103a63accd43996d30c63e048a197aea86f25c49048653131e04744ca899b0856041ca1b8091011a021c97698490f2247440fb871d1fae5f744508fa3293950de329920912e21a7c106898f023a26544cd842b020e50dc3c8879323a256440fb9a871c76618c7eb9360a86f194c34f820d132a13a4499899b2eda693cac88eb3350e618c7bd87f1306d3e8ea6c95a0b093263c4cd842b020e25c4bb6938b349e4e54c24882f105a61dc8e88fa303ee4f54a1b9aa129ba520482994c306f24e5ac24c99b2eda265c4c789712d3e6124a298f6b286e00dc0fb93d4a6c35684a6c921e9fb73d7c7ed8e3926c2167aa29c98f28a60b044cd842b04a66a84a3d8123243d48264ca8653132e1a7cd43899b131a086c04795910396071c199842b348a622cc3192091cee693ac43c98d1336086caf5808f0666489c4c7842b020e5db4c439a4f285e416486b94f907f20f7496881c527f9540eb798f30a23715d4a9a55d1a9a65742b1ac82f1f6a44e4b1a58e5933626648558d85199e36dcb5c96bd27624314c725887931a0cccc3c89331336194ca7d976d310e446c0259502abdf331466b95eeaa07059ca818f6eb05b47fcc165681932a5f54329869f12e25a047748ee72e4617a4ad19abf027268e489b87f1041a041c7db953129855f460be8181065e0b04a2997d11cbe566ca5755a1933609341d39282a8f7266c083942f2236263cb758f9522320fe4a61947b02fe05f49ca95a12ea15f764cd98ed11825f74aa69502b65b3064d968c169dcf265c89b9910b10f266c32989332eda53ec88d9887286e5204af5816502c25372c43c98d0666022cc4394f902ca540ac3dc8c930f6266a882c995203e656ac3dd4b120ba0eac1a79620a76347fcb8c5a7d8ca669f2d59c9410d3a165cd5993f527613fe665d94791ff25f92ae9d5d3220661eac0ad87b2ba55a3e45c968ea6cf0fb41b09366a7e35a1481493f111b22234c0a53b1a7624412774cee91dce1a52b47c69d0bb26b22959d0292565656e270878f2b494ece95c93b328fd4d9e0909b389de3265c7788513226e64ba778c6531de1664ec7199929de326543f88ef126cd5a76b4e86dd2b9d46c69f489950fe23bc432987f126cf13a434f936712666b147599836a2cb19ec2c89164afab44dcbea8513325e265a90bc94d2e514eee9d493baa1a3263410a8f92a02b24cc3c687aeafab5f5480a8451132d40564ca84e913363c7c34f90150ca624cc86884b312e21a54d288f1d24a943464cb9137325d4eee4cc881727754056bea8995133644dc46c871d0332265c80a991114324e3c4c790d1317a485c8d850158d3e1fc4b0a9ac522456446c88898cafab26544cd871d34da5f542268996afab0664bea938f132a266c46c871d132e4054cad89951336236438e869f1e3e1fc477891372c065a3c50c8eef277261c48d8568f8d3e1bec3f89615246a5a3c38e88d92b4e209cc38965b316e407c4b788b11e1e1d343bb9787260624e481a501588460b0441198b70ca624cc4b88e9911626b0cd855a6d904625c4b2d9a6d1e19569e34f96032b4e1fc491a92132d1e13a480a900b300a024449c93f921c24c0c2bc8577301a25bc92b57d5933661cc4c7595b8332656c9c78f1f2faa263acadc9951336236438e8823316e194c49989711d3222c4d61995aafab194c4b893ac9f0b070493451e9a1f63ab2c97c98d066664bad20ced9348169f64b89a7cb5bb3b7cd6e59f3918a452ac97c98d0436542275acc031d696c8e4cd86fb11b24adc7958fcca4a7494c97f571d965a3fcc4c695932f1e649c8098ee328b2263c5cf90012e393b8ec5896fa9e3f1a1cb40505b93364c2c82d8f1f20fd6b3638e9acca14342847d84f09b18e5f92c04c8d921fe22b2a0dc9950f1a506a805d46b202a5b92b7dcc0318165bec8055579ad7a55e2c78ccc320d54d9e49992c49ddf12cc9364eb5b1623ad2779cef31dde4982b40c9952d0218542a4854f0a7628a435b86bf26ce25c44cb869f226e13a4c7887f135be48d4c048f091dc612844c79b23325e265c2269366b25f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42dc79f977ca16f263c4ca85d9216d5df64c785970d3a3b2cbbe88c9332142de4c788c90d3a165ca31899b07da5bac8388941216e1ba4904865327ea497c7f8939d2a9e4aca9ced46327ea497c7b85367a4124d9cd3e52c38b1e4b0acb5c21b0842041c09083ed32d64e74041808933264bfcb035253833a494a780cf0124c13c860ca83551e4144be1a993c129a2667a942cbb5250a3b1460b8c19365a547433f912eae0f53343ba90712e0d446e24d911aa4134824be39a0730da0d3c4cc88312d861ba44ca586da4125f1cd038361069e0d8c418898f30da265c22889952fda25c47b989991262600c786586da4125f1cd03834f30da2662d03c971132a48244cd9a072f8e4c3c82489992f3e1e4cca99818af3f26544b89982a093266cc399209340e266c4ca904932a65f1c1ad8359140e4c3c4cb84511266194c4188137131e07dcbf68e2f1ee6577401b8293251e4c1c46c913712e25e7c7958e5b34a26bf48e8926b2606213c8315a07932a13a4d038999237e266cd039209131e69ec4cc899509d21a7c90987f12f5e6074b058ef72b463c5c9dd5a07932a681cd4d8995131e5bc4d0385132f8e482450384e90d3e24cc3298831026e484c3f891f929725854afa81d322464a54d4397df2b463e047c18f1b272a3d5c0e590cb086262ba824d7c724120d5c4cb8451132a20c414595a929c5681e4ca899b340e265c4c68333042a4824be38a07132a13a434f89330ca604dc4c79a7b0fe247e4bd78ef72bea6acc9ca8f812f3945b64998eb2b5032634d40808f22d95f1ebe39049281a42fc24f920934f60fb4be38653217e25c4b4793ad03061844d2b540d933661cc85fd209217e263ca0694b12f8e265c45b99dd34824f7cbf689951ee60a4c37497ef2fd225c47865a41b0da5f1a85fc98f217e6904be3940d132e48241409203211e1a7c4b888131262194cd3d94b1210e26543fc9235350e3a647af93a8b48342fcbe388131262265c4c7940d29624824d209209281a5f1cb8b8ff72d96690ad20da41271e065c0ca8995270e1ba4ca990870ff25a14446871f23164174a43879330ad5a16a5897c71262204c4ca86e92d0a5034843899729425b2c45b9924a943503484387f929625f1c4988813132a1ba4b4294a109ce45bc78c8e8eb4835f1c4098931241269eca589add34826aac4469b012f7a450c39793ed23156aaea589add34825f1c409893124126aac3f88994b5576aacc408a4127e142fe904940d131a265caf28333131e5f1cc4597ed30d957964cb8291363950369048451132d694ea999534a9634824a5897c7133610ac40c9621075667744ca894134a61ba445b88450b2e265ca06898ea96325c4be389951282194c4098e9929622654ca995e534a65f1c9c781991cb66062a58c98f0d3a165ca588ecb109242fc86855e5b0564822d29d7c730db2654a09921330da568abe3d7c70d2648244cb84511332144c4c69a5306665794be3869313324824d3d898f0a2a265c2899a530e42145cc0455e5abca41e2be3d209132e11444cc8653026e5f1c4cd99dd349e0fb4215997b32b250344c7869d117e588c1499529210e1764cb49389132a1c7492f996cac4748244cc89972f8e266ccee9959085658841d28107285e0fb486d9623041a5344b7094a5064e650416182d5227565b67be9720a81b11449b182932fd96566be39959281a2652cacd2091332265cd29899b08560834d1c995932d9694e4cd842b349e67744c69a532e7264bc047996900a239c4a6899fcaf8f5f1c4ca98732412265c2288999026e263c1ec938f032e06549c39869210d68b64cb833308a241e496f8291015a68b2868c93332a65c3c7b657c78d3e48244cc96990ca604dc4ca8933281a13a43f89235131e47e477b83d911b21c74be38f2f1f023b7c3bd92f921a148a621292289f93022c7e4597b87ae65ea868c98f131a434410a902135665e547b75ab3931a021406e9226a1b7087486d598b931a086caf55735869e10ac12683a72e696646cc8998b35655d56996933317de3e929b6ccbb199e47fc9b65869ade261a2a50c99723f62364a5058f3998663ca741d137096e410293ac7830f0249d4bf55a07893e1a7c274921332a6670cd038f6cb013176445f9808a2db618cac852ff9ed644cc07792fe9d4f095c7d45add8a263b74d6e53819a3e4e02d36c17f295e457a9c0d3812cc234a2bf2cd1f268e34a468498f0acc34cecb3097e4b0ff2d0c2ba8b40ad3b1fc4b4e8ef6acb35964c7658219806333c68f8eb53152330cc108cd72fca34a49c057d18bc6238cc6b522f931a023c199922ea16b178c85a53dd982e3064d96867f27b96346d9697a731a15eb681497ad1ee143464c6804b01be4342d61cb431682475c2ba98a6a7230ccc95450eb809643aa9d8cccf2d7a4ec2af2cf2b1329482690495e5132a630c2899391104625c432989331d321c749ed9ac2a7234824af298c312e20834d1c89972722263c08e95b92fa261fcaf257d1933266d4b7892710e3a05fcbe89a6ca723236441189710e3a5b8aaf2d209240a26648f8898f1336041c1fd842b04ae4a0c3298971132a265caf29391131a550cd1c811d1d4e08348b6539185820b149c655e58856095c85c95e4a41325c4904882327223a0a9d4c9990ac2158c2b3856527525d52795c2c1058a) (ReplayFast.packedGroup 6 0x3dccad15251931e1aa4cd358c7a68a631cb3a9250a4a747fc6678cbb173e575c9a790051ff64cfc86288191b0a208c6cb8a5d131e36dc8598bb535f62fdcad898e126da4d14b3a935126ae428c99291c31b5e5ee4b4994772926347c689925323d263cac65d8cb1046266c083842b216e66a4106919f06325dfccbd98e3346a6a440e894d1007202f2cbdd9a90632632c411899b0856041c106899532f620b452e898f29564bcc4cd8107349e0834499919f0bb64764b8084e11f62618cd4682832a516a367ba94d1351a3dacb59939b260e5c3ac31c99b08563dbcc318f95222e4e9416d82d524e64aaac3cc98d066661e2928d3511a264d5ca499250ac8324cc4cd891b318a5a440cd97cd23ea5902a55d4d911c652aac65d9a9131e42dc38e88bf0632480cbbf845511465b8c2ed85d5207a41c44ca94ed2e025e6abbfd08724e65d0a798c99b020e08341fd944d34363cc2a1ac94b2c896be6af39af8ac7358e47b55641a2725b8ca6c88e32c825d8accacb9f2bae401465d8ffb23fe333c99f90c5268659d44c78db7216640e45da97b9231e5a4cc70936d28ed63363cc87972f0a55c275bc1f51d6d49d60ca9742a29304d44ef919f27c74f8cadf4ef199865f949c09912a7c70234215810729a206cacd4c71d131e22fc09c8137335242c2928d0a32d264942af5ccbb1a3e63cc661933b24624e049a395eaa6cf4d5c9b356eba64a428acd4c8d9133604d44ef9aa12b7e534404699a8a4a72e7c4c79779165e5cf686096c6b5f36a5cc825399a73211344cb5399a16e4e644c781f735f151469aa9450a73342dc9cc88bf03325cf44cb844d10466a3c9ef51b7b1e646daac0d5812ed158e6acb9638a2c352248b051eb81fa06148f54fb99f723ff2d1dd6b303ee68ea9ccd0b7132e11344cd8199041a5cf4d4790cf333a04d4d3993990e3a22fcd5090b0b2d736dc8e154559b5e472a8c7cc032026463ccff55659332206cab254f18e3a53c2d19c3192b2e0c42899c93310465c04d78533ba3fe4cea780d1ff326d3bee77d8f00a6bf251cd945967a72a659c7b75673a68a524caf5d34d2bd565269ab9948a6cf4d4c8515a15a68a524cc894fb99f726beaae2cff31f723e829f2d3e52b8940e69aa995ca21b263c886859120725c4a986cd891fde6694a79935726194946bdc9250a78b4c948014f3fa6aa58a48558d94a3e3434c8e18d8929e54ed66c499a49e635344d5a5887999e47fc99f5181a68e349cb3a93332bd74d44b4993572f72652685192519b5e4d4ad00d477322759d4b49976da6a25ee4caed3571b5e4c368019353a3864c929bbd3771b593fbe7f79352b3173fbc6d05629ac524d4acd2d6291b4164666958d3ea68f34a49a353339a5234fa802d00526654cb69969332a6af37849ab53279bc24c9a992cde1264968363fc8455255143468688992ac37586cd064e2f9c5e6462925c7cb2495448e50991229cfb3b8473e562fac5e263a86dc42921b548a61f49228ae2f112cb8b5391a722265a8b2d1651325656ecad8994b5a36b444c8505387b2414ad1ec5cf347948ee91d8990b46f68dc4c7581db03a2652984d00126113aae755898cab034004ac055fdabfa266abfcc1252ff13b3e76799a4aaf355e49d850019ffa400285bd0b7331648244ca878d26024c3499750b7a41242dcb088994a16f263410d8997216e26644cd810732ba5db4b0b991334020fec9289469226a4f0493f9b0903566522c88c99b020e263410d99112bd61f1c3e19341a6824162bb6c995331648243c6899b216e2664bb689712d226ca432989972302621acaed95d1e61669ecd3898e9e63662c90489950f1a266c85b89992eda25c4b489b29131e194c8c0c9331336041c4c6821b132e2664c8895eb349e1f1c3e19a81226e41647d894d909c2460290ec34f32f70fb4cbd4f8581c23e12cc5d98b241258444ca53df91b255b2c8ecef5323a3dc2cc5d98b131e4f7c4cb598ba16e266490489953316266c1a8930124396c96d929a96a43b4f0c38e8971243a6cd479854418e3a51047b8598bb3164824b088994b317662c9ef8996b317266c85b899906a2263c45f871d0bb225c4aa691f73316265aa20d029288163661ec938725693e867d098d8a85350a49da50b7932e4824d3e93df131e42dc8f858f3997663ca85bc997216e48242249a7ca8cb532ca3250b7a41269f44cb93df216d3b2e3ff9062a16f42dc4c69209132a4c047658f3f27893b2e9049301131e1a742cb8ecb270a685285bd20934fa48244cb821b216e4d9cb39935f06c25f54899808925de266cd1994550df623648315367932e4d9c85b996b2ce626549299023066647ea9b3d96b26ce26544cb90b70dd225044cd83ed020e108445b93632dd647dcb20907127c63bc49b188b7020e0fb4374821b0e3a452493a9a19066e015c47198cd246666547be9434a4eb418c3ba889124ea5dfa8a4d3032292632acb5d0b7132e2654b39821b24120a2ccb591b10df6494c9c3902301124bbcd1988d920c568ce98187ff346662f60549226b2d7265c14890b72ce6266c1f6810708425904cb55367a16e26544cb920906320a049b398bd13365f5438e88d90df642343b650b7a16e69f49045a15933648243c6859712826854c3d50b7931e23244ca86e90b2e250485b883106ae44aa85bc9952412)) (q (ReplayFast.packedGroup 6 0x10ac08390b7041a65e40fb811d03de63d4a649a4f132a1c74c88899b0856041c85b820d32f207dc08e81ef032e5b54223843f31ea5e94a64992d2d961e4c3c895712cb24f0401b93d5272a52bc12695a12f56056c1819554b49f20c44169a4f29564e54a40970f25e5520671d93d5226a00dca4094d0acb352acb2c96ceb223266c215810732f24e64bd290b7023a5b54a64820d0e3a644404398790ffe2654499878d2dae528c7349a91036a20c43e381c1039250bca8c99b70f060c9c94959118e3a266c215810732f24e64bd294c9041a04744ca89330f1a5b5ca51883132221eec3e394ab3022656c7da5799b52202f2b87c5f30be25c3c8ec54c9a16e0834cbc977529914d4e6cd90a31b624d4a7dfc98d042a3efac32d62930c943ae0bf821521d559362289362abff2e847ff8ff3165e66a686095b51f695db66cb899b13323614855976ca8cb1ffca325979841a2654cbc99a910624e64aff820d32f266a4418898f2eea22fcb2686570caa5e64b579a8aac9b265c85b97752c9a421c18c820d132a65e4cd48831131e434409b92f503d1434645f90d127be5acc7d390e2abff265c46c8933131e22fc8ea95ff0e3a22ac2ed85d52d5e568ca5b564da16e0834cd483cf0e422654cbc8831131e2364b7197752c9a65e4cd483cf131e265c390883111b25b8cbba9273351e22fc858564d917e229c7d396af03d25acc8685241866a111c9205979932e4e644ca893332f266a4418898f2c9a4e644ca99a9106265e44cd842b020e263c1a78a05117e1c748cd95450bb6175494195a320e26314a769570ac9b2664b269a990dc24e34b4898c522725e5aa2fcf732a5a4f02bcbd0b70336195cbcb945ea2935af47805979931e65e44ca91492eea559ccbc5149a82248144cc5989933259343709988b2f342dcbba899b335265e44cc8353229266fc4ef813527c545264ca899b335265e44cc834f216e5dd44c7914929e242cc106810723423e9c75b90e303f652ccc539a1b07ce0fe4c7754b3a16e4e648a48d9732f226646c2899b335242ac1a797752966347c5cf95991a8a30b46849994a34352cc68f90b71b2e65e44cc8d85133666a4855834f132a45244c793992eea2e7cacc8c2d0e3a22fca788d4512d620c48d08d09332a263c8ad9b2b224a40bc92f54b3b2f226644cd99a9069e26544c7939921661c7445f893312ca25ac418878d2e5240443e387bb0f8652cc44991d90eee1384c5c54b3933610ac083820d140a0d4c1a789972eea20c4ab695a529b23e44941952d05ae0b74adf93c1296647eabbfcccf19765e24c798ef0a29365e44cc90b7132e5dd44cd831922925dfaaccd5d717de4d3acbcd0b7132e5dd44cd99a91062263c2cb8931117265e40cd99bf2b3204e44ef96b3020e518c4ca9265132e263c85b977532f266fc4ca94112292266a932da7924ca56acb1d966ab2f308344c7997935322652cbcd979131e22e44988597216e265cbba99a9106249d47d38899112607940f48e792d662654a08970f063247649e5947f1de63bec843877105064c0c7e292a8a4eb65e44c788b91262165c85b89972eea266ccd48831132a504418c9275132e263c4ca9411063242dcbba977f131e4524a085275b4f249d4d1d81352b3253449398e95217965e649899a91062263c45c8597108a1ba44ca59a9b3522664498898f0b2e65e43748994a4eb68ec0f459a9b352265ad33cdb72bd5410e6c48daf20864c9cc65d1cb264a6ccacd4d9a9131e42dcc659a6723aa49d4ba190e3032e534ca7390871f8a02dcb44598588aa1144c9699851145699e91b98cab51b0a347e258cba732265449998cb216e66a44c79a8d10464754ca988d9337e49d4ba190e3032e5acc8689387210e4bd4aff99510f264762d46d0b73352263c4cd842b351a415c8598eb733ba699c1f696210526436cc279086b51b2ed44cd8107085642acd278d97041a632c38e8995131e22fccd48d45351a2974416882f20b21144223843f1b6e6a844c78f8b199e32ec85b8c2d173e575c1068bef269e463cc7097891806041c21591ff200a3fec99f871d273250446c289330bb64764b8095a309c2528c7d89a81259a579cd7d8bf718166c9438e87c30f8e252c8b19518b64b57acd929768b5434bccaa69aa12956686c18a808729ad41669cc9a8d105a29746a290b7185a263ccd4820d17de266c2158107285e42acc65871d132a24cc45f8eb724ea5d0c87181972d6607ec82c83f907da5534c7791d92e1e34242f68bc924a54bd645f96b312664e2497a94f10e3a25ac44e947523de5c847d892552a4619d433e858b33b6439a868d95310461c7449988bf2e964f7c4b589650bb617548ec90d109c217bc7d8916328754b36d1a8e6925996a86228899b020e10ac106871d117e4bccaa69aa129563edcd0d9ab529a268d4d4881d11c8602f2d46c99b020e10ac106871d132a263c45f99a927326a34228845511466614b205a8d933610ac083942f216e66a4106899531964e6461699bf1d6e49d4ba190e3032e07ec82c83f931de0fb46a2898f173e575c5f7934f133642ac6cb94111b0a24cc45f8d09351a176c2ea95a32946665468f90110f76656c8ec5a8d933610acab6947529563df4c9059858bb61754ad1505993363edc82c94dd330a513c7b58e4b2ee1618e6db9038b2f7) (q (ReplayFast.packedGroup 6 0xb34adf9acaa9233db489c9490acef22fc9ef58fba28621dcc7d5b4596322cb48f69b44a1b70fc486d58fbb1f6450ab92c9972e4a263271fccc52bde38fa730d1f121566b6ad07c65b0f322462ab8c8bf0e3a5b8cab894ed0dba683ab92d725066e39829ccd47727316b6e6c29adb1331591e4c680852c8e59da7e4c98d1f92534c1fd825720be655c3ad543d893e50f2d1fc98f0fe21c74d1f997728494e66bba9398a953047413c80552951648e7bc9186a24350647b8504b8e46412ac88c99721725ffaa12c98f117e6104a1259778ade65da7f9cff317ee2c64605976931226cb4c884e35917e208c71a9acaac73534cb5d4fc9931a08547e44e358e3a552a753cea71c6a42da848cd1f1b2a266c6c2909113313a9e197919f1d4d5aa63c696a8a1234e04689969321224602b89d34f20094b2e92592caa6cf4d54a799366a123349cbdc8da71b524d541dd887d26ae583484890a2a6ff59849bf91809f27037c7c95297a52e5c4a9d0c32920d93c8e1668f22ad57263406e96aab3e742bccf989a6a8d756d4a35594d866e095ccf3562fad961e34bb75711924e5c42c76d9b51c6d5bdebc29a48ac3f580c98857d396325f4ac8fcbb313222c644c78ba1263a556298bcb19131a2cb498b51ed963247b27c2d4891f0947c66c289991b2a266c8f88994b687263419e82572bc6083c04782c33685684692e8e351f5169a6ada94ed1ed938fe99d8e3eb68710ac12b832f348a6d0c7e59a69226a6aa49e081050741661e6ca899b1a3e3614cc38998afa31c74be85559b152556488057d3931a2cb4ac9985aab37349cbd24f259a3e344c69390d3340a5224c2f93732bce60b2754c7fd1d5161e69bf9672b30f4e046898d2723e15fceaf78d129c7f347c9c09347322566d6218842322ad46b66ca8d852f72266c4cc98a7235a434c6d78d891b0a26644cd8d95235a66d2b3dc98d1ee213c4b3d908aa06f264447590371c7d458668f8ccf26ea4584af95229866248a2c5ac98d066665e4b9c98b52fe6661a7c2d85f2bcd51a62fb90b0a3e359d4b4997b926aa644c9ab8da71b52400c1dd887d264a58348f857a5a61a482cd6d530d9a3e5f949b99675340a4c32cf6c2d933d965e64c6820f34896b0e597898d163251dc9998d271a2657bcd6195d4b2c740a4cb18f70ab133624cc594c926ae400cac49324a16f467c92e595da3ae5752a92c71d2a49410e4cc8d852156410a853c6e91192429a880cb19220262a2c32cdaf30c94c5eac99316a203531c98991011dbe46d2a28cd8b331651448948fef32b965267f79948a8a351444cd582d999e60b2bf3c9912fce2632a64d62926aa44a46cb54519b2e5142c88d1b5262539462b097aeb1974c9c6d598caace342acb385091a3e24c92afec99b2bfa42429b8d0d3340a52249b89372a2a725c48a95655811e465419696551ca2036cc5a53999a8a644ad6dd34521a659d49865557a652555ac7ac99731ea6b6c9cc99111332206449894c9216e0834cbc81f7023a5e940f794692dae2484a688431010e38dac7ad979216e265cc7a899735b653249cc9911133224c440c99792f4a5b5c0438921086242dc08e96d5132a64b4b658447087e08340fb81ef1f0a61e445b8f250e3a43544cd91550b1e5364abf979b03023dccacd97d329a16b6ecbc90b7023a265cc88899927322654b6a97a5103264b4d4c94c91262248421898f5041a07dc4cc88190e3a22dcd6d97cb34221ba4ba594d933ee647c4cd8f6f2c3e041cb7b4e3b9cd656c2c88d911132d52be6d78d89336b366cc325911a99242dc106997903ee04749cc96d52f4a63d40f7843f088e0654c888823336a51a4a688f79065e3f1412789951266485cc969ad92f561e4c71b9733295e06b483e93119fd64882cdad911336a61e44ca59b59a1265e49cc97a53222208c4ca8d45216e0474b6a992d0f221e4cb6592171a3e53244999ad92ade66d446c8ccf041a07dc0f78197032a63d46db8bef28b230b484b91ff0e3a4c44c738ba11c7663b4b17974b1b0a2ed47ff98b530c2653445d8fa5266256c499f98e1218a4d0cb3a93a11c665774983963912922144c129163224158e66ca935126ae428c99291c31b5e5ee4b49947726da49cc18c96390e926cdcc9153a19a3e065c0ca94d1048a08e4b7f8b2d2ef23ad49d894772d2658a49ab90a3264a470c6d797b9334a36546c493c1274246dac3cd97927325e944118d45216e0474b6a992d0f221e4cb65956f242e347ca648c0312666b64c3c80872ab652247be88d9199e63d46db8bef041a07dc0f78c2d212e47fc38e931131ce36145da8fff1f4a4cc45fb95b1267e302cc7097692d7a64dc9a196751a124ec4a3b9693329e58a49ab90a3264a470c6d797b91b2a041cac88e69020e4daa734ce691cce5344b0d83031d25653e6d4994f21bd64469029911133610ac08390b7041a65e40fb811d03de065c0ca96d5349e3e14ba88831285e3f14180803734695d46cbc90b703ee0834d278f85010e265438e9911133610ac083811d03de065cb6a8447087e63d4bd294c9325a5b2c3c987912c9e55c4a1793c1006e4f540c0959b2ea20b9c1c48327332e07240da5a35b46a5e627c2c17d1f0950be4cd842b020e50bc0438447087e566cba882e720e2094c981832706064974a2793412745693e4ca89331336) (ReplayFast.packedGroup 6 0x3942ae0ce8521154abe79a92aeb597546cac29acb13214fa6bd99aaf1d89655e10a95bf03c95b7e4ca878d2dbd5a765f7991eab0347a49169aaf17425602addda9b1741412e4cb8993209656ec329899512663acaaddd5bb2d3a264ccab871d28864b22addd69d1326412c329869f2b764fa4825969d1326107cae053e993364fa4d79844d213a26641ab8423082626549fb84e90fe26b14d438ef7306d5706add86532b826c2ab4ec99320962644904969d13362534d91899320962644b4e899b2412655cbea88d90e3a53343c092c8ad3b264c82586532d3a45b44ca569d9326412c4c8920932ae1c7434f8995303a4b2427487f124266b1449989990f025a74c1483512e0e20bcc2b504b9326113482593b7131e1aa4b6e898d28ce3e9c7e0995720964edc4c789932f6e266c82a96dd131a1134a338fa71e46546c4cc8357131e127c35488eb132a13a43f89ac5126666b4ad28f4f2a6244b478b93152c7e3dc494b9189080e45cab6eda9b13294ede82597b7133611344c994ff131a0b0421193b71db25b7486f812b06ae104c4ca93f72b6a13a43f89ac534c25cb286fd957199e47fc6168cbb16324ca4a7f898d2b262cb482593b7298e3e84d6390051ff64cfcbdb899b1dba3b6486f9b2d21e236542268db720aa520c7988ba11b0a2ecc755930932e648046a2994b198663ccbc4923127025f949a6969326a25ee46d798171b56366c6c4981535ca440a734d7af0a2239a29dbd9572f6e266c4c9904b276e498c09594ff131a43c421182c1096e23ac4ca981d09d21fc4d62893313326c7c1ec92810e3a0a441498f632b6a208cb8089251292251481895210ee641c473f97831e6e3ddc769983ea76f266ca7f898d058223ac22692212e963d8c38e95b51046179c2ef9a61276e138c2b097af0a1e461c95d86f7122e242447e8f4335d26734be253b78e3a12dc47593b72f5a44c4aa4918332853b4e4ca84e90fe26b1449999531e9e44b43a6982eaf6f412c22689932f6e264ccab904b29fe2634769961b262d5ede4c786a9132a13a43f89ac512666a6ccd695a5225a2634a338f171f4e3f04b1f97b72e71586e860871d2b6a5fc437a947ca62f4c5ca7f898d2c36264a98bc71d1a3e655c66791ff185a32ec58c932929fe2634ac98b2d20963b4ca638fa1358e40147fd933f365a264c6db9055348e2e844cc8d851806404c7fa90ab23e6638475a89951a122fbc5d9978931e64ec4862931730424d1c6a29349302a4d34b7c90e8b3672664cd993b29da71c7482594ff131a11344c9961b348e238cada89991e823b4c4ca93f731d25c0427487f1358a45ec28794191d913b5e76b967a9d3326343ff84b73026510cb3dcedf2cf5545e271898d1f3a522c33e88052a2d586e095844d132a13a43f89ac534c238d2876d0ed1ed94b264ca87f12835412e4c8844d28da412ad91c99b10466c8acbac99509d21fc4d6291230a513cc638e844d13365c14d37541fad66265427487f1358a24ccafd972ca3e711344ca84e90fe26b14d4d898f2b16669eb598e35a24641cad5cc77b2052450cd5c504b9322083422689930e3a412c71a844d1d3538d64c694ff28ce263c09c94ad1c6a22fccd388a5342e266ca6c8421020e53148f94e9b841a2654d4d9427131d412e38e8991089a2664b8297d6b03b2654274981ca1f72fbc87d510fb0fe65ca875c11d21d5520e38e9482b2af264c4ca87f132ae1a7c909910f32ae264c4ca904b132e3a6cb08899b06a210843298933358a484c34f87f109d26cec806941f0dba3cc4d1c85e3131a65d494a972d1d66448c77b91b30a4e1a2cae7908525913cc64c8811d1e61412e4c98995358a504c4cc510f931e127c887904aa5933c6c9644e9b858248244c89a390bc62634bb7899b2d324882825c98f093e68ac45f904b1ed9655e4cb9957131e26544c99a9b131a1134a338fa71d361aa43f8961b117e61044c88fe528353a6e4cb899332ae26544c79a9b131a083c27486a9335a0cf4d5984231d35655ecab8996b0af5694c1987b11249655ecab9857132a264c4999ac50fe213a474c83d902560a2cd8f92809d3353fc4c690c1089a13a474c96032c3e44cc4c885111d493a66a7f898d12666b14274900d2b4a1b7449987bb240a2644ada99a92e023a62752d5fb2b15655ec2b8995132e264cd6294ff131a4304d9ec9990dd2206445b9b3d32ad615e4cb8993132a615c4cc8933358a1fc42748ea507b204ac145948e9d4b53fc4c6899513266a6cd62985713321fc47529a77126613a48068f4f0dba113441194ff131a509c38e820d132256d4b2892212e02143c7a89a612fbd523ed8f9280b3c7113412b978134964262d3bc2c108466b144cd8e8b34ee0d44cf182572a625e04c4494c324ba692cb299551335d615ed6287f109d2615acabc7f11332250437488b7283a655ca479428b1ef41c4c7b561b889a264c4c79a9b131a586cd65cfa735953a4e3719014ac37264c4c79a9b066e0854d1f90849ccf2c64aab9939316259a65a18b412cd215bcc64536b981663f2734d7011f3e461a8ecc98f23b25612a8dd51b131d5d2e38e974ab29f5a9c8da5585ab0a263a8dbdad522363dc2a12d6711b0565de5d9931ca51b4a344c8581d932a6b14c0e59578fe2206c40e8f6d356f5e14d5b528d82fe013c946505f8596)))) (q (q (ReplayFast.packedGroup 6 0x2ed44c89a8f163242acb14935721464c948e18daf334a3624c0a910318064fec4c68b2d2b263b12c82cd952bd65ee46d38da926ce0ee443d8d89352e60548818c033209645665d8ccf16324ca44c88bb51f726b1cad898e12f122fdca2c90051ff647fc99f871d13366834083960123d1680e4c789952ae322fc24f871d08a25dd43f895710cae6612b00d31d23da2e8445f814b2a8a5802d36c9951e9a265cc20843f088e6a3c4c8920523aa263cd368c2d16322fbc5d0820d023a07bcb5998c32b2611446db97752fa6351427487f120e6300c24d849521222cb485c977512661fc427498332ade66d4d439a03322a5f24b8f50919b0a4ca44c88bb51f726b1cad8931d28b262c477191e9197640147fd96b719864a8491897e52cea3b14b248ff91a124242d36c991041a6b5c08e832f020e3c84215944d20fa3f14cf29a6cb41b266c6cb90ab2bd561068fa898f117e127c3548991132e1c74c2091f5131e6a6c4ca5841931a5cbc1998139026a04c4aa5973930823f14d06996f21f947d64c8820d284d410e4cd8d9721564d44821526792625b5c32a9266afa764ec4cb97d32eea11448fa871d348d47d64cb97d308a222dcbba8f4d1322561410681ef2d664354a4194d9133655fc21581072b42686c8fa93951ede263c8f58597359d531ec1994c6afa75f4c3f88994a60b177c98257d3afa6507cac59975131a546c38e812b1e9a238cb329a611d0a42b432a86572d4942b638e88b71ec6263425b8931215a4fd4d12896b100a545cb2f57d3b2ea562ca8d88e31a8a36dc8ed90b321aa3d445d08c2d19762c649948ffd358e40147fd898d2b262cb4800920131c25adcbc79a8f12d656d438e8f63096e546c7a688e3126259c4ba19a611d0a2ecc5f7958119864a8491897e518065f4c9f4964927025a4c7cc93f52e02243436f93af296a3fa46cb87692072440cc0a9908a7eb22dc8569a2509c64fd47ce883722c63fa2856c595215a465aac5c9912b0a5d0aa0fd5852e8569fed3f964caeb70a34143832f04ae5d6c7d456a59262265427496a4a98f2654ce59412ad4b5a944ca4f4d93322064825558582720474ac258c7ae32631a7d0cfa1316230b4756997321f62e7ac81c99b04ae0fec94150fba8b243eab9bd73720f159964cb832f051641e4b9bd6cb2825431e2ef907eb2eb5e8cb978fa72b09597610697cca4932664924858f2b456aded5b95a2a09726644988995282613a43f892490f26163cbc296a5a5d65a92d47da8f12e2412a77bc995259213a43f88ef6b243222cc9059f9877221eccfc4e9391b25eb2d47d04b13266a3c4cb8911121e23e4749965d2f462634095890f2e0e6984cba4e939d26263ad47da8f2096244447c8993218e412c4cb896b351e242c488890f11f259744c997a3131a5cdcb3289dd320604744c895b502523d444ca900d2b961b74a3e8f752ca659e4211988911c63d34ab65665b51e3b6476e89932096597447c89111216265cbd1898d2e6e5994ac98b2d1a8a36dcd968903121e30b465d8b1926522654684981d201a5c1c27487f13536361436e95a517423ff48009ac72402401499c98e12d6e4314a63941f2b15531e4c88bb3298e56d4cb9947d1986430497192a11a3e5f9460180912cea3b14a3c9381302e0b04211832f239a0b84d3b907111b64ac2c0bd1032d26333cc0a962923fe3624cc594f3302e36ac5f795f326f1431e4c786a9093e164445f90c7232d4ac62d292b0ae6f3b7476c89990b2a22dcb9b99b2b51f265cd47898f1326412c488890f11f23a4e354899509d21fc4d4d99ad2c6e15d4b9c5a8fb51e412c488890f11f259744c98e9307b204acd658995201a1b8c3f884e92e0e450c890966d260e5412d65d3e113193a4e4cc981d13256a3e825890b1326265cd478e93131e1aa424f88bf3596519c7d3914b21664f7cab69a171322266ca6c820d23e6108408391f7131a638ca629884a8cf264c8258e93131e5974a33898d35362652d65c9992d866b2cc184e939326412c4879a8f2cba5e8c4c68e9311f225acb1ec11d13223d447b18995259213a43f8849b0956569483994270d4e084cb1e92ca9d27412cb2e97a3131a264c7499a8f121e3a144c692c92e0e56b2749d74313216a3ed47904b132e0b04211896b1206242c488890f11f259744c997a3131a3a4cd1f89972f4626341608423065e265480684e90fe21b8cd4d86dd34ee678cc2b8e9b1ea204a4092899111b6688cc17907921ba0a1cbb25857a01a265436e87f12f462634ba189912e0e448497e96c511b6615ad1fda3f023a3d444c888e31e9a55b2d1fd7a3131a5d0c4c888e3132a4034b8387f10dba448497e98572d893a4e825890b13323a4c08e8f5123b62642749c9931332412cb2e890b1d26412cb2e97429d2726448ed85df34c23a4ad47c995131e412c4cb965d13266a6c4c69739351e083cd1f4f4d91621c747b18995201a13a43f89a230e7a56948399521304a597c3538f4d1c8d615e7f59a238e661d348584e93a09659744cb97a3131a12dc38e88b70582244448788f913263a4c27185612f5e461c74286df296a4b14d11876529153a4e38e88b7132e689481487f92a424aa2b61c98f13325b0c36f91d8a03f13a480f8e92a243265480684e90fe21b8c8905707932a1fc42748a2534c2448c2934e5189c6) (q (ReplayFast.packedGroup 6 0x59cc68996491d8a475cc3f990d17de61027dfc98d041e266c1fd811d00ae3efc0839b0932c2659aaecda0310463b0c7a68e8b2bb2208c4cd899731aa5b94da155d9a166263ab72c99512661fc4274832f1046266c416882f106256d48c38fb52e02568ca9b96e51eea5694a98809134966224c299a632ca65544aec4ec39322680c411899b1d8658f44c7973d27f62632b1ec991041a3b0c7a69a8f3406208c4cd90ab185a32ec58c9329176a3ee4d6390051ff658f466791ff267e351408e945903de2fbcad88bf731c25e24c9b91f51976333cbc4882d105e208c52e8819185a2c6486091872e7a3ed45d093d1263a225c8f48db7198663ccb3091c71a2657ec68551f5931a4fec4cd4ec39322680c411899b1d864fec4c64ec39d866a3cd01882313223d3440c8d8514ba30b465d8b1926522ed47dc9ac7200a3fecb1e8ccf23fe4cfc6a2899723ea51642288bef1b6e56c45fb98e12f1268348f4931d17426a6c4ca4ec3931e6a6c4ca4f459e8a6092afdc4e92bf558f64c89a03104620c491b5a03932e680cb1e977508a2238c90f85df0bca3b0a9b5cc0316323ff4596978f20024daa7e6c99708a25dd4471921f0bbe179476151c1a002302a761c99509d21fc4c19979aa5533ad4a385015ab6a430427487f112661e34b6b975720765c04d3486dd0f6a405276ad5b509d21fc4c198ed188a25dd4bcd8ed11daa238cc734e8d827e265c4c6820f2e7265e419993d32a0e3a349548fd51d864702b1ed63d34061c747e6944320d23f34b1e871d34065e8c4c6961b1d3141a64c786a929764b227e6c9971f9a41a4bad898f35362652834c98d2e5e0ccc1e99068aeb75d6c7e69a0328da3aac25b9ada9d5758f458c8f4d1f9a51b4aab97a31d562ecc8f68b2d34065f4c6a29a8f23455d6ebd1898cb5b726543f884e92b6a04ac7429a6122fe41ccad19122a347365c8ff8ccf19762c649949557358e40149009339267e30b4c709789326e2eccac98d1f1b0a26546849a9b26da300c5d09347181659d4c7e8cc331e64e0468996931a4e5ee4821981521a6440c6988d3330be468c7624fcdb40642cc4c78fcd2c7a47fc6678c2d19762c649949a03351e42cc5d08ffd358e40147fd933f2b26263cd6d97a3165a400490098e12f1264dc6db97d31a8a3d34bad8bb3267a300ccfc4fcdaf46263299ecba12002263ccb99aaf267a5da2d6dcc2d163258f4d019a8f21662e844c797a3165a5e3c7a690ab2fa63514bad8b19265242cc5d08ffd358e564c800920131c234249b691ff199e32ec8028ffb267e5e24c9b898f1b6e347c6c28bb31806302cc7e8cc331e64e0468996931a4e4c34d6d8fcd22055d6e08e9742ac7b58f44c7849f0d525d6cd0188bf29765504964563db51e5d6cbd1963d34055bde46d903f2ded58f64c695b52182265427487f112661e34c1996d72b6e505c48e95a512d63b543d887b928fa506c8a1963d09563a14922575bb4063d34bad898f2d32238c38e9a48aeb76a3c7a69a032eb630b465d8b19265268acaab9ac7200a3fec4cb97a31d564804c7096b7176647b4596898d2fa6351468490c51806302cc7e99f91b6e04ac14589950fe213a4bd1898d2b52438cd309707224667c2cfcccbb19864a84bf2899535362e846848d951336564c6c28b191de2661c6d38da933f251e2badd8d504ae265c197975b02523ea414396baaeb726543f884e92f462634bad9a612b5238d2778ccbb2fca330c9508ef1322651e4ac98d1f19762c644ca8d09353663c45d094771f9b3e147625841a8f25ecc859991eb4570474ba1507dafca330c9508d1f1a8a4e048f88d271a12344ad01c997340641f44cb9a0308a268ac38e9a8f2eea61044c897d31e9a047410681ef2d663f348ff8c2d19762c649948991176a3ee4d6390051ff6333c99f899717de56c4c709789326e2fdca2c811d08a21c746db97751a8a42ac083960123d263cc99d96b3132e265427487f10f1a4044c969073092a5c0299dd33b165e69ac4c88bef28b2114438e977527b63d8c6168cbb1632344c68a8d0b12661e34ab897bb18062e844a5894731b64a12d35d1c734d61bec46c992f0f7e65127e6c99b129a69acba586fb11b269bc7e687970f32416c9448eeb256d41f64c79571132958065da8991163258028e3cd971b0a26549059672b457265cd018451351e5dd4c2089911e9a68acd019a8f30822644be98f4d023a08340f798c3132e5acc22897752b26471c6168cbb16324ca44c88bb51f726b1c8028ffb132e2fbcad898e12d6e0834a2c811d08a236dcbba8d85215668640838b2d23da41f47d091d30296330c5d092a124625754b248ff930f269ac3c68994b0f335146cb9878b457263cd1588bf212e63344cd97570862083408394bf31c6686c09c919ab43726444cd83fb34365d8c89a9998a38f266cd358797129a430438e8fcd36461ffc37d88d934de4a243bc905b0a226ae28e0c05d2382471ad01c991132e0834d01898f117e5ea4d01898f35362652bd4c98d2e5e5ea409c93df1336041c8f05a0393220834a135841932e6104d018c2d19762c649948991176a3ee4d6390051ff669b48ff8ccf267e08344cb984108a236dcd4797752fa636146a28f4d023a51640f78bef17ee56c4c709789326e64548ea8ba1263a47a466198f32fca4e04b3a9693320a) (ReplayFast.packedGroup 6 0x3b0c4c98995247248ec6018991032e06540cc899729a635146168cbb16324ca45da8fb9358e40147fd8bef2b626384b5b8bf71b6e5164c88898d165a47b4ac99a9b23d22e846618ec5254248c4a3c97e532fe264c4cb832f2e6d65fe6849986a477279cd6b819513223dd491d842b04ae265ccd5997f10620d4c8255ab78fe21e4cd5b52399d8606540cb9239329e265c4c883f3023a1144b459414b29f265c4cc899308a2599296ecb191ffa5e3c96e500796324c74803994f174165765d08b2f16322eccc8f995d321d5a2e02a968b1c8a438a7bac9e7289a5342be8cb19131a2cb4ac99312b68b2ed44c8898d2b266d12d79c05330756a3ebba84510e3a691aa80d4592a014d4e6cd8db1264e6ccc99291cb1b564ddc7969375224a2652761cec313264d4c4cb9a8f24122644d1c898d066625c4d79899b0bc6194c047842b2fa24fcca8990b311c62664ae48fb5131e414cc6a820f2e7259f4b8593f928963dd426e95c335ba26547388f97258204a47218933240e5c32d47c993351e3b0c909c65312e2265449984e924266ca43c696d72b4a3ed4ae487b9285559c6b4990391f3259c46c19948a6a73b0c4b893529f075b2c7c187e125b54d4e9a993c31d866a3c9eb89931d8e265c1998edb2a26194c4ca9a511e5666044159157336a6704a6dc333041e65e4c4694dab5bb6b74d6a92269d8f2534d948994a6a73b0c9a993c327ae6a3c4c9899b1d8e265c4ca84e912661fc404783332a26194c34f88e32cfa1c74a259109350e3acc33f90290ee641c48ba95e320f65b2c28a932e9d8f3b0c9a993c3351e264c471871d0ca626543f8893309d26ca43c68eb31d8e58943d895bc9db73b0c9e19513351e3b6c4c98653132e482483f8ea9325257f44cc951334f669fa83fc99b27f64f5ac94c6530d3e263c24f85cb207e64a483f882920566544ae784dd125a24a4abb85290fda67cad3dd2090ca63dd47da96d7126626529e1c99127863b0cd3d8ec312e26a3c761899313224824978899b26a65f54b79894d1046683ab79c99b0df6253434f871d10462364b79905b256e22b2978c99708a26a3c76193c3132e264476d899925e20d3c9eb899331b22644904821b020e667c9b38994a787263c76193c330e6266a9e1c99127f64f5e4c98ec3131a68e4761897127ae4d4c4c6899113263b0c9049a8f27861c84cdc865313220834090920921823a0cb798fb52dae24cc4ca59b993365f5446c99b8a787264476d89931d864d4c4cc899708a248249b1899b2faa1bec46c8ecaa7af4d4c4c68edb13263b0cd479add133225c4329869f132208349eb898f2786127c90487ff21825b444c892090ba641fc985899b07da5cd2b68d6d11e3e68dc4c788bf2afa1c748665a37b0e6266a866d0cd346e41129a9cedb2d322662b7dcc031816652cd5796fa9db73b6c7618993241242744c8519da33a53f47f659499b12662cca494c922524d5c6cb93529db73b0cd479a7d13253fce6018b1917423ff45fb8c0b131e5da4c7e8ff31fea3b6ccc653678f1a25c4b514ec39d86264a81cd6931f32642481c9775329160ee4cb832f307546d6cec925cb2bb2cbc4c68e3d32b959a658c9668acab26341079654abd732ec6678b1926523ff4d63931d31624804c70978923fe40147fd933f23d2330cc7995eb2702369c6d4969310f621f4bdc91b526ce5754ae98d88ae6b264421581072e6a638cd60501f8fe2407a761cec33406265c417882d2bb251bcaec91ff199e3d34d479a031046266c8558d971032361452e8ec31a8a265c6168cbb16324ca48a799a9131a2cbcbd19057174257fcd6390051ff64cfc733914f34063b0ccd4898d10464fec4cd4e6797664c74733920131c25e24c9b8995131a5e8c2288db723fe333c6168cbb2416300c60598fd1986335c68498c6a8df263c82b90b328de263c35494bb117e127c38e88e3230e3944d5c8f4528b551be4c6820f2e5e51bc74681eaa29f3b0c4cb914f1742415cbd1898d353626528a7da8f3406208c4cd8d1f2bb247fc6678f4d2156365c40c8d8514ba3b0c6a28997185a32ec58c93291ffa6b1c8028ffb267e453cbd184511b6e63249fd899ab1932ecc98e98c9132e453c199808f041e680c411899b08563d34c6a882d105e3b0cada91871f6a5c047ba84dd2b8604a40f796b32f5e14e49768994b1932cbccbc8e6724026384bc49937341a2654c6493432cea4d449ab90a3264a470c6d797b92d2651dc684936cb1932c646988d332912629c3f398c9221d453eaec91ff199e30b465d8b1926523ff4d6390051ff64cfc7a69a8f3406208c4cd8ec31b2e20646c28a5d1a8a2634596978f25ba56d49008fb531c23dd4bc4914f215635144cb8c2d28b243ecd3f8ead34cd453e8a791a31b6d453e8ff8ccf19762c649948ffd358e40147fd933f2f1e4b7490098e12f122634ac9936b3419576676195d9229e265cd018ec32bb266a44c683371f7e1aa424f85cf117e39f44ca84e90fe21e348d9973a9f7f3d344cb9a0310626a3c4118ec32bb266a47df898d1336668c5978d97103229746a28c2d174257fca0b514f931e1aa42e794bb229e4b22b34d5812cd247a2a0bccbb16324ca4d6390051ff62ecc98e8e6724026384b5b8db7215636144ca8d0909d21fc490589330f1a4314a0b904d1806613475a8cc331e2))) (q (ReplayFast.packedGroup 6 0x1fc48969aa92b961ba4719983d13320d3c9e6543b933665444a4888b206250ecceecfc7224542867618995132e558c8508ec3032a065c9c389e70256264c49984e90fe26a6cada99dd32a652b47e584b711c61c744c98ec303363cbc83984a109365eb42b08e6913320f64b86815f02ba0f54947922ab3bb06540cb93872fde279c49984e90fe2066c4cd99dd21ee53444cc952524925434ce7969aa143263491795e529a1558e4c98995126613a43f88ec32ac6263c24f86a9335a263c0cd871d117e53c48505563932204744ca95630f1a3f2c4c9893309d23b0c0cd89971ec61c74a51894b128e279c8189a290f1a3b0c0cd89931266528c4a6899b1f963d8c4a584e9128e40c438e87ff0f8e5462d14c7c30f8e68a4c9755639326265449984e90fe23b0c0cd9563131e127c35494311f6243bc814871d2879558eab1899128b204747e591ff199e30b465d8b1926522ed47dc9ac7200a3fec99f8ec317de56c4c709789326e2fdc0cb819513ce264c4ca893309d21fc40cd89971ec61c746a294f31b6e3fe4a6790e3295a07e479792c5290626646c2900713263f2c4ca87f12ac63d8ca7989331d86066c27489e7132252b496294831e5e36dc6a2945923fe333c6168cbb16324ca45da8fb9358e40147fd933f17de56c4c709789326e2fdc68f9a9b20e62e8424d931d224a47a49a18cc331e64e04b308e611a4e34246895007965e48bc741900729a23f146ca91e9363a3a44bbf96ff08525952a41d483291a25ac8b14ff9a9e636dc4ca89932ac635144c894591f9647fc6678c2d19762c649948bb51f726b1c8028ffb267e2fbcad898e12f1264dc5fb8d1f131a2cb48f69a9b23d263b466198f32fca440c7fc93811a2a6054b498d271f325e944c99a9b1742564c6a28fcb11b21c745f787f123fe333c65d8b19283a51449ee8c032be55e964cc8d8523e242ac68497a4a9e72654761819b1326558c4cb8197032a279c4c8893309d21fc49c394f31f8e52b4ca88f2f27566482a79cec3032a065c4c98995132e4e1cab18d45132251647e591ff199e30b465d8b1926522ed47dc9ac7200a3fec99f8bef2b626384bc4993717ee347c4c68b2d23da564cd4d91e9174263b466198f32fca440c9c098152d263e64a798cbb1f96333c6168b19265226445da8fb9358e3b0c5f795b131c25e24a2c8bf723da47a466198f3270247fc8028ffb267e64dcbf289951326558c6a296931f32265c4c69a9b31da440cc0a8ba12b262cb40ca8197270e236438e8d1f0fe244a4a0e93dd180657cc98d8d8b26a6662c6c18daf26c64cd2a79c9991b0a4d8c6c48d95331653cc6cd9355264e632c8018da71b524c941dc887b23966a5cb8a8c032be5558e6cb899b1322516408e8fcb23fe333c6168cbb16324ca45da8fb9358e40147fd933f1d862fbcad898e12f1264dc5fb8197032a279c4c9899512661fc44cb95630e3a26444cd8107085641049c390f72afa0fb472997ef13325494c4b817b283a3df4bf59038aac736dcab18fcb0e3a264c4ca91ff199e30b465d8b19265226445da8fb9358e40147fd933f17de56c4c709789326e2fdc3f890a7283a52345d0877b263a58c46a291e9198663ccbf293812b12605488197b3180662a2ab1c9991b0a42ac7419a9b1742351498e91e92efd3a0e4c6922f0666023cd545589ad263e64ac450399ede09349415589ab12509481c561b91c61c74b0d9464ac9b1c747b1812b131a1ffcb268e831322238cab187712c3650d4ade877b22c6450c27184f1254e491435c90a4b2bb2cbcc8f8bb31742263c58c995d30fe4fa2730d6931cc22662c76c98f132251645da898d2b262cb45d08c2d16322fbcaea53539b16662ca64937926a636c46cb912931954cd699a98cb9fde632a7e5c9971f9663b44c7849f132a264cd4d8ec303aa077422888bf212e266c82b898d13226b4c38e8fc89f9763b44c98995131e6a6c7618197032a279c7e594d12c72265ac76cec3289263b44c9921323a963b64c991d51d86265c0f081d724122644d1c8195032e3f2ca69983aa3ab3b0c4ca8993033224cc27487f1033647543c694a30f764a728eacec3032e06540cd8995132e534c4f3832f23aa208cc768ec3032e06544c98995132e534c4f384e90fe23b54c888ec31326265491c8197032a265ca698ed52b6a279c49984e90fe256a4c1d950d2e5963b64c6808f27f23f2cd7994d12eea63b28eacec3132e279c0ca899b23aa3b0c0cb8195132626544cb94d313ce13a43f88ed5322230b458c93291d862fbc9a78993132a48e40cc8197032a265ca69904b240a555cad898e11a1232ecb898ffb2d6e43144cd8bb335362e8498e8bf71806302cc7e97e5198641ac7458db72156365c6a28d1f367a3614c898ef128ee2cb4c53923b329947564c68fcb3299644624d90732a1a60ea76acec31326265491c8195132e412cb728ed4a47704a4aa85b3d865e5cda825c9991032412a7bad6532aa14dfe68f937ea47326544c98ec3033626440cc893324721e34a518431129a266c7ba9a1907f6041c128898d258e43041a99b3ca4733b0c4f39ad717de06640cb8195247236dc4c8811d185a26544c9819b163248ec4cd8823132e35141978c0332225dd48ea956f325a630ccda8ba12d96564ca419091165a015c04799c11c6e033cae89a64b223) (q (ReplayFast.packedGroup 6 0x4ca44c88bb51f726b1c5d0931d31624804c708d1f165a63b4cb98cc52bde5af49c08d13312659c2cbbc99113363b0c12b83fb32ee066c51d86550cae5e14902842b020e083491b899931c606cc941944d10625614d60808d2d864a341d896a1354a4ae4beb874b0ea21b7c32e865f1e0614a2cbbc99b32ee26444cd8ec32a8660acb325543933248744cb5977b2ee1c744c88ec3126222dcbe588192b0a5cc43b593a72d9626543f884e93532265ca2b960b131e550ccf284a1092a0bdc9ca99c9249165de4cc920513213b0e761819932ee264c9098fcaaa271c743bf88cf29993f2ecbb8993241226447e5898f0b96127cceb95130d3e3b0c0cd8997132a1fc427489333536670cadb898d207e162c199808f133646ac7e892bd306e3e0c7994fcb9f9606647614fcbb2ee264c34f8ec303363f2c4ca84e912663cba7e5cfcb132665dc90489910bc625c4471909d1332414c4cb899332ee48244c89a39131a023c7618197032a42744cc88e30bc61c740f081d703be074c0cd83332e72541cd548e431c9641bcd56868b236e3e043bd96a72ebe39648388e7334b93f2e4cd899732ee264c904899135ea68e44c6808f1d86065c0ca85e31f961c740f081d703360cccb9c9387289641bcd56868b35ba446c7495aad92e21a7c34a90792b926ab2cbbcec3033265daa80c991176a5402cbbcfcb1d8665dcab197751326066c4cb871d1ec607544ca87f109d224cc3c690112dae5a44a51894b128e40c4d1489931ec63f2c86091871f6a12547de9a52b45368a447194cd226e541ad14cfcb132e68a44c859fbaa0e1efccfd5977aac65dd476181d5185a3f2c8ff8ccf1326066c65d8b1926522654274893317de4d3cb898ffb267e65dcca999512d961e4cc1589971a8a36dc84b98ff2bb63d8c38e956f11b24c444c78ba11ffe36144a2894913222ed4ad88bf72062516498e98e123d25e24c9b98212fca4d3474184311f9645cc4288b2d2bd53a0ec128773226e541acbbcfcb23fe333c6168cbb16324ca47618bef2e263fec99f934f032e06544ca95632eea264c0cd899b32ee36dc4cb98ff1a8a576c6c28e832166263c5d08ffd2b622fdcc709789341a59a4cbb8db71d86066c4c98fcb2ac626544cb98ff2eea3514aed8d8523fe333c6168cbb16324ca45f797131ff64cfc9a78195032e3a0c8598ba11ffa56c4c709789341a2fdc49984e90fe23f34ada882d105e461cad1912d2a6e300c3718c0b2ed559a659796689d07266c7e591ff199e32ec58c93292e263fec99f934f132626445da8e831f726a6cad88bf7131e2e84c709459263a5e248f49a0cabb73d8c49984e90fe25dd4aed90d5291a6adc46f9163258565deab18451132d63fe4cc86e92bb622dc40c98ff249159a6b348e8332ed57ae6ca95eaaac73f2c4c98ec30336265427489332ac65e743c689e7132e3d8c38e88e32946252c4a39031299a44dc25b9506af3b264c4ca893309d21fc4761819b0e3a5e747e58ec30336264c4ca89972ac630b48ff8ccf19762c64994943b1b6e42cc5d08ffd358e40147fd933f204a263459789e7032a065c5f78f512b6226646c298e12f1264dc6a28c031fe6330cc7997e5330e351465d8fcb199e2c649948ba11ffa6b1cad898e12f12330cc7993812d2659848ff90051ff64cfcc9b8d1f132642ac741995d22063454684959ab30f3424cc3579d931e1aa4cd696a729e25e72812cfcb23fe333c6168cbb16324ca4ab1943b21662e847fe9ac7200a3fec99f8db713263b0c0cd8995132e13a43f88d4513ce06540cb8bef2b622fdcc709789326e3d444cc8d85204a300cac08c0b27ba0ccc0478fcb32a656d425b88e30e3a264c49984e90fe23b0c0cd9aa92a1a3cbc962907309365eb48bd93b90cfe3fac2a285472b2252129eecd9527ba52b45d9931d31fa63cc83e53dd9f96654c8ff8ccf19762c6499490b317423ff4d6390051ff64cfcad898e12f1264dc6a295b5096e36dc471871d13263d8c49984e90fe23b0c0cd8f2f258a41cc24d93dd2f5a5da48bd867527723c6433e977f31d2151cba3896b2532269aac0cd8513323f2c8ff8ccf19762c649948ffd358e40147fd933f2b626384bc499372b26347c4c98b2d2b02330cc7997e527025a4c98991f12b263f2c471871d13262c64bd993e9182e3064d9693dd176619fc3c094ad25f140967e591ff199e30b465d8b1926523ff4d6390051ff64cfc7618bef2b626384bc49937032e06544f38d452b26347cab18993132a24cc27487f10336266c6cb90ab2efe56040478333355254347979073093644949a1991328ee34249b6558196323ff45fb8b2d2f1e56027a8c71d1ec61fc4d23948d1032476c4b58f5122c640940f451f1a206345469391f121563424986543b8e3a264c7b18ec3033626544cb893309d204ac0ca8197270e50ec76181950336264c4ca8997032e4e1c850812b2ac63f2c471871d1ec624cc27487f1096e56d487196b31e5e4b14839849b33ba468cca997ad22f64ee433e8feb206e1b042a190310ee1468e761819b132626544cb84e90256438cb598933258a3cbc0ca8197270e3f2c8508bb316326a6c5d0931d1a8a555c5f78bf72ac62cb48d184b71ec61fc4a46973730b2458c9818f0b0d82422a8d1d1a3133150ee4c68fc721c6528cb5992c51ebe50ec199808f270e) (ReplayFast.packedGroup 6 0x2064d1c88e3132e11447d994131d5a265440c940b0cae1e447f588e3121a61727d9c98f0d52165c45c85cf35324ba48de942d1f6618a49d386550cae5c0489c958d0dc24f2c82792a32cd625944b59222a74f18a4d4c8597126613a49d38fd1294625944b59b111ebe4022aaec98d1d0a5ed68f393032fcd502e0958ec307b63ab44ca898d132e0a042289a39126613a4a05812b13363ab44ca97b5131a265c22888e3347212dc2748ec32d961e4c3c88feb2aba3ff4b508363032e66ec8f39a611d0a4c0cd43986f2916610a7fecd092f6a333c756899b132a2c649949a9917423ff480992dd2f1e5bec4c69593347230b49b595791a3e409cc4396bd1e024d1c3c987911fd65b2c0958ec307b6300c4cb828108a235144718819126613a4596952707aa2eccc1e95cb17de616c9f48cc5279e4e04b498f992c12467cb768d832a725e0c445889b2fd2496cad191871eaa69c4c4a9a97224a60b4792937326ea4d4ab04c9951d860f6c4c697b5132e1144095828107aa60f4ae5899b2a4e13a47569a392aba1e443c996cb096e24cca689609113661ac8f38e85260645aca9556099d5a265447187930f223fac40c985ca81761ac871975d1e9e5acc3709109350e61bc983940b230e59b2bc1c9950f263ab43c88feb11c62064c2e555d825611447b995a321c65acc7cd57b5931a2654756899b1d1624cc40c97b5347210ac761827b04ae24cc274812b132e1144197955d06ca0d8cbc1986b2b52438c7b9975d1e9e5acc370970130de5824d439187281614b2bdac98f0d52165c45c85cf353269e4bda8fb32aca561cacf8f710c4a18a4b8091991e22528c9c68f5f0fd61fd47b289a6aabb09ecaae54fd91c6435271ecc0318163ad4bb489931c7a53f4c864e419c8246ba87dd459185a43ead4ed4d135396b26313849935913ab675689912412264a756cead1325452666791489d5b26444cd8ec31d5a26644cb919f32ee6d24761899b13223ab44cc899732ee467c4ca833335365612da4c98f2fee6b32cbbc99113363b0c756899932ee5dd44cb921d1b6e35148558d85185a2c649948bb51f726b1c8028d97131a2cb48f6959336924804c708fbb24622634d4d8994a463263cc7694591f425ae466292a12462531c4c88ead240a2662a63cccf1c7d3e864c88bb51f413ab6cbb97751322266c76189970856041c1068ead03660234a63919f3625531e4ca84e932ee297449894c71d5a264410699772eea509aa63c98f0d52165c45c955f0cce5c04ab0c5db2ac13ab64c8820d132a13a4cbb89972eea266c761819b032e06549399695131e640c7568d83216e3dcca86986b298d3ab6cbb8d451a1230b44c88b1926522ed47dc8e3b31c2409c0cd89952d2a263ca2c8ba1263a300c5f78bf718163ab4b5c90c51a3e265c1068195023a6b449d893472cea333cb5e8ec324e65dd46cb98ed198a4f3c9c08d132d26349cbdc956b299248a46db5903932e5fdcc6f5ad19322266c083842b04ae6b44c8195b9335555ae71f8f2d198a57bc9c08e3f2b12369c6d490d32ad65832914c991023a35144cb899b1d865a5c8438313062e48a44c8899b07da347c6898d271b2e45dc6d7932736664c948e58dab1b36362486998bb34ad48a610b9228a37b08344cd8107085613a449886a90b2e4ba48de81b30cce0234b808f79362546f60cd91bcab0b622cd6653a790326a649d359779322266ccbb819b1476195432b93fb131a56144cd819b13224fec4c6820d020e10acc71965d0cae1c7445f96c72a8a552cabf97632af656840a596c2ab0b263c08e957b2d6626543f884e925d641cacbbd9770e3a333c6168b19265226445da8fb9358e401468f8d9713363b0cac289991b0a42ac6848997243a36dcd59898f174251641ef931d31624804c708fbb310e4314cb9833321d63514767973110624474c3093432cea4d449ab90a3264a470c6d797b92d2651dc87d93b0ae6326544cb8d9732ee333cac28d851336266485589911d8648746db871d356634246168b1926522ed47dc9ac7200a263ca2c8ba1263a62c490098e11f76621c862997306660f7c08e893309d2246cb9896cb25ee10fc22396470e3a26444cd8ec3131e5fdc199811d233e265482891b929b255143a491792bc541464ca893309d21fc476197870ea241ccb5994d120a1591eb238e81327e5c3287dd0fb1d5965ce6168b19265226445da8fb9358e263ca2c8ba1263a62c490098e1131a2cb4c76959332e63514b5e8cc52bde4dfad59c99b1d8626644ca8997126613a43f886a9117e66b4d4d898d06660854d59998510623b3c7c991352fea0a7c14b92ab2d9653ec88c82d52c6e15d4a0059859266661497b891a9f2726340258f929d9f26543f88ec3053a0a54a9896cb25555616cbb871d199e3d8c6168b19265226445da8fb9358e401468f8d9713363b0c49888b71032561449093a72a8a5cc4b6589951a121fc42748ecf132e6a643c98d452c1647645d08f5d28b24c74c58920131c23eecc4390c5312e48746db97cb27b6237cc6d91b9131a54ccc4984e923fa1a9c7345893a686624ac4bd1d9132a1fc4274960b0dd22644ac28819116e24c438e97e9294e625c9758f5728ae60bc814898d1efa554c96c98eaa37326444cd97f7066608548dc97672376459cc7593c101164452c49cc2d1632))))) (q (q (q (ReplayFast.packedGroup 6 0x42dc16191cd2b494e36756898d271a66a49c689951d5a40544c6538dad0e26649028990ad0f265475696870f1a4e34ab091932e0155864c786a92ac15a1e75689950f1a266cb48938d10325a1c0cd865734ae3ab44ca878d12663b0c40c938d0cae66849219aef24cd490e7618ead132a1e34499938d10326684b4389471296195c0cd96912485695e89c9a5735de4e0c9fd8990b4af195c8c98f6d2272251c4a58819131a461c2599a57131a1ffc3c689331032612c0cd820d020e0474989957b03664facb598091248e6c542b295332b5e599ad2bc99130725d34bf886b92b5e1f14d8a5243931a20643ff919322724e0cba6918708a204ac45788b52a663a1492159a184f2266cc25819b1322083408383fb023a66849209ad731c6695cabd97631d12403c0c08149028e3a841258ebd2d920a8a9c1d3832c9d589e4c881072c4d43b686090eca8173ed488387492f25452e199988b359b467cd66554d932255348a588a524f6237c8855313823a1144ba15a9da33e0834d4e4ead932e3ab4989898f281642ca989d3131d86266cb098999281664e44b88c2d2eea10ac601919f132a264c49984e9215636146db8d1f1b2e2c64994833330ea023c97b99b12f46083c5d9955717de04a4bfd82831cae066ca868d091c76409c5fb95a51e5e6a1cc708c0b222a445cc43991b2c1a4314bb4934327624e62989cead28163b0c4cd9613133264e44b88c2d1a8a5dd4601919f132a264c49984e9215636146db8d9716324ca44c68b2d2b265714809902717de6384b6c8ba126d64c4cb5c8f21327225c44c68993132a5dd47619123281664e44b88c2d16324ca4596898d2b26571480998e11d5a266cbba961313263b0c4cc919f17de409c6a28c0307be265449984e9215636146db8d972d96243471f87932d96266c215825704f20cbcad482e1011a42dc7b98fb51da138fe8f38ccf310e0c9c1988eb317424dac98991492d7a38fc9f497b31766444c08e820d295a199c87199bb03f23dcc01d96e72e4e568a891c4e904f25dbcc3596b3224641ca790cccf22925af471f93e91766047479099bb2f4e5d0ab6cc8e3126613a42e786a92e8a5b640cd8657284e44e4a349494adb35b6488490b10bf21c84c3590729d674ba4ba295a2b2733ab4b098993327268e434f89950ca6178c4cd842b1d8624cc7598ec313363ab44c9993934722634047833328961a7c4ca86530bc610ac8a894e32d4658d4ae4918d0d2a1af494f9a869d674544a7196912d46572434a86bd1d664a547ed9a86a2a3263404783332d964bdc8a881e129b564e6761899b2c2626646168c032156264c6c2940b1b6e26547568d1f1b2e2c64994993930ea023c1078bb32aae2fbcba98e3b204e2fdcc708c0b329a333c8c08ead281642ca8c0d88717424c74c7e91491a8a34249d89347230259d468993512bde4d5c8519325238636bcbdc969328ee34c4699948930be1f84d7c594daff66532c9ccead28162654b09899332725a446168c03126613a44cd8999215636146db8d9716324ca44c68b2d2b2657146a29013204e63848de8ba12f1e4dacb5c8bef22024dfc75691bd2816584c4c9898d132a64e44cc832f0e3a53f47679155298620c49bd96e4a6ff333c8a496bd0fe256d49bf97b3182e3064d96867f2b6e143c890537f998a4f3c9bf51bd9d5a502c8595939932a1e44a058ead0f263facb658ec3133610ac47199390666023cb1796ff289641c438e88a50e921dcac9ccead2816238c4ca87910f262634ada98e8a9fb3b0c3a7900ca813124ca045613ac26265ab15c6250c5258aab09d6131d8653f4bba92f72826264aa7ed40b29fa3ab28b4c793318961d6107808f2ea610ac19993fb2fee61d2d47c333011e083cba999e6ac273ab44c696133472264ab09d613351e3ab2d4eda9d216d5716ae29556ac27264ca05898d132a3ab4b09940b131a26548b48d451d5a333c6018c2d2b262cb46db8d1f1b2e2c649948d09327234244ca84e9281626348b48d45199e300c6169593165a24bc6db8ead1b2e266c7618b19265246f410695c5023a2e845f790272f1e4dacb8e95592d724ec4b5e91492ad6360c8cf8f21284e5e9ccdd59399766555cc9c91ed1c76409c71e96fb2d724ec4b5e9149268e2fbcb4a955917424fa466295ef2702344cac48d2731a23c92b09d695131d5e9e0cd803b1c5e0574ce4556b9a3e4d1cab58d132bde5ecc60b8c19365a5e9caad867f2c1a584cd00556b9a3e4d1c69399192ad65624c8997b321a63cb4bd3960ca2d32634a0589951d5a45a47618995065e09e44cd899309d2611cbb795a923ce61acb5996f4b08f26544c998471d5945a6b4a898eadeb0b0cbac90b70dc220dc7b997012de95a564c988e30b9e5a5497491692321611e4c6892f0dd21fc4c2384e9103224bc37488b72b6a5fa4743576f84f25dbc871562dac5a49a2bb7c129024a60ea9adc257065e3ea2a05c99728162654756899b26b63b0c140940b0666266cbb7808f041e4f4cba9994d00a6411c86c829b227d4d6e047842b06663b0c14084511f8e264c499986b09d24a7488a820f2ea6479cc6e93d326b65434a749a871e763cbcc1b911731ee50faa05c993132e26344ca940b132a3ecc4cc899b1d860a04228834f02565e3414e9086a8176a6c4c74fb3931a3ab425b89951266) (q (ReplayFast.packedGroup 6 0x45b2920c3f7042249027dcd3291f72555a993cdb1264d65ae6d8996aa39736c48e5582d9b5e4c9a9a1cdaf32d54d1e6c58d9aa6f336249bc52a1998a4a82c50cdb731414d5e6db9356a64736dc991581bb0364d1a862d0c5268d64dec9b93429f9f3f3c4cd536fa6de60b2cfdc7c133f5536ea6d898ca1ff43fca4853e585824f92821d04313316376c6e89969c6338c471758d5832a6352a1ac803286950c699b98869dfb4cc4c435851932a2504c2859c9931e6184c5d803f33914ab6b6492ac9df33be477e5b3982566ce2909cead2a7a3b0a756cead1325413e89c904e9d5b3ab49099430a1531ec43da90a8a863264c4cb943113364814800898f21364e34bba8ead1d86083c905865529d243b404795072ea63924c59520b932a3ab49c68a5d126613a43c6920b2e5150c64cd9205132250c40cd93faa8634e3452e89652002263c354909b1d5a265427489332e526a1ca1887f10e3a127c45f99ad21de658cc1496fd0ae2544c8335001a40a4e34bba8ead14ba5e8c0cd89950f1a13a4499972924171eecad252b587b60d8c95a520593264e344cd898d2eea3ab44ca9205131e351484d920b16324ca459695932b8a6b1c5d090012402401461698e1266e621c6678d9718065e3c9b59149232642ac90e8db71a124ec4cdd8bb3342a64ec7565a159b0a685468995ef2d3a4fa2cddc995240a266c9c69775131e5e3c761919307be24cc2748997023a0834cdd9a9d2e8652b401d928f0336057496a521da326426c4cd938d1d5a48144c7978f132e3b0c90e9a30a32726349c68ead132a29744cc91932fc1478e8f1906732e13b166678ec5303d5dde2748511230e5ddca568f9aaf1f266c4c6938d2eea3ab44ca9205131e351484d899724162c649948b2d2b265714d638ba1200248048028c2d31c24cdcc43978f199e3b0c4c898ed21f63314af791492d7a59849a28d091a26524cb498f992c9a48746db993b2ed95936756993b13315f864cc86e9116e5f84bf49186b4633b0c4c684b711c61ffc44e889b0502597cd18917104265932cddc27f050666ea902c98d13266a6c4ca50eda18244e48765ac98d526b2284dd38d2eea266c761909b1332264c4cb8279240a5ffcb65899509d224cc85b938d2eea3b0c4cd909b132e09e490289951d5a264c49991412ffe5b2c27495a50ff23d3ca98896b12ca1aa4ba29a190b9e58ac7e096251e9e0cdc10789991d865e8cbfd99b107be066c7bc8e95286258dcbfa92a51ef61264c149135253660bcb555a19a71a5dd4761899b132e09e490289951d5a264c49997ff2d9613a4ad287cf0f96083c4b5896513226864d9f83fb00ae041c7d3927b2216494285bd0b7131d48169029923131e426c4c98995126613a4756878d131a3b0c9c6899b1332265c13c8a5d2eea0cbcbb7919f20f22774ad282c30f661eec3de925d2e5238c4717819b226e5702902d09b133248144c85923932a2634d4d8992a743265c13c8313274161be761820d295252b4a13819b29a261bcc91569ba95266eabf0c78d294e1fc4bf0969aa1373ab4c9d8992a71b265c9c689929f83263c35489330f1a1fc47e0909b29fa3f929c6c99512663ab43c6938d22962644a2d86572946252c4c785cf0d5224cc274878d1ec61fc445f910d2539516ea2d914b13224e344c785cf132a3ab4b6d820f0f1a5a444cd968713323b0c89c90ed348a3ab44ca878d2d224e344c7945b2296264489c90ed2db6083c49984511d1a44f42288ec31ee662ca746cfb52dae066ca748e8d352969168f28fb51ee6023cd22919f2a0e5ce4ba994d11ed63f54b3e952d00ba39c47f396aca1db5fc437a90eca2975b6c4ca8ead271a263c3c6969113365a1c4cc89331d8648748a5810721825cf4974962722725b5cc2596e31eda066ccaf94d91ef2407405f95bf2bf15b6e4ca8ead271a516c4c7878d2d22266cb43899912663b0c4c690c12e7a4ba489c96d730963db40cd86f52fe226441068107243a06ccb7194d91336041c16f96db2079516e4ca8ead271a266ca2d9accac4f173c860973d23c9516e107898f0d5224cc274878d1d863d8c3f888bf093e413480695a51e9e1cd43e587cf28b62644d9f9627020e015c09c954cb59b26549c6898f353626329c6d38d359a238c75689950f1a43ac8f6820f2d0e266449984e91ec61c74cd4940b0cae528c4a589471d5a40c4a6691372a0d502e3f888311d86502c228828102566cecbc6540b8e3a238ca055acda3da266cb4389991d862644bfb9acca1d747b44ca8ead0f1a5a444cd968712663b0cbab96d7318a612c0cd9aef227243ac808964ea1d7083c4cc83df1336264487581072fee4074c71912f24ba44d411d9119223a091c7b751eda71a2654756878d2d22263486087ff227247b48ae86f51fd64f447b651ed985a2c6499489951d5a2634ac98b2d2b8a409c9c6901331c2621c860878d2d2235143ff8ccf1806266cb43899921563614274920b1b2e3b0c4c88bb528b248748f68bef1f4236dc8a496bd27b620b47da973d230e12cc5d098ed198a4f3cb3096731a2a60b4d9687f12832407cd1753db932a3ab44c689912d0e26644cd8ec3243a04743c6969112665d5cb6b894b128e55ecb5990c1227213a47b1901127b6461cb46538d9d86266c756938d2d0e26543c68933133213a485bd7fb011e) (ReplayFast.packedGroup 6 0x236c4ca929d1e9e58ac9b8819524e65344d43963731166bcc80c5371841e06ccd2d972e9dbb44844c6953d1d855efebdf8edd26e15fce66797f2a05b263c4ca902d263e1fc44cb8ec322422634bfd8995126643b441188db09d209e419b96bb08aa5aa4047973931864fe489b97090f225b2c3c9962f2ca23facd6c90ed120e1954b8097c11e0a3b9429785750ade3dc42d292aeb5b36b6471b8eb0a63f40b44c79121131a265c98f9121131a26544cb902d126643b441188db08aa5aa41999979011e5ce410793df0f225b2c3c996511fd61ca489c9701260a406cab79ad913324c1cce099ef29b63dbc0e881dd1cf649ba9efd0ed132a208c4cb8455205a63149ef531fa63e263476192f7131a265449990ed11b613a476192ed253a083cbd1819b032a6544a518965128a5ac419998df011e5424c81944b2a1a6a1cc1b8ef91dfe406444c888928725d7c7ac8847109e3e1cb9f92149c6f38dca684eb188aa208c4c6956f35b26704a6d5709931a2654107808f32f20cdc49984e91d8654c494e97bb325a10c40cd9709311a3dbc12482f71d624a2ab5dd6bb3361406677f8ef921da236c96090191092213c79c943f0ede221c7ac94eea05b44844c6953d1d854b4e9698998add74d5c9a196eaa24344848768995132e40b422a87910f264c42890c997205a11544ca912121da208cc6293deb3a34cccb4990d3276a3cfc9ab90a3264a4d0ccb58da933a25442bdfcd09132a434cbdf9370a05b26543f88995224224cc87688db1d8640b436089491f1a4bb498196cb23cd40b64ca902d2eba1e443c995b528f95d7681691212eba3b844ca893321da236c2748ec31ec656d4a7e93df0ea21d04c19850f2a6a528c2b398fb128a6bfc87c56b1932e3b0c10798a52f460afc0cd94d12a1a3cba9b8cccf26e140b6816850f132e2654876882311b63b0cb5887912d963fac8f3871d2ada1d24a9056b1a05a143c9efd0ed10462654a7e99531fd64f7a816c9950fe240b476189972d6209e4ad456b1932a40b43c987911fd643b446d84b721da3b0ca9b871d2d625b14bd6502d932a1fc48165b39a8e23ab6c4c8d2721a654769da8f3f26ae400c84cd09926494f16a3b93512d264d5cbdc93c4a63f3b0cbd1927330d540b6bae8ec3132a13a44998f4f22861d44a9a55979d866354acb986ab08b3d3cc224e55a1a64d5cc8493c5a6864f12976c82312d625244915901932e43b4761851123ce4c0c1979900a1334d0ccb590ab1b2a5442890d121089a265a7e1d1a9142e3f0a890c99535364482a97d0ed2a5e1bcc3b798250e426cda890c98f2242626e0cc90ed1d86143c28889970582479c981832f313544864cb91211d8609e484c5121932a6b147619121132a12dcd6284e921da3b0c32b92ed201a1fc439a87410ea239548165121a242158480687f1263d44864ca90ed2b6a654ca3e9120a63f1d44a9a5161b52e4582c80d9011ed9626e25b88db23e6509c106989a9e2b43b478a8f712a5e4c7a720da972bce4582762cccf1d862c647628e412a39640689c9900a1db264c4cb90ed1d5a42ec8768ead3672263c4ca9213131a557cba292fb230d557e909898d3672263c97490ed1d5a266c7618281132a557cbbd90ed1d5a266c1b09b3511c6484c4c684b73672263c2e786a9132a24cc2749ac5341222e4b6697af2b4a4b947a99142aef726648cf92fb2e8a5deaaafd213131a263c97490ed1d5a266c1b08ec3050224cc2749ac53412557cae59a83210d557ebc689991172165c40c955f317d5deebbd95b2b673265c4c989951d5a6b144cd90ed1d860d84d9c983d2b964032876c993132e265449990ed303a3ab2876c9991b0a34248768d1f1632484c4c69593165a571499498a123b6178c6169027358e56c4c7085cf1742263c9b596b91d5a11340cc899b06a20b042f38ec32cc65c145d98c0317de5f449f492a12e324314d3091f3215626542748a370842365c25b91471a8a479cb3a832f26a2333cadd98991a4e4cccb4997b926864c8c6d5951121a65834d058f94a3b73ab48ed844d132d3fd67fa95c51d6a3fb461692091765476ec5091db2166263aa4dd49b2c6d476e909898d13363ab4c50899321da265c8ed8999132a6b1427481991e824fdc20b83510582238c25b9a3908423b0c9d091f32db2479ca13930306620c9c1068205223e513c7cb927f2a1e530c8ae95cb350645f28edd8a11032476a876c993314243b44ca89330bca177c2749213131a430474350ed932e3ab422690ed1d5a484c4c698a11326265cc9d899903321ffc25b8ec33472652c9d098a11326484cb0d898ca743266c1ef8351084249048f99427274208341029ae11f2e508c1d183a5289e3e3c95650eda42626344c789930d5262844ca893309d243b4761899704f2426475650eda1da19542c58666ab77300c909898d2b262cb458c989d2b764fa28f9c2130d76509aca5cedd1dad470699495c5358e56c46018ff523826abe7719aaf329564eec9d8992b143266c7568ec31322265cc508999132647cc904919f03320834226999d362547ce909898d132647cc34f8513132a45b477b51f393223ab44c98997242626340cc91f2b1433ab4c0e89929e1347fc7845145a272238c4c684b7228a597a991d3233142400aaeacdab23953abe75795d5198a47128b6c9930ca6))) (q (ReplayFast.packedGroup 6 0x2642a7fc44d29fe626c4c650bd932e0a0c85e52a9a5526262816c997205a26543c6893321da208c4a697bb1d86662413c94270d523b744c884e921022634b9283372ffe569484298670f9e417c90b92ed1ed2066cc9999571ef2600424994090a4e3bb49709110a0bf066482f5081932a6a6ca135989a84e265481689971dba26448768ec3104624cc3c6894d2f7666248408996b313662491790ed1046485c32a86572272066c3c68933129a1bec46c86a909d2486c3ff99c721fe3bd47b89b23041a4594be65989932e3b0ccc4953d13196626876894d0f1a24cc41186fb0d524304ce399890f1a43b437d894d338e1ffc860893310465eec46c9745333a44e4d91991ca84f3b744c8898f205a265c840c20d21da265441189330f1a2534bdd9081242e066ca1350818f1a24cc8768823129a5eec106811d210140164cb832f1d8609e41609078b187263ca2c8ba1185a2c645f79a04b58f263ca2c8ba1185a2fbcd02502d932a3b744c890ed104640b4d6398c3200a43b44cb8823089a24cc22a88d925d25b8c39397011d666542802cedd1322265c8768823205a6b1cc61832f1d8610fc2238455041a2654274898f023a6b5c80283df2f3642e404780572c66033c2b487f9131e0cbc4ca90ed1d862364ca9974b243e64d43a790731fa645bcb598f0324ee628ccda992b22bd5e6ebcd8d851d86265c76e8991131e6b1ca549005353a36546168b19176a3ee49949027202663845d0931d28b23ad4b5c8bef041a6b5c08e90ed104640b4c619593241a113422384551806347c6a28d09132a2cb4c7692a12e324314b3a8f3f1a4e62647579065222626543f8898f132e13a48768ec311b25d2cc9a94fd20e65b2cb59963331460604b644f3f9a3e4cccb4997b91e7e4d5c8519325268665ac6d38da931f25442bcdc99721da208c81684552f3540164cb90ed104640b422a89992f3722dcba55ac7932a265c8768823205a115446c9ac72dc61ca439397012e8a5e6ad63d0ed11b22c649948edd176a3ee4d639005202630b4c709431199e265c411902d089a10fc22384551a3e35144c88d09132a3b0c4c78ba128b24c7475a8bef27624314d6189950fe24262d61c98d358661d4b498f991b2a5bacc5a935126ae428c99293432f7243546c256eb9332360c8949629af7258a4b755099932e43b446c8823205a11544ca84e91d8642644cb90ed104640b446c845521a942666c290992d6664d48395099932e564c84c83331a3e342458c93291dba2ed47dc9ac7200a404c61698e128622e8498e8991131e516475a93b1218a3514b3a8ec321060f7c8768823205a1134c6296cb18062fbca80811d132a24cc21f844708aa13a4abd939f24ee55bcce499c133a2646c69397b32fe5426668f8d0916324ca476e8bb51f726b1c8029013185a6384a188ba1263a26444c794591d6a4ec48628d452cea420c4cb8bef199e43b4411902d089a11546018995165a63b4bf98d2726666814b4993b51e7e4d5c84c90a2a107265c87688d9104640b422a90d5133163164cb90ed11b22654411902d089a1154c629691227253f4841502d9d863b744c8902d245d663e49986a921da2664cc79a7925a6450cc5f851132c948be4cb898d245e677c0ca98dca05b40b4d4d8994b3bf265c4c6922f33be04c4c6e599d83320834761919f333a69cac5fc4e9317d40b64ca87f1185a2c6476e8bb51322263ca2c8ba1132e3b0cbfb98ed131a564c5968995205a2fbc6a28d0933ee5cac816899533ee1e446168b191dba2ed47dc9329202663844c8898f28b22e8498e8eb5132e3b0cbfb98ed25422634ac98b2d204e5ae45f7811d041a300c68f8d4509d2342487691292eee6a5c9069ad729525c6486292491d4e3654b0594192c1e51dc72a90ed16323abcb1888d921aa2404c8b52499d8640b4cfb898f1dba2644bfb89950f22263449984e921da492445b94df1d9a1254d80982eae575cac13c95a8ae5736144cc8fb92652409c80998e1263a3ad4b5c8c031a3e333c9d897f3218a349cb3a9333340a5a4ca8e4e55ad263e64c4c93511a4e3952b07cd3129125834b07972ab52f43b48948ec31dba2644bfb898d2b262cb46168b19176a3ee4994902720266384a2c931d1d6a5ae44cb8bef023a08346018d1f1a8a34244ca8ccf27625fcc8628d2726665a4c7cc9a051fde4d5c801932526864ed4c848d831b2a6a740f294ad1ee6066cce55a059a3e434cd028d311a66617c9b987e1352d67de6168b191dba2ed47dc9329202663844c8898f28b22e8498e8eb5132e3b0cbfb98ed25422634ac98b2d132a24cc81396b917de04741068c031a3e35142748d0921da54c47a794c333ee504c4cc8d853442483481994a91d4e5c64c308d95218a51dcb3a96932a3a5ee486993551a4e4d5cc4c90031d5e4c9460b8c192ab658149a15a219f724ca4813901331c24c7475a96b91806347c66793b12fe64314693967526665a4ca8e90d3340a617c9b99a97b52e4dbabfbc11d132e6294bfb82bf344140b676e8991131e047410690809dbb3b7481690ed22425bdc4cb898d041e541c89b808f132a24cc87688230d52173c46d84e91d861e4cc62865725da5dd44b294a30862251494e87eb30d642bc9399370a53b265c4c68ec32eea629415f90ed128a10c44b2820f2a0e44dc04783330b9e) (q (ReplayFast.packedGroup 6 0x347c58c932917de5c4c9a78b2d131a564cae295b11326482461698e1286234246019445368a62449d890c5176a08346678ec3205a0a04c0e90ed104613a44cc8d83331e44a4b3a98ed2fe6349cc8c98c32d264ed47f7982d20064c94a2a8dab2a22365495a946d295a69540cd8f731f3e568ca0959099fde64249ba9346a827504c4c95833932e3b0c8168281025626348e09775132613a44b898332bd2438cad499a6b0674704bba902d113625c44c68991096e264c27487f12b6a60cc3f8902d025626344c9893309d243b476190e32d6641cc9628f2f09361d447498f192f0d417687687f132a641748c393072cd947068e08993303a24cc4cb902d21da3b0c1409aef35d665428e0c98d13264704904981d205a3b0c4cb828108a25fbc1069169340a24cc27487f10e3a51b4a56819b20e6495497587551e3a22b27d4c32f205a3b0c8ee828104ae4ad41b28fa8a38360744c691c113262644876882322d240fc35484b711d624cc27485cf1d66413ca1692ed2e2217fca3087eb20e547064c98997303a40b4876882322d247041978ecf233a0b0c162903b2d4248acc1e519da05a265c22891e71d85470658c8991165a2634ac98ba1132647045d98c03233a2fbcc8f981d347230b49f492a1205a265c228812b21da208c8b49329269e5714ad89713266e5ae46a288eb126613a476183db1a3e333c784989d3036342499397f30336065c4f38d2732a264647c296cb0f225a4c7cc8feb2f7e3654a57935524563dcc85e803b1c62568c3f9970d2a1a4c142d38e53305246b29aad81d205a265c4c68993132268e42288b19165a564c5d98ba11a8a300c6168ccf17de647c9f48d091a3e4674bf98d271f0a5efc6ca91c125423c24c8c9693313a4ca49a795c52b625c4c99b96b930363e64c849355268e43b4a578933264e066cca896cb02563b0c14084e907b65d34bc68ec504764dcca689375217a00ec83c83172e1a0cc4c5d56a1926613a47b98e86b07b264ca0989989d9f3b0c4cb832f205a1144095828107b60f54767983caf7f43b44c9981d12664c9c0cd995113ce065c816899708a25efc1a796a12a1a26647b999caaf7f351458c8991165a2ecc4c695931806467468497f3132647049508f091a3e349cc8c9693199e62749948bef269e5714ad89713266e5ae4c0d8f9921da60744999327033665440cb902d132e11440958ec305020f6c1ea97bf307a360c6c2823b24ba4c14cbd53279a3e2c644c88b2d131a564c4c991c11766300c8ce92a1199e62749948bef269e5714ad89713266e5ae4784981b205a265cc0e9a3908a204ac61690ed104645a47618d45126613a41ed8d092fe6349cc8c96931f323e149938d9532124d549a394af34c20b0c162903b2a6248ac7b98e86aa6343b44c9981d12664bb441197111a1240b44cb898d132268e42288c2d18063b0c1408d451766564c5968bef1a3e2c64ba6978d1d8a572ca98823d26e64a8c3fa8f5b26ea6b8c8b08d30b4c343b4c0e8991131a264c816899708a204ac4119169096e23ac49984e934c145863f387e122c152bec8489991b0644a4a575327a05a265c4c6981d1326264422890ed104645a47618281096e23ac49984e9264e0b0c162892310a6565c1a791f330d62664c2896d2ab2f351458c8991165a2ecc4c695931806467468497f3132647049508f091a3e349cc8c9693199e62749948bef269e5714ad89713266e5ae4c0d8f99205a265c228812b1d860a041ed83d52f7e60f46c195972a614c9e8168997131a60744c9899108a204ac876882322d212dc475893309d269827c2cbef1f0a264a9a3d347264e400c99291cb1b5650949bb5a619d8640b44cb8281132226344c990ed20f269848f99303228e45fcc809144af7f347c58c8991165a2ecc4c695931806467468497f31a4e40b44cb981d132668e42288c2d1d860a046a28bef21da0f541c38da72e9a5efc76293b526e661949bc93751a6234cca44985f0fce1f84720574da05a265c2288ec305020f54c1e981d21da208c8b48ecf32a61c74a909a592e99681646c90eca4c743b493197009f0b434c7c29a04b03b607485d902cb03b60744b894ff132e40b409b8449219d5096a128d849cd739ac99654ffa9fe607447c891113262644816890b0d52265c761889d111654f49fb8999342669e42cb9ac928fd53fea7f8993241240b44c789970242112486754ffb03a25c4c0e902d21da2644761953d131e04ac47589970582112444e889b033253fcaae581db03a641c9048992b20f60744c989910d3e265c1608ec3205a1124c8386530bc61a54a9e97c2b03b40b4c0e8137132e1124867581d9d8654f44cb902d089260744cc8993247a40149fb523db03a2664761902d132e1124140898f02560d5c4ca978d2b96264cd62900ca7ef43b4761902d0502264446d898d06ae11242e78fc30d520b0425b81990846104c931903f132a4fdc8c384e9247a6b14c2287f3366e54bc78a9143258a4b5c2499700b03b60744c957bf9a125efa816c993205a43b4c4d9611132960a6c148ef925813b6676c98292449455e87696111329626e816989b132e48244c89a3921da208c76189710ca626548ab998308624542c4dd02d24122644761953d34722632c9bd1ff326d3c26667989d1e113ab6b498eaca78b59d49e25075a0ea) (ReplayFast.packedGroup 6 0x63d44c8899711c656743799071131e26548218d851ece342468f8b9f2bae6c645d98e3b1806173c916843110a2211c4278d951b525874d7098ab224a58c47428c2d349a4f4c81398e12ed22fbcb7f98872d7a4ec459694772ef24d34c5493512f665fcc6938fe32f7260b4d9993252baa54446a290d2ac8b59149019a3d0efe25948b1944112ca63d44c888e3096e173ca16893309ce488cad2890d1f6168b64c6973906665cbcaf2d5e520f20a4cd16572f858a4f4ca71972eab3b56743b6898d226e0cccd424f67b11e265cc7a899111c6263c37d8f67131a0ccc047820f132a512ccfd876d29d20b04a9e913129e25b7aa74c99731ea26340478995041e5ce4411921729c653a4ac195e5015a5d4c9c899ed1f9d623ec47977131ea26444c790b3132e266c0cc842131ea26442e788e305821c744ca89332aea0d84da0904307920a4414999411332105c84f92fb2b7a6c2c8449ae11f2e49fc1d1837735da477cae35575b1ea26448598995358a1c74c7a899111c6173caba8991131a422425b92e51fbe4f1ac47c98f31ea2644859898f132e623c1e48995208626648e48c0331ea263c5cf95d73632265c4cd9771311e2644148829329a226548218bef288a0f3c21583c9050222fc72e91251a12333c8ff8bb31c7639ac65d9339267e351439088e30b9e48b47429ae11f2e5c2c9638b2d20e25de4bf898251dc6347c3bd999b2c62527a8e4c98d2e7265e406891c8b11f1c744c79771132a24ccc7a899111c6265cc4794e906663f1c047944b117e48cca9197cf205241843b9588f931e6c1468f899520863424c7a8b9f2bae6c645d98e3b180639ac4c8922d131a2cb4bbc988f117e39747719125266e621cccd8d452ad2421c3fc91a71dbe58c45f7949ea087480ca0858639b2e266c4cc8d852156618a79dc7290e4e3ceaa4fcd851b2e263c9168b9f2ef262a4a4f93b128ee4d34b4997b92086434c69397f327125eca724d04d28c95dc6bb898f5132242cc4c75863af72618aba9c98d32f2023c199820f350a5d4c7248fd526ba697a831d3d9277d4e26d1c8c2caee3263c4cb93d307960f4c1e8899b31ea264447185cf0856421cbb895e520f24e2418e84b726060cc48319071353e6a9c9be92c7309e592ca529aed1f2e696cc55862b1d3a500ad82c71d31ea2644a2188e3132e2654a0d89330f1a48cc826930336093ceeb808f3aab7b2654d628933209a40a4ade94cd095e12d4a0d91051eda603c8985389932e1144ab49389210d6c3ed87941aa70b4e14bf48f6ca5bf522c7268670abcb263409f845127a65ce4af2808f25be56cca6880a925214e269c4899512662664cbe88c935324fbc908987d09c255cc7a5513d811e0ccc89e8451027e4e4cd5481972a5a02ccac1539388a24f4c9c95489b62e5de468f8e3b31c25e24b8c90c5266659d4b499628a667347ca3b93332912617c69395e7255158a64cd8d97215658a2c69d4d131a5477e04691deb49b300c5f79444a393266c89a834f2392693493e55ed931a083c19e90172bd94c66b2b99ae9f8726442e788db1f85397672e898eb11f6c5c5d98991131e2e7c9169779311d6bc64c99af1263226548ab902d1d8660cc09f813d316560cec1990ed104653a490b5157a05a11444cb5319932e3b0c816828135e2112c98c5af193266bc48ab902d306626543c6893321da25344cb94a32c2211440cd946ca2af6bc44c99833205a04dc2259157219d6bc6d788993131a2644c1989950f1a24cc876894d2946430432a946ab5e36bc4b8b902cb5e343b4c19898d132240b47b3889b131a26544c9983321da24cc4119af12436498ab5ecccf2d7a64dac19d833131e264c4ca8ec3303a2644904902d132e1144d4d922eb03b264c4ca893309d260cc4c786a9205a3b0c4cb828108a26074c52932b35d64f4c3f98f4f29d2548cb1b949b1db25ce2c0ed8331326263c4ca9a9b131960ce4ca9833303a4704bba8993126613a481690ed1d86208c4b8889d12ca25ac4cb828106666bbc0959aeb30d66c74ad2891d128a023cbfb96b121c666c44c896b32ff6512c9629019306d60ce8168ec323825dd4c19971323ba265c4c99209025652a41ac969aa95360748e0899730665dd4761971329523ea46ca820d180634249068d45205a222c876882316324ca45f7934f165a2634ac995c52b62264c9048c2d31c24cc4a2c89331a3e26646c1958f331e44a4c378ba11fea5ae4c76898d21da264c81691c1111624ccac7882330aa450c4cc8ec3025613a41ed930520b963b65da98ed337a6b5c950960d2e32666ca3b96752d264d44bdc982d20064c94a2a8dab2a22434c69398991d5e57a4a9b990cae27342458c932917de5c4c9a78b2d131a564cae295b1132660cc9048c2d31c250c46678ec3205a60748e0899705023514a2c812b2eea24cc27483db1a3e300c86d820d288a6d14c19820d1d8640b48e089970502264c904812b131a5dd449984e907b66244c3594ad28da41cc0cd8197094249542fc95f702be05749479748b12326344c98ec3205a470444590ed104604ac49984e907b62664ac79855260a450c82e5b45976a6d14c4893b1218a64649b18d95210e5a5cc3594ad28da0c4c18b919520e6066c25092550bf257dc5d098ed030262ecbf9964328ee349c9b79693358e4dcc9a59908b233)))) (q (q (ReplayFast.packedGroup 6 0x351465d88051c765114d5793392d6a621c9b6535fb1ea2644d2493870bc625c44cb9b0713ce2654499878d26be413485a9813226e12dcc115387b1ea2644d2485e311c63f0cc47897120a66c1c0ef8195032e066c4cb93870e3a4614d828995126659bc83c8fc70666023ccc192332896266cae18f732fb64cbc27095a52eb24454ae59b0d202e3dbcb9c8f7d319e1aec75f5079b1ea265c4c888e33492178cd838195032e4e1c38e9b05132a25c44c684b70d763f7c981880520f20b147959364b60b63d44c889973492178cd838195032e4e1c4b8819b11c62654d8289330f1a6ca4a718885249a25c49af878d12664ef438e85e311c61a0c35a868b1e5e13849979793096a3ebc83b874524b1493679384b5265e656c27087b91e5e1a149265a49b60e0654c478997351269244c68fc52e7202bcc855a49b11e265c7e19b07032e5b54b29871d31ea26442f39a89032a066c25b9a491f4a45fcc7a899111c612dcc4796d50bce3e947939b1b0e3a42c4a2187ff2126506a8bfcfc5066646d44ca899b22fe6c747d694bd27a2568a7d2da49132e623cd8396d531ea26442f388e336361c7485888bb116246146c291ff351230b45d98bef1f4a066cbaa8c03199e1ae4360855122ba532cb2f90711e8e1df4d2c90772c623feccff933f31c25e24bd18d1f351e456c4cd8d951a12609cb8c99f4b49363d44c884b71f86265cc479b07032e5b542f388e336361c7485888bb34922e848c28d8523fe6a246168bb317de3e940ca8c03199e2cb4d8b97791c765114c708efd31fa3b2c68f8fc523fa5f8c79389951a1224cc9d890c5313e4c0c4029a331a8a5ad465d967528ee51c4756589f932212dcb2f9093313e4f1a8fec997360e0654c479a891d963f1468f98f5165a6c5c5d99b1b1f865b5438e899111c669245d09779185a300c5f7944531fa3e9471d8efd31c2179c85888bb116246146c291ff199e1ae436089951a1247f49d896bd28ee4d34c4c95211a8a479cb498cbb367162666c291ff199e6964a3898991a4e3f8ca8e8d4521a53b2ec7a988f36366c1cb6a871d1322238c25b85e7216222ec458819b1d961ffca668f470efa45c4bd1ce750f826af2d83d88f03ee265cd8397a30ca648fcbd198f53472264291fc98d247e0ccc0928129132a3f14499966f2a3d4db69b693c4a6cb265449989710ca6265cc7a969f2d22528c8ac936512ae38e47ae95a51f221384a968fb535fa3dcc7e24fdf932a24ccc558991096e194c9e397e71fbe146c34295a31e364b7aab4c99706321c74c7a899111c655a484393bf20c60a0cb5f97d91f8a5ed2bd1db070e3a347cc7a8991280e3f0c4718ccf311e07dc5d98c2d36365e8c0f590b1131a2cb410994950bee12dcc939b1717423c9c8138e3b2ef26384c439583197647fc8c288bb1b0a2654684936d218a4cccc6b934d12d63514b5a96932a3a618c869917f32a6349cc4c94711d6a4324ada91872e023db4ad192fcb4df69bc450899b105e3f72ac1d88f132e5654d448fc531ea2644a0388e30e3a6c6c85887492a42479ac6bc99111c6635cd378d85269a618c6a29692b60f265cc7a8991280e623c0fb9b07131a560c91f820f12e204ac4ca89330f1a4d7c82690b5302644dca8359f59a8a4f12c09c71d1322238c7939812a16b265449989710e3a42d445d88b127e620b49de88e30d6a67d483b995b2f2663a2d83d8f51322501c471988f03ee12dc3ff91f31e4e6c1c38e8ecb299a1bd476b865312e260e491f812b27e642d441796bf0e8e4394a0798769daf63d44c888e3096e501cc4791f31e4e1ffcd8397a31dad60e6c7a899512e2194c499878d2dae5a44b5f98389f87623cc7a89911332473e84e91850bce5b528c2c81911c64274d8d9184a78b666c9e2588fb1ea26444c7988f0b9e265c8e788db1f8669d48d48213226e608a8e7d8f51322263cc4786230b9e473c0cc99d729aa5b040f5898d04265f8a8e7d8f5131e26444ca90b3132e623cc7a899133ae263c2e794d521c6529c4cd842b0c463a2c1a783d3027e0f2c8e7913d11c62634a4a907503d63e5ca6e94d0a39f263cc7a8991311e188c8e7849729761a94355878d1266404479d970128fa6af4a51995b12961ec43da98acb11f265cc47899531ea2644ab388db065e263c2e789332dee623cab3898f132a5a64b7756f7adee4884d24879309c225944b587212b4a48cc7a797592c56688c8e75567931e623c4ca98f51322559ca0889991d1642ca8e7c98f117e473a9ecd3d912e25392c47c71d311e208cc7a8991131e173c7b3903f2ced3d9ec47882331ea263c4c885cf2cee63d44c888e31ece265cd1682c108466c2c25b898f0b9e50b44ca988f2b3a4c0c89892e5100a6a8cd9783d329e25d848448933117e3a4ca8a93c9358a47bcc1a559db1ea26444cb88e32b3a1bccb2f88231266480ca209a3d09ce24444b2896b317140fec7a8991207e06540cb819b132e208c9c389951266480c84394f10ff222fcd1e949923de25944b595231f62568c33e8675092e439ad16d88f104663d44c789910b9e59dcc478995132e208cd1693032e5e263cc7a8991207e12dc90194f132a63a4c76f84e70d52127c3f89187300d5cbe4c697392e5e5792d16c995311e265c4119a2d311e63d44c8899711c6567437989951046263cb2f9645311e) (q (ReplayFast.packedGroup 6 0x178c2f2899b085624cc38e8447087e083c047833303de39ec0cd992d1f6a1384ad2992b05c641c48ae854d25c562ee5968997324a1144c7a89912166263c223843f328e179c0fb977511c643544cc93d5317640442f18c2d1a123514aeb55c3931a5ce4107808f0666592c0f7819b032e64b4ae18831006e458c9ea8e7b202d5d565d997551ff64cfca4455d79a3e47fc6678997324a113422898f5132242cc5d095d7362e409c99f999b176638ecc7097791806263cbba88e321aa36144cc96752c525a4c5f79477288a63f49d85947a022266c2158997324a1144bba98f51322238c86a89992166263c38e994720a665e44cb992531ea265480884e9132212dc38e8451089a238c85888bb11625dd4b4891e5105a266c21589332166263c86a899931aa5694a75965f0ee6525c3fd8f4930161c0c9b491591cea1f947ae8e4729463f147b99448b2f32634cbc9739041e023c19980d1226a458c7b780f3311a39ec0ee9270a2c7266c215824d05c63a7c93e5011932e6494226899512665dd4c7a89912022458c2f28feb2e02138448f87bb2b49458e4ca8997324a1134808871d31ea264449984512eea238c8589163131a023c199944b299a1d0c39e979321e613843db87b3343a63a2bc9c71d11c642c4ad294eb2f265124854891ea2c722ec45889330e3a264447184b7286a1ffca66916321261df439e943328ca604c79a86b923c5399617e82e31cca398c05e51e5a2d24792a24c6550cae3ed48f25925932e649416098f513225124c928fc3311e5c5cd7a588f932e3f0cc47899b358a689c19794e704ae0a341439a10b44f26544cd9ac51f86265cc4789330f1a689ad62c995324a6b144ca8fc3288e265c4cc86e9116e2064a5397e91e255126c928fc32892265cc479595324a0b047e19447241e02d4a965925932e3f0c1979925311e63d44c88995294e6a242f189712d3248844cd825731aa6a4ccf389971f8626544999a890ca659bcc9294a72d3263d44c885e312e248844cd8257311e6354d499a8d065e5b2ccaa90c305c16a364cb8fc3311e2654c9294a735125a64c7a89910bc625c4910899b31aa6a3435d8933344e0afc16182ff1f8a594ca9d913711c63c9acf3c98d2a7e679ad49d88f132e3f0c4ca9925294e6a24b4c98f51322178c4b8922113366354329893335266ca4b6b87bb105a656ca3e8f731f8a689ad44c9971f86623c0fb9a8921c604947e294e7351a534c05a952cb24b1c74c925a8da88e6a3484359259f86623c4cb98f513226494b6a85e312e2690cad4828d050e6bdccf0899b133263549ad5a43adaa194cc928995126659bc4b889971f860cbcc4781f731ea2644d2199832d3e26644cd8e8b10624904c6a9657344e0afc1618fc52ca6692c7b9953f006e41b4997898d063a4e2c27093d9012256949ea992b34c55b564cb988f2daa0494d448fc51f8660eca23828729a6534405a92e6b24b26547e1988f132e6a4cc92865312e269f48a9969f2d465a444cc899b08626354d87924f2a7e3f12927c995126663d44c8898d0d765afc927926cb61f3f0c4189657311e266cc6a8995132e63d44c89b0f1ef650844c69703041e5ffccd794d301126302c92c997311e5b54d4481251f8a3f0cc478997324a5ffc1439b20b24b265c7e1899512666c3cc7a8991352664944cc988f2daa179c4c6902311b6208c90b819b23e651ccbc55023b44e266a936c4e92b49508641685e32d7e50849365a27865e539cd258197011a689c9735925b11e265cb6a8125132a6a244998fc3352622dc37499251f8a511a7e1c9971f860b044cb871d31ea264481185e31f86238cc4793bf1efe5c6c4c68333011e5e84af889952896544c4998f271e523cd485894f7277a1ad485a945d1f114efe7e184230332265c38e98f51322408c2f188e3311e07dc9df98f5132e623c0fb8fc320461c7409589952fe226442f188e32f422634c558f97096e06640f88213213a3f7c4999ac513324c0c97297f935fa4f94046978133a63f6483887e72a8d4efe4b893bf24425f5cc9e94f7105a23ec4cd89991c920ccc75c808f257e083ca2581292b7a46d4b7f961925de41c479b91f32a8d39264c885e311c642c445d88b1277e20bc41689710ca6263425b91f32d7e39249678fdf0d2a4c0c3fd91310d2e269c99080911e0e620a990c98d132a26449c5932127ce688ca7055f1811e108c10795f0afe326442f188e303324afc0f8898d042612dcc5587ff2fe24c04b3f97e71c9a1bd4a45868f0d0a5ba478d89330ce14bbe97780893179408e4cb8fc3311e0664aca9a8920461c74c7a899127c226348f984b7280e6c6c47190b1327a3aec47c8911297a473cc7a899111c63f0c0cc988f23e6501c25b8f271c91473e8e7989f13324c0c1ae96792f025ec48388f9129d61dca75dc99111c664f4b6a8ebb11422454a5e4fc3b1ea2644471988f03ee265c7e19b070336065c0ca9a490bc625c482993870e3a6bd484a93f32162266c416882f26be10ac4ca8933230a0ccc047944b2b863dccaee97412b46137498395a524aa53aca0286830ee63ca488f8f4934dd4616c7a988f349226442f188e31f8625c48c293870e3a6bd44cd935f132a24cc6848d1f215642c445d90951742365c6c28bef17665d54601898d165a12dcb8d974f0d7655a4c4f9b172ef2) (ReplayFast.packedGroup 5 0x26447f5832f20ea5b4c10986b903de492cad28f912a5a692cb2992ab31121fe4ce25abdb57a247c3dd995b2b4a3ed48838f911ee612c4458952d2da6497435c9889234a6712babd16931ce5d5c3e394ecaeaf487cbab85e5218d4df69be871d25054df6c7a8991324a5dd44cb844d08a22654d2390111336095c9be99e92166263c223843f0856635493e92c72c96265cc9298f513225dd4226899520224304b0b564b9eea592c21581f7065e095c170808d035206c4d2592ab062a58b4c274f75860a0afc1618f751f8967a6cf4871d2507265cc92844d132a5dd44189169133663d44c88451348e0d5449992832d963f14b488f7309d23a1a941c831132e6494228977531ea264422690b3131e2654d239b27133663d44c899252eea265c2268451132a691c1aa8a0506a620c4859898f03ee4044197825708564a0c7cb96d726b60b847b981292bba06b40d8930703de194cbb98f0cadaf20c4499878d2dae5d5c3dd87c72b4a53b47c8945f2e0167a6c7a8991324a5dd44cb844d08a22654d23901133d2266c12b842b361249f47ca95ecb3d364944cb99e92bbe0c04b6582bf05864c62aefc997324a1134cf498f513225dd42288995348e40444cd8257065e577a98cd8f513226494bba8997089a11444ca9a47126642cc4c781f720220cbc4cd82570856497498c80371cca449aaefc99b08563e54aef59e9b1ea2644c929775132e11348608994a9eb26544cb9925089a021c3c698f513225dd42289a47126642cc4c79011065e266c12b94f533d2656cad28e6f1f6a1494a968f7321e63f8492e5a47933222dcd2388190dd21c94391916927095e1639297852e02656c3dd891ea16763d44cb992508a242cc4c850c18f1a5a4449990c12b6a66a4d348f6d2eae3cf43da99eaa02340444cb992508a263d44c897750e3a26543c987912c9e20bc8ff9ab1185947fe8ff8ccf233e32ecc7a9497165e6494bba8997089a11444c890b31742238c86a89991b0a40444ca878d1a123514baa5497b1ea26444cb9925202226543c988e32eea11443c895b531d1467ec7a8991132e64944cd9011132a1e4c471977508a21e44c7484b51ee61c74883878d2166263c86a8999233e1d24a4b877320e26842808c997324a1144c7a89912166263c0fb977511c643544cc899b088e10fcc6a899508564044ca385e70bc6570cc7a8991328e178c61685e720226494bba8997089a1144859898f1336238c86a899931aa07dc6c28ba123fe333c68498bb008200dc65d8fc51a8a5d54596833333b2634ac5dd8bb132e649422898f5132242ccca385e7131e07dcbba88e321aa26649ea89952022))) (q (ReplayFast.packedGroup 4 0x53647ca883106a645a4c7397570f221c8ca619b2706de5774d084f959f2a63d44c899252eea265c2268451132a691c859898f2022266cc6a8f75132e40447ca96172166263c4cd98f513226494bba844d08a22654d23842b26fa536419782573496265c8088f952c2e63d44c899252eea11348608994b4970b840469a4b243e20bcae595b52b45572e859937d132e64944ca84512986572c806521fa2d2639c90f8f790bce5544d084f95a6fa5364c7a8991324a5dd44cb844d08a22654d2389332166263c0fb9011065e266c12b8447087e10acc6a8f952e660c04b6582bf05863f14b298f732a7e00dc4c684e927aa5694c958e6512665dd4bab87bb105a5c04a514e659cca698c89a8091284606b40d881ef29c65afccea932eae6763d44c899252eea265c2268451132a691c4cd842b2022095c7ca90b3131e63549be94d9065e5ccc4cb9925087e111c4cd901104ae0cbc9be83e531ea2644bba844d08a22654d23842b1f2a5ce4a6c90b3131e07dca8598f513226494bba8997089a11444ca937d29b25d5cd23899b29ea44d2a85d50b2d215cceb9997ab1ede3a7c74b87930f22614c7b998e8ae732634b9c808f202e6b9caf0569192661e34b4889912eae20b4bc29a47286a6af44c894350f1a24cc0cd86530cae5c0488384b11176) (q (ReplayFast.packedGroup 1 0x40444cb9925089a1144bba92210bca208c46d899522d2654cc745011932e649422684512eea63d44c8899b2022095c19790b3131e07dc4ca9a4726fa) (ReplayFast.packedGroup 0 0x264cd7898f51322)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808000400a000004000002000000000000000009000000890000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808000400a000004000002000000000000000009000000890000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808000400a000004000002000000000000000009000000890000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 52, 55, 59, 84, 87, 157, 182, 205, 207, 218, 235, 243] 0x808000400a000004000002000000000000000009000000890000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
