import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a233c48851)) (.fork (leaf 0xda1ac3284d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e63ac71863)) (.fork (leaf 0x14224447889) (leaf 0x110619268))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1822fc5d8af) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1c23646b899)) (.fork (leaf 0x1021e43a839) (leaf 0x12e82c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e22c457831) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1d638c5586b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x11e88c)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e61d439853) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1d62ec578ab) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1d239c72869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xb155b2b4)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x18628c41803) (leaf 0x105603262))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1722dc5a899) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1de39c6786f)) (.fork (leaf 0x1be27c4d88f) (leaf 0x140850))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd159b244)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 0 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 9 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e635469893)) (.fork (leaf 0xde1ac3384f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ce2bc53827) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ee3a473867)) (.fork (leaf 0x16a2744a893) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1ee39c6b8c7)) (leaf 0x2023045f8bd)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1f61ec3583b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2e45b837) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x120890)) (leaf 0x1da374668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ae34c63897)) (.fork (leaf 0xfa1d439855) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1de2fc5782f) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1de3b4758ab)) (.fork (leaf 0x17627c4e89b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xb956b236)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e639c728e3)) (.fork (leaf 0x19a2744688b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x20238440861)) (.fork (leaf 0x17a2ec5583b) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1f63cc71873)) (.fork (leaf 0x14227c4e891) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0xd85a9248)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 2 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 11 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1b42682d) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ea3945a875)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ca31452865)) (.fork (leaf 0x1a22c448889) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1fe2fc5d8af) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f63746d85b)) (.fork (leaf 0xfe1ec3583b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x15222414809)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ba2844e895) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11f88e)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b235c69897)) (.fork (leaf 0xe618c29833) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f63cc758db)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1722644a889) (leaf 0x139842))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xb5563234)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1be35c6789f)) (.fork (leaf 0x13623445883) (leaf 0x1328b4))) (.fork (.fork (leaf 0xb615429843) (leaf 0xea1942a845)) (.fork (leaf 0x1822e45a899) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ee3d479873)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xd4da2246)) (leaf 0x1a233c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 95 [93, 87, 127] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 1 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 10 4 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xde19c2782f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1d22a452889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11862926c))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1f63cc6d8d3)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021fc3785f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1422741081d)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de3ac738cf)) (.fork (leaf 0x14227c4b88f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xcd593242)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xfe1dc39867) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x5b036)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1de3ac7186b)) (.fork (leaf 0x17627c4d893) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd619431823) (leaf 0x11d80a)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1e6394718a3)) (.fork (leaf 0x19e27c4888f) (leaf 0x10d613424))) (.fork (.fork (leaf 0xba15422815) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822f45d89d) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1822844e899) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xdbdb035e)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 8 3 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(prev h 12 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1c234466891)) (.fork (leaf 0xe21b43282d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ca2d452825) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1d2394628a5)) (.fork (leaf 0x16224446889) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1822fc5789f) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1f23646b859)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x14620c11803)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1d632c5586b)) (.fork (leaf 0x17a2744d895) (leaf 0x12de54278))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xc3d802fe)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61dc39853) (leaf 0x12a824))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1422644b889) (leaf 0x11e635270))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xb355f2bc)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1be36c6b89f)) (.fork (leaf 0x15226444809) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xf61cc1d833)) (.fork (leaf 0x1822e45b899) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x2023c4748b1)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xd2d9e33a)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 95 [96, 87, 79] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 5 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 0 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 9 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1722a453889) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ce31c53867)) (.fork (leaf 0x1aa2744c895) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1b235c6a8d3)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1021f43d875) (leaf 0x130830))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ee2e45b837) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1e23bc758af)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xcb58f240)) (leaf 0x1a23346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1ea1d432855) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x87)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1b62744d893) (leaf 0x125e44274))) (.fork (.fork (leaf 0xce19431843) (leaf 0xbc5712e0)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1d6394718c3)) (.fork (leaf 0x13e2444788b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xea15429815) (leaf 0x1d239434865)) (.fork (leaf 0x1762ac4d83b) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1822844f899) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x12581a)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 7 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 3 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b6354698c3)) (.fork (leaf 0xe21bc3384f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11462126a))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x1da394668c5)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf61cc2d83b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc758730c)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1b235c63897)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x17e2bc5382f) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23a472869)) (.fork (leaf 0x1b22e44c889) (leaf 0x12263d272))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x11b806)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fe37c6789f)) (.fork (leaf 0x15626c45883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xe615429843) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1f22e45a899) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xd65a5348)) (leaf 0x1de33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 6 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 10 7 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b235462855)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1de3ac738e3)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x14622c41803) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xde19c17827)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fe3bc758af)) (.fork (leaf 0x17e2844f81f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xcf597242)) (leaf 0x1da3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ee1dc39837) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x2102202402803004)) (.fork (leaf 0x1822c457891) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xc05792f0)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e639c718c3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1de33c5788f)) (.fork (leaf 0x1822f45a89d) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x14e29451883) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xdcdb2362)) (leaf 0x1e2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 8 7 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 4 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 12 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e2344668c9)) (.fork (leaf 0xfa1b43582d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x10213d) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1a224447889) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822fc5b8af) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1b235c64859)) (.fork (leaf 0xfa1ec3983b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x11620c05803)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1422744d88d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xda19431845) (leaf 0xc357f23c)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61ec3b873) (leaf 0xeadce252))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xb255d2b8)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x15224444809) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1622bc1882f)) (.fork (leaf 0x1722dc5a839) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0x2023c4778b1)) (.fork (leaf 0x17e27c4d81f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xd1d9c336)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 95 [96, 91, 87] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 5 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 0 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 9 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1de1bc35867) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x15229c52889) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1d239c53867)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13683c))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1da3ac668cb)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ba36c6685d)) (.fork (leaf 0x102a03) (leaf 0x1005f925e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13466127c))) (.fork (.fork (leaf 0xee1a433827) (leaf 0xca58d240)) (leaf 0x1da344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ee35c63897)) (.fork (leaf 0xf21d432855) (leaf 0x12c828))) (.fork (.fork (leaf 0xd214424809) (leaf 0x85)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1da3ac718ab)) (.fork (leaf 0x13e2744d81b) (leaf 0x125643274))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xba56d236)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ce394718a3)) (.fork (leaf 0x19a2744888d) (leaf 0x133836))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xea1cc32863)) (.fork (leaf 0x17e2ec5583b) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e638c69873)) (.fork (leaf 0x1c22844f89d) (leaf 0x142854))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xd95ab248)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 7 4 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 2 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 11 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ae35469893)) (.fork (leaf 0xe21bc3584f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13625449883) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x17e2dc5789f) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f636c6585b)) (.fork (leaf 0xf61cc3585b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x17a2844e88d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xc6d8623e)) (leaf 0x1d633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be3646b897)) (.fork (leaf 0x1e61cc31833) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1f63cc7587b)) (.fork (leaf 0x17e2bc5582f) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1722844c889) (leaf 0x12163b272))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xb6565234)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13623c45883) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb615429813) (leaf 0xba16c2684b)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1f63d479873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x141852))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xd5da4246)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 95 [91, 87, 79] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 1 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 10 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ba3646a855)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1d22c454889) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ae2644b893) (leaf 0x13783e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1da3ac728e3)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fa3746a89d)) (.fork (leaf 0x2022043e879) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xda19416825)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1de3ac7386f)) (.fork (leaf 0x17e2844f88f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xce595242)) (leaf 0x1da374668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1c23646b8d5)) (.fork (leaf 0xee1cc33837) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x72064)) (.fork (leaf 0x1e22c4578a9) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f63bc7586b)) (.fork (leaf 0x17627c4d88b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe619431823) (leaf 0xbf57723a)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1d639c718c3)) (.fork (leaf 0x15e27c4788b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1822844e891) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0xdc5b1360)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 8 5 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 4 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(prev h 12 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1a233448851)) (.fork (leaf 0xfa1b43282d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1da394628a5)) (.fork (leaf 0x16228448889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c23646a899)) (.fork (leaf 0xfe1ec3983b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x12222408809)) (.fork (leaf 0x1ea2d452895) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x17a2744d88d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xea19422825) (leaf 0xc4d82302)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b235c698c7)) (.fork (leaf 0xf61cc31833) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1622bc5582f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1d239c54869)) (.fork (leaf 0x1b22644b889) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xb4561234)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1922a444809) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x20230440841)) (.fork (leaf 0x1f22e45b899) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x17e27c4781f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x123896)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(prev h 5 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 1 2 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e635c69853)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1622a452889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1be36c6b8d3)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c23746689d)) (.fork (leaf 0x1021f43685d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ee2dc53897) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e23bc678af)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x121812)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xf21dc39837) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x5702e)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1b62744d88b) (leaf 0x126e46274))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xbd5732e4)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1d639471863)) (.fork (leaf 0x19e2444788b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb215422815) (leaf 0x2023e440879)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1822844f891) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0xdb5af24a)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 3 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 12 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b635469893)) (.fork (leaf 0xe21bc2782f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16a2644a893) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x1be35c678c7)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c23746d89d)) (.fork (leaf 0xf61ac2d83b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xba1540e815)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xc8589310)) (leaf 0x1ba334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1be35c698c7)) (.fork (leaf 0xf21d439855) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d239454869)) (.fork (leaf 0x13e2744d893) (leaf 0x12363f272))) (.fork (.fork (leaf 0x10415f) (leaf 0xb8569236)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13a2444688b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xba16c2a853)) (.fork (leaf 0x1f22e45a839) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f63dc79873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x124898)) (leaf 0x19e31c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 6 7 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 1 (by decide)),(inc h 2 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1298a2))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d239c728c9)) (.fork (leaf 0x16e27c4b893) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1f63cc758e3)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1c237c6d89f)) (.fork (leaf 0x14624c41803) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x620bc1682b)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x17e27c4d897) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x122894)) (leaf 0x1da3746684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ee1dc33837) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2402803004003004)) (.fork (leaf 0x1e22c457891) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13c848))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xc157b2f4)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19e27c4780f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2d44e83d) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15629c51883) (leaf 0x144681286))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xdd5b3364)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 4 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 12 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c2344668c9)) (.fork (leaf 0xda1ac3282d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1da3a472865)) (.fork (leaf 0x16224447889) (leaf 0x110619430))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822fc5d89f) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1c23646b859)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1422744d895) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xc2d7e23c)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61d439833) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x138840))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xb1d5c2b6)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1c237c6789f)) (.fork (leaf 0x13224444809) (leaf 0x105e04262))) (.fork (.fork (leaf 0xc214427849) (leaf 0xde1ac1782b)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1de33c5786f)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xd1d9c244)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 5 3 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 0 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 9 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b635c698c3)) (.fork (leaf 0xde1ac3382f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ce2dc53827) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1d239c638a7)) (.fork (leaf 0x1aa2744a893) (leaf 0x115623444))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1a233c668cb)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x13e25c0f817)) (.fork (leaf 0x1722dc53897) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xc9d8c240)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee37c6b897)) (.fork (leaf 0xea1cc32855) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb214424809) (leaf 0x5)) (.fork (leaf 0x1de2bc4782f) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1de3b47586b)) (.fork (leaf 0x1b627c4e89b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xb9d6c236)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ce394718c3)) (.fork (leaf 0x13a2344580d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb215429845) (leaf 0xd219c32863)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1f63cc69873)) (.fork (leaf 0x1822844f89d) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xd8daa248)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 7 3 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 2 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 11 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21bc35867) (leaf 0x12781e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x340580a012223846010) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x19222424809)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1422744a81d) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc658523e)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1e61cc31853) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f63cc758bb)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e23a472869)) (.fork (leaf 0x1b22644a889) (leaf 0x1398c2))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xb5d64234)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1be35c6785f)) (.fork (leaf 0x15623445883) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xde19c27847)) (.fork (leaf 0x1822e45a839) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1f63d4798d3)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xd55a3246)) (leaf 0x1a233c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 6 3 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 1 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 10 5 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ba3646a895)) (.fork (leaf 0x1de1bc3384f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1722c454889) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13e2644b893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1d239c728e3)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ba3546685d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x14227c1081f)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1de3ac738af)) (.fork (leaf 0x17e2844f897) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xcdd94242)) (leaf 0x1a23344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe1dc39837) (leaf 0x12d82a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x6a054)) (.fork (leaf 0x1822c4578a9) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1b627c4d893) (leaf 0x128649276))) (.fork (.fork (leaf 0xe619431843) (leaf 0x11d88a)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e63ac738e3)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1c22844e899) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0xdc5b124a)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 8 4 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(inc h 12 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e234466891)) (.fork (leaf 0xfa1b43284d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1d239462865)) (.fork (leaf 0x1a224446889) (leaf 0x11161b434))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1ec3985b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x18620c21803)) (.fork (leaf 0x1ea2e45a895) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ba2744d895) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xc4581300)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1e61dc39833) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1622bc558a7) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1d239c64869)) (.fork (leaf 0x1722644b889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x11a804)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be36c6789f)) (.fork (leaf 0x19226444809) (leaf 0x107607262))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1722dc1c837)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x123816)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 5 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1e635c69893)) (.fork (leaf 0xde1ac2782f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d22a453889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1ea3cc6a8d3)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1c23746a89d)) (.fork (leaf 0x1021f43a83d) (leaf 0x1308b0))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17e2dc53837) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23bc738af)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xcbd9031e)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xf21dc39867) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x5602c)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1f63b47586b)) (.fork (leaf 0x1762744d88b) (leaf 0x126645274))) (.fork (.fork (leaf 0xce19431823) (leaf 0xbcd722e2)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d6394718a3)) (.fork (leaf 0x15e2444788b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x2023c440871)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1c22844f899) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x12589a)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 7 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 3 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xe21bc3382f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13a2644a893) (leaf 0x114621440))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x1ea3946a8c5)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1f61ec3985b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xde13c1780f)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23b4758cd)) (.fork (leaf 0x17a2844e81d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc7d8830e)) (leaf 0x1a23346588d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1ee3646b897)) (.fork (leaf 0xf21d439865) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x15e29c4782f) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d239464869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xb7d68236)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1be33c4f85f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1a233c2884f)) (.fork (leaf 0x1722d44c839) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f63dc798e3)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x124818)) (leaf 0x1de33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 6 6 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 2 2 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e61dc3a873) (leaf 0x129822))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023e4748d9)) (.fork (leaf 0x1762bc558a3) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1ee3cc738e3)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x18622c41803) (leaf 0x103e00260))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xee19c1b827)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1de3ac678af)) (.fork (leaf 0x13e26c4b88f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x122814)) (leaf 0x1da3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1dc33837) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x610a212422843084)) (.fork (leaf 0x1822c457831) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de3ac5586b)) (.fork (leaf 0x17627c4d81b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xc0d7a2f2)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e639c718a3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x134838))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x17a2d44e895)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15629451883) (leaf 0x143856))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xdd5b324a)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 4 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 12 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a233464851)) (.fork (leaf 0xda1ac2682d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3a472865)) (.fork (leaf 0x14224446889) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822fc5b89f) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f23646b899)) (.fork (leaf 0xfa1ec3585b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12620c09803)) (.fork (leaf 0x1722d452895) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f63ac5586b)) (.fork (leaf 0x13a26c4a88d) (leaf 0x12d653278))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xc357f2fc)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61dc39863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1d62ec558a3) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13225c4a889) (leaf 0x11de34270))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xb2d5e2ba)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19224444809) (leaf 0x106605262))) (.fork (.fork (leaf 0xe214427811) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1822e45b8a9) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023c4748d1)) (.fork (leaf 0x13e25c4781f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xd259d338)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 95 [96, 91, 79] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 5 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 0 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 9 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1b635c69893)) (.fork (leaf 0xfe1bc3584f) (leaf 0x128820))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1622a453889) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1de39c53867)) (.fork (leaf 0x16a2744c895) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1de3ac678cb)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x104a07) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xba16c0e81b)) (.fork (leaf 0x1722dc4b837) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1e23bc758cf)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xcad8e240)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xfa1d432855) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1762744d893) (leaf 0x125643484))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xbbd702de)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19a2744680d) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xee1cc33863)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14227c4e821) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xd9dac248)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 7 5 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 3 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 11 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ae35469853)) (.fork (leaf 0xe21bc3582f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1a625449883) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x1ba354668c5)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f636c4d85b)) (.fork (leaf 0xf61cc3583b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x13a2340e80d)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1422744681d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc758723e)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1e61cc29833) (leaf 0x12b826))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1b22844c889) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xb6d66234)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1be35c4f85f)) (.fork (leaf 0x15623c45883) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xbe16c2784b)) (.fork (leaf 0x1722d454839) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xd5da4346)) (leaf 0x19e32c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 6 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 1 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 10 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b235462895)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xca12422843) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1d22e454889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16e27c4c897) (leaf 0x1378be))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1ea3cc728e3)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1fa3746689d)) (.fork (leaf 0x12622c41803) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x7e0dc17827)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xced96242)) (leaf 0x1ba3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ee1dc39867) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x73066)) (.fork (leaf 0x1622bc54831) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1b627c4d88b) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xbfd782ee)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d639c718a3)) (.fork (leaf 0x19e27c4788b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1c22844e891) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdcdb224a)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 8 6 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 4 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 12 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xda1942682d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea39462865)) (.fork (leaf 0x1a228448889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1de39c578a7)) (.fork (leaf 0x17e2ec5789f) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1be3746d85b)) (.fork (leaf 0xfe1ec3585b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x10114b) (leaf 0x1322240c809)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11f80e)) (leaf 0x1d636c678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1e61ec39853) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1de2c45788f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1422644a889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xb4d62234)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x11e23445883) (leaf 0x132834))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xda19426845)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xd45a1246)) (leaf 0x1de344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 95 [93, 87, 79] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 1 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 10 3 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1e636c69893)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1722a452889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16a2744a815) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ee3cc6b8d3)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xf616c1d81b)) (.fork (leaf 0x16e29c4b837) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x14227c4d897) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x121892)) (leaf 0x1da3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf21dc33837) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x5a034)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13b846))) (.fork (.fork (leaf 0xd619431843) (leaf 0xbdd742e6)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e6394718c3)) (.fork (leaf 0x15e27c4888f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x2023f44087d)) (.fork (leaf 0x1822f45d8b5) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c22844f891) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xdbdb024a)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 3 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 12 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e6354698c3)) (.fork (leaf 0xfe1bc35867) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x16e2bc53827) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1aa2644a893) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x1de39c678c7)) (leaf 0x17e2bc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1f61ec3585b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2e45b897) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1da3ac728cd)) (.fork (leaf 0x17a2744681d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x120810)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ee35c698c7)) (.fork (leaf 0xfa1d439865) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023fc778bf)) (.fork (leaf 0x17e2bc4782f) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1de3b4758e3)) (.fork (leaf 0x13e2744d88b) (leaf 0x13a844))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xb8d6a236)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d639c728e3)) (.fork (leaf 0x19a2444688b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf61cc2d853)) (.fork (leaf 0x17e2f45d83b) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x14227c4e899) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xd7da8248)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 2 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 11 3 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e61d439863) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762bc5588b) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xb0d5a2b2)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x18624c41803) (leaf 0x1318b2))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1de39c678af)) (.fork (leaf 0x17e27c4d88f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd0d9a244)) (leaf 0x1da3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021e43a859) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x640a813024043084)) (.fork (leaf 0x1622bc48831) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d638c6586b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x11e80c)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e63ac718a3)) (.fork (leaf 0x12223c46889) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ea3545a895)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x144e82286))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x12681c)) (leaf 0x1e234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 0 2 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 9 3 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe54568839689af22c445c8a7305a60c9226ac86f165e21a2269c7e116461f7a23cc47914e5134653b84ab05d1133e41785690a31133610a81ee899709c41358226810302042988a72899329d41c8839900de0f1c11544c794da041c21182a0898b219c0e8886c8987289c35844c1940227a225fca6d0c32199225ec75910cd12ee0f78ac903d112e6511881310cd12de0b68a6c896b1b3c25444b18fc62c7c3f344ad9402281417c44ab91f223ec11444a98fe61fb4116449f8f2a26c43ef448b85ae288c433448790de21b45908a3514ee0d9c22c447790ee11da240c33f064a11fe16e82df044d11e6222884308ef21ec11644518c3223ec2ff444d88ea11dc35a444790222054114444594e620fc0f18842887f0b541688226887709d417242db85b60b64113440b85720afc11543f59e0a3c52164c2c91ab90fc61648d5a87db0b246ac43df8592355a1e9c2c91aa9098e1318c7087a3098c63743c184c631b21d8c26318d50e761318c6884cb0994631438d84ca31821c5c26518bd0d861328c5c86bf099462d426784ce311a1a2c26718890d061338c42867b099c620431d84ce30fa18cc00b186d0c5e1578be4862b0abc5f14303855e2f8217ac2af17bd0bce0788bc285230a445d942ef85222ec2149c29317490ade1498ba284f32e5415b8279170d0bae15b8b828107298c041405794ce015a174ca7714460b9e3ae892a85cb0cdc19242cf8af2295c37642cd8bda17bc54142c99aa200046a942c78d7a1afc36086c3045a20244058a82854305a4536428f91fa23fc114428d97762ef413dc52f14dd099e61d82371879099662b8c590217187c536810b0c4629da096cc7318ea04b4535426398ca095463340f99852309c5588bfe819b0334609400b8016308c609826100160a141578c2301f22f545f28bf700160abc0788c2301f230946058c0d17fe2fcc5f182c717a509865f48aad17d503e66098bcb15462f32005c2c901f20abc5f3828517b20a845e4829117720994131826704f60a34130800b1e263c445a4400b80162d5a130c26116c90a361468b6e84f709ec5be426784ce2e32131c263173909961478baa81f30abc14280f105220a4c5fd8bfd17d62f945ea8bd7179a2f145d98ba5059a09e41328b85170e2e045ba80f916e50b365ca85bb17210b26157828501e2303c6088bff058a2fdc5f28bd7058f2f0c5dd8a9f17790b165ff8be915522faa15bc2b716e208bc5b942b784ca2dd2157cbdb047e2f72142c0f105422f1a078c2af056e0a1413c8265172e2e645c88b85170e2e045ba80f116e50ade1498ba6855f0a445da42a185420a4c1478ba885430a445db4293973e000c5d04291975a08cc5d7428f84c60a145cd426384ce098c5c5426784f6099c5bd427b851a09ec5b6428d851a0a3c7888f0f168d0a3e0058b54851b09845b1428584c609e45c4426384ce098c5bc426784f6099c5b5427b84f60a147878f0d16890a160058b5284f709845b0427984c609945bb426384ce098c5b4426784ce09e47868f0b168509e60058b5084cf09845af426584c62d9c13282671e123c1c59f426780162d32132c26116b5098e13182651e163c245a0426580162d3a131cb5d04c3299c5ac400b94c62d2a004c00915e2002a12fc00915de002a12ec00915da002a12dc00915d6002a12cc00915c2002a003c009159a002a002c0051526001a12ac0051522001a11fc005151e001a001c005151a001a000c0011516000a11bc0011512000a119c001150e000a117c001150a000a116ca6914ca29fa115ca6714c629f2114ca6514d229ea113ca6314ce29e2112ca370015088e4e4800a84431dcc003421d8ee2001a109c76f000d078e3b5800683c31da400341d38ece001a0e8c765000d07263b18006838f18dc00341c38c6a001a0e0c633000d06fe3178006837b18b400341bb8c56001a0dcc629000d06de3138006836b189400341b38bfa000a0d8c5fb000506be2fc8002835b156400341ab8aae001a0ccc555000d06362a880068317153c00341898a9a001a0c0c54b000d05d62a4800682c71444003415f8a1e001a0a4c50d000d051e2858006825f142400341278a0e001a08bc505000d0456281800682271404003411189fe001a087c4d90005043626b80028213134c00140f989a2000a078c4cf000503b600384cd000903a600384cb0009039e00384c90009039600384c70009038e00384c50009038600384c30009037e00184c10001036600184bf0001035600184bd0001033e00184bb0001031600184b90001030e00184b7000102ae2568008813f12a4004409d88fe002204dc361001102661af8008812f099c002409584ca0012049c2630009024612d8004811f08bc000408b8456000203ac227001101ce111800880e3045c002406f82260012036c111000901ae087800480cf03a4000406581ce0002031c0e500010186071800080bf0274002405d8132001202dc075000101260388000808701b4000404180ce001201fc065000900ae03180048053017c002402780ba0012012c02b0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1ca612c88dc87230e4453a4727846e03aa17bc2f714e50bee17d8a7285fb0bf45394301860229ca1b1c25906c50bfe17f8a728e1308cc03b4269845e00b20b7c16f14d9001600282688d230e6453a438f871e29d21cac39514e90e4e1c98a74872f0e5c53a45ff876e29da1dfc3bf14ed0ef61de8a7687770eec53b443984aa046212dc25b087105ae0b58a6c82b7056c535415582aa29aa034c00300d1055e0ab8a6a82b305645354519846e17fa259c25f14b90d060048a6086071a44537429384661462130c009096500f601e8a6a814f0d040538c31184e179c61440a78e120c0c60982610606304c38480a7052630145f682f502da0a3417782b70d4e0bac5bf8a97170109865ff8c0304c20a4a053cbe9014e2faa392c20f03e11c8e70785f11c21054e0a98a6a850f09fc14382268973094c12884b914ed02d605c80b5044d1c863ae84b88e3f0dc4113449180121244259471793661c4e4c98b2513151a9e3538b9286070c0c60d45478a8e3b62388c5471dad1c261818c1c851b0a345df416d82da2f3a340c17f0d0229b2382ca6f0a561c0653786c10d2910b675a8eb70dfe10cc53b4419885a106454046ff9d6a26d475b42c19b820b046e146f799f61b1467e46f194de2a0c36986c30d291bae707887d1c211ba621f833b06551b9e69b871b1a691b8e6848cfb19fa2b2a370cdc10fea370a36fc323154e0cb2212c9c1084a29da36ec47f08b11b6e1238a728daf1f9c258875f07751b5605d849903e105c60b88a6c8da727ec4fb8a828d9f29d45008a0514e6091c1c846cd86522b5419146af9376188c4c546ad90f221d454146a986620d3c19645af8a86130a2c1c42b02420fda26dc1f703cd0ee60ce819b044d0d5e1aa83570633150c2e8431594da187430242f3824e057c3e042c5861a21f453942af8c8e19241144285877229da133c22f09b50996321863d0451098e53a83c509b1023e033808f044d03c630a86bf0d65033640e88190451002e35486ad04c609941488c5504ce0c54179800b01e20a141578c37184e30e45f482c5019a2fac6148583177903365e18bd7019a2fac61485af179903365f28bd317c62fe460580cd183d0bce1798bf3063203e46034315863203e418a8c0b1842002c61c46ad825a31fa354cc8319210d160968c7c85230d14354830318420a4418a8c0c8d5330d41818c1b182630cc6148ab3184d0c0e1488c09180e0b14149c27917dd0a4613c82f317e909e618186a90d5a0a4414986a704f11ab61468bc08d5305b45e846a7971e13f45c840079a86001c6a246a39afa00146bf46a19b161dfc6c6469d9c86235c722469b9d56268c75645478a8e29d234bcef504be3bda18bcefd00123bfa18ac2f317f20c5c0b6828517a90bce18a8697051a0bca34bc16d17a51a3e6b7875f1ae11a3607e817702e11516536817b009612da0b6cbcb0a8a2f320b4cdbb1b9a373c6e08dc31b6a2b6c6d6406b94da05a4035816c8d0f08fc115467b8d821afc2544679800209cc33c46618fbe1fa42788661045a1fe454146618fee198233cc23b046119c6293869a8ccf1a5c53746659d160f5474646618ffa08b232fc55d0abe08a232dc4bf0451195e3c78795064919565378a010d250f3674583cd1d19193e53781b9036a1a4a0b1ca6d0cd206dc0b1822c835706240d585d28c9b18e43688502836f29b430281b70cd118e636a86d9095118de53687150c2e181231ac9e7165627ba319c98d16262652318ca2311e6279a317ca6d036a06f4333462d8baa01c4315c5e1045918a605d8355064d189e05d849d064d18960c8813d093a083c0f246238f1a1e4c114440587260ff61e383c904550e0e05480ad044d0e061c18381044d05d61fe8405150101c62ea81750ba101b653b806d00e20eea310c83f14e5187e231836d08b1182633c8a82849311a412483928c0f03cc26c46058cca29b2301ca75079203cc1ca45fd94ea0f2407983968bf708542fcc11d097505460ab8abf02a117d61df8ab9077117ce2b188988a8f3b4c76a8547140629ca2f8c88b110a08b22f7cab702dd17b63668a828bd7250c4a38a828bd314144f345cf91ee23d411445c3995e330a017c02f14d516fe46588988b7b14dc35a45bb90e22c0c43545b7908e29ca2dac75d137e134a2d9c871160a21ba1ebc3d7150116c65368173157212da2cfc6191255165640185948b3b3afc12d8ec08b372b1c0f34507841a141a2cbce8b1d1a252c4a6822c8b2b179446e454f8eba288c2a7458f845a1cfc423458d864e2b74191458b9bc637da2c4ce4f04b239422c2cedf0b09161e23b886a84bb0974774458584ba3b9a2a6c54d14e516064988a768aff1554537457d849229d22acca7711e6155e51286151255155635f86b88a5f288c297455391b613ec28645518aba14622a7c50510cd145651885148a9b0bf456882fe8a97264459e898e8a933a2c1e58e8c8a8f3b4c2348ed48a6b1fa457c87e68a5f1d74433451f910e2a0a12ecee304ba3b9228dc82b051d145e51285158c3a1ac2282c82b0a0914465248a608a1f06e4116450d8ba22c1c2e9450b835a08b2284ca5511e62652283c19503c9135e45184d68a0b20a4114417382e629b20ccc199037e08b2281c7ef0fe22a0a280c5a3160e168227fc8b911460c9a274c1ab0459138e3aa87de89b3) (ReplayFast.packedGroup 6 0x21c245ac54309f61742459c0b106760ca2457c1e5157e07aa26fc4df04cd22ae53684ef024e05240af86690f8a26a44dc89a1059922a630886bf0d6d071e0e381bb0d6d229e3e181470f95163e539847908ee14ac2c7489d89ca17842d4489588ee08b439f87369127131435a86bf0459160e2018582912314fc1494415882a0fda447c64509b629aa43ec86d10fa1ad2446c1f5040e07aa43ec6bf08ed2196308857e90c718742a18a310d6111a6509846914e5216e2ef85270b4d06860d081a305411096212842b0fbd20e630a86b69023065440846cb88c620e20adca6b02aa2ad40ad46c789521b2c36348598a6e177c2ee485589c2099a31fc63f0c7608a2429c7df0fc607240b1485186d60da4113484b82061c9a423c6411376262a2aac6150aa9211611684a90ea21fa2421ca730a561a540d6872a908314dc360883f8d722c4435a483d88d2118c4f64811816220422f7ca6d0bde12da41cc46913d11c7e1b7871e815f00c4057811f04d120de0798158906b08f4396410182021c9a1bfc37f06fa089a419c17702f608aa418c3751033118c22c4811841a07dc08e81f08beb17d453b446988d229d23d0c57105250d361a688b314e51dc6144828b044d1b1e28186c709511dbe6f28dee87e33a3c1f8476d9cd63a023b5ce6b1cf90f0672f8e3b07811da670a8e268ecf37ac70247659bd637fa3b1cdc71bb51d860038db08dcf36746d846a19b3a36da1e9c3d30d411b6e6808d148d4f340468d46a3873a33aa34dccd519d51a5e66a8cf086bf0d7c661412d825a327a347cc87193d16760968c988b2b321c64c45518aa21dc471445518aa21dbc70b45518aa21db470045518aa21dac6f64551867a1da46ee433d85d61b9c6e442eb800e1a8c6d940078aa20bac19e80071acd15463478d9e85d7154417587671a5915462a887651a2d154625387631a05129e1ce876119d90e761ce86db19ad0e761af86a719890d7e1ad839d19610d6e096835f193504b618e812d191100b6007800d045e0144265802c84b322b412c85948153234c1ad4077846602a403e819300ed12964158521046614fc2a8435d894e0d72102c4a5040909e613c87a0851b09e460b828d0d3630ba18ec279063a1a5c60c45478b3a151a3bac7750a8d1e6e2ce879a901b1dd43cd480b9d123a6a404ce871d35201e7448e9890033a1c74c47ff9cca39da3fece651ce91fee71983ec8fef383471147dd9c16388a3ecce0d1c411f5e7058e208fab378c6fc47d39b7a37423e8cdbf1ba11f3e6df8dd28f9b0ec46d442c99a420b223e0cd2305911efe67c8d0c8f7b33dc68647b799f2343a3d9cccb19c11eb66668ce2856f0adc65e47a9856e32ea005ccbb001632923d0cc17063909e63d0827917e11e865f68c04862f3bb418b479f9dd60c5a1e8ceed1de10e367758ef0814f029c6514345814e328215bc0a70016329a148c2b71915029e3cf834507a20e34053829118a51e7e15b8c8e8f3b0adc64643179dde0c5a12ecee104b9151e76885468f373b3c2a347119d9a1c423cacecb0e211676754859c8eeb3a9c2ce46099d4a18223b9cea30c110fc675083f08d3b3a7c1f843ed9c820fb21efce3f07bd162671e85890d3a39222c4c5891ca91dc6709876f9bfa1db66f4876b9bb21da66e286e79b5e1a8e3478d9a876335b41d8438b9ad60e2a1b0cd6906c11a866b2833c8d1f001c35086a31ac61a3c6b946a38d463602350c6a11b1d0b2669982c885eb34c417a42ef9a5e0bba1e9cd2b05d5001e3b383d3000e34a43738d38800f001c6a347679a261d9667f876399d21d8666986db99821a9e656839d992e0d7e0968c84863b30b4146412d8d3604b41ce835f189a30ac18e412d825a31da34dcc150d2f2fb4600416d970205b21facb7f02d90c5e1fa83170d2e3bea18bc3171e050fd61fa869b0d2e3be234dc3171e0116762ce8ebd0d363aca2cec59d1d8d18263048ebb0d363ac2304c59d1d890fc61f88eb90d363aba1f8c59d1d850fb61f6869d1c990fb62c48e5887bf0f7c34e8e4a87bf162472b43c187821a7472343c18b12394a1d8c3b107821a3c6bd43c18d4636221d8c6a11b2d0e2e1c583b10d1e35e21d8c6a31b0d0e2e3508d9486c30d841c5868f1aed0e2e3518d8486c31a846c9433d867a0d843478d7486c31a8c6c1433d8d423642164c2c9067a1b9c6a0433d800e353a17ac3f105ea1b9c69f42f5800e3532177c3ed05de1b9c69e42ef800e352a175c3df05d61b9c69d42eb800e352215bc2b70782029c628838a856f04b463d428d851a0ec41b0833d189d0a360968c7882db0bd40b6828d05de0adc17586a68c0f21e443a860908ed0e6653a8a0514021b6c1cc40eb846e0dac07780ea847729d41e486068463000411d83690461144611b8131020603aa004c0090a211d6e1198550899f08cc267457f832a15fa228c23708a11d2e61485e7184d1d262d28afd0b551d160f38ac103d5046612a83c901fa05dc079811889b3136453a46698cd229b2337c66f14d90ed61da8a768d2b1a5453746938d2629ba34cc69914dd19ae3358a6c8cdb19b453642f985f229ca398c0010e611d0e4968a768e8324d453b473d925e29da39dc92b14ed12be4998a7684bf097c257455b847e156a39bc84514e51cbe4208a728e5b0004118472b908629ca289c0030a25))) (q (ReplayFast.packedGroup 6 0x8cc113812914d522ae147891a8f5b29b430984af038619b23baca2314da0cec53984ef09ea24d4309866d038607040de89370caa11443ac891e8a6302c40f58211085e29b4447888d06860cd453b847d0eea29dc23e80b103d608440f3833b085e29b4447888d14e60d0c19a84ef09ea24d453a83c314d604a409283bd021606a433681c1037a195429885250e120a3c1138519117d1dd6302810b077a0f0c53a447d88fa11d449643bd94ee0a1456983bc885f08342c38a6a869b0cec539834d140229ba1a6c00b06760d34058808b12421d140f58a6d041e223c4dd88d109f61f8c42981b70fe614e44718478885b39b473f418d94de29cc0c6852b0ca9002e19d8a7300162804537400b81620cfc19d8a73069a250c4a9808b120629b44478a271bae37ec45589bb00150a964928a6c825f0e343cf400b816229b4447892314ee0cec53980b114da223c53581f71a4a32fc53a89151906339419188af0dd6289c76e8e69085a39ec2a4833f1b320cec53983c51a2229b44aa8c93068a32dc6648291193a32cc6638cdf00161eb467987b705921f340b18dc305023a742178de506860cd40588be91cb638945378ccf0dee33646848cef1a3a341417a8d1907160bbc6d283610fa236842c58dbb0fae37343fd8de10ffa37cc4008e071c3a38bc1ef8e631ce23a0c74a87730eea09741c6879f0b0a1c4434e8e911cfe39b473085891c5638647018def1bbe372c35083d3054a0a8c27986db0c0a19a434d810b025e05242e183bb02da30a42ca8933182609e2491ca6d062a18744914955995219fc65548ab91a60d542a1886d10f222aa481c9030e89254e058808b12421d145378a6d126a289c454495199a233624a7c9df13ba262a4a1c943067629cc5008a6e928f29b430886b7038219b24a1c94714da250c3f988d89287250c49a8a6e928f2484058808b0e89250e04580b114de24743a28a6d144e22a24a0c8fd127906360d6818d0e5524fe35a81b90d6124f639c8730927710d45364933841608641e1408b8162009446e833b14e6022c4998a6f140206544968a26926729bc51380b111ba0cfc1a6833b14e6280449688df0dbe234c1aa854311d621b435a890d0d7a1f144d0899b0d5a2924004895f13e5022e058802511ba0cec539808b032a29bc500892d144d022e05888dd067629cc0458a0114dd24be0fb8a6a91670a0c13e8226811702c446e8a6f126224d2012c02501162b1c3f980b111b229b42c38a6a811700943f9808b11b229b2166c1910326089a0fdc20b03d107d63f18b1d0fc9022e01281fb004a1fcc22588d1011626c453b843503e907ee5378a27125a02c450089fb13ee29cc45988d303f6269c4db82cd042a161c535489389e21f8a2c3c1f7023a07a2166c4f10a860b342e941fb8fe613c43f141f589e216bc3f3810b0ebe0ed2045c7f309e21f8a012c0b1004a02c40458ac7125e07a40fb8a6a811707d42258a27125a224c537402594da26ec2c381fb158e06440c98a6f144e24b4500846914e622cc19d88d3064a29ac0fb81e90c8a0094113808b060224cc53684fb036d24ce48385f110da14ea0fdca6d1376289c49681fb14dd24ae6548677195523b653b8e7b0a9220047418e9511d9249e6af857d1ac111f6511847d14ed224e5138a0114e622cc46985431125233611e8226885f38dc1a68e38878b357c3a38d6083fb14ec43681ad0d6907ee5138a01115229cc49588d3116507d62c380b11266234c2c38a27125a24ec56381a3124e289c49688d303ea1d742a1886683eb29bc5008a730676234c058854314de29d44668a770d7e28045398469144e219c43686bb0ebe06d42fa83b5078a10bc49781e903fa07ec0fa86991502020418482fc924f24f43ae89b1124e219a49eca2711a629dc49e8435076a1d7c2a18866927b29bc5008a73067611a451388d30162241c497853b03d221b444580c905f924ee4698a6f144e150c44949338652289c499892c87870f141e1493990e20624433493586760d342c74933867629cc5008a6e9263289c2a185af03721ad2497c11d14d524b64f68b3d13d5161e2c38195144e29bc46985431125161e0ca8a2714de22cc53985430b0d24ae44989278a76241a492c61d13660c54491c1150cd9246635e8918924307dc53548398d7e20e248fc525045124760fb8a6a923708a430085188837106c54049198d862a0a48bce071c3901e603c8708922b312c07a8c4882c70394070811702c5244e10a8911826e0792487c053015d094e129872c921b049c08885d2921702c419f832504ee09cc1dc49098e9e21c410987e8917722ec23b886c920f12a4116874f0fd122ee582853b1175241619d8324920707dc53548ab94da13bc45585d291e31d744d887e8858b0b1411548ef9d6a10d475b48ed901a1dcc12e8795071a16143cf43c387862a02475c11702be174a152c2a505621b7a474c1f70bf5239e0ca88a9160a2192472c6c10459238e0c585d291c31b042ad48cd919a29da46fc28304fa0ee246ec32915ae0c9246dccd919dd23664678b1d09e626ec3f248d78f8a2c5c3e348cf89e626ec3f145b589f616d2274c54310da131427485d69127224c43ec6c10d69161e43e86b5163a1afc2c348cd8786106c1de48c78d8214ec35a48b591a222d245fc001045122ee23b822d0e9e) (q (ReplayFast.packedGroup 6 0x256449f84e8947f15042614a3d9046209c1144a3b904e150414942d985b208e413588e28dc7342c3718ce519dd199605b82688707089c1c18268879f0f3c54043d79d163a3433283d6942b29ac0fb81548a1724fc35a850b10d503d607a8a6a92970f2c1ec8a770456252c50a4a39896639c251bca7708460ed2519c62b0bb1212e5398245145504ce099884a945b289c4f94a2b94e60c0454e82fa945329cc514824714e928a653983490601287e53b8741161e1cf250dc6f30a5a168a50cca0113e52856001822c94271d6439849cb8096272a508ca6d02de2a640b842e9937e0ba23c0c7810e61283e38d86b6941b086c1504a0b81de29d207ac0f514e928263708dca940f0cec16b88dc914f1f2c4538213045928162b988908cab1274058865487f30fe420a4a03995232ac0c3818f045518ae2ef862a93ff12b41238a748bab175458085d893fb042c30e828493f3025c115498d8aca169a1face7b10021ffc12e83f51d063a543b987950b0a29544c64991887e241249aca6d01fa05dc0b748ef915a22dc54148ed94e6280449a472f84c2249c39845b794e616dc39742918dfe32545368a6b190607041488c9d19650fd61fa88ec8ff726443fd43c191de26441e043f187ea0fc234ec3f50d3916264c885888f3b1bfc3ce43d3878a0f4a003c6ff078a05b40038db686c30f141b0438b878a0e2a3e6c3c50f99203637f8290825b05b437f812c814f1bfc05342eb8dfe0f140b682ea8ec305b437f83c50ec11a8e37f816d0d45129e37f816d094d0cf60b686ff078a0cf46ed459d82da1bfc2ce435f8dfe05b41af435b8dfe05b41ad431d8dfe05b418e40258dfe05b4012439d8dfe05b41ce8cf08f670adc3d947ff87ea20322a3c3f50a8d1e6e1fa879a8c130fd4304477387ea1dca3fec8ef0ffd1d1e47787fc87bf26441ef43ed932238d41f6457d91de3982259c8ef1cc5123e2b3856b045111ee45b84b284c31d1c2be8a72843f11ec20f8359043e123c13049f58ace15ac14749cf8de6273a4f8ca7504560ff412283928057054c015815893bf04c409a822687c70f8c4d1854a93b707b455781ee939b29cc11489cd0e72188209fc55f0c86215209ec13d027e089a4ebc0e509de18b24e7c70f0c821bb249ec75712791cae3978b170e55273640f88210451272e0b58ac302e5272627d89bf0fbd271e1398277044d271651389e6938314ec43549bd944a187435b484794a6211a4daca73067615324d7cc290bce309a4d6cbe90aca2faa21dc49d087526ae09b89a5841a07b215ec20f014607aa15dc2bb057a2a024cfc791133b231444c499994da08344c9c10702e126266cc8da0924f1ddc3be82288f531b0429b86b28c6b128c24c8634868b234c462858c856f1bfc3d483451926247c4c482b6868b0d1415b491f83823202477ce5b1202397237fca751892312c07a8a6a87eb1bfc53b8eb711de247a0b6c16d09ce0fd21e2c3c5124e29ca4c8ce39117238da4c6cef3062d262614880a6912b225453949838ae614f4149497f814608542c34161826a29ac0fb81610b0d257e051812912bd25de095897388420fda4b6c0b1120925ae094895a906f05dc41b48e9814623a24b4ca2511e627ca4b3c57709ea099a21ac435084626523a6c7330e9a1cc2337c66f095d259619d832e92c315cc2bb822882c329ac4ad803102c2056a0e4c213039221a24afc05112b52576412895692b700c41344149822a05242e949598bae044c2e84957944e24b24a9c5e109ca22744a3cafb0b4921f629b887c9287178c2f28a82926b29cc3a3852d0c4116de57e85b6925f29dc47989b1144a1d443a0821d0fd1249653689bb09f609944294047805e011c134492188460fda055ca7507260e4405583c28eb714f43ad491f937629b248ec75d126d246e11e88e2922b26ec27d87de8f871f140f087c29223139c134812914d522ae536805314da10c408381350541182e11482650c1622aa481c6fd03d2047453541bf860606fc34a48e384a21cb245fc4f10ee921c601a8268828f057c0a385a08eeb150c286466f83a61cea22dc45b08b119560fb812b03d1181e51288388b7b11bc540408d88ea116203bc08d00ed01e604480788b770834488418990ce24244388189045914c6513847d8a86219a233ce951d2e152473c8e7e886709dc13982cc851b39fc748427988ce097a07ccdef1c063862045c4a90cf616f2012c27901f20a32005c00b03ee29aa005c0b10016022c3a28a6d03ce191446e89bb03d60ca4219820f004910ce53688d309f6214c29c8552885f07dc535434d847e12a212bca6b023a06f20e0cca902fe32aa0deca6b045620cc01b815a804b02c400588dd065200944698a2703fa02c40de891d0e8a29b44dd888f128e24bc3a241bd837a02c4536874503ee29aa0dec9bb120e06a63f988d880170cec539800b140229ba040c53f0451002e4978a6f001602c41a6808b03d608440f38a75067610bc536888f111a29cc1a183350a6226cc53b847d078610cc1de83bf0216041407f81a904a2093c12b89410caa24d45368a73117e22ac11784f5044e19bc38481c1037a0202298c00b01620d34045833b085e29b44478a730a6223cc51189f3149229043ba81b70cd224d433e86070eba16ea32ac003045629ac0948079044d02060408654917f) (ReplayFast.packedGroup 6 0x1eda58bc035162d2dc607a830296df234448a456f816a0c8a19eca590ade1bb2175ccbf102e26b4175876314f20cf25b6c90111e6248453b407189f601c44294b6b997e26b42ce85c3123e0d7a38bc8f30e2d2da653684fb137619a25b3c69b0d4f1a9c1774b6394d600ec5b14b6589fa0a825b1ca6b01de2d86207815294f329e46d64b259db628d476e48179baa2c946ea88171bad2c9653982d71bad1b8e67a86e2833329bc3f687f30952149c0cc82f28a1f038c07681b514de1bcc18186670a4e143a179c5a715e616aa0afc2f302be2c943e44b5f8c8a048c53641998606066434a410181de040219fc0b1067e0c925a8c0c509f22d425aeca391d051e2e3c5879104511b6e320871687a71b6c1e94b5b94ea091c231869096b3091c1c74b57841e02ec4574b5586aa02941954b2d90d62cb44344b53845228f43984b518c4607d25a7c2e10645298e41688251026298c1954b4d914622e4196435b935a304c4d7835a863b26b418e4b4b89f623443f54b498b1236e23c0c8230f012d1e19d80a506512d163c1878904510c764d7831c9687234c2a184d48a230cb4557832a86ff0dfc2884b418c8e146259fc34f066a0c9a431c71510c52cde27c8b36967729d4115824509912cde2b68854966b0bbc6828d18889f115c22781e696670ff44fe49378c3a24da598ca7501e60f241c74aad8e022ab2595c0ef0721017617c805d06011886539852d0c41041608280ea85df12cc177416d896605b21e9c4b307a50bd625982f48f8312cc3e042c989660b22175c4b305d51d862598760867b12cc19e4b2994ea118c1b386909647289c4f3462194e628043104a678ac6299a590c5631146226258fc7a50e612c6e47989b113292c6610681e4962f02e40278268962b28d41734b0f8176159445a4b0d88c2097a585c7150c3a14dc3584a5593762952584c82514591c862a188d10e412bf6500881313d52be62b086f30dd9181606f80d514da13ec30249519a121b8c37b8950941f07a42cd8a0e90ef1d3c43b85b295e329b427d870f036d22d638a88b495df1e4427c87de95db3a4c734876a86f73a2c746894d06f52bae07280e911292ba62a8859480df01bc3484a3794ee041c51b4ae78272141a4cbc99b1352265a46cc16311b12b9641689e695c311a423189ee95bb29b41068137098d17de2fb84e50b4112ce69386fd1a49029e25980a7158a3272053c0a7196d2b166548cab192a2b14649437b9d160dec746493b927626c453b4adb8ad6215256cca6f140214b407a86f30605241624a82d312092b5e122838e95ab1d5427b822895a70934396457594da048415045718ae215d41144ad182fa05e45404acf8a460a4a566c867165221a2565ce951c0e3a0c70e8aa914712b0e641868f14d632cc65a81c119261652560c0b103ee166e2cd81e895770d54459858c8e8f09b43a347058e0a2ab60df822c953b289441c88e50d6d181653682650c090c5653684fb0629220638685610bad1ff638d820d0d691efe52982af0e1a1584376451f9102147a3dbca770c3a26cc39d45e38e0e178c2ed4747866e0cb218aca6d0e2a0c5237fc8d10ee915f63df87b719f633f46798acb19c9062e2d2818b0b45154660989ad00490fb63c487f1134e13dc0fa43c587da0f121b0c3ed0e8d0bbe17783608967029c65c43c589661ff21e0c4b31ce50ec62be8e151c5905b61e083c502da1bfc2a8438b87160f141d88daa951b0e2c6d34589871636922bec5890af90f7e71883de938702f454e493b938624ea37ec6fd14dd28a606f88fd0e5d273e2b089ce8f5b1eb453b4843908629ba48dc27d05a2246a502c81315190b9e1738a76801326e400449d788d228a241bc83714d525ae07189d6927b1ddc49e494b86d2246a481c6f3120525063c1894092172b24485488f8c82223a408c49910211e8629287a084ff09fc556413f8f1204fa050c04f01410b661be82d8879f209c50243cd9d163a341e683ce86f70f6c4a5413386f604ca395c72b14e50ede056896a812b29dc0488095076d020e13d80828d1f1e7434744bb8e361c3425d44cf8a4615042674ab98e36083c35847998f321e5c114437986f20dec1134ab7817e0c92559c75d14ed2ac65118a76955b0de44714aa99c5e0f7a260c8ff09812a9e27d8604826b04d4552c05304d12a8e536870b10a52a864098a0112ad2a7e4098a2710d92a464098a90953b02fc113463586a6124c19640cb8162032a27ac8f30c6904fe27a813e953319bc1164a978ea60a941164a938e3622ba548c28f15192a3e0ca808c951b2804516483186e60dd411344dd903220c41b9822684cf1374133432f86aa0cba545c0bd0e112a2605980b7044d1fee3fd87468143028408f895a950f0d6c1af85c30382324a53eca7d0dd629ca542ce1914ff15f47158588830b32a40c28caa94fb383c1898e10943b28744a14a7b8a92165c53b4a799b822b6c6e147698ed20f02538ca81083a05f425b4a699cfe39a473647e389f61f8a533c8cb14cb228444c449f8eba127a531c33714e5298635a8b0d0d6511a62348a6e81ff29dc1e480ff07790b9e4d882e694bf08a451dc5690a4228ea52ec1250252089a52bc9b314ab09944c54093812608aa526cce50dee33bc6824a4b817a1dc2346c68d14d9002638e8008948b26a44dc86ac9487)))) (q (q (ReplayFast.packedGroup 6 0xe8449248e386a20f0a39bcaff0e6d21560a585b08acf159c5334677995219dc65547cd94a22c223e0c2dd11c5099e2b580c304cd0dfe0cd801306fd180647b86008efb1df42af885487171f041c542c985920e2a1e8c2c90f99097612e83d0871b09741c647d597021f525c1cb811be92d465c08df2814f029c5c242f59a3e0bd258accb5170507860f08a728e43206c3904aeb81862d42514c0ed15d5207623a8b148eb70364514472f81b2037c397452586ca0484201892084071bf41014483903a14920cbc375032d097e241825e82bf14843ad4127824e057a48dc3691235250640f894080af13f402b402d825200b25b9c5cf16e513ae1ec883289bf13ac26f4bdb85a60cec46e424b84961cb208fc277023d2c5e53b861b10ed047e08f8b16973b2e747454bd785be2f5a5ecc70b0dd92f5e23f8831032d2b3e5678a768d4f34143534bd59bf6380a3ccc0e50f312f4e16982e48dab065410786d497a3186c2d74bcf8c361aca5e6c8c511e11cd63ae8734979715a42b68228979304341144bc7867610fc46e4bc591922e2a316c5390ab5176e31585db0c592f0e24c819b11be11fc36f4b73968a2dcc114471d8e3a0d025e0c5c30d2d18a61368628977f083c0ca88ae977b0b4c3a345f394a21e1446485f2977712645de496b8ee61a744b548a18c462eea276c8a10ac613b21c9c77307252ef60ca8b568f6f29dc518875911ea1eda5ddc75d16dd2a5651885430e2a1874358415782b22a540ab429185222e0a561cac317052d8e53581f7024a2d8a04fc6f71a09027604f809d1501210e22281bf108526865368c9503820baa37dc337065511ee52089a10df611ea55ac9c710e11c46315865f0b510fd63eb8e0707e9181673687731cfe151c748812f84ba04ba2c2ca6d0e2a181222fc8d30a190e4e2a3869d04ba1c441e88585062d02de53a8691156a0e4a016c0b70059097e206845f0686080412f4101823604025dcc73f0fda1f22580c4a3093228044f44751960203c2343ce8b1d1a165c1ed83d90d0d074e53b875103a61d024c6c8af0dfa26325dbca5d03cd065e08d819681f303e453f4bb587b21a420ffc17903fd2ece1e08e82976320c433c4b9f89e217524a2c945128515462a8831d11d22ffa5c3cc8314d629b464a81c1173d05260a48512941328245c34baf8162136a5d6cdb51741181630b860496c329ac01d8b6083a708740e9495f8506257a5d5c523051d2ea61478ba784ca1c4a1face1d0ff62aa451c83f48127347417a40418082024a5d2ccb317052e8e2078a749307049408245258a4a260a5d0cdcb170d285601d8a14973f16542e142b9857200125cec60f1d192e6e2e18cda9733170c34d412f825e1a745cbc7110b092e566d18db48cb729b4132865a97271a6c1e94b91924618e2177cd1905dd2a665ff8c13135e1a8a31cc7ad1531183e1ec83db045507fe0ff81548c0318043078b40832f065c08044b58c7212d25c7ca0112d12e2e44f878511312dfe23f83228f4308a4373c53f0f4112ce37384b296e71ce45094a9794ee28c45368a970f6d2dc643d872a8e6b188c5bb45b788ee1cd42db407383ca01cc0f34843908608b2592c8d10a86175a581ca77144a2dea4e0c6170a312496348839508d22dc2489c0bb1225233e43d89c08aa7234c536826509f61c542a986370a6e188c492416394da058c467487790ee29da576c8b911420c92567c75d16e5299e2a08ace935b22e4450832692d7151c3888b24868323541a048bb9b5a368c0b48db5170228246f988ba8a47148c3ad467f8dfa07b20e9c1d315ed19de33b867f04591e66315896b09de176e58185da89db1e64464889884cf13b41578267045122ee7038b871c3a37bc4d6487794620b9a390ca510e0b1e3c53343eb944a24b21f3c8b11399054e2d484e702a501160228a770e410f765bf822c808b0f741f583e70842108c5368a6f0a5a2bb44098704805f00bc02247058ef629bc50081a911a2289c43b88bb0e0a23943088b8a840f07cc10381ec8ec31d842594b378f0a190c59b4113822616825bdca7716f608a25c6cb7314ed225636086bf11292bde3f28af70fd12e2e37e8a0e95db108c05d8aec841307cc10481ec90ab13dc42a4b8983e608240f441fb83e607ea558c75d15612c9612e8585025d2bb62b288b514d92ac6468854314622b32543ce791cfe2bb24d6ce031552386451c8a7f1d0639b474a8e7f0f363a4412e8609025e1e563ca8584902f11a41c843dd94de204c5298a0107ca0f741f483eb07ce205c4e78a6c902f2db44908ab113e51d8e65f89ad150d05b640b89ad197e05b21facb2507e912ce40b8762800f32fc4d684b3000d1f5640b87d48b17205c2c5412d935a04b23b0c9ad197e1d82351c9ad197e1a8a253c9ad197e129a2cec9ad0b390d7e4d68cbf06bd00964d680248b8732fc2e1439d997e26b41ce47b3997e1eca15bccbf056e332c671425d964a09722c2cb250b092e1e40b8dde970b32fc6644b83997e331a5c0c8171bc12dfe3a8884515ee1f925bec8d109e2241a5bdc5cf0c361cea5bcc4a903e92dde4688aab89ee1f7a0f0c14708ee08b40f087368c9b1d743a044b58c9a12d42814045808a09a22d6c5610c5616b2196c32515560cb25bac35501760c8a472c6bf11c900b601a802c8e4f03bc3934b739462) (q (ReplayFast.packedGroup 6 0x13f40fa890314d619c434689d907c1072674e878905021dfc3e18e9d0212108c09b87890efe0a0413a896f0362042c2ac85050c1a150c59784fd05421ff427888e511a22bdc4b18869165e078c0e48af3114d1f0e46887e68a3329cc19d807d05f106c674e878905021564282823714961dc414582890efe20ac1478b2f0a863a7409b8237093a2af428c81b112f63a7409b8237093a25e44ba870d03ca30fc0ce87c30d6525e6386897892f7130c61f8a5315f1146674e8137046e12745a0851912f625e2519c14309b125e661f86b30cf62bda4b7ce9d0f120a043bf8b6e916f130c35d8a8f0f871a244f747899d3a12740848a6b0a4a29d239ac4a915ed1c0657987c68bd7149c38045db9d3a19ec35e86c303ea258c4d389b711de1f122d2c20f059a07921f7c4f91376134a1f0ce9d07de0f844ba897113de11a459d45599d3a15643bf828116ee25ec3be455982123a7409f8a6d093a29ac2928a74839307240f187c686af26c439a4109904a3a7453b88f3171a29b44bc80c5105220ac3c4881314e62cbc4168b5512de19244bd810d021e04243a0855914d6307439a849d05022dd42a183570e8e234c2ed43578a86178c140849d06ae1c642d28b4d115a22dc46985eb1465169632a87c30c561c442d28afb14dd176e5a185d9044218aa1abc5db06ae2d343e14c1d9d3a1274062871b042a1cd414083570a221d1c45c87c30bb52d563be8978957b1c6c10684c292f329dc4798b170a091e2674e878912f22c0a47bc17100520a8232cc65902d72af40b5488986762d523a4c10b0541010602e80410601084e128823083a3074410987e08b571d242d585a504f622e417c459f91ee26cc2cf4883910622245414b73937e2d2a3b5ca7716e608aa121ca750456090c26443f18ed60fc204fc09f05dd16ce46285b28d3b2e5c1c9876d183a1a72628c75f10692cae70d8a7e950f29b4419822b01fa2842402ca750806200e5958a74872739e47378e7f150e3a5c1c9434b869609e2163c80510060b1a552c6fd03ee168a2fcc1f70bf1132e11384cb13bf277c5524c2994da0474614495199b233d44a84c4f918a1e3c3ae87de989b1dfc3c2858c989704745354c498aca0c8a1cec8d311920ca20acc9a302b1027e18e879d193a2e9466d839d013e29ba0ffc1ff14d5311e19d832e988b1c3449845ad81ca13942d6415782ae29aa364c35906a22b42363c6c90d8d12ce6cc84b2980723246014a03940629aa621ca51104a18c22fac77b136217d22f9c8a3104a17ca620c17b009a17ba61fc9c3059a2c622fac75d11a21f7a206ca7710a217d213cc40d04f130f62448493150130ee1698ae498731dec4d18403163530de51285370d7530d610782cd115d25de2018976986728d42a184e8900b246440282c696e70ff412783be888f111c5b9406f80de0e42248c35308e61242618c10b0b5d30be26288e48cb31c6c32c4c2d8e1a1bb2615c58b0fad13a64ac84e898532b440b84c279402163a612c23f07f9308e09b849d07ed30863af83ba983f234c1aa8a42983b15247484c1b8436131a146ca771cf6152414647378b1e11dc39b438987120efa3d0c4470f41196608586590541306629f886686331c3418c4c178956284a2b7c3550add2fbe6678cd917de29ba49ec8f912792f9668282f496231a6c18e8b868b031d0458885808c7f18fc56d4a1b8b122f922b5c56b143530562a186b49823294c5484bfb8ef22fea4f2c9e513c6262a607c01b003200740de4c0d9b9a1f5254cca99142b0f4c37b8a6e937b06cc2d746a394de1a8c37b83d292472e4c64a45878162161a485ca1514d50c0e37e852d0605071e53b88f3038d06065368a770c3a248c35881810d6d145e24c890b175d02ce0ce80b3115d12ce6d686e10965071e53b8a2514da187428b89bd124606060c081c6969f0d5405d88df169d302e19a83c298130d9c53a4c07833a066c1dc89c70e59033659b80cc980b33645264c038a8621b2423c64114a6211c37989f517b12f7621f8bdc8cfb11dc33e86ac8f8309f43e04b8587962ca2337c9950a96190c14741c7895e19bc0e3822c8c4333945c243179162188212ec25d062d263e3c28a59131d21ae4368b1d10d50cf6379833c884b13f42124bf197e229ba600c70b17d91f2608887c897fb159437e82f296e30ee45d745b591a216d24e4c75d11a2272256dc4f915b514ae2958b708f33038c3cc4bfb91961c3442088448b7f15e42df48458952211427884b087bf38641ef4bf99386141a197c0a5065d2fde0958ac097eb2a346dc4bf39c360f7a5f8c52d0de606fa5f6c6110d7e2fb2279c4a9120e13cc0fa4b05960a1ae2015c0f500552fbe34b809e8f3f1874337464d94ee288c326438d871a1e7a5f6c6b9160a22a233aca4d05dd19ce33986751505286e45884e11435233e58e88ce97d714ac29d855a97d309b41974481805a0b641dc40af815e120246cc8d914d92f9e012859497cb36e45f1cdcd16a12f866fd876497bf0b4c5eec33706592ede16e82df13862eda584c7691cde39fc74b87730a8e0e34584879e934b04744d24b9389f61c5437f4b8594de333c37b8b92970339bc73f8e970ee6151c12e831716132e5c34e8e911d261524733876a95ff366453349418eaa2502517ce091c390d06517834094cf1a843708ba08743) (ReplayFast.packedGroup 6 0x1f060538c83101906c60d88a748e6f1cdc53944ed901e13b21afc01113bd027e1af809e8b5b038c2d647ab81b2305a3c4cadf176d1d4e4078bc484cf033c133435781860d5a2abc55714ed1c9660d8a6c8dcf310453646c795922d3a295c52b14e50c5e18b8a7287272e041c9434b8e1a2be2135c9ef165e27a2109c26b04250806100834a8d6f2c1435b46ab8506243a338c81f127911ee4fd847a86831c641a0437d86fa1f022b3c8150acd18fe40a86e682d305a47074625832a081a310c49504ea2f7a2f4c0cf01be288c2f44019803a006450145ed8046007c50145eb94da04744cc45a788d228043678a7315c62d620a9c5a70dfa054a2f1c83302ad00fe536804b02e600fc06b45db84fa0a0c166827d1166297408245d78dd6379c3b2447d946211f22cfc2550e4515d612980c084b321fc46082588ab3294c4e74553893a2fda28ac7711209123e1b6858288431c7c2c143e98fe6144a1bfc1b317910b1619c833115a107c619c83310785078e12280b683171ebc25487ab031506c63078ad7045505a67088a7d0589058e315822d0a721762084c49d12d903062cf8a7680570424430885d102629cc4158b2f105a20a4535802b017629d4537875f1d3a127405f80c103c608dc0778229027e29b40b1828107da1d743be8ad514ee26044c387750baa178c1bf87190bca1b4c4f741638a4a2aca015ca6b021221347088dfb10c2217441288131bce29cc4158b2f105a20a474e802b02c6127409581f717fe07c41328a6d14ea123c414882d105620940848e9d14d600ac0b1881314e610ec0fb81f11cd229d44268e111bf6379c6cc8d11199e2ffc18e879d014e33745618951012616241328b8717de0bbc6d0816916a2381c70e87b30afa0f446dd87cf0b161fdc7128aa9078a29b40f981f9093a1d7c0d8891307d21d7407180e714ee39ec2108a7b0a4a188440082890516175a247c48f163206440c987710a4a2aca0f8c02b14d6058c416881314e62094084884d1c2237ec430885d1bce2cbc0f881631d3a204c5398825005629ac53781f303f20424430875f10562cbc414875d14ea0fa435f84210d6618343be822883e307dc5ff8e9d025612743af8a75091e1d7453b8365172629b40f88b18891f344421d8d99199e1ecc18e879d014e33742be83d114de1bdc7128ce519e634240498589091e39a453a89af18260c74537812b093a34441f085491b5a1d74370874f17261f4c73d8a6d192a2b0c2c5852516d61f5c144828b17de18843fd82ef100222ec76483b903ca1c6c3fe88bf11c9123e3ae8a76884329dc1b2849d16ae189410f81930346069c3b8828511c616321f4c1091d3a20b4412816303621d7453b8a751cf638946fd884d1c22204c6f38a73087600ac5358e690e9e1dec537886107d215243708d111b32333c3d981f717fe0c743ce80a719ba15f41e88dad0fa6162c3eb87fb100229bc74e849d035229b456189130a4a33644a882890516024c61a83b90b12293476482ef11762e1c31043e9845a2394293862b0ab507c60d38a36830317ac537416380561bf441588290f7d00ae0b1802b14ea29ac084886110ba20944098a7310562cbc41688291d3a127409581810b360abc1f48e9d025612742cd84030e361aac38581f114da064c0c887710a4a2db443b43e987d23a74095849d0b36100c10681f114de064c0c886f30ee21bb42928b6d162e123a1f4ca6d07d20d943bd863f0a0a0a3c53789c10c2e2b8445b43e98eba29da0c0ce9d025612740c0871b0e1a07a20c0ce9d087629d435a84c3127e060474e8a750a2a185c53b8b4507c206a43a788e514dd060653681810256127420182150a1a0fa453b836512421dfc3ed84208303154c536810b1d3a04ac24e84030ebe24a41b283e1084624841dd85750efe1d3c1fe84fd047e29bc0c0822c8aa71d7453b418189ca176a0b1c02b14ea29ac084886110ba20ac59788291d3a128c5298b3d148229244c2898712ea04ac0f4859b0e36130c49f86b5084229b40c085ed07c2058a210c10b0e361d7c10a850d07d229dc1b283e108462df461283ba87d31d4c30d862b0ab100ae5358e9d025620a4415882514d619c40018e9d14ea0424430875f102629cc597882d005624ec1f483e50b1a20d43ae8a770842149453685530e9e00bc53788e50e4a2982015ca6b0ce23a7453a840302121b1c535867100063a7453a84030212218442e8b2f0efe1d743a78a770f1220a441582af0f862b6c282828f005627023e1c01d003229b441989990a8a2204622862a8f1307a42cd871b0f121ad2363c3f706ca1d7453b45ed9d3a145430b8a7704520f8457589070fde1fc436385ec8e4b0b34392478991ca29ba2a2ca6d042a1512338c49d1d39175e1dc8ec91175156632f85d683c7292c05e80bf13861c7c41a41b1893a078a084c1b114da3a740848a7514d615644c283e116dd15662ac8505036229b4537881314e620ac147882904ca27040848e9d14ea0d9430b849d165e20b457085430e2a22da1f0c365093a0a044bb41e385022dd20e4c9bb16f106c65378e9d0f12156428282371496127459781b10c1a06bc2a181c90cf612a43fe89030a4e1a620e4ce9d0212108c09b87890efe0a044b781b1021615642828543035e08dc525849d102629cc59781c9047e1b043fe82a111ee))) (q (ReplayFast.packedGroup 6 0x57c0ed8a47149e08944688a6b00021d5402883b8844b08a4112874f04d218344fd4269832a1ae42bf89e911c908962a1819510de219c4e8822504d21a940d7866684d31ae42bf86bd0e6a130c33041db91a229ac2a8831d17fe2be415780010eaa01441dc41d19926327446880b50ac229b427d85430bba164c0e887ed0e9e1dec5a541d18bc218ac472862f0d3102d61778ba5158229b405a8a6d12be2dc42618585027e000452f40b58ef624ac27d87e30fbe12a433d808b0a6e177c29388570ab50146433873513a2143c2bf404995860bbc3848b871906012464985950b8629ac53781a106e6014456182ef0e122e1c38583dc80a301443bf80b50efe0a0c1af8a74816b0ee413e835f14e901461778a6f195232ac34081cf03a20ee424c822f016a25544958ca9089a0b4c1708a7300a20d540ed4051864e22e4191805104d2163c39b814d028a0cb2226c56f03b50d7e00c88d10e1619044ef84fb0fc62454551867b0ebe08fc29b844d16650cb61308816864718fc27d858506bd0746320870b05ba150c564832d1172135c3798af90ac202ec42d8a47149e2dd4191867711a613ec3a785dd03a2287443444d78dbe0d540ed435f8c46138a0edc70b09f62344269874f0eaa19dc0ed857110b1076e31d8636839f003c00b83b881af2744333404995860bbc0ed87f915860bbc3848b8701ae1fe456182ef0e122e1c38583dd03ba066c53786f314d6073c537819b00921dfc3b88846839f163419184d714e611fc296804f0142244428040d78e160f740ee819b033a29bc57d8a6f0de6073c0cd870b08fe0b4c170804f14e6035c458852d11ce16b42f38a2906bd2bee191877b0ee2211a575c8b30d562dfa3fcc1950342234c5618709170e0bbc320870b0ac229bc57c8a47149e0d542a18c0109f61774315874f03a21f8443487f914392b8e3bd84f2941b1dec483473581420a0c3bf873483432b8c0d083b914de283400082af02be191c324850495c70bbc4dd8290907f20fc5374a0d94de294c1a5483f8302274443e44c386aa2f0a1eec641067a29ba0d0c1a1009e26ec53641a193760a4417785430e1a24ec0d081cf0542042c261437394ea0dcc006806714d60f7453682910e122e1c0128c13063a2ffc05088b311a21dfc1b38a770bea23c42e685c714de19ec0ca883e92eb29b40838a0c87bb0f7453b836714e90326535805d05f220cc064815486e70ee41b98a7485df34444ba82ee94cb203c5324815993a2e92384ca6f199e2fbc0ca8708803b0084011801d14ea118c40a4adf832a269256dc367151d1b6e52988f30db51e86511881313e50d0e1a18c0a89c7234427187a08e8729dc39e8b390e8525ce137897295af1c542a186b0957b33cc6844ab39b5a1b845d649df9376277a07bc0f702e524de3158ab290ff0eac43f4703936624da377c6ef0e0503ee07d817712f5259e3bd8844919f13c446747878f0e259a559c6f313b1209e4138a6c83bf077c53a4aa7822e1fa254fc5431192131254dc6f30f7d29fe51d82af067929363868543127d28de5368055142329b4081882788620a82125c827183108d611a824a8c5b234447845298a5218b238fc10b12f5198e27e893b0cc60a820efc0bd03be240405f871f10a229dc5298a11105620a415789b10e2528464288a7714a620c4480886093ef27dc50b892c8d9f103c36749fb845a27a631584f10bb912ae25582290eae1cc43d28af693bf2a9c536472f91f21d5c39749d98a4e0bca013ca6d02f6056c01385b092e710044b9492188022482448c6490ef91b9647f828f0a0a22422bdc46908c609aa187c40108560fda17bca7308ca0c3c17b41df83be294c2bd8a6f0de630b20efca6b03be076c32086e50c92191c5368a6f094a08a400089c3020230c4393487b89562182316c5df10f618b2381c703059d06e60da81b8936f1c6c3868586901729d4231860f10161364079822a901729d41228bb4837306e4333479f8f3e29da392c80b072513b647f84ec827729b409d804f0e490c664688318932703d45b0498785a62062248c211084e1242493c813140e29ca29fc8d10eba24e443384a90a7e249c5b943dd832a218a1afc8e508ee2fac11640ad908220e404583dc806702b4019835e92f729b40b88a9b02e525e65588a7292ef0ee422c45818b0229da4bac19514de333c602496f84521d545a9439582522b02077ca7501de0dac1ca496394d60474485493d8e46000c0b4492994de280429686949197232c3bc8b20924b1c6c38581e88b6711dc3a7880f0b650f1e53a8245078e249245dc8c709511c2667286f716cd00be145802e810f01ec043870885130a2c14488bb0ee1243e11d81e2920b269c4db89189177040c45d48e384ea308a467c7f3096122ee113871f0e4d05760bb80f302b922de234843d13dd224e3f9889289b7297426d48a794ee26c432645d18e36150c2e8488191e626c44c5449f84da127a43fc3ad0541218651189e690bb29fc5f08e1a8f23294441288c511461e442b68898903f14ec43d8a271026233c54f481594ea0d9c0f1ca7504560ff40f147f788c629d23f7c10b020e1ac23e5c2d3188d1c065368423132514ce38087ca87cb0f94508415794d603cc0bb81568a3b141431842938a3a14cc14947db824224823b1c76314d51f0e37e86f303cd) (q (ReplayFast.packedGroup 6 0x1952183c40706790bf660686610b510b165398ad1058a0c1c17e466799060c722dfcc930b7d16ce5f185b30cc329e46da40338066089a32dca6f14e614b450084e510850f9e27083e68cb31c6c38781e48cab320c2ab463f892e0db41fb402994da04dc4cc802915b9036e5ce80db07ad0c7618e8ba5162a2b1402845cb8a86172a2fec0bb042a0792121c5fd04850cbe1978a6c8c7729bc59a86f68c730dcc4194637918a0622317c3d314062e62035ca6d00aa08540354601982626bc2ce45e7974a247c01245e58a0a21822eec8bd113622622b7cb99123e15ba2e8c8790ce619f2061c0c30f162aaa2e5c8d11599171e0288b988b872d6c03789f887cf0f9c5394025804a2e9458a8ac517cd16fe2a88c9d162a320c5f3443d9906155a0f7c7b303dd083e2bf85930afa143c1074303860629ba13ec43d04f904b62a8812c8b67373c5a845ad9b9e2e0a2d4cdcf0fa9169e6e68b82819b2a34066459f951a36ea2c4c589019916563e08cdc856f1f0415b40a7814e33722c9c0a719bd15fe05382b68ae31d8c34b456f8ec61a6a2abc76319b50c7618e868e8a7b0c743ce4025804a1a3a06aca6d018a037c06a89b30cb5148e5c88a76822b045453b428982420a22082ca5d0209071e0e38a6c804f009c535430f84de0c3a271c365124113363c5896e8943169c53a411391f6044a1afc81b06bd07462b981d086af03b42d94347904a249a138c2150ba100ce138803284cf031413340eb823603aa170c0cf0941076e49d81da84972084291401b803629b20d0c347034102e6464824a805f02e401742c9818a0d5a091c7791339028e05181230592294c1a54123814629ac536812305920b84323864914d607dc536811f0de6294c53a8b6316c22b64539843f048e14140af87bf051e000436582f58a32089a170c0a30f820a442718c13004a2e1c29e838b17de0bd2164c7c10522337c2718d110592024c667895083df15f40f740a38146294c4e740a38146304c012879d014e2b0c66f84e31a220b240498ccf12a10a4e0fb82e0841f024c16441ef85260b22051cc83101a029c2ac8d11099a17cc2ac8a6b041e195409f8bbb03ee028c0f78191086612945508a730aae289c14784a303aa279c2b78a750a0a2c4c4c989c08adf279c4148ba68aaf0e544c841ef841e195409f81f7014607bc15e86450aae129414744cd899a0b24049850f199e33722abc4a313761c4a2aac9df14d91546012879c8a7b337c66d86e28a370ddc3ed450f99ca1bdc55e44e3856e337c2be415d881e057226bc5051389133667282b70f7a15f437b8cd119b90c0e18181e6815b1d4405640eb820603aa265c8b109c22a92253c4a714290ba66d68db51411044e30c82e88223044408944c387fa183c45344bf94da1c6c0858658822b29b425f86190cda045431c4189889a06221f8c10b0e4d0d3653a8e691cda119c3b985470d3a097210dc5810aae0d34405408987e22e5a03dc07b01120b540c98a8a80cb0194536416b94da10c4083841f043601540b544a181be14143d544858a862324433444d954e1f7a1c4c3890e590b96009800d087e0b920e3ca771366071a212c3a30731107e5368055086225d2209ca73102623b2208c7150c2e16ba041c05d01060be21eec227006a132a1b9c30b060a2b421afca51171d0cf613a849507ed05c65368173084a05c200fc26f026e0c3a00dc1210046007c00d8423150d04161668105044d0bfe4a385a8813b0e34250825c81370be417f809b01390cbe0b582a0865b289c60a432382422db42018a74862b047426642e18256166a15ac51f0ab50a4e4a8809281f729b408e80fa84fb11a445b851b1259070e0e181bb0cd509a62f288c30bb1089645c88dc83b713f415a84d283af104c20f8a8083a320bc14941cf8b3e05a20dac75d137e2bba0d0c1f9090a104458640cd8f9e1f4453c8db880930124609802515861c245c98b86814b1d745b94049814a1e3c066829114de0bbc0248a7703420294386833d1362065432481b517f502960d080cd05221c245c3831d17fe0bbc38681cf14da012453b8a6b14de2b24052877f136222440ca8841036a23444b341b593621c342aa86010a7a171c2e582290eae1f7a052c0a5014226444bc41a1819a0a443848b87063a2ffc0e78a6d14d606d40d08a6e836b02941aa86ab0772005424c8aea834303341488709170e0c745ff82ef14da29ac0d0870d000229fa0d0c6ab07710336024819510c629da032c9bf0629014618e85948093012453581290772012453580510ef6019408e8a6c80cb00045af89bb09f6047431b865f11a229b427d871510b2214a028c04900ca320c4068a6b033a297409481d7023a0bbc6498ac3193a01445d2831d17fe130c536892b14de2b2446f847f06fa1f2c197826114e626ec2c280cd114a1cda024c04914dd035e2a188d10bb902d6083882680a3320c4068a6b05de15441488c9312aa2052024c04915920c745ff81a11906203453580a500a21bf437985fb0976324c64e88d101690146024831d17fe29ac0288715136e29b2028c049063a2ffc0d08c83101a29ac0e880490ef629ac2a881a100a2224419e8a591146191c51e85be80a323442a18195107e01443638893120e1afc2bf893f036a035a028c31d032a20fc468854314d61544448856117fe) (ReplayFast.packedGroup 6 0xec2a18897138e14b41388959148613f447283830d7200044e88229035e1a4a057c2af14d607dc08e851701622ebc16f84bb0336271c05784fd0dfd055624c81548a4330bc3fe4155855e29ac2c3821702aa29d21e7c521079d23e6468857709ee09c2471c2af11d229aa20bc4171845169e37085a6919b1b8460642b985720c2e182830b150118be6f38a73150a2cac7078e1114fa1d94186862f0965226e3fd889a848729d42078242870b0e14535487b927a21ea461c4311269025e5398a75048a025a45ec37310950e662008398917737ec3de48b58fb228bc1b0886e90cf2004433485b8f36216a417c82f04b9011e3ae8046914b224c12e48a3923e20522a6c025123e04b21ddc3bb01fa228a189ca7300fe0c4c2a648a384560c34425408191a202042a7483f901220fa41cce6d0782205c233879b107122866f787bc9137245c43748998e6a0e32449c5471123202440d85491cf121ee54287731cda119a43cce6d102d21d66d686e10fa517b63aa8530803336644a88cd901261e7c3ee87bd0ff637bc4008ab30f36368412e878b0e6a00642f6877302d22b2a15dcd9905751ef63ee8e030ff61ef4437c8011552219e3cd8b5d10b7097474a882e90b3245c42bc7fb155221264008b5d107f1e6c74a8839871a20be3b98734900f2f9c45a8c94876338641d843c18782201a410c3c11d09206e51c8806902f28e474247ff9c12387a3eece070fb91ef67038e1e8aff15fc3de42b7856e1ef22bec57f0af91e6e76487fe8f2b3b243cd47359d921e52393c73514e517be5388a6c84fb128c13e44b78bde12da006c00d1569174643a85d08cb72bcc32d415d823a0572062c72714e502d605a8a6c80d701ac53640c3818a030a2b8c36512e50d5e2ab85708227044c53b40e581ca0d5a133c79304cd155e18e8556900b29cc02e807b11990a56535826d05291466539890110a215ec16a851880ef0b5403b466b938e19aa3e8c36508461f421facec907ea19d46678cd883a711340e9822c8ff326ec5a540d78e1a158406b412f9d2a1dcc7368547051a04ba078ca3101e10e16122838480db01b408c4097812e212a2e1ca7300fe21ac18989b4825b04b45d242a9855220d214ac03b0529055612f81f7023a29cc169803b081e170c0aa42ad855a0a8c1954295881e055c0ff82948ce3103c33847e1964e1f82330cd990cc11f96449890689a72344269466391a21f9a258c4b10cc61fa23bbca310eee22ea205c7550fd50aee6d08ab31bdd0a565398349048e0a5420582bb00fe0bda25bc16f096e042c38d86b08fc7150443340b9944602e2025c04b02e50dae0c8836b02011bee13686fa86eb0dd453a40d789e2178406b47db833603aa3eac33705a62f4c1ce849e85ff250c17f43c7878e08aa3e8c40111c51eae4728c368deb1bd4541479f9b3236b43708a1a8ec720f440146619b422aca263c4fd09f6131a2f1c56f0f550e1e2b080e70ec50e161c383850bc516b64d9879e8237169c33085ac81ef046c07b40c994e629ac01d834901911f3e02585b08f6736b45fa87b28e831f943a0873b0376062a39bc4990e6d1f2e3208bd887eb29dc53a85491cd236b474e80cd17ea1ecc2c583f48f93368c6da8a0882bb07dc01d815c8f831b843b047b38dc22f8a08bc1170f911a866cc8aff0d4216b2078c7770b9203c23d5c3d309651e9e236845882430484183473786ce1cda3d1ca2315f91e76500881310911e2e5e0863a8ef3228c11245e7993a179a157c4a5055d1dde51888388ec703a449b42af8de61c34529856101be0abc376475794ee1d744d8874103760b9a28eca7711e62c5c28e474b8932077c5e946df8dee2f92247c281092a123a2e1ca73066e1b7a037ca7514e6118c2078247066e0ecc393826d00de102c2e180390529025e04b80b689a329dc43d84d10366141239bc2d308c62a3a00bc017002a271c5ee453384c2091c299447d94e6204c23e473580ba243a352c2750d49135e14784d68e5f0ea45944727848e118c02e47259c1e0c4470847099b4216ca36fca73048e118c1d9805d0c711b2e1d1839688430a0421045b38b3e16ca07bc17701ed1b1e6678b9886eb0dd440143b394e6091c2318300865f0ebc1d9832e8d4b1dfc4d8898a8d2329d441886908d3b209409146559346100c31945bf8b7e195234dc81313e519565ff86548d2f0b4c19b8be88b1f203c2c7468f88e211ac5404671848e0a5223ecc2714e50e9e4d88c4e861f143c668895085eb0db4187428b893217f210dc7710a49037e414875501b3234429840cf8eae20a4023c8d108f9003e3388a7305a61ddc53a836d01b21d5c24a80cf01be29ac09089b115ee003c10d8a6b019e037c28280468437086c5358a750ce229cc23182d306da000414580cf01be1412145c72f100a0bd210dc5050fda1fcc53a867114e6118c3bb88f90eae0004398872f0f461e9c05b8a6f04361404293822d129a0ee422c8a35074e1d0210dc3b90f85011e53a867114e6118c1b680010e5e20144e1400f93620004007828b138629d41b68495080614943388a730eae048447c80470435048e45181228d031c6c38681e48cff19fc0c040d981b229b406f88a08cfb0f0474187248ce7118c4bb442f885e079a035c43100d519ae113843f15a512fe35a8a61097e1aca32acc130e96))))) (q (q (q (ReplayFast.packedGroup 6 0x3267348033144e379c3708dad0dee3394641880d0afe0abc6888d9907a21f4c2c5807d1d3a152471289e7105620a452a82910b26143c04982ab013619d2051c2af1a22320c4068ccf014e143c0498de714d629cc01286e11b5a00cc05187d30b1605847348b63023a103c485824702ba29dc03e8e9d03ee303c2a4833b0162389473d8dfb144e05a43eb87fb10021e6c12e87350ee63a545ae8aa9122e1ecc33a8cd905221ad40b384850af62b9400688510cd603220b0ca6b004a0abc05884a312fe161c4b6858d02c21c6c41688d31322289c2a18531126213a411b87550cbd0fce10a87ce864329ac15783f50b0d01f624e8524804b29ac01980250f5223cc5128a75187227bc734872d14e62b944f381f7023a01f460781571bf60c2c01581691c4a2a5418ecde70dc236b46cc82af1a221bdc6728c83101a15fc1e887d30b161f5c3fd80330522164c28780930f3e245c554809b0cea19842fc409b8522333c66c407d867627fc03e8b63138d00960198aa114ea026c6f382af1a22320c4068033063a1ad42c9850f01261ea40128e69064238943708dad1b321bdc672857f07a21f4c2c58a770a920fcc74e8e7b055619d46678cd88d6b0a441e7c4a5027e0a3a18ec77f0f52026c0128e6919060fcc0198a2713ce20ac4148a5505220abc688880d0b26143c0498025064238946f386e11b5a366437b8ce50afe0f443e9858b14ee15241f98e9d1cf61ea401982ab0cea333c66c41ff944e14144f3409b94e6009453581f7023a00ec207824716c6056c0ff817d14e60d24249831b138e01f404d80ca804b00cc55082af14d6161c1fa8de7055e3444535897f1826154464180250b26143c049820f0b0e1c6c3d4877f0066389418e879f10ea379c2c58a771bf6289c2a1893114ea21f435a87950d8a046449e8917079d0c761578d1114d625fc6098551190600942c9850f012609d418e43f58066289c2a1865d12ba23e43fe88fd11fe1a2c4b086e4879f1f5c7348361144e0fd455489710fc600ac4f3431d8066028c53582af0b0e1c6c4bf8d111bf62a8451389311bce29d40ae893d0bce0fd4712831d11f20f3c14745e79826154449185e68fc739ec53b8a751cd2152442447a9855e29ac251897f0b0e1c6c4988a27118e150c3fe8a4111a21dfc3ca8905117e0964472479591a21f92396ca01144a1a6a38fcb5d09051c165fa88cc8dff39b474a828d0f2a182439a809c8d7319d43eb870911351a4e37b8ce51b32336433a8da10e121f645cc83d315fe37bc5178aa9078a20043cd825d0e6a1dcc74a8b5d1cd11976513831c8bf337bc7018a850a4339b441084670ee61cd445245178ada2992004ca2100110aae6d68dfb0555145610a8a36890b2a84513826b15ca29cc03e89fe8907202441f879b1d163a341c683db10f61cd2217c723000610167078a7d05c610121ddca77064e2cfc46983530a620f0c61043898cba2b5a1c1c2b30df50c76528882513cd0c2e4128a5111e62182155cda10f6636d43de8def0dc22e82154ca270fc509c64b08752846b1e6c41741858e6a09720c1cca91956061450181830615055611f8b0b0f5220cc38f4149919e02b4422412791460c72045ce9d0ee500ce0198ab114ea29cc1698a6b10220abc535811d011612645d7408b94d600cc54a808b1462150c539833b055e0674564811d14e602c446f86ab16e2259409388310551049e157819d159229cc231811d0162237c3558b7112ca20c411e82350e5a0aac02e8833096d00ce24c8032815f304c40685930a1e024c3848675100e2e6a019c033055e02c43a281f714d500ce1578a6b03ee23a4057803304e2227c4078a77011605543c28543119202c4355858709762dc41be8261024e289c290412791d6243408b812702910b7e128838884e329cc16980af104a055453581f714ea303c5398a77011602bc218833b14e629dc1b38463144e1214601875f06260ff41dd4033833629dc045819d006629d416e821282ab047453540af855e126405880af0e8a07dc53540af811602c424c834714ee29d41b382af0932022c057877b11be066c0588a6b02c207dc23f84bb001502be08e8a6a81171dec468808b11e20abc24c8a6b0b0e204438d87768117022c41280ae81cb0dcc0ad40af81160394465408b855e29ac4748c130aa204740e08e7b015e1dec3708d991b5a37ec6888e25093202c42c38baf1022333c38d819b033a339405386f70afa2af41e880930fa62d246068c83009219842d387dd04e2055448b8aa9078a022c64a8be717320f4c2598df11c062a145d9880910260b7a138c2af14d6126408e8baf0b0e1c6c13842df9c4a39ec53b8a731bce14543b28e9d1611022e3bd88d10115039652880e484e329dc53a83670ef6115c00540e5855e126c13882df04e2039415780b109361dec409845708aa002c53581f709750b7e5d78a6a84e3047453540e581ca09c453982af0162126c07282d30ef629ac0fb84bb08aa278c005427189360abc058842e8117245427d89bb11ce217c04581f482ab150c7078e11109e213444287fd11ca19ec278866281cb047453540af82aa02bc40780e50e0902be4718499015d0396157849b14d604745d780b1093629ac157815511c602bc07288d10bf223e4157811d03ee12ec2fc819d0336120c407849b15be) (q (ReplayFast.packedGroup 6 0x133c28b828e81cb15943ea40e194ea39a42a486fe81bb12645ef402595520092065c9af05d503266f7803c818f383c70883090622075a057c8210782216a051cdad0f8101c60388a6c814303a40708a270a0a14ec0fe8b1d0a1502762ef82f281370d4431340419cd229d453b8e7b0a92010204bce6914ea39b441084670ee61cd4449809c812b09d45e940919c4a215a03fc7d9150a1fec41c405f90120e4a020cde7055500f66fd87dd1c061ffc42b403b904a2c8a018ca27006100ce5138afc804b29dc73d83cd10cd006653a82af004a083453581f7023a276c01d86ab059a00040c88193116600cc00c88f30aa602c401e830b14461e8c4308ae514e620ac4a586e913620b9c15882b3174e1d2201dc033003223cc1578025041a29ac0fb811d13b60644560803d14461e8c57288b714e60cec01d807f00bd00ee019801911e629ac3d18025055e047401e88611056154c2f48a730ef629544d888811582288c57284930912025416484d080330abc012820d14d607dc08e89db006600f453b80190d560b3448d8a73144e2804018c81313d90066019801914e62a8200cc03315421b840128a6b055e04746678c83101a029c019803d1cd237ec6d68a770a9239ec10681f713b606442a98e9d1582124c2448d111bce006453e80310d6a07bc4a887d30126162c3eb804100fe0cec0fb811d0076091c0ad80cb05ee037456840418f3e245c1b088010f36097439a87731d2a2d7404d8aa8806301fc19d857b00be2b9451340198032240453b82af14d604740fb8c0f07fa0094083820d13b6064c56081a7033e289c1428119037a078c126809704f900666f386e11b5a009453582af023a333c641880d014e15f4688820d03ee276c5608489092602446cc83d10fa6162c3bd8c0f007a29dc2bd80190caa055c48781bd00820e14018815b06e6059c515831b076d00661578a6b004a08340fb811d13b62b0424484930122379c6678c83101a029c019803d1cd237ec53b85491cf606442a98e9d1a2232541488095063e10fc18d8e2501422ba400c405f83ee26d4402805f0062032a04bc22f020902562bd811d03ee303c04b89a302ae243c0de8041109600c4072409194ee04740fb8c0f07fa0cec0838193016200ec219815d02b619c40de809105962b442378095081a0594438409b8be6389204bc11d086a15ec4cc88bd106500f61578025041a29ac2518586804b29d4019803d154229cc19d8a2511e6025c57280250626150c468875d09a90096019802514d62a84539803d01622894479809713ce0d1c08e8489092607dc5708ae513de0cec04d8245109612b41b980c702b5026e535811d03ee00f404b82571872055a04bc025007a02c42518347008d00f60198aa1007901b636287fc808329cc1c28518807b29d40198a27008229cc04d8825107a197448088c512ba0094535878f03ee0474190848909260c7c04b8c0f052a028c53b843104aa05dc07983c900da056c0ac82490ebe00f43e389390951028e11585430b85026e53a8a77004a29ac15783e11d3a15245398033008202c435580a31b320cec7128de7086239ec37b8ce503ee04740e08d111bf639a40818c83181e2034064857f0a1e0f4404985890b16026c48088fd11fe1ad4084882d055a222403681690fae1fec400879b04ba1cd43b98e9516ba2aa448b865f015d04266f382af1a221bdc6728c83101a15fc1e88a7314ee02c4064850f012616242c5811d03ee303c7348033144e0f8474e85490d56389473d883d021210fc0758061199e101466c86b8821329cc19d8a7708620ab404b806d037a150c2e1409b8206289c539833b0082009461d809b05661442081c033008239a46fd8a77004a29ac15783e11d3a152405886ab014636647128de7086239ec0fb811d1a220a8c153809b1202320c60786b5101a164c107850f012616242c5806d02d21f5c3fd88010f36097439a87731d2a2d7455489170e1219d46678cd880db01b453b409b806601047348a271bf629dc0128a6b055e0f8474e854901621aac051877b1b3238946f38e7b03ee047468889e7105620a46418c0f14aa203414888c30b26083c0b4850f012616242c587d70ff620043cd825d0e6a1dcc74a8b5d1552245c384809b0ce9028e539833b007609b45138a75081e091c3388519053e1ba453187628083379c539802514ee10c401986f719ca0abc535811d1a22128c528897f1c4a304c058833b0b0e2ebc3558551140e2e245e388dd0e3615fc033810300c2333c6fd80a712ae24c42878469012629d4734838b04020f8421783bb1d3a09b46cc85890b161f5c3fd87e31552245c38486750bce3362012c0331542009405180410ef600cc4798a6b14e60fcc1858033144a29d461c8e6915ca279c53981f7023a38940848e9d181e055c6fd85e9105605a452b831c808300cc479804114020d7c39683eb094620b419f404194d600ec0198a2511e629cc1a483f313de2b9423489d713fe29d41768c3902ba19c4020896287e7128c528896d105a011a051c0331542028a0b0c17b07e503264068ccf014d028e0518a51104a232a051ca75006629cc0b08e691bce29ac01286e11b5a1bdc6728c83101a15fc1578d11014636641e887d30b1629dc03e8e9d0ef615247128e7b01921ad42c9850f01260aac33a8ccf19b1) (ReplayFast.packedGroup 6 0x2c5c08089b10a0a12aa134ca270d7e12642528543065a1c1c38c86b30ffa183417083ed0efa157c27b8139051607b413486fd0da606e2170c3850451059e02f86e11b5a34446cc8bff0a7a29b464a81270b2615f41e887d314de143c0498b49181a1e7c1d886f719ca26bc16488d10efa157c27b8e7b027229ac641828b053a070454c8dfb1826175433a84b3199e17843308166858b1dec537852d116228144a088ff058a13845dc8710858b29bc502881317550a765368bff0a7a32540938ccf19b10a666678bc082cf1c8c0b34161823a058210bca89042a22ba02fc05f14de085c2b585671821085e5358a6f00be281410b83cf14d9098639f879c842f281453a84991402204c4b48a7711fe23f4458852d023a03ac32f8bab0996079c4e183e908260df20f1c1250f1105d630e87150f5505be24a8a8102ea085a02fc1e302de017c1408a7305a61254537855914ea17cc3548a6b0413125409582070411085e19c81f916190826095849105020b4c24a861f06da0fe42368a8103f20bda0f1c05f03c629d20fec45d0f4d078e536848f14d506ee2b285610b7505be02f816f152a29dc53a83e114d505be02f8a6d14ea123c53541018ef62c6a02fca7314ea118c537849908f6017c53681010e6e29dc51188f30e2e26cc322863d0c8629ac28284a50e3a09945a2866f00020b843ac874d0caa09843dc87a50f6a287c39d837503760e4c328864b1386144c3e181e2820329bc02f8a6d0e2a05bc08041e3845a149c280410188f612941e7813f08220cb45a287130a0a1b0c35e8997137228b447789190d0a1a2c080416f80be29b438a8a6f0c7a190c2828b13144e11ec25283cf065a1c745a28a2d0d861af431986850d16266c37888ef020309642fb88e480bf0f7c24c8a7305a629d4231810114d60474104805f0e6e08342838197134a29dc05e80bf17f207e42f98a2311e61c5c45984dd106208f438986a908e611b405b825312762a040f18c2880bf289c0808a6f00be0f3c1c4871280bf0f7c537811d0be6150c24c8209144e05bc6f38d9907be34445ff853d023a0a2c60989af0a9a164c187809314de32540b6843d0cea1c246d08ce50dee15fc1e885890b1617cc71281c11d3a333c5cc83d315fe37bc641811d0516304c6888ccf00bd05be3a281e50d0207e410b87fd0d6221f4362810b02de0d22080c3df14e629d453784a50be607f439b8a77144629ac24c8ae7017a0b4c53a80bf09ba11b42398831027208344ed873708c6040410481f917f222cc000823d0d52099405b825315a22a040f1897a83fb29ac1ef81390a86289c53785f30932082414c8de71b320f7c6888bff0a7a04e41458c13135e15342c9830f012629bc5398a7507d207f464a816d087a19d43848da10afa0f442c4858b0dee33942f98e25027207041458c131a223a746f38d99199e2e641e98aff1bde320c02f42998e8a079434081f9042e1ff4358887d0d8a042c329816f0691078e1ea810b0e8505be53982d311ba0cc453a846308620d9c0f88119009a116405b81e308d61a3c17882c5081205bc12d8299053a163202fce6914e629d41f48e79079a2aa45ae8a770932379c4d087671bf6017a1f4c91b01d6270a1efca6f055d0bce2dc82f287b71d9c42e43cd97aa1ffa1d8cdfb0fb901360268a6c82cf37bc70187ff07be0f143b283b102cd01360bd804d02dd0eee4d78c1317fe33642a685be85db380c3ff8bf305d90bde1ff82f6872718ac4a48392876f2ffc609816d0add0eb63ab8b170c46074a1c9c9450c550e1646888290bd90aee15d88ba86f7158c34e407f9cd201fc53a435f91a202041a485370abe13dc2ef85d8869329dc51288f30ef626c4468875d0c9a1d5c2a18b1709521fac27b84f10a0a08b41108872867f178419f40cf8bc22e7a040ca7711e6033c58b8080867f13c41f44321949a1e52025c17b00950c7e21f86fa863b02fc4e1847f04250c6e140849d0b1902462518a5101210a9e4128a27180502be0b480ae846b04741368053017e21c20dece690fba1fec73c8a75054e37bc48b8e030469008e5e88446804339a453a8023004205a40de4309913a08b217dc5630ea50bde19c8b0c85db2d7474a8b2b0c090a566fd8e7914ee380c3ff8294859708f44e1401f892e007a160c3550df5007e1b6801e857f029c2be42ad8ba219a201cc2bf00710aae6f38e6914ea22ec746894d07b624f43ec87fb1cd229d45178767046b2aa45428b5d1cda20242338234854f39e453b8e6914ea383c7088a7d0dd6222c1bd8de711410a7e73d8e6915522d7414f80e0854739ec7348a751be2380c3ff8aa916ba3a544b5828d1cda0a7e54285d7165509ee130827b10760bea14ace6915522d743fd8a7510ae120c073837a850b02ec1aa858c8193379c06442578b8212f432f424d869e0c9a124c81b025f2d74097420181761a5a0fec86314ed075e460886c80bf39a453a87dd0eca1fec59588091cda017c2338e7f0ed225ac7078e1114fa3a44445837a81972ffc0654039807219c2065cc13019502be3ec8a850ff602ba0decb9d10b105b65ff860082cf05b433e41658c82266c4d4898e82c70ea41d6839682bb303417e82c11311056e051876482b31dbc45a41578f9237ba084c22d02c614e42b28a930a19040e3c78102815f39b40574103918a))) (q (ReplayFast.packedGroup 6 0x29d424d89d513c6015c39b8a77014a16d401440a585a6126c104828114a21aa202bc403025629cc18b873f116214b4170862b022e054c07a818c80532d5c53689ab0b7606ec37e802900b229dc3bd805680eb29ac023807313aa126c5378b5714ea01d453a8a6f00e6011c24d84a5149227744f189d50182047455f8129024a29b43c4813f02be1cdc05280bd138620c44598001047a15d411440a594de011c4f1807309361294060811d14da04fc53a89d51492057c39b8a771366118c0928abf0f122d7c23d89dd13c222bc3bc871b014a08a430c8451022a12bc33680f5047e149c2ef8539044603a4060811d00e6011c24d8a7514de27544f18a4902be1cdc536813f094a27844ee846314ee22bc0928abf0f120294114871b136618642578b5f0cda088c08a85390a4e11ec62688d3090e147c0d686f90d2903a61f1816702a2139c28086f90d060ad203ac77b11a203a4536811d1632269403a85650dfa29dc0cc88f082cf063c0c381b0814b04745368a7713662d7c3c18a130a961e94052415f823a29b45af847b14e604e40cb852d1162139427785650e56140445786f90e36291415640c194ea29bc03980470936294425289dd13c2278c4ea8167027e057c2b280bf017a20c40cb873705a629dc4d981d7045208dc06089c3116631420afc073008e126c5288b5714de27844ee8a7502ce04fc2528a4908f6278c4ea87c316321964103873714ee26cc0af82650f6d057e0af8a7713661e0c509854b0f4a02920afc2290c320454257866d0446057a103c13905c21e620ebca7700021d644e183f10e75065e295811682cf081c5368b19041a26940cb816700ea02fc05e81f905b62fe4459883109ba08f4354883504a607f42398ad1150217bc4bd8409083a0a6c085825b07aa1cf20afc5270a721a5436886d9035a075c541407394d601cc023849b017622bc10a8a6d027e29bc4f1815f08220e14114414788f629cc32d81390a5a22c4494872b028e1af4356899b11ad01ce039811d172629b2039c77b14de011c24d89d513ba0a2c53a807306910966296847704c107b62d68a76822f29cc18b852d11621cfc184407394de011c24d89d513ba278c2a182f103da0d9c023849b14de27544f189dd05e2261c23882d308c6150c1458a4908f6159458386810f8601cc498832d0d861af41638117115a1de44828794822f09a44cd8a831182096439485d3045a220c08b827b0bed09a629987c5016e13940f8822d073a13120f6c26911722bcc0f6854311a213120f6c2cb12621afc38d86b303da1bf40dc42cb85a6118c31582f7164a1c6c38a81ed14da1bf43ed82cb0b550bde2a18681073a13a2134ca6f008e126c4ea89e313ba0bc42a1828b12a609a42a188d1098909a611688e5126229843408a6d07d209a2178c54314e614b445882e1113a225423c864f0d650b8653988b10a5a159458387c30cb61682145c87d0e3619fa04ec5270139070e57a81c3095d09e60758216840b0ce40fc8278808f29bc02382ae821315ac2b38c1080bf289c3bd847b070e1c3406b8321045a0cb412c8904808f29ac023805f14de0424099c4a50ef604fc5b787550c150426023805f02662eec3bd849901d3234427d81c9035203a4084418b8a761b04530413994e622c423e4133808e017c53781330e2a1dec4dd84fb0b0a04fc0508bed039104ce0238a6b023a0a2c5c94047893229bc5368047031604cc4d585bb0dfa159453a807502720b4c30f8a35040504ce5368a7500ea04ca0c5c04714da126402f8a6f0316244c4d585bb0dfa15940b3802914ee01643bd8056840729dc4798756827329cc29688b11026196c2d141338ef6038c106849914ee22044798ae7027229ac05f80bd03da2f5c418808d103228d43ab408d8dfa29cc29688b110262804421407589321cdc539852d1162204c53589a50dfa196c28040598fda12a431589d880af1d744d88af680530b4c05f80bd070229b409b820d0932108c3808add0052023403a805708c2016410282030296050c28d81331495062e536804700be29bc53a877b041a12640b3873714ee04044408ae7027215940f686fd031618b20b3c20d14e614b4458881314021114535862b131a269207ec4e5067d022651287510c0d011e536805f14de09a4536849902ce04dc53782e114de017c0b38a6d0932244c02384a5152228144c0877c808f36646888bff0a7a32540938c13135e10f433a8da11b5a164c28780931692198408d8de71bde0f34370857d07a21f4c60683b10be6389455483c514ea0db43bd86f719ca108c2a480fd1cd237ec667881b1c0637ec7348de7135e32540b68a6d076e18bc1e98e6d0966208423387650ed20d343b6802b1d22011c3048e7b0a8e022412e42e194ee0b141a440ad81c61dec51289b101590b162ef82c481fb2344391893d0fe613c407e83c90dad0b1629388410e361a045fe81ec82cf017c5368a6f04d23a741628de702ce017c3bd8a6f094a0a3c17082c500be1b846d68d111b322ffc29e8a6d192a049c2c9857d07a21f4c537850f01262d246068de70f3e0ec473485f31c4a1fec252854311a2289c53a8e9d0ef611ec67284990a9237ec1c28229189629ac641828b053a070454c8675096619846f887670eca0f6c1e68bf307820a8c4d888f1179e0d0425a42e194ee) (q (ReplayFast.packedGroup 6 0x1b9c2f589db02f2027c09440eb94d600a40028a7514da23cc53b8aa114e6246c2a18a27009a2abc252828f045e10c4480811d01d6089c21f815100aa151418a8087025905460148a7514da00144798a77154207046888d9917fe14f464a81270b2615f41e8850f012616246f3858b19ca013424e8e9d135e152473d8e69167a3894609843d0cea368438488bb1bde299c64186a2825b12dc0a583fd146501360028a7514da23fc252828f11fa197c4798a77009a29ac10689a5115e0fa4094404d94d634446cc8bff0a7a29b464a81270b2615f41e8850f012616240148a751542379c2c5800511e629dc539891b0a86289c21885491cf62cf471283e1023a07041f482791d3a1a040b6832d0fde333c362804d0d2604640b4412994e6045e29684ca821f26ec3bd84a516de1d545d3408d8e2e18f432185e4800b00a4002808d094604fc060ca270a861c540ff826b0c7a185c4e086890d7502365358005011a2d5c5c9408d800a1c54014847b094a04fc208832d168a08a40ff8a49058e01664dd84fb11a2102a020ca77136628940f6861d054a05d4291400594d6023424e80050ef600a42518c9514da39a47128a75023a016410689db0dfa03043708d111b322ffc29e8a6d192a049c2c9857d07a236b43e98ccf12a2024c5a48c0d19b208340e08107013a1e2c536811d093a3a742518e251b3201044098b00808301045118c390bea13f443f85b1054222dc0a186ca818329dc511886102021d744d8888105ce20a441584d106fe043c3a04059838234446cc8bff0a7a049c2c9857d07a21b846d687d31d3a29d40148ce50a1e1bdc01980931bce320c2c5879f00a20ec45cd87fb0cea19846f783cd155201642598074813b32545ff80c080f739ec73480410dd622d203ac3db0a4101665ff80510382344436383d2800b29ac046802914da29d408e809d041a276c37e849d094626bc02c8d111b322ffc29e8a6d192a049c2c9857d07a2333c4a880930b1207cc10680fb0382047424e8e9d092612242518e690a9205ac08384311156304c0b6804d12f601cc0b4817d0286052c6d08c830b3e0bf42538a670d42045c430881314e601d403d83fd0456093c1228373071e001423282c31879045e536811d1c4a39ec04f8158813b023401484a3144e00cc45b8d111b322ffc29e8a6d192a049c2c9857d07a2143c04985891bce162c0148a270dee33940e0811d093a3a742518e691c4a29d46678cd90cea368438481171c4a39a46888d9917fe14f45368c95024e164c2be83d10a1e024c2c4858b19b219d438483b10ff6368401486f719ca070408e849d1d3a2abc2518a750a9202741e98a671bde0f3445d8aa91cf6206c3cd8c8304ba1cd43b98e95102e39b41ed80cb042a0c5402a8c39104e16c40a18162822f29dc73c8c8300a22e641e98a671bde22ec7458e8d07b20aac065821502aa0d22074c3d710dd016653b88611052288c252877b05ce080c468875d136222041bf87eb09a2157c02c409d94da070464a8bff1732320c028408d94d634446cc8bff0a7a29b464a81270b2615f41e881170dc236b43e980e9041a39a47128a75005207045ab89a5115e304c0b68ccf0dfa159405f80bd135e01cc4a8809d1b421984049859f05fa169c04688d114da04741068a230bea26c43d184fd12ce29cc101810710a216c4150814302960e8c26c408d94ee03240468e9c819329dc73d854901922a8208bca6b14da03a41068d111b322ffc29e8c95024e164c2be83d11cd229d401481c116ae22bc609816d199e02fc05e89af00e625442108da101263a742cf858902ba045c1f48a73144e2bf208bca771cf21e8c6f38709022a37bc57f8c83094d045671283b10ff60f3401e8aa91d163a345ae894d090637ec70140e994da325401480331bce04540748a6a822b29ac070ce251cd234446cc8bff0a7a049c2c9857d07a2143c04985890b161e7c1d887fb0dee339453a8029023a17f4609816d135e234421e86750cc237bc1e68aa901c21dec04482c513622112070ca771cf61f8c2a4880116ba3a7407083db199e178a074c029006629cc5138a6d14ea04742fe854301d23a74015828107c2160c53b837106de270c18d868111a6307c2d787750c36095a074ca6d023a03a46888bff0a7a29b464a81270b26143c0498d99005200cc6f3811d0bfa26bc0b68c13087a19d43848da10a8615f41e885890b1629cc51386f719ca389453a854908620fa40f286810ffa1fbc66786c5009a15bc08c83d302d2299c6f783cd155201fc6fd8e0281d329dc16283488183320c02840a594ee39ec2a4880101c1027e536820d01f629dc083891b11562664082817d00f608ac1fe824f048a0dcc00285ff058616f2046c28900f901d648d810480e704b45cd8d110c76027c640805783820a62023c5270bbe2382014c02914a6011a014ca6b008e00a403989dd13c2278c5378a7500ae04745af8a6d011a1cdc53b89b300e9023608e8a6d027e29cc18b8739094a182a02bca6f008e126c4ea89e100e600a453a89dd011a1cdc53b805705a62c644d280bf017a1bf40dc881d09b9015e536813f1366184c02b873a811b00a40718a6f008e126c03989e314e60c5c39c80a5011a2692052ca6d027e129430540758c26070c3d64057894a1d64305402994d601d4039804714de) (ReplayFast.packedGroup 6 0x145368023032a2804409892d146a288c53b815d0862041c12883b506d229d2011c0c1006228c40028a6f007e29d4019805906ce2b24536811d0886115c3bd8a0110262e3c52484a50a8602240298197028e15942af86fd0976008a018ce7b000a29bc01f803114ea00cc02c8e690a921bac71288df1a2229b45ff853d192a049c2c9830f01260bbc6cc8da10b3e15f41e8858905fa333c56486f719ca3a740e0845716ea05641e98c8315fe1a8406587d90ff6200404f40c194ee00fc558409f9bf60a8a02cc03f14a20bea019ca6f007e2a82018ca6d085604740028031033a066c143805914e900c601f803114de25f4019403194da10ac08e803f14de0014018819d03360a1c53a8059880618fa018ca01006100fe02c84a302be29bc01f84a5079e1dec52a86331052023e3aa8b1f0ff10236479808c80eb04fc1e780c0807f016400281dd1bce2ffc29e8a6d192a049c2c9857d1b3234441e88005011e333c4a880930b12162c66c807500b2075420f8a770326064456484a303b207340af8e9d14e612242498355116629ac64181c101f601443c58709076217cc3188e2514ea39a441687fb0a220cc46fd841f1cf229b40d181a5007e25ec0b48179122e03a2047ca6b1a2229b45ff853d192a049c2c9830f012636646f38a6f0382057c02c80051592023c6418051173619d43848da1094623cc1358a270be638942be83d10b12162c03a81d5039a3a742a1809f01b629bc37b8ce51b32299c1e98ccf1731036e6fd81bc813f29b402a8a6f0862209c25f87ef0d161a142e282f2811f01640028ac90946057c2f98a751c4a01d453681d51a223a746f38a771cf601ac0b0854902d229b40e08bff0a7a325409385930afa36641e8830f012616242c58a6f199e1a4c641805080eb29ac2f98e251a222ffc29e8a6d192a049c2c989af182605b421e86e3012636646f3800500ea333c0e0878b0e12368402c857d07a216242c58ac9094607540e6815f1d3a29cc0d1897b02fe05ec53a8e6902c629dc73c8c83094e2bfc6f788bb01fa1a1a03aca6b199e17cc6888bff0a7a29b464a81270b2626bc609843d0dc6024c6cc8de714de19d43848da10dee33941db83d315fe37bc1e68059038215f41e885890b160ec40028ac90946057c74e8e2514ea2aa41e28e6919060bac03a406d94ee39ec2a488ba80b7237c142405980b229bc157405980b6001402c819b033a29cc2f9806d1725016e02c8a73000a016c0cd819d0be601b202dca6b000a016453985f308ae289c22a84430a860d7c029ca7514da047446f819b0862252c1dc89c300a604d42c68325171212dc1a981f1028a05341cb4059800a016453981910326016c2f9806d91660a1202dc05b172501665398a6f00da0d5405d8c4d00b611ec09f84a5079e104438a80c104520cb452482c700b101b65c9805b94d6016c2f9800514e606440c988b3050a29d40b1835e80b729b408e8a6f144e01b410a805500b603c435f8a770862209c25f810b0b921ada02dcd1114da2ffc29e8c95024e164c18780931b32379c537806d02be333c66c86750e12047410a80bb03d22e241aa8a7314ea081402a8a270afa0f442c4858b1cd23a74002809f0ef213fc45c805b05ae0a0c459808f1bf624b40308063146e03dc234897b054229dc73c893d02f6052c21b82970c621f5c48b839101220b8c1eb80db06c5027e536806d02ce015410a8de71a2236645ff853d192a049c2c9857d07a20c3c04985890b1629bc37b8ce51cd2070408e8a7502be3a7453980bb03d2333c66c86751b421c241d887fb190601445cc83d315fe37bc1e68aa90fc6045473c88270b6221fc1d4809e822b17cc73483b10ff6057c74e83cd155204543f1416794de38945288825147603ac2b6899e80db01b46888a6d17fe14f464a81270b260c3c0498d991bce29bc4d78c13087a19d43848da114ea17cc712857d07a216242c586f719ca39a40af8e9d01c6039c0448a7b1cf600f46f78a6707a6333c0ac406d94ea29bc2f98e251cd2379c6888d9917fe14f45368c95024e164c2be83d1061e024c2c4858b135e304c21e86750e120ec43fd8da10a86289c37b8ce5023a057c74e8ccf02b20f4c57f8def079a2aa46fd8e030e3e39e42a4843100fe24f4346806d0231058e48d815c82bf29ac53a849d0be60a04539828507c20d7a0aecac711560b320accc9514da26bc1db41558382171a014ca7713621602002c029000a29bc0a9ca5306961294323864909ad054624e80bb0b1900160028a6e825b0b4413f4129937a1412002c0050252158c002412994a21a7208bc7a50a6903ae147865c81c312745ab407b80a21e2a026c2590459001600283cf14d629b4070820d14ea00a400288f314ee15246888d9917fe14f464a81270b2615f41e8804d1b5a1b843e98e25023a07044ed8ccf12a233640498b49181a36646d68b4911fa23fc4798b3d1a222ffc252865f051e320c3be805113021e2c74e8da10cc2046c03d8def022e379a070cd1117fe14f45368c95024e164c2878093009a00a45508de70f3e36642be83d11b5a1b843e9858b14ea00144798a770a9239ec7348b3d1c4a29ac64181c101c2014424e8b9b1d3a19d415d409f829628ca026c00514ea23cc47e88ff094a197c147804d0912124c0758a6b14da083453b8431023a)))) (q (q (ReplayFast.packedGroup 6 0x29b464a82911c4a379c5358c8313460704028895119b2162c41b878b012619843d98def079a2aa46fd81bd1c06152401380ae8057006c2518a6f005622c45008813128209ac260892d1442285c537847b0046129432f828f09c20fb417f402b9a22333c00d84a3093a008c537802b079e043a015c5f31c4a008c3708dad1b322ffc29e82bf07a21f4c6f3858b014e39a453a8e9d14da3254093895119b2024c3cf806d1bde19845358c83038201ea00dc01b14de2a8200dca6b009e008c015804f004616d400d402b8b6a29da00dcbff0a7a333c0538de71a22008c00d879f0126199c4a8401b9cf629d42a48e69009e379c01186e11b5a34446cc8bff0a7a333c15f83d10fa6162c53783b100b629cc53a82050046013c3bd81a91376001400d8ccf0326064401580bb14de2ffc09587710436100c1b2859b03f60d14649866707ee08ec37e8cd9018e00bc506892b00b2209401e405994ea379c3708dad1a22366429e82bf07a21f4c2c583b11cd239ec71287fb1bf6320c48b805100b1016e74e807f1c4a215c02d805280ff26ec3bd88c5166e294434e85690cde0a3c5d48755022e1e0202dc0230ef606a407387231bf6245a02ccaa90f162d7433080f9014900f653a8b3714a21a742b4828f0c1615ec00087550eb60e4416681db029e1992017ca7506ca06440c987710a4e00f401782cd087e08f41d08834809f008c6888005003629bc0158059009e008c5368a771446080c6218e251d3a379c5ff853d199e029c64a812712a2024c3cf8cd903821b846d68d99057e0f443e9858b00b608fc03f8def0cc21e2c641805080ff0ec414a404f803629b40158161000a29bc0118ccf17fe14f464a812719b2379c68880a712a2024c3cf86e11b5a366415f83d10fa6162c53980591d3a02ec08e859b158e240c0e08193033e00fc712804f015a39ec02d80e3039e165c6fd8917155201fc7018def0cc202743c540ad94de008c01f8e25000a006c0cf8a6d005605846678bff0a7a32540938de71a22029c4a880930f3e1b846d68d99057e0f443e9858b0762016474e8a751cd2152408c885702d237ec48b405b93621dec3ca404f94da08fc29381810d8211a434c8a7501ea04641fe89f104562144122804f10aa0e3a02cc0bb14da04742cd8ac71206064c0c88a730ee20d1419180ad14ee26c43bd875d089a229c0d18a2700b2080c483805a815b29b408e813b0e02108c1bc814b1845025e468875d0cc612c42e68c308037008c5378a270036062c029c9bb0ef604cc3ca401b94de008c01f8e251cd229d46f386e11b5a34446cc8ce517fe14f437b857f07a21f4c2c58a2714da32540938ccf0b260c3c66c80930cea1e7c33083b11bde0f341b08aa9012e29bc0118a270036080c0568052803729bc0158a6d042a02ec481811d144e29cc0608a75080629bc0158a6d042a02ec48180230ef629cc0b0801b06ca00f402989b10f29030653b88f3114e0b9c085805900b60d2204bce9d0fc623cc04b80231d3a29b40e08c9514de00fc71286f71bce2ffc2a4881b0f360e3439a87731d2a205c73683db09660f4c5cc8c8300a1025e73c87570e3e37ec701405b94ea100c536823f0a4e060436084c30d3211a407a81b109b205dc1f2405994da05ec4e540538056006c536816102d229d40118de71a222ffc29e8c95024e164c18780930f3e29bc6678cd90cea19846f783cd007e389455486e11b5a366467286f70afe0f443e9858b076239a41b08e7b16ba02945428dfb1c0500fe4128a3b14a203ac2b68122807b08fc29383c6805729ac5c980231bce34445ff853d000a00ac74e803f199e029c1dd86e301261e7c3708dad1b320afc1e887d30b162b1c7348a750be638943bd88d1135e304c5378a6d192a070408e816d00e619846f780c90bea23cc511875d136213f401e8023005600146888e9d007e333c7348a6f14ea36b46f386e11b322ffc29e82bf07a21f4c2c585f31c4a304c05383bb0dc6024c3cf8c9502da29b44d781c100e6198406485f509fa37bc1e68aa90ef62344467811d158e15242d8817b039e01fc3b38033096500f673c88a70eae0b9c0e9803d021608fc74584eb02e500fe73485f31c4a008c3bd8a6f08f623444d78c131bce1b846d68d9917fe14f467286f7144e2e4c2a1857f14da0f442a687d30b260c3c21e858b012619d43cf8661076237bc3fd83cd15521f8c4d888f102921ddc3f8867b0a4e177c2ad87070e32147a015ca6b000a00ac0c8819314ea2e4c536821b06bd00ae0118de71a222ffc29e8c13135e2e4c536854d0b260c3c049879f14de32540b6843d0cea19846f783cd0dc236b46cc8ce50dee15fc1e887d30b160ec42a188d10be6389455483c51bf60d7c7018a751cd2152440d8ccf076e18bc1e98097096600ac297829e806729ac53681c1192a26bc6098c831a222ffc66784a6804729ac011803f14de0422011c005004600fc53781951541008e5378023006600fc550805300b214b4458813f113a157450084111399016600288df159229bc01f852d1162016c16985430e2a2274277845f1891014e01f8a6f0066008c3c28a3b14a200c447f8a9111fa2f2c32184de806729bc002803f154200cc01185430e2a219409c4033800a29bc01f80230be62a84564805b172500c65008a51144e1a6a011c03f14de) (q (ReplayFast.packedGroup 6 0x8404886cd122e0d441ac8a7d0e4a106c543404394e61b240a1846507360be40218850804729bc5508b93000e29dc0028a6b14a238945ff853d182626bc33385931906155c371857d1a22024c1c5802510ea379c2c5835b1b5a128c536803300461f243d98def07620f3455483c514ea015c3f1405b84e609dc61f40578fa23a72028c241057100f61368333049900be09e8570804f02f41724025804a2a845374025800e128c0028a7314a209b41428b93000e128c0028a7714a229cc5358a6d086229d448d833704da091c2078205046a004c31a83250d5202f41f489c310a2018403181cb04c630a2009ca75105a0b5421f895710a211a4401400794de2a840028a7714e6001c53a8a6f004a00bc480836514d6009c009810e805f00bc01283cf14dd00be0028a7714e6001c53a8a6f004a29ac013801300a21dec0028a75081e08ec4dd8a6f01762094462807f093a09d409580e107ee166c01e86fd005e13ca028c10f01760cdc24e8275043e026c095820503f60f0c1cc826a80271dec4dd80bb06aa246c1f0802d0e2618cc08286430c7a1eec0098233099a0c7a012c02714ea001c5398a77000a289c01289e7107a24045358a6d14e629d41238337081e058408f836b087e1c9a012c05b1c4a2ffc29e8a6d192a049c2c98a7514ee00143e88e9d0a9229bc73480070176379c5398d111cf620b41608025120229ac641840f02c2070411d8051199e05a45cd802300ae25440f786df10ea01243d983b10ff620043cd825d0e6a1dcc74a8b5d155237ec48b4025800a29cc00380bb00b620b41608dad1c4a29bc5ff853d14da3254093859314ea29dc3e88e9d004e091c73483371bce34442bd805d060229ac641840f02c2070408e811f16620144667816909922e6c370822b0f162f044a881ef06d237ec3e983050dbe0b342d2858b0f660c5424484930fae245c0f987fb0049016e01f8a6e804f29bc03a8026807703d425040279a222ffc29e8a6d192a049c2c9830f012629bc1078a7514ee00143e88e9d000e085437b8ce514e6152473480bb1bce39ec6678cd90cea03342c5803b120229ac641840f02c2047408f823b004e05a41e98da30b6600fc71288b51bde0ba41aa8a37063d00ee6f38bff0a7a29b464a81270b260c3c049820f199e336433a80cd0b163a7437b8a2719ca00145398a770a9239ec01d8ae51c4a0b046d687b3117637bc3e48b1107a5016611c812c809f20b40274007800e29ba027c8250875001e6fd8bff0a7a304c4d786670b2615f453980051bce344473d8a7717261bdc5368c9514ea39a40b685490fa210f474e86e301260e2c5358c830066008c0e0811d081e368c0668ccf0b3e0bf42d98007144e12944688a77000a2094075856312ba2a7c27b899f019e12842ea88e501ea16642c88698800f38943de8def05d2282448d8235000e3394106836b016a270c21f838280473444011404d94da047428a8a8907b901266d68704808f29b464a80728047015c31d401b99ca1bdc3b04005804600140ca801b02a629ba011c01b188a008c00d805f14dd00ae52987ca803729ac015800500360654537808914de008c0158133000a29bc011801b0056011c74e819514ea289c10185491cd21afc3708dad1a2236645ff853d199e0afc1e887d3014e143c0498b49181a1bdc6728ac9053a19d46d08661023617cc7128c83004e0f4c2598df1009214b4500864f0a861aca024ce7b1bce0ec41e683db0ff62aa41244047832a29d4513820308aa115c35f819b033a2b243b880df0256086c4688a6d0c222c3c5308a0f0a821bf43058929045e0fbc5398c51077100ae535802300360014564819d033629d401580471d3a36646d68d1114de06545ff853d199e029c28780931692013c02486611b42046c641877b006201340d4805913621e5202cca770a921bac01186e11b5a34446cc8bff0a7a001400d8ccf057e0f443e98a6f032a029c2878093169230343ec8e691c4a1fec73d88010dee3394564802707a612cc6fd82a2809b22c4026403194a2040c018404786da011a027c02314de00ac0298023000a006c564819d033629d40158455008e3a746888a6f032a379c73485f31c4a12a43bd8a6d053a047433a86611bde013c10a80970036008c6888a6f000a06545ff853d199e029c28780931bce1e7c1e68aa91d3a1b846d68d99057e0f443e98b49181a0ec473487fb0dee33945648a771cf615245ae88011d2a25ac1468e6d07b612cc1e98c83004d013e0118d1114de001400d819517fe14f466780a70a1e024c6f3879f079a2aa43708dad1b320afc1e887d3169230341d887fb0ef61bdc6728ac902b223441a483d311e215242598e7b10020f6c097404789521dec201812b0ee20fdc468893b11e213cc023402b94de00ac3608528808f29b410d8a76805729d40158023000a006c53781950a761b0451388c70d6611ec29d877b11a2129402387070e32221c28f85031336269c0fa87e90a9606cc56a402b800a006c5378a730ef604ac201836d032a14ec360823f033606745648a27118e062c35987710e3629b408588d100fa0c8c53b88a70eba202c0bd8170804f29b464a81548037344401186e11b5a00146cc8bff0a7a006c0e681c503aa128c24e8e9d14ea39a466780a7057e0f443e9802b1446023462184f50202) (ReplayFast.packedGroup 6 0x124c2a1808d14da047453688d30eba0acc1588869096e0c44568401b91a229ac0008543013e006c16b852e8037027c53a80151726006a012c7fb00a5006e002833704da0d7c536811d12360c9428883e913860acc0e58a10802b027c0028a75048e00445508de7000223cc5ff853d182626bc33385930afa150c51883371c4a34446d682c913621d745c988d114da3254245816d1cd200942518493091209f40ff851d0602017430d818314d6320c019891d00f6011c1e58093013a2e5466780b700da1ecc5fa83cd002a1b841d58aa906c2022c1ed801b0c7217aa012c0111cd22e4c64a816d0002027c2a1875d11a2122c53689b1059236b40028a75048e2a846f388f317fe14f460989af0cce164c51883371c4a34440518025019e11342b28656804b37ec2a7808110d208dc30d8a6b190600cc48e840f023a070403e8221008e333c04988e5013a2e5402f87b317ea1ff45e783cd1c060054083805b187e2aa41b0823106d200941d78603150a23dc0b44011813e29d4044800505a60cdc24c80a304da009c3a388d308c6091c2a18a6b1062103c1ba806f044e12e40084089813e29d424c88d1014e001419b82d300021d7446880971362150c51888f3094a0eb439b8089156221a411688850765025e2a180011462025c00240a78002001427880e5019d029605c85ce812f2b34434888b0765022e04588791cf222442a4809681231d5c0c4403b80022eec479809f000a02442518861105220ac13286af174600ea048c00516ae0644219803514e900ee089826b00761142045cbb31012024412e873514d2022a051c277156d027e5398001156102766d68156812f024404b8184804b21e44488091071a009439a4053922e2004554809116ba025c44c4025812e022c2a48e790859008e500800111e629443d040078e361c3c45740018002008c5c9400194da001c0008a77084600141bb812114d500060038a7700020d9c53a4001800a00040038053004a0b4c0378a6a8003008c5c9800080a7001c01282d3000a0cdc53b8a6f1402126402982d914ea118c1238367013a23744e18a6b081e200a04ec24b14a213b43e6405380462e4c0004025804a014c53680231725014e0028a750fa229da012c023172629b40128a6b000a001c53b8a75144e150c537849904da29cc2968a010496014c11a811d0fb60c7423f850715da084c1dc86810f860c0c3588501035e0f9a03fc8e5045a184435d40159bf601fa008c011002a2ec204dca6d02621452045ce970115025e74a808a81233a743cd407f8b521f7203ec5570dc501ee5cd86e280eb10bc53a407389320802024c489040900c60c889828013235400440178022005a006c4a3116d00065358c8314ee001c53a802514da07045ff853d0046304c4d786670b26325421e86e314de1bdc667803117ca15f4036873719ca0edc35380491b5a2fd4039800714ee008c39b836705a6126425288d1000a294c2b0870d06320d2c0ef8a9b188a29ac08e84fd09ee04a400087db001a30cc33940739a220f4c3e485a7076215247348e9d1cf6028c6f883cd06c220040398a5106f501ce53b8a750a921264712809e804b289c53786f71d3a001c53b800514e6379440987211c4a29d47348367199e01cc5398a01094a1bcc06b8bf1004a2a6a039cdfb0b9601cc3af82dd0cf101ce73d8a770a922ffc29e8023182626bc3338593192a10f43718d11012615f40368031166a01243d987dd0ff62004003849914da36b45358c830066070408e87db0f922fe46f78ce502b60bb2018c667192a167421e803114d901b61c5887480bf07bc43a40319782247c1ab402380be008c0038005040200c4003802305a6017c00280bb0d9a0d441ac805714de2f7c13b82730efe188453b8a6b034229d4231824706ce19cc05b846b073e0e944998c29108e22ba018ca6b00be001c53b8825004629bc51387f714ea0b4c0188005066e2b6c1b380c5118a1e3c121800300c626ec0c58715121222a4116406382c229b202fc499000d015e0cd819d138e0372026c2d90099014e500881314a6159c3798a2d11fa1efa025c6f313ea1f2a011c0070932008a012ca7314de14b42db8aac8047001c539881314de2804296802508ae008c05d819b000a06744e38aed088a23b4468803116ea115440f8a6b009600140038a73004a29bc22b819b033a271c0188b75103e014a025ca6d0bf6047c37e8c07037e2ab43af81e102221f843f3403d82560c1a012ca73000e02ec5378031000a012c01e84490d9a0d54012403d804a29cc0038023017629bc018881314ee00141aa826d0c5200f45ba89ad08a611044768a6b115e00b410582190dba282c055404b94e6008c53685fd023a29aa012ca6f14e6207c029402394de289c50088130a5a1bcc5298bf10ace286434a8a9113ea099c32486ed08ee1a7c4354007800e29ba010c04b14d9001e0a98a6f14d600840118025000e128c0028a5114ea015c5ab8191086600d45398aa0806b26ec19b8bdd09f600d43bd81f50fea19c202bc0250042289c0c5805280432a845368bff0a7a325409385931a22008c003811d199e07bc0128951012621d410a84a3017607a40fc8cd903f6001408f8a511c4a29dc0b08e7b14e6379c00b858b186a37ec33a87b3076229d42a4840f0fa2091c74e8e690026))) (q (ReplayFast.packedGroup 6 0x260038a6b03ee02c400c8a6d0676006c53a80b1000e0d1c535801914da29441858a7707c200340b289f70011006e46e82d105aa29742ac859a8013190452880090e1e1bbc2bc82cf0bba1bd2006ca7700620cec0588395087e0e745904007803229b4003864113762bc400c8a6d000e1904006877b0e1626ec46c8138801b1dec00c8a6d000e008c4dd8a6b03ee2344006801b0daa2b8c513818a803729b432089bb0ac2009a006c8d1004600645368007137629ac095800d15c6289c0c5400d94ea1cdc36d8a76800f02c400c8a6d001a001c53581f70c8a2494012400d803229b44dd8023016229ac0fb80110ef600344a78007005222a40e389e511b2231c116874f00363024005402980321c54536400d804602c4535812b000e07dc00c8a6d124a26ec0068a2711a2231c571401188ae0042003c0b1004629ac0ca877b003229b45df8007111e0a4c4dd89e5129e29b427d88d110a614e40d5886a8047008c00c8a6d0ac21bcc015402394d607dc058801914da008c32289250b36009631e86430ef602840d4850517da08b40e4874f0ca228fc132828f0e661cc2011c023154229ca011c02d0ef6006453689bb14d607dc058871509f615545b48065070a134c014802303ea29dc3af829315820e5415e8077047e1fd42a58125087e069c53a87af10a200944fe8b4707fa034c0688037031e01a2016c019172629b2014ca6d09f61c54513818b0045009e536870f00e1009652881d10f0e2ea2011c77b14da26ec0db81c8804330ac012401f803229b400aca270a860052007c00f044a11f200dc8250c6d003e0078a72802f03fc3b5400d924a003200ac0ed01ce038c38a807e8027289c54f400f913e163a006c8e703cd00164068815199e236a000c00d093a00340098015000a09bc000800f005a0c2c0138a75005229aa00ac00f00020c2c00a88f300010056536802d00261c5453784a514ea00543db826500810056002800d04de009c02c802e8027004c5c98a6d14ea003400080050fa20b240404013805a003c0008a6f061600140068275004e23cc4d88a750eba288c00b8151017604f4469804f13ce27ac4c28091000a0034200800106ca10941fb400f94ea0014006800f003e29b4000801b1529003e0108005001a29d4009813704ea29bc002800d000226c451d84e300021d74006800f0f222c0a009ca6f0042000453a802d14da004c51d8001000a091c00684010b9e0052010c00d14ea0db40168005048e118c20080230c42025413a833705a602f45c985110766020c5368099010a308c1ae84290151006e5358a75001a0004511812b00360834010878f000a003400082f513621d7446887df098e003400282f511a200044d8875d0186029441280908043006c006812b032a29d41b68023005a001404a8275066e0b4c01e802103be0ecc28881fd0852189404c816e803700340958a7506da0014200802d006609bc31f84270be61d2c0028bbd069e006a019ca6d00021dec4e4401b85a600140068275080e04ac20a801a8047003424e8033004629ba019c00114d600cc53788f30f4500ce006812b000a101c0168275004e2f4c05f8381067a0112016c00114e62ac2014c00d000a08d424e842080430014006827507f6105a00dc495032a18940fe816e8023078c227400d94de0abc00089b100220034000830b1462027c002802d0036208c47a87970eb21cec30a8073000228c431b401b94d60004479809f000a29d4123800d00020c2c231840f003600b40088a3b00e629b408e8a75042a28c41d3878f118a1d743ab8877179a11345bd802902160dfc117821d0042262c1168a5b047e02cc3078690805b004400d800d00020c2c04f8a6b14ea0d9c2318005048e29b410a8001023a103c01680b70e5e0e9c1d18b64805b29b402a8005005a04740d082150002120416c809b009a01ac031832f104e16c410b8a8905b6021c11583a902f205f4246805080370034000830b1476004404f80050036173c0398012803729ac0028001013e00341858a75048e103c00aca750c3a26cc5188acf170a2472009c8c5036900460068a51013e0034000830b14d629d451d80110a8623240008a310ac600143ae8ab1066e033c1698b2d0766031418685f104aa08ac13680388023000400288c9059226c43c785cf132a1ec4478400d94d6004400088f3001a02ec518809f000a004c2518ae5058226c43bd850911a2000400287b111e1004e4688001013e001419b800d0c521d744d8801114ea0124207824711e62a8405d8a310026000404f8005066e0034314875d136229d4207824711e628c401d861d159e1c0c1e580ef006a1dfc478844d043a1c5454e401394da085408e811f115e240c5c481e900260cdc3bf878d0f26195c5ee82d7046e0052009c01b05ae004c048401b800226c43ae87df09fa11340028a6d023e103c4798a31064a0ca400d835106b229b42d883c30085006e58b8203012224bc282822d021a06044e986a4802b0aa41144011801a02ec000809f000a0cdc02b82d30932037403983290efe234c47889b10eba127c2268a6b00021d7424c80bb14622eec457871b042a29b430e84f9157215042e78703043a2a72006ca6b002a027c002833704da0004518801111e6006c2518ae5155e0cac1a78aa114ea091c00683010912) (q (ReplayFast.packedGroup 4 0x7c0588005003229b400580b1000e0d1c0028a6b03ee004400c8a6d032a0e5414981eb111a1c6c108800914e62804007800309de29d400688dd002a288c06a853e8017289c0c5801314ea005c005890108aa0d9c4478715152d002e058800514d607dc0088007068e006453687150ef6002a00bca51140a23f447f82708027006453688630162001c0028a7317b629d453b836714d600741a38a270fee0cec00c8a6d031607dc008871515ae150c00982a7065a042c03f83130d8a000c1fe822b121e0ef40798439089605045d74015866a097c0ca80b114ee11d41b3834308b6106400b83bf00f20944082400d81620654447834714a223245c587170aee15cc53b828f08ea2b6c1b387131276005c03c85db05be0412004c0b1032a223c149834717b629443c28717001a29d2002c01914da00543bd8019000e02c45368347000a294c02589c4800b29ac0048aa114e602c4003834712ae00645368a2703160cec2348de70dee339415b81f71a2200fc71288dd05a20b5452e84db124a006c0308067199e165428780930716008c6cc858910c637ec6888e6914ea02c41a38c9314da29dc73d83e10a9201d4010870919062cd400286770e9e0362011c6cf14e9006e19d88dd05aa2f1c4598abb12b60c9c27e88d30ee900260048a731541) (ReplayFast.packedGroup 1 0x53780010006006453684a3093a0014321863d0a0a2c4c25283cf168a2ea40478632800b00645368003094612741e789bb0e25000e00c8a6d0ab2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808100080a00000841000a000000000000000084000000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808100080a00000841000a000000000000000084000000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808100080a00000841000a000000000000000084000000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 86, 91, 157, 159, 172, 178, 183, 205, 207, 215, 228, 235, 243] 0x808100080a00000841000a000000000000000084000000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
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
