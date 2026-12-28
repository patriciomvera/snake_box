import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x72064)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc4581300)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1c23646b8c9)) (.fork (leaf 0xe21bc35867) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x17e2ec4f89b)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16228448889) (leaf 0x148689510))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe25bd24e)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1d21a433829) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1622b41882d)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f23a4728c9)) (.fork (leaf 0x19224444809) (leaf 0x141852))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x123896)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1be36c6789f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12263d272))) (.fork (.fork (leaf 0xa212422809) (leaf 0x11a804)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ee35c5b877)) (.fork (leaf 0x10d197) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xce19431843) (leaf 0xeedd63aa)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ae35469893)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x19222424809)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ce38c53867)) (.fork (leaf 0x1021fc2f83f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xcbd9031e)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1b634c6585b)) (.fork (leaf 0xea1cc31853) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x102145) (leaf 0x1ee39c6b8c7)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x1468dc))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xe75c738c)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1be3646b897)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x134838))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xde1ac2784b)) (.fork (leaf 0x15e2b45582b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x19e2444788b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xdbdb035e)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e6394718a3)) (.fork (leaf 0xfa1d432835) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xbcd722e2)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xd219431845) (leaf 0x12d8aa)) (leaf 0x1a233c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 15 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 12 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1c234467891)) (.fork (leaf 0x1ce1dc37867) (leaf 0x130830))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1c22844f821) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ee3a473867)) (.fork (leaf 0x1021e42c839) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xc7d8830e)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1be3746d85b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x17e2ec578ab)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1a625c49883) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x128820)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1ea3746a855)) (.fork (leaf 0xda1ac3182b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d22a452889) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e23bc678af)) (.fork (leaf 0x19623c45883) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xd7da8248)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x2023846e8d1)) (.fork (leaf 0xea1cc32835) (leaf 0x125e44274))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb7d68236)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1722844c889) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x12c828)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(prev h 6 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d21a433865) (leaf 0x106605262))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x14227c1081f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d239c728c9)) (.fork (leaf 0x12622c41803) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x122814)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1e61cc31853) (leaf 0x11e635270))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1ea3cc728e3)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x10aa13) (leaf 0xeb5cf252)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1da1b435865) (leaf 0x11161b434))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x2023c440871)) (.fork (leaf 0x1622b45288d) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3cc71873)) (.fork (leaf 0x19e2bc4780f) (leaf 0x145683504))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xdf5b724c)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1da394718c5)) (.fork (leaf 0xf21dc39837) (leaf 0x12de54278))) (.fork (.fork (leaf 0xda17426845) (leaf 0xc0d7a2f2)) (leaf 0x1722dc598a7))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x85)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xfb5ef25c)) (leaf 0x1de33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 4 6 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 21 4 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1ce1bc34867) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x610a212422843084)) (.fork (leaf 0x1822844f891) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1021e43b839) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xc658523e)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c23646a899)) (.fork (leaf 0xde1ac3382f) (leaf 0x11562326a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x17e2dc578a7)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x12e25449883) (leaf 0x14968b514))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xe35bf37c)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b235462895)) (.fork (leaf 0xf21a432829) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xea1cc1a833)) (.fork (leaf 0x1722a453889) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d239454869)) (.fork (leaf 0x11e23445883) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x101153) (leaf 0xd5da4246)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1be35c6785f)) (.fork (leaf 0xf21d439835) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb5d64234)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1b22644b889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xd619431823) (leaf 0xf0dda256)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 6 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 18 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1b635469893)) (.fork (leaf 0xe21a433865) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ce31c53867)) (.fork (leaf 0x2022043c861) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xcdd94242)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f636c6585b)) (.fork (leaf 0x1e61dc39863) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x10c145) (leaf 0x1ea3cc6a8d3)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16e2644b893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xe95cb252)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xe21b43582d) (leaf 0x110619430))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x20238440861)) (.fork (leaf 0x1762bc5588b) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x15e27c4788b) (leaf 0x144681286))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xdcdb2362)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1ea1d432835) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x11d88a)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x2023e460881)) (.fork (leaf 0x11219b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xf8dea25a)) (leaf 0x1a233c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(bitC h 12 1 2 (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1a233c48851)) (.fork (leaf 0x1ce19c23827) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x18620c21803)) (.fork (leaf 0x1c629c51883) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1de39c71867)) (.fork (leaf 0x1021f43a86d) (leaf 0x13666527e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc9d8c240)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f63746d85b)) (.fork (leaf 0x1021c437851) (leaf 0x11862926c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ee3cc5b8b3)) (leaf 0x1de2fc578a7))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe65c5388)) (leaf 0x202304588a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x10de14266))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xde19c27847)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1de33c5786f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xd9dac248)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e639c728e3)) (.fork (leaf 0xf21d432855) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb9d6c236)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x2023f47d8ed)) (.fork (leaf 0x17627c4d893) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xf4de2258)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 15 4 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 11 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 19 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e635c69893)) (.fork (leaf 0xf21a433849) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xee19c1b827)) (.fork (leaf 0x16e2bc548a7) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23a4738c9)) (.fork (leaf 0x18624c41803) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xb615429813) (leaf 0xd1d9c244)) (leaf 0x1f62f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x139842))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb1d5c2b6)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xed5d3254)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1da1b43584d) (leaf 0x1358ba))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x17e2bc4f88f)) (leaf 0x17a2b45288d))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f63cc69873)) (.fork (leaf 0x1a224447889) (leaf 0x146685508))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xe05b9370)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xee1cc33837) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xc2d7e23c)) (leaf 0x1ee2dc598a7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x4f01e)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xfc5f13e0)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 5 3 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 21 6 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xee1a433863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x79072)) (.fork (leaf 0x1c22844f899) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1021e43b869) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x11f80e)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1bc35867) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x17a2d4568a5)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1a22c448889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xe2dbe37a)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ba3646a855)) (.fork (leaf 0xe21a432829) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x720dc1a833)) (.fork (leaf 0x15229c52889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23a472869)) (.fork (leaf 0x19226444809) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xd4da2246)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xf21d439865) (leaf 0x12363f272))) (.fork (.fork (leaf 0xd212422809) (leaf 0xb4d62234)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1422644b889) (leaf 0x1498e2))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x12b8a6)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1b6354698c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xba1340e80d)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1de39c63867)) (.fork (leaf 0x2022043f861) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xc214426849) (leaf 0x121892)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f636c6985b)) (.fork (leaf 0x1e61d439853) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x107145) (leaf 0x1b235c6a8d3)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x111195) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x129822)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1b235c63897)) (.fork (leaf 0xe21b435865) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xba16c2a853)) (.fork (leaf 0x1762b45588b) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1f63d479873)) (.fork (leaf 0x19e27c4888f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xdc5b1360)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e639c718c3)) (.fork (leaf 0xea1942a835) (leaf 0x13c848))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xbdd742e6)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xf7de825a)) (leaf 0x1a233c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e234467891)) (.fork (leaf 0x1ce1bc33827) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x12620c09803)) (.fork (leaf 0x16629451883) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1d239c53867)) (.fork (leaf 0x102a03) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x120810)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba36c6585b)) (.fork (leaf 0xde19c2782f) (leaf 0x11762744c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x17a2ec5a8b3)) (leaf 0x1de2c45782f))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14c691520))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xe5dc4250)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xde1ac3182b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xba15426845)) (.fork (leaf 0x1d22c454889) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1de39c678af)) (.fork (leaf 0x19626c45883) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xd8daa248)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x2023846c8a1)) (.fork (leaf 0xea1cc2a835) (leaf 0x126e46274))) (.fork (.fork (leaf 0xb613425843) (leaf 0xb8d6a236)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1b22e44c889) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xf3de0258)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 15 3 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b635c69853)) (.fork (leaf 0xe21a433829) (leaf 0x107607262))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xea1941a825)) (.fork (leaf 0x1ca2b452825) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d239c72869)) (.fork (leaf 0x18622c41803) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb615429843) (leaf 0xd0d9a244)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1e61cc29833) (leaf 0x11f637270))) (.fork (.fork (leaf 0x101147) (leaf 0xb0d5a2b2)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x12a8a4)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1b43582d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023f44087d)) (.fork (leaf 0x1da2f4588ad) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f63cc718d3)) (.fork (leaf 0x14224447889) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xdfdb824c)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ca38c62865)) (.fork (leaf 0xfe1dc39867) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x11e80c)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x87)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xfbdf025c)) (leaf 0x1de33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 21 5 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e2344678c9)) (.fork (leaf 0x1ce1bc33863) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x640a813024043084)) (.fork (leaf 0x14227c48821) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021e43a859) (leaf 0x133e604be))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xc758723e)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1bc3584f) (leaf 0x13683c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1622bc568ab)) (leaf 0x1622bc5382f))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1f23d4798e5)) (.fork (leaf 0x13625c49883) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xe45c124e)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ea3646a855)) (.fork (leaf 0x1d21a432829) (leaf 0x1338b6))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622a452889) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19623445883) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x124818)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1be35c4f85f)) (.fork (leaf 0xfa1d439835) (leaf 0x125643274))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xb6d66234)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1722644a889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xe619431843) (leaf 0xf1ddc256)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 6 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e635469893)) (.fork (leaf 0xd219c32849) (leaf 0x105e04262))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16a2b4548a5) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x20220438861) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xced96242)) (leaf 0x17e2f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1e61dc39853) (leaf 0x1388c0))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f63cc6d8d3)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16e27c4c897) (leaf 0x1478de))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xea5cd252)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xda1ac3284d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xde1ac33863)) (.fork (leaf 0x1da2f4568ab) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f63dc79873)) (.fork (leaf 0x19e2bc4788b) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x12689c)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1d2394718a5)) (.fork (leaf 0x108175) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xda14426845) (leaf 0xbfd782ee)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x20238460881)) (.fork (leaf 0x14227c4d88f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x12e82c)) (leaf 0x19e32c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 8 6 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ae354698c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1322240c809)) (.fork (leaf 0x1c62ac51883) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee39c71867)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xcad8e240)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f637c6d85b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13783e))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1ea3946a8c5)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14d693524))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xe6dc638a)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x10e615266))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xda1ac2684b)) (.fork (leaf 0x1762bc568ab) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x2023c4688b1)) (.fork (leaf 0x13e2444788b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xdb5af24a)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ce394718a3)) (.fork (leaf 0xf21d42a835) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xbbd702de)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x2023f46e8bd)) (.fork (leaf 0x17627c4d88b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xf5de4258)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 15 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 12 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d21e434867) (leaf 0x10960b414))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13224444809) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd2d9e33a)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb2d5e2ba)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xee5d5254)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1b43284d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1be35c4f897)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e638c59873)) (.fork (leaf 0x16224446889) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12781e)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1d239452865)) (.fork (leaf 0xfe1dc33837) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xc357f2fc)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x5d03a)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xfcdf23e2)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 21 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x7506a)) (.fork (leaf 0x1822844f899) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x104177) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xc4d82302)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c23646b899)) (.fork (leaf 0xe21bc3584f) (leaf 0x114621440))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1f636c5d89b)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1a228448889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xe2dbe24e)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xe21a432849) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1622bc1882f)) (.fork (leaf 0x16e2bc53827) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23a4728a9)) (.fork (leaf 0x15226444809) (leaf 0x1418d2))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xd45a1246)) (leaf 0x1f62fc5d89b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb4561234)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x112a23)) (.fork (leaf 0x13225c4a889) (leaf 0x149862))) (.fork (.fork (leaf 0xce19431823) (leaf 0x12b826)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ae35469853)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15a2a4528a3) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee3bc73867)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe214427849) (leaf 0x121812)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1f636c6989b)) (.fork (leaf 0xea1cc29833) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x103145) (leaf 0x1be36c678cb)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x10e195) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe7dc838e)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1348b8))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762b4558a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee3d479873)) (.fork (leaf 0x15e27c4888f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xdc5b124a)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e639471863)) (.fork (leaf 0xfa1d42a835) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xbd5732e4)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1b62ec4d893) (leaf 0x160eba296))) (.fork (.fork (leaf 0xea19431845) (leaf 0xf75e725a)) (leaf 0x1de344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 15 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 12 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1c234467851)) (.fork (leaf 0xde19c23827) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x11620c05803)) (.fork (leaf 0x14e29451883) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1d239c63867)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xc8589310)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba36c6589b)) (.fork (leaf 0xfe1bc3382f) (leaf 0x11762726c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1722dc5a8b3)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16626c49883) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1288a0)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xda1ac2582b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x20230440841)) (.fork (leaf 0x1722c454889) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x15626c45883) (leaf 0x142854))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xd85a9248)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x2023846e8a1)) (.fork (leaf 0x1ea1d439865) (leaf 0x126645274))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xb8569236)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1b22844c889) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x12c8a8)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b635c69893)) (.fork (leaf 0xe21a433849) (leaf 0x106e06262))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x15a29416825)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d239c728a9)) (.fork (leaf 0x14622c41803) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x122894)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61cc31833) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1ee3cc738e3)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16e27c4b893) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x12a824)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xfa1b43584d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2023e440879)) (.fork (leaf 0x17a2c45688d) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee3cc59873)) (.fork (leaf 0x12223c46889) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xdf5b736c)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1da39471865)) (.fork (leaf 0xf21dc33837) (leaf 0x13d84a))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xc157b2f4)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x7)) (.fork (leaf 0x17e27c4781f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xfb5ef3dc)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(prev h 4 7 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(prev h 21 4 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c2344678c9)) (.fork (leaf 0xee1a433847) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x2402803004003004)) (.fork (leaf 0x1c22844f891) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1021e43a869) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xc6d8623e)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b235464859)) (.fork (leaf 0x1de1bc35867) (leaf 0x115623444))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1de39c578a7)) (leaf 0x1de2c4578a7))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16625449883) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe3dc037e)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d21a432849) (leaf 0x133836))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d22a453889) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x13623445883) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xd65a5348)) (leaf 0x1f62ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfa1d439865) (leaf 0x124e42274))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb6565234)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1422644a889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xf15db256)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 6 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21a433865) (leaf 0x105603262))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xea1541a815)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x2022043c841) (leaf 0x140850))) (.fork (.fork (leaf 0xc214426811) (leaf 0xce595242)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b632c4d85b)) (.fork (leaf 0xee1cc29833) (leaf 0x138840))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ae2644b893) (leaf 0x14785e))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xe9dcc252)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfa1b435865) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xda1ac32863)) (.fork (leaf 0x1762bc5582b) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f63dc798e3)) (.fork (leaf 0x19e27c4788b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xdd5b324a)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1d2394718c5)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xbf57723a)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x2023c460881)) (.fork (leaf 0x14227c4d897) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xf95eb25a)) (leaf 0x1de33c658c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [101, 99, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x12222408809)) (.fork (leaf 0x1662ac51883) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1021f43a83d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xca58d240)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1021c434851) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1f63cc5d8b3)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa25449815) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xe6dc6250)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x10de14426))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xa213c2684b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x2023c4768e9)) (.fork (leaf 0x15a2444688b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12581a)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ce394718c3)) (.fork (leaf 0xf21d432835) (leaf 0x128649276))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xba56d236)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1b627c4d893) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xf55e3258)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 15 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e635c69853)) (.fork (leaf 0xf21a433829) (leaf 0x10960b264))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e23a4728c9)) (.fork (leaf 0x18628c41803) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xd259d338)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1398c2))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb255d2b8)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xeddd4254)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe21b43284d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1de33c5788f)) (leaf 0x1da2f45688d))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f63cc59873)) (.fork (leaf 0x14224446889) (leaf 0x144858))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe0dba24c)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xc357f23c)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x5b036)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xfcdf225c)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 5 4 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xde1a433847) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x2102202402803004)) (.fork (leaf 0x14227c4c821) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1021e43b859) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x11f88e)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1f23646b899)) (.fork (leaf 0xde1ac3384f) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1da394568a5)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x340580a012223846010) (leaf 0x14968b288))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xe35bf24e)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xf21a432849) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1622a453889) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d239464869)) (.fork (leaf 0x1922a444809) (leaf 0x13de74282))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xd55a3246)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1be35c6789f)) (.fork (leaf 0xf21d439855) (leaf 0x13a844))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb5563234)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1722644b889) (leaf 0x159eac292))) (.fork (.fork (leaf 0xd619431843) (leaf 0xf05d9256)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 18 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x131832))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee39c53867)) (.fork (leaf 0x2022043e861) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe214426849) (leaf 0xcd593242)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b634c4d85b)) (.fork (leaf 0xee1cc31853) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x109145) (leaf 0x1ba36c6a8d3)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1ea3545a875)) (.fork (leaf 0x13e2644b893) (leaf 0x15069928c))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1298a2)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ee3646b897)) (.fork (leaf 0xe21b43584d) (leaf 0x110619268))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762bc558a3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x19e2bc4888f) (leaf 0x143856))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xdcdb224a)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ea1d432855) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x11d80a)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x2023fc60881)) (.fork (leaf 0x3342e84f09c1362484501a) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xf85e925a)) (leaf 0x1be3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 93, 13] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e234467851)) (.fork (leaf 0x1ce1dc33847) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x14620c11803)) (.fork (leaf 0x16629c51883) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1de39c718c7)) (.fork (leaf 0x104a07) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x120890)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f63746d89b)) (.fork (leaf 0x108a0f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x17e2ec5b8b3)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1aa2644a893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe65c5250)) (leaf 0x2023045c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x10d613424))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xda19426845)) (.fork (leaf 0x1d22e454889) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1962ac45883) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xd95ab248)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ea1d439835) (leaf 0x13b846))) (.fork (.fork (leaf 0xd613425843) (leaf 0xb956b236)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x10ea1b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xf45e1258)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 15 4 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 11 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d21c434867) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x7e0dc17827)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e23a4738c9)) (.fork (leaf 0x14624c41803) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xd159b244)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x104147) (leaf 0xb155b2b4)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x148860))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xecdd2254)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c23646b8d5)) (.fork (leaf 0xda1ac2682d) (leaf 0x13583a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023fc4087f)) (.fork (leaf 0x1da2c45688d) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f63cc71873)) (.fork (leaf 0x16224447889) (leaf 0x146685286))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xe05b924c)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ca38c52865)) (.fork (leaf 0xfe1dc39837) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x11e88c)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x4e01c)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xfbdf03de)) (leaf 0x19e31c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 21 5 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a233c64851)) (.fork (leaf 0xee1bc33847) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822844f821) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1de3a473867)) (.fork (leaf 0x1021e434859) (leaf 0x13466127c))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xc758730c)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b23544c859)) (.fork (leaf 0xde1ac2782f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xca13422843) (leaf 0x17a2ec568ab)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16625c49883) (leaf 0x1458da))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe45c1380)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ba35462855)) (.fork (leaf 0xde1b43582b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1722d41c835)) (.fork (leaf 0x1722a452889) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1da3945686d)) (.fork (leaf 0x13623c45883) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x124898)) (leaf 0x1f62ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fe37c6789f)) (.fork (leaf 0xea1cc32855) (leaf 0x125643484))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x11b806)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1b22644a889) (leaf 0x14a864))) (.fork (.fork (leaf 0xe619431823) (leaf 0xf25dd256)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 6 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b635c698c3)) (.fork (leaf 0xd219c32829) (leaf 0x105e04406))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x20220430841) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe214426811) (leaf 0xcf597242)) (leaf 0x1f62fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61dc39833) (leaf 0x11de34270))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1d239c728e3)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x10915f) (leaf 0xeadce252)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xda1ac3282d) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xee1cc33863)) (.fork (leaf 0x17a2c4568a5) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x145683286))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xdedb624c)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d239471865)) (.fork (leaf 0xf21dc39867) (leaf 0x12d653278))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xc05792f0)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x5)) (.fork (leaf 0x14227c4d81f) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xfadee25c)) (leaf 0x19e32c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 8 7 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 4 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 21 3 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x15222414809)) (.fork (leaf 0x1c62cc51883) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ce38c63867)) (.fork (leaf 0x1021fc3785f) (leaf 0x13766727e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xcb58f240)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1378be))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1be35c678c7)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14685c))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe75c7250)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x10e615428))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xbe16c2784b)) (.fork (leaf 0x15e2b45588b) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15e2444788b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xdbdb024a)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e6394718c3)) (.fork (leaf 0xfa1d432855) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xbc5712e0)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b627c4d88b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x12d82a)) (leaf 0x1de344678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 15 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 12 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e636c69893)) (.fork (leaf 0x1d21a433849) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e23a472869)) (.fork (leaf 0x15224444809) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe615429813) (leaf 0x123816)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb355f2bc)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xee5d53a8)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1b235c6a859)) (.fork (leaf 0xda1942682d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ee35c5b897)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1a224446889) (leaf 0x148689288))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12789e)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1da39462865)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xc3d802fe)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x6604c)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12f82e)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22c450844c787160dc4262c34106860d5222ec45d10b212ee43e835c89471a8c1e8848b08c1127616b8354893713e424cc08503e111fe31f88e70c4111f63548a8b0d4511ee06b80d906b511c652786ee88df2074410835888db07ec51c81f688d70e2c4fb4465875221e4439445d90aa0ae442c4453867e0fc619c833506a90cfe16c83f0867b0cfc19e8354889f0c6418f835a889b399c73b43cd879a3312225c3cd198511261e68cc0888f0f3465f4445879a32f21dac3b517b9110e1da8bda88630ed45ec442f876a2f5a216c3b517a90f061e08bce88570f045e6442987822f2a209c3c11791103e1e08bc6878b0f145d8440d878a2eba205c3c5175910261e28baa880f0f145d443e187c22d5a201c3e116a910061f08b5287ff0f845a843c387862ce21e4c3c916510ff61e48b2687970f2c58d43bf87962c621dccb0b07720efc57e43fb87722be21fcc9f50b7d0fde4f885a0856727cc159429d93de0a72089c9ef022501464f9805087eb1ebc50043f385a211821f8c38306e10fbe3548a7b0d4d0fb64fb803d01510fae31d86a687d31ab4316868487cf18243058a1087cb0d842cc88290b290f8e06789f8879b32e40008cba878f27fc17b805705fd0f165d28377174d0f065e18bc502490ef65d98a3317690ede5ef866117c10ed65e8839517a5002e5ad800b079e0f845c683b516922d5c5b3800b171e2db45bb43b596fe2df459f8a2f1681002e1f183e507c22d641e78b4b079a2cf41e48b2f078e0edc1de83c1078a0ed40058e751ce62afa005c00b15990ed61da8ada878b0f1457243c187822bca1dec3bd16050ede1db8b12878f0f1c59043e596b62daa1f1cb6d16f50ee61dc8ae706be2ba21dcc3b915d50f865a6837d169d0f3e1e183cd16750f0e1e783e107860efc1dc8b0d161e2c1c57d8afd15ee2bac0d58ae887c30f2c58e43cf87922caa1e6c3cd07960f1c58f43cd87922cb21e5cb1500062c5a1e4cb2306c22c921e3c3b707862c421dbc3bd076e2c021dec3c1077a2bc21e0c3c507822b8a1e2c3c5078e39cc7388abc878f002c56543c5876a2b621e1c3b7077e2bfa1dbc3bd076e2bba1dec3c1077a2b821e0c3c1078639c47378aba8787002c56443c1876a2b5a1dfc3b707722bb21dbc3bd076e2b7a1dec3bd077e39bc7368ab8877f002c56343bd876a2b521dcc3b715ba0ee41de8e6b1cd22ad21dec00b15850ee61da8ad0876f0edc1dc8e6d1cd62ada1dcc00b15890ede56983b593e62b3a005c9ef158100260048a7700150ece0048a7500150ebe0048a7300150eb60048a7100150e660048a690015001e0048a53001500160028a21000d0e560028a1f000d0df60028a1d000d000e0028a1b000d00060008a1900050dde0008a1700050d860008a1500050d7e0008a1300050d764fa89f114190d6e4f989ef14150d664f889f514110d564f789f3140d0d4e00589ed00110c5600589eb00110c4e00589e900110c2600589e700110c1e4f0800a8597277400542c993b6002a163c9d900150b164e2800a8587234c00542c191a2002a15fc7d7000d0af63e9800685771f4400342b98f9e001a14fc7cb000d0a6e3e4800685331f1c00342978f8a001a14ac7a300050a463cb800a851f1e5400542858caa001a141c653000d0a06328800684ff193c003427d8c9a001a13dc64b000d09e6324800684eb191c00342698c8a001a133c61f0005098e30b800284ab185400142478baa001a122c5d3000d08ee2e88006846f173c00342358b9a001a119c5cb000d08c62e48006845f171c003422d8b8a001a110c5c3000d08562c9800284271644001420d8b1e000a105c58d000507b62c5800283d7162400141e98b0a001a0f3c583000d078e2c0800683bf15fc00341dd8afa001a0edc57b000d07662bc800683af15dc00341d58aea001a0dcc573000d06d62aa80028363153c00141af8a9a000a0d6c54b000506ae2a480028353001c2a38004834f001c2a280048347001c2a180048343001c2a080048323001c29f800482ff001c29e800482fb000c29d800082f3000c29c800082df000c29b800082db000c29a800082bf000c299800082b3000c298800082ab0024297800a82830024296800a827b0024294800a82770024293800a826f0024292800a826b148400441338a360022098c519001104be2858008825b1414004412b89360022094c4990011049e1db8008823f0ed4004411185960012087c2c900090436162800482170b040024107857e0012081c2bd000903f615d800481f70ae400240f9850a000207bc283000103d613f8000817f09f400040bd84f6000205bc2790001029609b8004814704d400240a18266001204fc1310009026e0978004813304b400240978256001204ac1270009024e07d8000812303e4000408f81ee0002046c0f50001022e04d800481130264002406f812e0012034c0950009019e048800480cb023400240618112001202fc06900010176033800080b70194000405980be001202bc05d0009015602d8004805301640024027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2b44fb45d786fa175a1fcc08707f10a1e00082868b0f000c2c343998732235a3e3c37701fd0eee1cc83ba8cb30e5432c47c586c201aa053c0a713ed02c605889f6815302a44fb40ab815627da057c0af13ed0bde17b89fe8f6f0d7c01542f585ea27fa09cc3950271018e001806288b31164501445b88b6280a310c3770c4109de003827685ff0bfc4ff42fd85fa27fa17cc2f913fd1ece2308a028f5f241c50047a7921228023d1c90b14011e861d989de8f3f260c502479d930e28123ccc00913c91e5e4bf8a048f2b24045004793931228123c7c98514091e364c08a04819b03344fc44b9897228122fdc5fb13f117fe1b085948bfb17fc4fc45f58bea27e22fcc5fd13f117de2fb89f8886717e44fc440b8012148a200c4330872283a01ec03d13fd0f2e205840117362e745c98b9116da27dc06f8b7d17062dc45ad83ca880310045b68b7116b60f2a3c1c18104be08e23bac75915221d723b7c2e305ce0d523a4cc110d6a304a068c0d113f11d064fb80dd01550fae35683ea8e7b11f413a86b106b91cd6444888d14211c9e02c835a8d871b0c584468f8d1e38ea392c68f1c7110062008b888d1b1a3459a46758cea2d0a391c38b13fd1c8669583211a591c7e630871f18c51c766bd887f1af91c5e4ff82f702160be2389c7850ac61aa2388cc9f0f123272387cc6f18e231846318c5514a2313217dc2fb13fd1c3605489f68e171e143ab47098bc21d5a37dc7690eb11bce09184228de327fc17f8a2505f511ae23583ec8ddb131426146e794060f5422fc48908af117c52e84568dc721ec43b8a108d97207c41184cf899e2812364c59f0ab327dc0588a250159152e0ff81f8879f123c09f8462874b0e8c1d289f9078b16e42fa43c38a9628121e0c6410d3d0ef616981cc876b0d7c2ac400b877a1b241da83c107922f041e2800b16b60f0c5b18b6d16e9002e5b683cf16ee2e2c0058ba28d930edc5f543bd97fa2fec36483bd17d91b261e48bbd0856110c206c3b717d10f2620686c908022e2c1e483cf16f11b265d08401170e2df45bf8b9f172628c45c8440187922db45ba43cb87722d7a1e4c3b907862d921dcc4010d921b2c1e483cb0d860ee2365c68d166d1b2633a8b448d872c142b88b068d7732ac0038cac8d3733940028ce68d3327fc67982dd19e90ea634c89f91b560ea46d646999b5623346d646979402382c4a78e0c8d1f38dc31a8e348807395c1d98e5887c3397c0048e60879f0f0c5b483e10cea0f3c5a443c388061a3c34683c28d1f19d45a3468d966227dc03f8b328d17335c3e18cd8843f318410f8c628ceb2cfc0438b408cdb349469c8d3b1a5634b468f8a631a2d195e1ae837d06b519563d6885c8ca718ec352429f94020a7c14b89008ca3202c408835c8c9f0494043870503e10cc619889fe8c9b37bc21b8df08c971a8c13a81e906b919265008907153a2422122c9f9046209142fb42758d3e09d4351464786660ca41ad46458236173a321ca0512fe2aa44c343f39406121c1f9463589ae280225ec4bd140918c64fc85e104fb1e142fa426984d209f435044d79332135c5024627830606141aa461f88f600dc055461d932a23644c4461b88ce11cc5074259941e09640ff81f68c331f0443946179456074230ac2010212074a309c47b06b600dc059460b89ba08140e74609824207c22f9c9ff08ce0c9c17f45ef830a01aa2f5c201030604040e945e987be0f741aa45e790b22a7442d45d593f217e411685f48ba7113c17c45d1920628022bbc8730aee21a22e7c20103f117360f881f7012e172e101835a8b931dbc4fb83970b8f01f405445c59bde24d46f845c39116223c1ae45bf8d7a28420e6c1cd145207422deca0308be298422c4511907e14422ddc7230e4228422d6c7810dc21d72016c02d13ed1536461854c8b4b305c61645a198c2081c631459b918222ba2c9c87314fa21b2069c0d313f1164632e87608b1f280c1e884870afd16360f6825506b1162e50183d10b1312242bf458590e629fc43845838cc6160631486208a9b1e442a6457f88ae280a2bec221046617ea2bdce1f075a38822bcc62906b115de11882be81ab03544fc4575917e1382067c9f9145a033a2b9c983153626222abc37314ca0dba043c0870b7627e22aacd4f1ac5154e6db83991b71154672085508a6b14d472545518a6a39222a7c92f125a28422a6c9cf13c9152e2608a49096d15262fd8a790bf914e64d985388a8f18bc1ae45458f6a21c22a1c6d30c41150626a84bc8a7f1abc3598a108a7b256422b453b900e29ec40245398f8221a229bc887142114d672283af1c8d14ce37586e906b114a641c85288a631d6c54d87608a5f1b9c37283588a5b18f41ac452b917621c2294c83706b1149e34f8a8d0d411496122835c8a4326a44d78a108a3f1eec3fe451b90e22aac43542bf857e0d7228cc66d0cea0fba289c7850eb5144641e83588a1f1b84502450d875e144a169c63514010b3616982cd06a9127616f849c8a1721a414d886e8a13048c20d4507940a1b64282c99b1301140e08c81fa8a0327dc1208071015913a636186c90975139e31f869e89cb1efc43444e190e22a84437447f8cb611fa26fca05130e2ab44c144db93ee01f412080ac89b32394473835889a726cc50244d187a2133e27c84b6897721e425d44cb9166) (ReplayFast.packedGroup 6 0x276e04380bb0be9276609f858893af122c24387fc938f1eb43ca40f181e603c450749c58cd605143ab49c3932a281431a8187097927063ab8a8f0eb926f6334866706b126e63358458936b050c1aa49ad940228442a7894b0f5d269e4a886b30d45267612e8238933319ec33c864893271ff440082990c95198e332866306b1263e01785c693131e2404385f485771e9c15d85d0930f236c46e8358930b052c3b486610ec1165e46d85969307093c507497f8482060411c497586aa189c07f4967926224cc1ae45a78b4e16524b1c3d707a228044cb878c89af135426b878c92c30b6449c45978f56165a4afc459147e1eca2e3c9f70496171a4aec25704da283a3bcc7790ece14c24adc19f033a0d524acc78904ba1d5a1ecc3db07b20d5230ec0710c39135e26b8a00927300c40a687b6926f17642ff493585d20bac1aa492b91be23841ac492591be248e3dd87d0911722d44ff89f708ee00ec17c48898cba1da43af48878cd217943ab485b9ba6378a224cdc71b461122429cd7f1b2121162a18d709073355c6b848299aae35aa40acd311a8d20461ff8d1a8e23341c68d46bb9a0e348234cc6bb0d311bee6338c7c8d37319c6414697885a3142347cc3b18a11a2e61d8c56881f103c61642cd859a302232bcbf1181118fe1668c028c3f2fc460145a38b06222c6c045838a8622246b645438a86221c6ac4543888a216c6a4444588521c44699442987fe1a6c68e43ff8a860ffc2148445199d150e3458d0887ff145c1ff88531929145e28a884518fd145624b883918d1125e216882918a510b62168815187910b62078811185d096652484cd09920962207c3b7085a30621dbc2cd081e3012166c407076e2fca0ccc14b029e1bea039c01d0036187c4fb402b801e00341af804b059a00aa035c36100e6066403543338666203c40c83290cad113633487850bba1d5a1fdc66711ba0ddc31f862b0a850ec61bb88e10dd2160a139c9d70b450456139811480a709cc02942a787620a9a152c49705490ade28b82b68543145415043b987722e0c1fd86971731101e1dc8407089a2e122bdc57b0d1d2236446868e912715ec4494915911a224a489cded1bf924366f58dfc921737b46fd49099bd637ea483cdcd1bbd24166e68ddc9207366c2a949019af2363247fcd771b1923f66bc8d8a91ef35dc6c548f59a9e3592479cd511ac523be6938d3c91c734a469e48d79a5234fa46ac4471a250f3664483cc91a7322c1e648d198be31ca467cc5d18e5233662f8c74918b30d4623400b80163092461c00b18450ee646183b916c1230e5ae8b7287c3393c1f044439c9a0f82215ce4f1ca510367268e5287930f2460643fd8792302a005c3c90016303a1e5c3fd17e90f26461840d088610ac1e583c9177d230e1fe8bf891470ff45fb43e19ca20f8229ace430a691a3e719868e912738c434747259c5e1c92447ce2d0e4915ee704857a911b381c2bd46c39c0a1b0a346ce030d8519d6700868c8aa736a433a444b9b4e112a1d4cda50aa60ea46d845538aa636f2445cd6911133554443cd4510b734bc388cd190d371a2c682444799aa111a218ccd3086110be668842e8d333334214468b888a1a6434d8ccb0d16336a34dc69b19d11a6634c8cf6879b326c1e644139932104a204cc9708111aee64983fe888b214c22286bb19221c4465046bb8d7632ba429cc7b108b319441ccc4f105330e440acc2b10233054216cc01081f0edc5f74407972e0fea1dbc697076e10b42078bb7172a101a1dbc3b717c51a5e5c0844d96ba2dba1dfcaf7077d100e57a83be87c311341f084031cb90f861f08e64889b113434b84031cb51a5e1f08e628af715ec70e86971c2515ee2bd8e268d871b0c70d86971c211b0e2bd8e248d1b1a3470c86971c1d1a362bd8e228ceb19d41d48db48ceb154c6e0444b88960ea46d9444b8aa636fa224c449075236ba224c5531b75111e22384490d16338a224c69b19e1111e34c8cfe886310c4223868b19c1111e34d8cee88631a6467e442f885e10c43458cde88631a6c676442f8d3233ea214c429085e1a2c66e442f8d3633aa214c69919f10f361e684290e2232a2214c6bb196d104e22584130e22329a209c6bb1969102622484090e223292204c6bb19650ffe22383ff0e22328a1ffc6bb19610ff61fe843107962eec21443fd876e2f9a1fdc3fb085e104c2048bb887f70edc5f243bf87fe19d434683fd077e0fec361480b807a27da3dece150916385a3d2c8e10c561b6431045ef9b420e346cf45bf90f621dc2df84ba823b0d8404285ee81ff0ddc0a4811d01fd165e00087db0f7a1e922cac3610b2e1652329c6ad0ca520161b0807100d51c263c287088ff70d84042806a8fdb275438446178402042430b86148fd326dc4dc8608832f065c12f8151047116061bb85808c3b0d842f745cf8c3a28122a6c1190b9d0026004854c8fb326cc4dc85088faf104420a81f08a4728144cb88df130111fe1bb847e89a31344502445788ae280a1f2c5e30daa0f9228ec48d00120e8429143b387120ecc239851c8fab1e440048957119e279225fc4bf1409033e06780d28afb15f44fc409d86fa02723e9c4bf140912de25b8a0489831304502479b800e1e6a3e8c0010f490eb61d6895e8f9f241450043af875e271a3e6c0050fb11f2e1d9851c8f93))) (q (q (ReplayFast.packedGroup 6 0x295417c405780ae01640534b4f9b0e37dc6cb8de708962d365848dd89697122420d4b498912108a5a3c5e50bc60d6259dc5e516752d1645d8868968726dc4c54b3b82da056459d47cf8f9e28025a0c045019d2cfe500899511b21f3a03fc07f13ed2cf655a800306b52cee3b486630eb12a1e36b899b13151f3e3e78a870f452ce601b85d393fe0b442e94b37820208040e640d3808a034a59ac03714512cce050841e8f7f1efc3e84a5794ae2cba516c1f9145a07d2598c9ff072e278a597c9f7006e0e5c0574b2d8dae1da43ba4b2b84a2072a30cc8bb0c312ca632e8512964f00dc1ad4b258cba1a12591c77f110d2c8646c89b31315295e2f08a5713ed2c7e3bf8888963b345c69b8d030e212c6e1c3833b13f92c6650284ff10621e3a53bc0a900ce02aa3bec77d14ed027e0e5809f039d2c5e4ff829305fd2c562b784329627036c06e8a0e822f040408b87c696232804319894f0cfd27763c289dc961f253c22d82d113fd101e1dc84070bbe2df255ec3f1142529763c4877f03f10bd64ff82f514ba0bf2289c5e10a2528261ca835c880728042018de912262b5c504490388062822446c403111917be2f7890288932af42f784488ceb100c33a43a98bde0ea2451c7bd11451a66523869887ff1ef452383bf07fe3482217ca47085d14563de83bf0a2a320a218ca470861235652388d487fb1ef41fe43cb8f7a0f2a166c3bf0f7a0b321e4c7bd0791150e1df8a470f7a150c6b544298f7a291c1df842890230efc3de8a4710211a5e3de83bf0d2d125e3de83bf092d160e1df8a470f7a160a222c3bf0f7a291c2228d468c7f0efc3de863e8a2f1ef41df8516961b0efc3de851518f9103e3de83bf081d0ede3de83bf076d101e3de83bf080d0ee63de83bf077110b63de83bf085a315a462c00b118921163de8a47077e211248ac403122915ee201857a9127100c44946c388061b0a346c4030d19241e55e8906920b2af4482444b8bde112a2a9c5ef1b3a154a585cabd1b912c2655e8dca960f27dc1c087c8960b13f424283a704de102a581c9f701b200d40584b0182421f1a57fc9f70716015257ec12303f12bee0a8815306a91cae2d08c6e8e531cac394835c95f32b2c1dd8a0e944702bc51187c895ef20ac4168358953b265454e4af58d0e2a1c34043339a560ccc6964af39406123c0a6857e95e327dc1c5803101512bbe2b789550ff92bb63c4877f030e11b2575cc61043a318a158c2b110e52ba64ff831f006e0bf216ac2d505b60d52573ca050dc226dc3cb4ae58b6221b2571c2d30c66074a570c0e701ca186a2d6c6e10b5a1e04547875695bf1e143544add91b2259c3d34adb86ba1ec42bb4ad992562ae41ac4ad79bee37e42e28de11bc92b563d6835c95a737bc55a8df095a30efc3de83b70e921692567c477028a29b622c8a6d08b52b3617c8acb86360c745074ac98fba22ec4574ac780fa01fc42a4a2993ee02ac51480ae8abb15742ad83b4958b01dc10181d295871d6c3af85dd0a652b063908d1f1a02342a55fc07d13ed2ae6500899511871eac2e8400b8f7a230c55f8bff02e22ae40054abf87fa002a0b8c17117d92af65018dc307ae37123decbb305a62ed2201c7bd14050efe1df880b080517be2f789fe957739541f04ab987960f2255bc48708c50ae6243841a8083010401687b6852f0ae414b8870956b25244a3835c8bbf2e4c06f8b908bb7176c2ef83589553012c017c02f0f6d0e4e0eb81e30bed03ce4fb839301e61f222fdc5fb03aa17d2553c2af050d00ce01987b68c0718143018a10946b08cc51a4aa38d5a18e43544aa18d5a18e41f74a9d91b21e7a54cc48b10012a4e27c84c280d70214035406d810201b2546c2d913fd2a2e117823b0bed2a16356835c94fb15bc3514a778d5e1a8a53ac9b714e716e44344233846608842fb43b996da0ee2538cd0b1a3d1b1e60886c7182529ae6f789491be101563e48055015105c660881711825299e25d859309c21ee45334a698976164a533c5af06b929963b886e294b3107c52c842294c321f42d7886e94bf37546f24a3d8782190451e46c198221b046094a5b986e30fa52bc0d913f1170e6bd85c31af9091e118822110b108d6123823510b108de42e823710a9294e3fa8951149f1b8c439418d831606341aa4a4b81060272401c801153e200a523ccc707ea332251fc873046221a2311c6230c4128f60eb86a6946f15bc4fc4a35848a2162519c6ad0d521a84330853c94630a3c1648a108b3f167c0544a2f97262e44512c0e901de0d6a510c62106b1287e1ae84bb0f6a21d23e2cd731b0d01b603687c4943b280c17288169437121c3d94a1983b606e42fb4a17942a12ec4374a1594fe16c44f74a13870e0dc2506c67f03ba1a12505cdd91bce37da504c9150d1a14d4447840d0aa2110a38dc71b06b9281e092841a93fb0dd452f837093f7196c32f835893eb30fc62a495f92be280a4f9c5990bfd27c6501848913d114964fc85b910de142c29285fa93db27e446389ec93df12ec1ae87b510e527b64fc85b90ade17d2140c5d105021e8a2fec5fd14fa10ca4f5c4d50971205e40b8a0293d3280c0a5857e902f052c247857e9027205c4098a1093cf2804319894f0f4d27963b4859093c727fc23b803b05ed27860fa8a3703ed277e1ac89bd076927763b4865d0ec5) (ReplayFast.packedGroup 6 0x1312627ca0507a22d821c4c37f0711312e36b8774948f34ac3238d2c8f7b10246358c808b4734ac4128d2c877f2e346ea40b193ee28a405888b5158d0ea658483a90f7a291c1df85a31b29102658484088d332c2434c44139612104a469cb0911a50f3658483cc88532c24214481196122042222cb0908891a8613d86a09533121c54c4b439182264a505c831168523ce502899b103e1e7a336cd0b1a4a19b446b8d4d11e6357c47b8d73144e361c4848bab1416240a282ca05104e1412623ca0513aa20c43cb4a5b98de1c3c38f8a5a9363281437089d113621e3a61ec43f08820d6a1ebc3d714052e6e2b38b9a987711e43244c39940611dc0a2845897431f745d04c2f8f6a21e42c24c2d8ade1e1413a4c2b9a5620646964c258b4231aa611c4790f292cf62208b3c970328345c08684844321f4110887093db27b43c589f8909713343e54849909621243ca4c218fba15b43fe447988f227fa60fc6cd0efe2c7c54189e49833005c00884c4982f21f4110886e982b1e2c3208714981f26545904c0d9406286c51d858e981729844f74c098ece1db450847e18ace1ac4351464b8fc2192a602cbf1077927764ea86d713b92cf621f8b3c980701dc0594c018d62156c57a4bfd84be07dc04b81f097f70ae424380990849109e243842697f312ec52885b109c12fde2da85f495531b845544b6980ee2da22deca0308ee05142de4be582be05bc32d86290c7a2f925c3c083170d2fd60918b4a97e704945164bf1840a07fc50740d181060342599c11b16652fbe100811b14591b6e3b287770ebd1b6636c86db06b12fae31687190d5a19625f4c9f701ae2e5224ac4950a112f9e502883b0f2d2c26647825119190f2658483c91486301a1e4c3c9183d290e6088c1314862ffa5f2c92b14412abe55785d0847f08fc0a287828c0f181c306835c97c7060c1ea8b0097c301f412581cb83962f7e52281c897bb1e2411c818097b716e42fd438f86f60e3c1c08a0e95531dfc3358756954b0aac143450989f2142250dc3d1143521ae0a38aa8883f27dc1cb803b0e190f662ec85dd06b101a64348aa510d5019e009800f07b213e4090841e80c3019c034806101392f665ff861e97af249c6f0485990b22f561c689fe933b06044ce48838e3a360a29bc8830a6d2f4e356862f0d092f4645f8acd91920dca528c4bb06ba1ee443943898712283a515ca01132a259c56e8b3f0c5e2b520e8c1d11456074a4d0cc610432318a468c7810ead0ebe4d083ae919b23444668c6118c631646268a50938f17a425b49419402265c2e847af8482063c11c42c58ba20b143d749078c6a26545b0467194021acc35786710d5a132c1ae8941138d24164ff861b159917be2f789068aa7154c483442f8aa62412204c409085d0ff61fe8c1e96130f2461049079612241a5e7cb091bb5111e1d48d7f1b2910c62188a47088e34525e6c4311a212c2e2188d0e87530ea4585444b9b32112a128c25113ed2e9600a8ba496e705bc5b94a4b8042292a56ecadd14012b6656c8a00979709040a5899c950f209c5434bc98f56280258cc4f916312c4623b8b10978f26dc27f8afc959f2b3c5014a9d953a28124ecc9d91405249641b8924975b1b542cc8936930328144ca88d9130124e616f893888c3122c23046f389f21bca5a8c9f7070e136a275c63509d528261718bac904b203c3238819141119366f78df10c9a2d4207ec0fd021e10722cbc8250b2d0fde03f83f6853b0fd414e46579146195a5aec6cf16b92f164d98792978728044ca82ba9783266c3c74bbf936e1e3a5dec3d317770f541aa4bb98dae1e325dbca050bd212e2543c9d5150d2ed62f48286976726545024bb192561e7a5d7ca05103e26cc54e4bad87a62a9a5d5cd9708952ea62b7869e974f27dc01880ae974b0f645534ba3901602ba5d0c56d13252e7e40f89b710dd2e7640f8a0497371ac43524b9984be11b2311c6370c452d762cc8b5c972f0e8c1bd4a278bde241206ac32d0662283a068c9f901a2289c06a406180c201940e74b9593ee01dc2ac4b8f9b062e365858d9307512a5e01080190eb61d643c48a970b9a020a5c5c9870c912e265c2875682f724fc6f8406f982205ec609406980d2022c0e7406780ce01bc0e74b878042006412f85cc950b1ac45424b858dbe1b741ac4b83909e21442e84b81850a0d725b4c021003e00642e58a4a95af021c5b44abb8042007c51789f6922728046e78dd51bd2244c48a8535157615444478ad70d192dee55a86488f43268c3d04a638eb62a5c3ac43319a560cc4696432d9a5a34ac19689fe90a734ac5318d2c8893214c2244b798cba1dfc3af4801918215bc4004b7793f223042fa4b7581be27da511ca2313ed2dce23789f285bb0b744ff4b7198aa31aa203c9f716da101a505cb0914152dbe45f8a74949711ec52545cb8402172a5b5c9f70076092c0534b69813a080a5b3c33709aa130a083c41b020e108a4c7c9f7070e263c4fb4b65940218bc2e84b638d5a18e43534b61940a13e40c384be96bf20bc419835896bb20cc2db85fe96a7054c00682df00622d4a5acc03105ed2d5e4ea83590a66178c3ab4b5581b60374200847a8c17060430545498a9227e22e7c9b30b9d2d4e3db835496a310f45074163820a058a52ac2510482144a394cc610e52318a17dc9ff05f6)) (q (ReplayFast.packedGroup 6 0x244e6f78b3d1be123d65e789128cef158c351467186822a9a0eec67703ba19c2372c17d0dca2f92469c011001e2d4a218c8d308610f361e6843091ab234c46a4535879a2352215c5350855103629a840c8e371c6c47a4be78e363582529c71b1abd0ff61fe8c3087930f246184413990e104a526cc1d14991fe64ab87f914a5128e23c84a2938f271c50240ad84a202b2491c81d12452f2e6628a0496b32d644ff4ba597ce281250dca1b140527762f089dc96e705645b94a4b80222e9237dc01f1495196e0c08bca8c47196c31140518ae20142089c2d302250ace3e182b28117022c65046998df61a621f1c9f916260f8c5074c81990a32042098ce4968327e406c8b409a4301c43fd4cfb97262e4467d8a2e9a3b012c2624d1b9b0e359c6b94d19810a033203ac075023927ce2db89f2961b2c3434c4d15859e0e2c63a406583e201940fc4cb9937632e2407c80f0f99344e3c4825f0ead33fe635869a984b33fc6124325864a172a688cd671add1f3625d89670f9a0d7228ac533181d102628a84089a1f16c443a48cb870e0fc44fe47918f22232a684c5a50d15341e45d8c20871b0e341cb85e68aeb068c2ba46fb8d2e168437d45bf8b7e11f2682c5690d3d23ee2b185f691f323e447d47cd8f721eb43e64c339a6e30ca67fccfd18d533ae5bf83b891a32e4c5c88ceb145d225e51a88970ba9089e113875681c70f6446840e1972203840714cfd8e3e313267bccf70d3133ee002860699f32f3c6f34cf78e4a1bea67acd2b1a5a30ac4074b1d9866214c58e4cf38b4231aa2a5c2570a9533c6642841299df37bc61e8df08c8b2fbc3224c1b9836293258bc319162d33b669a8c3299d70e5430345a98b521652192c32517e133a630f85a499cf064c0ca835499cb2c2c204866c948b29140f949039a7223dc38d8a271abe24246b9890299c716946204c8b8f0a2ea2392c5a50d1d15463928550902b322c40a4ce19a1a347a654cca903e9337e6b78b4f9a6a30cc6ad4903969e240a66ecd6f171d336e640840899b316946208c5481c7038c507438993fe0b3c1c48acb05f9145e28b869891f723ec42e4cd78efe2a8266acdef131237c24c1c2491305334e356862f0d050126024893899a30f641ac8ccf8ad60ed22d3c5d90b4d0f8e12d83e289c316bc270402b806200aa425c0310f6d0e6e127839b10951e0e1208782999b092413b4ccb86b22eb62da8bac952b1e143858a950eb533263908d00998f04b45074cc589e2330e26487d299831c4440a4cbf83721a922bac17f097616bc2ba4cbd93fe0e2c17b4bb9940a266c5dc4cbb88f6033a108cc610422318a65cc7870f3132de041835a996b049429348139a56204c69643c7840a07fc4ff8389078d32ce372863d0c41302e4638c0a9963232445f836e8e7b0fac1ae85630e7932be3dc85928c5b1ab4316868695cb21f4572437f873e0dfc1b94cad97e228b2655c4bb10e125764ae8bf103f5326e2b683b484a7206c50b41ed83da0d6211cc2530471248e3d58922981f207c60748cb91961e62646c1ff03f5312650087ad191930d60828be2924b1eac4924c2989fe13e43c9421998c2086463141e3820a1f1a0eac1d503c61a8a4f5ca05066e27aa09cc11b0271203e407835c984f27fc1c48a0f05fe047c1bd4b5b8f82231c584c5b9137e01a2447c88f0aa119b66148c9b0cd90ea66148c2716b60ea2489cc9b1225100e64d840295a3309c5ad8ad09207326c4814815985220521ffcc2716b62c241ff451596b6309c28a48f5985223d22aacc290aa90b365ad82cc8a8730a45ad8c271612150a408cb5b184e204234bcb5b184e1a5a24bcb5b184e125a2c1cc29184e2d6c58485828c7f2d6c31f451796b6309c28b4b0d96b6309c586440f96b6309c20743b796b60eda1dccb5b0771169661385a4885b309c5ad842c918b309c462400b984e002c61a8c48908b30a46138b5b1612211229acc9b0a69154664d8550986730a46a54c31984e30ca526cc2718611c6e6148d4c878f0bfc1e3810f0b95130650284c1149a12e238cc7190e3511164ff838b13c510a66138c2916b610a440a8c9d0889262661e837d1569191608d82010c8a26240fa49e598ce279210bc217141d1a6e34d84089953049434f4ca7807a029a652ca05132e2ee25f3c78f15622f9a651c9f911822c52650c111014a0d6a5a1c5d51685327e5028827178132764298d16993738f427f8e3e985335044118d428e1f316c387421d937a1e143b14219843a08641ad4c27984e06246144c99940611dc4af472b989a31643954c9787160dc21dfcde51b060efa01cc0390ba5325659585309143228444a885c99272d346f34c918fb61f741ac4c8f899621725acc39716b1323650089310f4526d60a389b498ff185c63f4c8b8e22322637d8698990720a42244c7f8b960d6c03d81d298fb280449887ce841f31841078c6298f730dc2d08c3f16e131e65c98b910c22183c5084c7587460dca639cb5b13f22dfc2ef83b698e311e422d4b5f86b22d7c3e84c6d8b9607ea203cb5b080d30966208c55184931a65858d228b832c4c06743f78f0e254c3cc427387ee09cc2e04c678da61b541ac4c6588ee116a62fcb1301e210ca4cec14b1339317603f807d10ad217e25d885f10ce17ea62bc149029a1312629c39d07020dca628c1470286) (ReplayFast.packedGroup 6 0x275454d84531b1e31d44fe8c531bfe31943cf8d5316fa01745f689b709fe0ee405189e1079631346b58203040208141e488cf188a1cac63d844f0c3614d46788cdb05f22c2c336803719dd011e0b28a05091e016c02389e91ac1028e12b8c8c808f123c0b28a05103e27fc6b1805b140226546d0865b0146366c27e838b06f602f41a6829d05420d241a3801306c201c402e848f1b360a7415284ed055204540b28a0506e617842d688bf140235a44ff83cf02460fd402387c3021604ec09e84eb056227840f882010f12044c64a410b940a28044ca8123091e05ac52c854b13c2079421b4047891e366c091810b0636115c18b804702ce31b22bbc62f18450ac60aa813d027605045028995103e123c27f8c29056224ac3d9887f0ad62be45708c5f01da0d6c3c48d90886f080c1008d7e81470e841ce848f02ca281440f89ff1ac6016c50089951b420e2c05141fb90163342051c8c902ca28145008995091e048c4ff881f07ea35a421b8a011ad228144ca8123103e0fd400080b7017a1f646aa8b4b06e21e3c53084f30bc21ecc37486eb0dc214cc30d825703fe07ec043886f1922028c564443782161f0c53a816b14b2152c1f981e588e6119c30d843717e204bc1de879482d7048c27984ff00d21ecc043847308ce2572085c48f02462d2c27987b31a32186c1798071049202a2051c55d1ad9016e0b28a0513aa123c4ff84570292314c3d9846705e611cc5008d6918ca26546cd8d630716207c1fa845313fa0dcc05e88c90742346414e805f00ba016c1528d7709da205c05186330f2a2504506896b14c205ac2bb40a3940a2fc405184f317ea042c4f0416b853e2e02085c7c314e9028e2758d98813727e4135804f0246123c1d180cd02160c5c04280b7093e0d540b583d50146026c5a481e501fd10de21e8437141d368650281890c4e1e3c05b87d89b3f30f407dc0fb08392f0650286d7178136765c68cdf1b052f7e3e187d896572f7c59545cf940a207c2e74d9b821a03ec6aa4d99941e2fc412481ce8a3b0d3450944fd89fa09b428e4d97814207226aac12308412abe5578c22841308245654ccb829635544c24c8787160dea5aec5e316b912563e1849488df11bc665449f829a127a1f1c3d1190d04ae095843b07c536561358d709b2703741dd468d9bfe1a326c8c5cb0a0505ee0bd8dee832b065440242b5853a0a8415a4d8d87420dca1c9ca1907261a0a030c07700c1362e1ef84c682cb0f440b24d818aba0d620b2c2e502ca123c0c3857f18ae1342640c5b510d116362e8858d10a926b66b58c430e5631ec64042c58ece0b144d64c65827e31926bfcb390b9535e60c981950edd35de12880a89adb2ad46b64d7189f2048c0f84d6d9402210c25d862f0f292bf627c8afc96e330fc5b88cda879f11dc1e7439b88e60e6a6b5c6570e92306a65dc7810789042e4fc8cbb01f6042c18b40d193f2035c0684d69929e1eca505c6e11256282a6b2c6610afd34662478af3093e15fa4acc08712b225cc4344a8793f205340a48d1906a905960b289f6902f28040d181a90c5e2e043ca449f82920d520b2c3d11aca27544ff838b05ca123c40b857f0f66315c5cb89f90bc216b424f82e513fe123c3d98d65071615fc62b8b9713f2205c4ea85e10b5a11e4500899507ea23644d985d1150e05941bd449f830e0e2c172848f0de613e40918a93025e152c1bd83a1073a186a0b2c18713fe11cc23383a1073a2fc41de84c9093e186c0b2854a9acb27fc6b1838b05ca123c6b284b113f935962bf8149098d358e026896084cb052c13287ae82eb09dc0b9c17302ea0d6a6b0c6d70ed231aa6afc78f15661e32635c75915021d7a209cc6b0825356601d838b0155327e50289d5193d122e2458a029aaf27dc5b68c729a7334e438d471f99121c7c5f248a5914e22943ab4d5595061d7a6a8c38b06e134a61c0874096ef16e443746bf87e234a2338c4bb0d7e1b8a170c2e10ce12a7e1eb879e946f28dc5bb442b93961dac3af43e188560f82436c86f153e21b267ec1890dae12da5b3c18716cd03860708b9295df1f044638aee88131a6c67e84089a9f15bc2ea4d4d8f0a199c4de83d917ed352e4da84588d431e5414286a08b3717842cd4d499b06112a6a3c2d919312d0e4fc878511822d0a682c7851a0935165e68d229a87061c1ef85e9098a34826a0c3fb06b128864de8a20998b13346624541936613ec2a04d3f847e2df261ac14318690f064de83c106b120662b388191005067e0cf84d0878315b43bf83c09a7b17942f18b47130e1efe3d587be888b27fc16c844497d317845f489f89a6f1b3438c86ee888704940fe440d881a110a69ac6cd0efe1d82699c9d50fba1f6c28a4a0b93aa26545054ae583aa0d7235ccb930c0e2e4235bc6b70d722842537ca9f15c927ae4f58a6f0a8134c61dc861e9a5f34e45294d2987060dc2693c4c5099d150619b854099e700ec1c580a899cb135403e81ce998b13245894cc3972603c45c84c8789de330a031c3fb190d01160228062994330dc61f868b19e5321e2cb8b46990b35d46c34c3189f2061c5b081bd145930761ca847a97cb30dc24b8c890b412d4e0cf821e954f13545b0432b90fa21c2192cbf106560c922e6c0210106173210fc26b0935085e6308c63043e085a286c50d08762d521dfc3bf1be5)))) (q (q (ReplayFast.packedGroup 6 0x42c1c58ae9063a30f409786f1078e113c050843b039a074c0998c26821710743e182ad0a36172c1ad8bc7072a1e2442f408b990e01744f081f10406081410085cb0f12113c15686f1062e1074239861b0ae2022c15c40a39402067c5028995103e016c08684fd13ee196c4ff8d63071607ec45f81e50246011c2478d650602028c4fb8a01033e28144ca881f00b6043432d848f1aca27fc1e78d63060235a427e838b03f622fc0f28047073a0dac2fd8a090f663464239846706c201c44028bf107da1f245408ae30cfe1ba456c872d0ad6276a051c7b308e6119c64380a30f860ab41578d1906c201c402e812d015a042c4f082b102d50ae662f83ba825f11cc30d8c3b17e204bc1de412d8eb61e245748c6c8147119c239848f00b628144ca881f0b9e04344fb8d63060213f41c588bf0246011c5258d55057215ac09680a310161f741da40a394520e2458980f10146021c2fc41fb9402067c5028995103e016c086812313ee27fc023838b1ac613f40fd83d707aa0f4c61489fd0c4e0d542a58c5300ba278410182050402186c22786f083f727dc4ff838b06e6123c02d819f140228144ca881f0b9e04344fb89ff1ac60c046b284fd0716048c02388c9073a0c3c1828a4b0572057c0ac816d02d60bd43f781fa8bf7123c5008a05132a207c6b1830109fa196c09182510492093c3ad87890f66119c30d84eb97e213cc0fc4301940a0624313878f055e1f620f2ca01033e28144ca881f00b604342e7812313fe011c24785dd0bc21764629892b0716358c27e8bb90f1a30a41b881890a66152c00087ab0f9e07941ea835500ba278410182050402186c2278301006e13ac1ad41e5940a2804495878d031230a4091848f1ad22d240f287b289d730f456544958aaa23da0cfc19f13ed0c76233831d0de110de0c384f109d5067e0cf89f913fe012424a843689d708140fb44958026005c57042e187160b8221bc38b05c313145cb427184e2102a0cfc3d1091e35945008d6900b60b8421b881b0bc215d40cf8a2b1a6623643df855d0a2910de24789ff0afe315c21b42e1891e35944ff838b008e2ba46b1805b05c2339c2fd84eb0bc222fc0cf8959136e12524acc50909f21f0c15685cb15fa25644f0419f808e123c2bf8c57033d13ae02389ff05c213ac0098d188bf70e2c1a2881b06e114962fd852495c30f7c68c4acb855a1072095c9f9009e033c06e8d55062e04ac5aa4a81940a1e3c4e08789178d292e5028bf50fb230a43c786eb1255287643583548443088443e85e693d31da43198684935b280431789330c9125764df84bb1a1e1f3249fc59d0ddd22e62ce8d368d5713dc1d5840a8cdb2a14355443d91b61efa0b3c64905762e0202dc9f700b610f45028a9b02cd190e2038d6a82cf2ebc500405b887a2814321883b02ce0f5c54d8a01132a1e7c27f80f907aa373c6f089d505ca011c2478d670e3a26dc27e812313fe11141c58d6306e60d541b0805d00be07c44f0825d18ee016c3b4863308e216743368451060a1bc2336cb0f17862ae4324860f8cc62e0224cc2511655059e21e8a051536059c5d78a00874b2e4c3078b9082cf10f450289d502ce0b944fc8c75071627fa0b3cde1087a2814172848f0afe04fc5f683cb0792002c579864302921c741f88d531ace287463b8d65107637fc4ea8d8f13a2272c714804713fe0e2c5008dcf02ce2df41dc8d6b188a2334336896b11c2237c1ec8779074a1cac67884311a062ba43c28531093237bc6f88cd5128a24fc3718a1107ce164c45c87f7086525066f88cd511da28321d2c38b140a1e0441d82e506e623241d287f714e919b621e8a0513fe28044ca82e507162bcc321848f10762a6c023879f15d21f6427f89b701ea0ab468c86270b9601744f0464393ee10f450289d513fa0e2c4ff443d87a210f22a3cc090d0d10f6247843d05ca15fc4ea8c57008e067a282c4790f651256172848f0afe315c57982e11a32339c402808700d21252276c4bb195e0d7221ec3d1087913ae1728d63098d126662683cb07921da461b8407135910f64fb82e5087a0d041a18d1888a70ab41ad443d93fe10de1c582e506e10c6e5068988833f292c0cf849e854b28044b387a71892151a12bcacb0c360bfa023c2e5008d059650286d713aa1412030c5cb00c20d6a09ec9b30c8504ee2fc8a810bed011e32e8046821b28143708bbe8217172c0768bf081f7048c5a44047808e27da04dc10d01f502061358498808f059402380810b9e2802040ca0515362ebc500404793fe123c6b1809b13fe358c1c5812302ca281440f83f5091e011c1eb80bf07aa28041aa80810dae2ee4479863313aa26dc27f894113fa2c3c02e805f02d207c2040c165140a207c02383d71ace1c744ff8de102460e2c6b184fd07aa28046e780bf06aa2654313865b18ee016c5738c290a9601c41fa87cf091e020402e89e103e20814085878905e6186c6bb813b18a5020632d8c7702ca281440f804707ae359c38e89ff1bc2048c1c58d6309fa0f545008dcf017e0d544ca862700b62b9c2478c290a960fd43e78c87100a0e74040813d061e107204dc9f90136013c13583a305da033404287b3017e2eea0b3c9d518e904f621e8441187a186c59c413b8bc214c2085c2030402174c01b8d9f0b95016e61b88c50b42340c7148a05091e) (q (ReplayFast.packedGroup 6 0x21ca43ac5630d6211f22d8c5b110fa21d26d0c1870399367e4fc856f118e1e2c2dc85f69b2301fc57b85fe9aff0b3c6c64d6d874e2c4a584c37311922c226acc3590f762d7a6aac1890dae133a652ca0307be0b644af47b589761ed440d894095bb2b745024c9792563292611c07d145520ae502882b0265304e502881f02652b7649589970f3904f616c813c93f70b6464b48b587be1312405c6410cd9202650288270265158650182e518190fde42b807f01510c8604385b903e90b2e2ad856107690b165e3886883cb22ec2f287dd1062079445789d483cb22640f242c195ba0d7215fca0100fe01f44ca8c5d18260afa0f2c1e511b228020f2c9551aaa17944ff87dd13f6280c16c815f02b222d43e088bb136605b42b68c2113be0fdc4048c230642202c50082c108f20bf41fa81e5059619e416241e58a621ddc0f28b3e9aab17944ff87dd13f6280c16c88b50f8222ec2b68c21076a20246118321101611e417e8a010fba17944ff8d5507ea35644fb49fb82b205b44fd4d6385b2280a522ca4503e1308e4ff87fd10120ed41908c229abf09040544d59848219941da855b08d601fc03e899518260a926aac8d9140135361728d0e94df16c443e89b7103e29bc5cf4d478cc619fa69ec571006534863bf859087ab280c1ea857e9a33315c2c54d0f866e123a273c56f12aa139a647c4f9191d217e4fb847b10be0d6a679c5111409216642c83f505ed304e0bf81a30976207c42b4c11834e068c2ef86b913f129061ac856913bd147e043851e87fb0ff460883c907962fb45208c1282af19840ab434790460d1a12bc2d104ad323e6478a04881310240cf42e1859e0b82618cc311409309e40d8d3c885b0f44613440f881e10b2674c11b145a029452c4959881e256266dcd19140532ee6a689f88c971f7c32542bd857a280218ec2d106390f8e1f18a04997335644fb4c65997627e24f9cc651405208641089f293d727ac5024b019a8e280a553c95319710f6e5538a04833b0f6c0ce8b008f3b28143ce8aab0f1915ce2b98a04819b1e24066413b827627e2668c1851a4121ae173886a975b20845d643a1874235ea5e2cbc5140928ee01e80a892d3280c2bf8a3b0f65090e0c4863512d212e202dc24300b532be225871d1b051626501878d07ae1622650c8d9178929ce24f858a86030c0450249a3937e29ca441c8830895267e4cf89a31421325654283ee991f13fc58c8ab10f2d022e0458a04991b2bec2bf4c7b9abe281262fc9b310e507b613381ec8c4b18dc3128a2098b7109451c8420958709743c4826b158627e2613c4f916cd0e8643f8d7c86f30e841bc4add8c5e2b72612cb49170109f64fc85690bba09f2611c80b05f12efe01e8a2885170a2c552454b830e152a5ddc9bf0b6201a2595cb2b14092ed60c486d70c292dde01d89fe8c0317d406f860096cb2bc41aa4b4b8cba2f4a5a4ca010c66265c15d4b39940a27544188b2b821a2ac45734b2192562812587c6d7161b265c3cf44fd932a13f257cca0302920f7c22b4af3976a0d5215ec633132e1e9a14dc29b057a1ffa15fcb65057e1e8a23fc62908fd2b8631a84d50f39253e4a78a009597280c23c8458950f18d44cb84c09503198422c4a5b97fe2fb43a48ce8949712042428b129457063c26a809e89f713ec4db84b684e709cc42a4a23916a282250ec2891549222636b8888941327dc01b80d90155276e4a887e092b310b466d49419176161228fc8bb0a710cbe45d851e864f27dc1cb80310e190c961008203064a0c9c197835a807327fc23b8019003600e2488c12304d607f242fc07914451dbe3b78a1c8fdf265c495898a8f7f265c3df462b8dae0d64495862b14411efe4188b208f4300f4386472d937a1c222fdc9f7049600d438645f98eee1e1c37145f18dc6323a2a7c24b0b96018408481cc83cb153c4a681e48b4b30fc3958c5b14b5088e128818904461d622a3c8c9117e0dd209cc35b0b9604e2216c4071146301c60d8c41085a30940cf44fd940a2754413878c891f0e1c5cb44698cd615fa20fc9111bc11076234845a8813125c20443ed989a2c321e7c8c70b5e21d21e3c9f916fe177c31f43bb8bb227021d9c65d0a7e151a1c8c39113ed0e2645f8b76819b021c2f880cc86370d54313812103f107ce052809903e50c063708796857328144d98c46856327dc03e824b083d0abe3ed8b4683f72db44fb89f916fe177c5f241e591661e820cfc4071146301c60d861f0b4a328461b84970b421a6a0b5cafb0f0504f64da847708c5011e1728046826728144ca892b0f1904be50284d9027904b650682a48257280418d8648821728043d68c7c80b7138c1d9404f9be223a44a0404793ee27fc02389f9009228040cf8a05132a016c40f810d024609ac02783d707aa0f4c614862702160d52027ca01033e016c4fb8047009e27fa085c08503e1028e495808b8a661e32027c48f140a265440f89f90092173c180826b009e0e8c27e80d11682033404280a313f20e8c135804f055a0abc1ad8a870115028e09584730f65022e08b835480db27dc1258cf2808f07ec45f89f703ca28040cf8a05132a207c02d810d0b9e048c4ff8047091e0e2c6b184fd01460f5c1ea83d317721e4c614862706aa152c18e8ae901160e2c574807109fa048c24783a3073a0dac402806d010e) (ReplayFast.packedGroup 6 0x1a2a347cad10d1d195e5688c40880f101c32b48a3880e228a1dcc3b90cad202e23c848b0f65095e12b89fe8f531974405469b8f520d62207c40f0d352e960ac8d908e531ca4500414f829e332a184c30914052d7e5d289f685b70b6c69e4b1799223562520c3d91481102620784088ec719743bb87670ec5107620e8a0288170b3c20541e38286078a587cca1140920be4178b5e85730ae450244fd89fa28124c0cb1713fd1ed60d487b4905705e4415493793022812419cb0f140905f6470817c8b6716cc36f8936904322fc419431d863a27fa21ec81d08791b3e3678820982b158c2fe4ae58baa2b925a1cb4313f11ec643c87b10b09303e0368bec8bdb17b4551497b919a25ea5c8c1c70c25296e67883cc92f737141e648d585b20dca3a1c7430792101c45147a3989a168446747438e8623544bd8a030cb61e8a4d6c3b911451e8e16c87a3188a1c3c62089ad047e101c52d49ad96fa0ee45678a5a8e8725ec3a18a030f47196c6e387a311462fb469f83b892f731dc29a8743080e228c6b58dc717da280c16c89f292f331342d08c588f470f2c6e3407981ae01e4059474f8b7226fc60a474380163114466471f8f82317a308c48b09121a7a24bc667092d139e333870a892f1e1427343ed892e0fb22dfcb930c222e4223fc08709fe21b203ac33900e90c2623b8dc8836306c44fb41e98eee0c220efc8c9113e06d61c582d906e506c6500871f12f611fc5018c0f0f8226cc38f8979184e21a41058a3f18be26b44ea87390e861d3c4e889cb12ca280446c8d63189227fc1c583711bda30644aa81b112461eac14087a315b624b40da81df0c9607a464c8af4836b159c3ff8cdb0b7d06c61ec835913f206d40d88dcd0ff9309e38f89d5140623246078373071627fa607c2d913fd26b638f89d5140626b44648c0f05b227fa4d6ca0308f21c7c4bc87430e9e1f046b189b318be28fc6138a030e3e11e44ea87430e9e27fc65289551359309e49a887907a2257c59f4c0f86e60e2c4ff4b3f92aa1f841f5835c935b0fac613471f940626b423c8a01181e1ba439f87470e3e2cfc3d589ff07b214541c582d9184e27e40da81b106e637b43d981a318ea23244af848b13252cfe5008c0f0dd21c7c3a3873f14062cfc4ff8933184d26b65008a03181e1ba439f87470e3e280446c89ad13fe309e40f87c107160b641b983711192317c25d895505b234643f0471f9a66309a1f6c71f07d937b625883709ac737b4009800d13fe358c2634dfd85b2131a6fdc1a302fe2fe26f6c81f1366238c0438343032937ae05281cc901725543bf880a878325541e04a3d8f56280212ec78904ba27024dcc95f0f6626e42458a3c9bcf0fd422249f3940612244f94de3940a207c4db85729b1b0b946c64ddf8bc236da33fc03d007619fa541ca01134a230a3afc75f15061d82675c9f90ad21e142fe41d983b21ff258ecb1d19d932360148059019d1f2e41d8a048f37323450144d589aa1c461e884c2892333b46198c9d0e21102e1c58b9687570eac248840a86a7280c0a9858e862b27dc038806c862733ac6b5430986a60c5418983090d5e30243cd467d93662c3a201c67d0d050e166e78dd508050936271824d070a1f2a231c2d908c5078e1ef81e28c2b092c30a4ab3940a05945598c9e85bb0b741728aee97371f845448b9a9bbb280c16c8ace96eb2e4c5ba8b909bb7281440f8bc0981b280c1688c0c883b120c20e460989f218226ecc1091b41374e06c803501652abe4ca8aae9ba30f5c4ec4dcd87160b3c63a4c0381ae300a557caaf10a9372e4ff803b08ee0e2c16c87168e5b14cc3964dc9936a116a6e3cbff0e9237026e2c5a519e1181630285d69b87253c1f943cf90fa0f3a691c0870a5531c62408485141d12a61eb84ff095215ca610cc7114052d163e089551841238e3e08b4491af235c4718c9d1a452c5658a89f88c3f101c30f4903961623bc691855512052f661dc8bd89b83301c60d4dbf87160dc2312c81f185105f60af816f02fa1ba43124bd5891608425d2c9ff00ae00dc17a42b991b20ae25acc9ff05be2d621fbc85d17aa0fda157c5e30bca0abc6ac4b19932e2c62256c4ff107612b45d24ca993c232a26dec22f047615226ddc9f70c021f226dcc48b0912197435148c39402236c4614db78f0a1642637c81b10b92d7e45d87bb10d11ea63d887a916bd316662c8c6e928724f44a18a1097d718e45f543c593f21e2c1e2466d8cba19b2403cc370b42145a270c4bb09c20d720ecc1d9100d349e50184871a4d36d650182e50b1d36ce45f89a29a4f0b942bf4c8181de029a419c83319010c666938a0485fb0c6417e4db1940a275441889628d371a5c2d0869a8bfb17f44fc45038402140a5a1c56f168536be0748079014d36b627f89b70fa536ae0d381a1035226fc2764b558f0a14fc35348f58f12097413587ed13f110ee2a988f4886b2d5421a843b16250ca619489fe95cb30b45724a3793f21e142f08a36842319842bf41e78baa10cc0f3835c841f08441074a8f8cba1c2217ec29305f919f6547867c9303209c4c04da993aa062432e87089b4f1f6c1974c6593f2231c6324b898efe2e22019c14705be00ca6d2c9f90bc223042ea4da393f215bc1224aaf87ea1112394c94f155d083e3948003041e0d6a440c6b10abe1a923dcc7b91102))) (q (q (ReplayFast.packedGroup 6 0x1f9e6968c2b0fca1f9c65546098c120dc2363cbed0d8e24626f6c2e50aad34266848d6a980f12446ad43c1980e0f026e4c6d71409371650286d7175e280262acc4d18a9240e6a58a5b19e2240a6e1ca01134a1eac3e74d418ada3502592c4f913c11efe36b89d50f7d1a4e3498b24994b338c6524d0b940a0f4418c44f599da2f32107c333041d09c627a83a704e1237668588dc994318242634c5599c63152543cce31a1124fe61f8ca091bb311446e4675950e279c4af445f94060f4422f45518aa237fc33a483f907e24aa11ac235127d2f1e2e58bc68b9b00642e64d978f0a2c5240ac81f13151c4e3588712841f083c40a4d918976348a67bcc4d0b4233da6c3c72b0b4a307c61b4b718b422dc2480c74919c61d2463b8901183e313462acc551ad716843de4901986e105a46dc4f509de283a21dc66106be054c21d88db140a27543ac88a70bc628144ea81331401236e502835f140214cc3ed892488770d7c21d8a01140a14cc37486eb11be1eac58b443b82a631dc0a38bed079605346e38c270ed230dc2d28cf112f630fc3a48bff0c3e105c46b89f7140a275401286610e1227e45bf81fb0bbe343462288db1402361c5b68769186e28144ea8e291ace2ce462685a107fe294c6b989010e3a37fc6818429105210ec58e8d5d107110ee6c48d830875112e6b589f68877111c225843a9b0f27dc6a98abf070e35da6b5cabf070e35da6b1c87509d92a562f08a949ab31e243bf81f6999b2fc46664c97992e28126a8c021003e0064128876900c227da69fc0ef13ed310e6858c429a7727dc4fc85df16da2dfc63b874917da07ec34c8c1f189934166288a6c99af197466b4cbf918e29d25bacb750851268e46389a28d77343435d4cb792da25cc6354c1782fe305c22e4bdb89de132438842fd85fa27fa5c6c9f9117e17843c08bda963f0f5c22b8489140502960528d96954b0d541f88aa495cf32dc636493b92760d72572c9f90ade2b9458a4a5185b23542526cdef128a37c2231c47708c5291e50285291655290e52389fe9243281441b8ae691b734e446d871a923f12941b7491d8e922466698872491bb34bc52988db993a347a440c68f191121464fc83a316810b162e58c6d010e0b12410c8511aa520464ee89f88d6f1e1432e873c8ce3054c02042279b8627fa088c1890f12089a087c111021d101e2038c1b149a290c30f41c38386071c054460985b2280a25bc6cd163d105e68487bd0b4110462948bc48783306c0b883b8870b121c62d432b8b5e0caa178c1811b510a1e4058b9a8427269442b420b9406122457c41bd90f61adc33841318cd23412070ca3f14a1033650180cd05b227fa066c8d9140a0f5c1438361019a03841a08d3313fd03861eb88d9019a25a420883c2819b280c0708489082a104469f828704260334043891d0cba18642db85ab10f229143c48b3e81c32fb41e58d3f050e082c0ac8361019a280c46c8a05010e37fc715891f123a236c1eb857f0f660bc419b83411a32354c57d8d6710422ffc6e3871d18ee16dc4fc8b7f0e9234c46a58a5b189a338c67884f9160a313c2d08c55026213246e787bd13fe340c46b8d0b08ce1554622825901c223dc1968d2f1ae6361c21781bd186e1c9464486bb0922356c6b78d8308962d341c2844710522db421442f191b228141eb84f9078506f60de8aed13c90a1e0668a03123e24641eb8987050e121c683428792d2261c14388d9140a0f5c27c83c2850f280c46c8a0507ae35a410880cd123e248448e8919106a3464440828711760332143ca3f14a2334c0d58652819b033446d8663130e0d7c46c8a0505e234fc043892112320a1c1e08341098a256c30487890ada1a7a1e0c8d9140a13e41eb83c2819b34fc20b88d9140a13e41eb83c311b228141b083d70682033469989fe819b12dc63b82f11a7e236450285b516fe26b45018d1917fe317c6a58cf114b60cdc38e8d671aa616ac109820b041a31346c780871bfe38ac490891d12320f5c5f6865d0e9234c40c385a119c6373c62a87bd11ae155447b8a27078232fc2c887890c121f5c262857f1ad2009c5e980cd1192294220bc5b513f10f066e78b7f0ed230dc4fb8b6d03f6177c68683ff188a294c6b98d8717562d341c28b8d1b0635bc6ad8ced193a2042178cd3f05e2237446d8159050e0f02178c5b7130d0a1e1af8a0311b2281469f808707ae34642c5895f06e205241e1841705e20a1c5798ce7100a27da178c2f113fd12de46c8a0507ae27c469f80871242246427c819b096e0d041a1879b082a34ec4c3856d0a4e1e2438081f0867b0cf426a4cbf8d6232fc57a47358e6a2a126a5cc270e55043e200810f1b25135627c818709a934fe48e891f140634fc4ff8069119206d44fb4d3f923a206c4714d3d8c3e1c9232cc2070cb134ce6998a029a77021c2da85b713f2097c0cd81f09a6711dc6a54d258362332e3708756994b31342d08ca198aa104a5a1c9f90bc22d0a1dcc3b9183629345218d3098bf26b46e34c338e92338a4bdc8c512f52f9e681874294b72b4461388cd0e56296a166c9ad0599294e69d8a52979b34ec5f3471b9a761c6a408c8111865235e5e688d6988b2f346924b0b9616235a621cb0b1a490ff61fe8c4298830ff4622400b87fa002a1e4c3c91885309e1e48c4495a30f24005468b95a2) (ReplayFast.packedGroup 6 0xf52490cab10f1d101633b84ba80cb37bc677840500c9230e38e8b8e908f3444461479193a21e423e8c0d519bd160e5698df289d30edc67b441789d21b8a203c8470fa10e0e1f8838306f50efe46388370b05086e61b8c4d0b42086a126c2951241086e1df8c88825f14cc097409d85ca155a03dc07b04360d9404e4217986e2fb42038c3f076e30dc3a4841680df30dc1dc8c3f076e093420b87bd00de085a684c9d5074637b2682cc4d0b422e1c67f4ccd85ca0e8c2ab4bcf8b5e15225c3cbff179d28e612f8181003e00845c38a3915cd31ae23b82d91a092f7e5f78bde983733c436a87bd040d305e20985a08d2726543494bdf970e290a5e7cbed0e9234f24d1c4bb13452c7658e8d5a979324ac40a4ba582a20f525cacc370e921c942d08c8896f7006c00f8cee969b1d246844b279a0610a258bc8cd121a17146f04b01873e0dca577c71d171d2b464518dc6907b281441e8522954b28144db8aa48e5731043954aa5903e1e3a539c6f3081929b64fc8b7f0bbe09324d1c08710d916c640d89bf0b6125ae3a48dc087cf28a45ca8b26871f0f9c1ae417182e2101a0a0c141073a0e3a1dfc7490e490d8e66a83a1077d06661b1819881db33bc076864c928f176c6c0493b90f215122d8c7c1117616c2381c829088d1c06380870310d124a65e48b16922b28144d48dda92171f044d1417182e23702481cd6f12c22d3a0ebc3b902e2075a462cdd5118923fe6818b0a80bf017c50045838f7629d21d4c5831b0a0ea2223cd83088d216e42d8df4919f2f3c48548cd969a242a462cb4d1bd1230e6ba8d88917335cc47f48939ae63622447cad1119d221646288ce90572b44466400b80162332401ce2912291ed671488928de738a444746c59c562452348ce2b11251a2e715888e8ce301fc2ff465793aa2812307c1a3182d14260bf88b8837b21dc0de447594e6280a208c4111409117e0098abc82df05bc5d243d39b2e27e21e7cd1914050b361738670857b29b4501424d84761a2a0f1c4750499064e0c981e2850b06843da428382da20aa11dc4070cad01ae19c806a841f0b5455241f1924e24a42c9405f80be280a0ebc2cd1835066644288d082ef1c1c382886c82cb155447e414f8916200a0a5c43f128e1104107413b93f216e409d405f829e27e42b78199029605dc50286d707a6269440f84a907ae378c0b2814f13f2231c5d689ff1a821da4319823b03ae36fc09184891842127c02e805f02d207c20ebcab91786183c15e419985b227fa0bbc3d10295059e41889d5191d052e4ff8b01029e27e44ff8047118e345c16c8d0316fa26b45f681770772052c5028e291b8a066440f8dff1bc2363c24489f11aca115c0a68149079e0fc46a9816706562f7c530416793d21da43198a0d1b9e269456981671ace1b5c3b48c6b1396274463b881f0e3a237c470896b07b224ec605877912061b14141828503ae204a1e7c14b13fe0b640cc838b06e1052e0a589ff008e0f3c16c81770c661da40a789f9175a26944618c671a8e06bc22f414b93fe011c1e787c102960b640bb86330ed2053c4fc88c7175a269411d89550ffa230c3318d47025a06bc4c3423b93f216742d786ef047604ea1e7c9ff05b213e41e78d1919f90f3e31989ff05b205dc24486f30ed2197428487c3029e27e468c8a0d09f2061c32d83c30d9631ac65b83cf12ee2dea22fc14f15de27e20bbc47912bd053e0a78d4113fd053e4d289ff0092053c502881f0246117c0bb83d7177a12a46f1805f010105de4ff82d9029e06641bf8dc5160a1224135895f042235a4239846713d21a443e18c5b17ea10d4279861b02ee3332348c14f140a27fc6e2848908ae0b646b482110ed218cc33f895f08ce11cc22f8199036a23241bf8b05103e0e2c4d2826b17e2347c3b48a0d1172161461786911a6d347e2c4849f01ea316c21a8a288d232e044244589810a017c2364199940a207c36b89a5033227542c4445f8912281440f86d714a2066468f414f93fe0b6468c83d1091227fc16c8d690cba27a43b48d5514a2117c348814e9a830b644f94d1f94a236c422b479992ae1e6245cc1a711712b7650286d715b92d4e0918b5299572dfc4fc820716e9309661289e696b319340728912949b2d645de47a380161e8a1d7c17b149a0f9c1d74c63810e28da1e3cb6d078d30ae6f78df114d6110467d4b25893e1b9a104c209089d2c766868d1f1639081e631820718c126160118021148525860bf819119e925260d381a919e9251600c801b148524ee3c083d9130906665018a05132e1b5c4ea81990f1a148c4708b468cfb281446c867c92331ae44ac46d59a062372349c92b1bc50eb61d6893d1275052e0a581868ceb15a423743af9bde37c40bd8ad3128a180a10fcdaf13ed052e4fb89ff029615c45018961043e18cc3b482d914a222d462b8acb0d25087e4ff8a0305b2362c580420b89761eb41fb414b8ace052a0ebc6e3075d052e0a585971a8218cc3b481d7134a1b542cc83e508e2021c592414b940627fc22f820b09120f44330814d0296075c28486f312321f0c50183d11036048c105845f1b2a087c0438d91093e127445d8069129203d433a897109a124664fc89191a15075e50189ff08be052c60f41b983ae06e457a491993aa358209fc48907a204fa231c343126a346209fc13f08c5)) (q (ReplayFast.packedGroup 6 0x281440f899b0dae019451382250456097c3b4865d07161c74502881f1aa61b5c3a28bb9095a08bc502881f177218cc3b4899b0dae21f42ce885708e223c40fb867f017202aa117ccf51a5e1f146ce8bab0006013c539406580ca05fc2ce83830dde08bc3f38d2f0f8a2eac539807319a90e0e319825f1ace378438e8a05103e266c501887d0b3a11c42c4846d177a02e423f8bdf145a34bc09287c50c221aa45d587b30d6a29cc23982770c9901965138de1140633d469787c51b3a2eac00186b10fc22834539806507dd09e632e8a05103e1b5c4ea8c9f187e24544d785e515921d8c45988b11b06132a114c9ff14060b641c58a0513ba0dcc11480c5019228043b4899b0dae18cc3c1822b044a2e643648470845327fc6ee805f17fe2fb41e587491b821cac5f38d031ace01ac38e8d531a2e2df46988e07194a12546348a01118e15bc3c287691ace01ac38e8a0513361b5c31981671b9e37743198a0513ba363c3b4865d14060b646f08d53070637743198a0500be27746c787690cba280c16c838b13361b5c11282290d5a18b456f8e2104f21bba1c1c2bd08f20fa45068cf51a5e3672114c2290456289c3c2865d1bc2354c5018cf51a5e1f146ce8bab00061c4c33b8a0d14e6019609280651015059e54582330ddd01ae4ff8a0305b201ac15e865d0ed22c4401e807d070e357a035c9ff0456280c0a9815107e2089450286d705b20cfc1c18db113ba27e4035820f140228144ee89f9070e1b5c03e81670f9202e43d24cdf87fe337a247c3f1091d2ff6501846709021eca494c03d15e91e965fe847a89370d8424d892b024a1e94494862a9c47097c3d7815107a205ac24e8c19143930fe4cd87690dae2754319880907ca16640c08c3e8c0710d4229438f8c060e3a4c4cb81141a0df44c484529c1b21f41fb4c3d987a114e52c83850236114a69ccc6914e234e25e7c9f9075e2f3c5694d399ace13d46578d391c1900264d789570011388603f8a3a9c3f252c35986828a3716bc122851a9c3b122c5cd4e0f87ae0fca283c8e10a0d370e2dc89b7143d36762e18ad31c1d288e1998d9c846f33bc5118236923b2fb448e46758cba1e1443a83fb12ce2a146e1867508f916f631987690cba26942de822713d2283433f820a9c371674265845c8417082c54241b98372128a6b5c5171b2915d640d857484a722ec12946778d6219da66ccc4d19b235aa022c0d9006e0c7c02248d382a60b7c29e88d28733076c1cc44058f162d8c2024e1993f22dfc2ef86969c2f1a2c70acced0d1a17146f08a5e94732e6c5fc48d386be234c2b885270c7a28e2394c3f50e511a9e35a86a69207354c46e8a711aa61f1444989030b85384e6988dd49a9f27e44608d4e8e3306a40d181910f161c62311c62306b11f8e3f185269c231e2c5504cd998be2ffc5f687491a623362707c7c51c1b2eac5138a72990b1c746424e0b83ca1362704ca05106234da4b5cbed07961b543de896b13e9351e50289b71a8d381e5858749194910266a4840897831d145e04a73992623345394e059a2e35146df4e0384323222539cced0f6a29ca6cecbab1b3a37fa700cced0de537fe67c890d100610343798ddb8d1a373c52f471b9a2e31a453886d50e36289c4848803081a1bcc6768c931bb62eaa577cd5314f235bc577485b9b9e216a6fcc7491ba937de0668227054937d65d58ded992633b2005c3fd001537a6620800a9bcb0f046204ddb8e3a1f126ebc3331b3937565438d6a843326144a28218995f1c743e24aa7974a211c6b78cae917b22f4553488f989a16844474dc593f2231c5724b4591762d126dfcd1719c636be6818a709b2f345c6708d8a9aab31346aa8d8a9b2b1aec603470f8e3a1c3a58ec71d1a9129e668b8b1c8ca7194c53c83ea9b2326945004c2594021ecc1088d6918491af62a88df310b6052c64141bd89761af40de4d8b9a0612426aecd0318651c6638c835d0c721c52361cdf30d8534e66b3871a9a1b2a1c60b4581970a1602204cc9319da1a2a149cc3705250ffe20483ed1a1a0ffa22fc00d08bd05c6451817115a10f0662f89ad078115ee6fc857a8d1b37e434646c39bf21b0a3dacdf70f691a466fb869099db37dc3464c459bae379245ccd0d18891b166ff86c4900737fc401488d9bfe223238dc71b117115562aa88b891ef34e447b4ce38e3623da47ecd3911f91c3e38d88fc847708ec3874bcd99c61c3a248c491179930ce2488d5c974b33b46ae4b4d84a209043ac4a3b947627da149cc33169904be0978a04841f0a4c107460987161822349c6931409124e5d28a0284e3124c1384c3383ae30ca6c4c43111fd3616678897b11fd360e29f894b13d136064c689a9131528e66488a38846f37c448988eb046d16062c083589aeb18d44ca87d28f2728144c689a90f2535ce6ac8ca89acb19141ad4d5b940611dc4da82bc9aab1d2434c4837940a20dc46f857294730cbc1ac46d9803228e2311c6d90c45351e50286d116192a96502899b0da22a9242cc85910ad35063ed89249a7b2e6c5f5835c9a6f28144db86d10f2d1cd635786b30e69052e6f78df114d6052a0ebc1d715a120f650289d51079347e50289971256137a2c0c63d0b0124861eb8d268f2f281449087969a3328144ca8de29a2328144d988d9132a207c2b94c3f810e11c42364ab18292) (ReplayFast.packedGroup 6 0xb0e3348ba080c718cc3b4859700c60fec4d28b4506b2319c4f2859907ca11c40438aec82bb280c03282c3140a0f4427c82df02ba102c4ff42df85be27e2161c15d05860d4e40d89d50dae258c24389ff05a225a4500806513aa1b5c32e8889165a2cec36d85e3046905760ae8a0285ff197454a42df8ed2178467e8db682bb057450284f907a20f0a0aeca0102ba0bfc161806513aa1b5c41385230a0e2d1c625876b0eca09444cd878f13fe11dc01d8915135e0b641c589e30e1a0fd403f85f110b2254443188671a0e2dcc099415d9a8201944ff86d713aa2a3c4fc82ff05862cb45a3837705be019441389d5165a11dc01d82bd02ba0e2c44d835285bf0b5c16f849d12b601c43fd43538b3e2aba186c18717dd0bfe17f8a00861735246498ced111a0f842a88df314be111c6b3882885ff01944ea82c3165a178c44486d70cba1b6c59d8235904e1b5c4ea87ef0c6624ac3c387690cba266c6a088bb1b02188c315868913d21a1c4a5894d0be214842fc84cb0f5a08d41ae865107310b1e674835a8587280450182c309aa2812161c0650dae27545968a03104e2cec2f184d5192d08f60758cee81a301944ea86d71062258c54789f90cba0e5c1f98a0108f211cc58c86330ed22224596807d0cfe1e2452b80af01a20eac30140a38dae20f44cb8b2d1676178c45380a2847333846ca8cc9169d084e185830d084107de1fa8212838f08f411c419b919222ec0da41678976226422e8c6f0b3a2b52035c9fb13fd019650181f705ca121c249819b00ca26dc0fb881f0da228044cb81c703ee0194035816713f2280c1728487092619840a28153091e2fac4ff8a01127a265c4db86d11b9a0b8426f8e0911d623a44e788991392205c5328c6e838f36d454f8d26833728141a9819a82cf26dc36885b90e3101ae50181f705ca121c249806b038e01ac50181f705ca121c249816706a60b844ff4167940607dc172806b090e207c0328a011a8e0f5c10889ff02ce37320e3ca0506a60b844ff406b83ee019450081c7140201944fc878b140607dc1728487092619840a281530c6601ac5028a1b07a211e44ff8a05098a27e42dc838b1bfa151c40d839309760e2427f83c2838f36d46938a0507ae1b4440f89b71619066e502819b1a1501ae0e38a0303ee01ac4ff41c780ca017c3308a03028a280440f8d37136e29bc0e342298c661da428441f783ee37744ff41f7845207dc50183d113fe1da402f865d00ca280c16c89fb036a0d141a183411192280457d8c2f0c66269429e8acb0a122e0469e422993fe019402f8cd70ed219743bf81f714060f4416c8b5d050a234c1618cd70cba08a450181510456342a161c53d14022e6c31989a50a120d7213cce1d0f6508be4fc856f1a9e226c51a422994060b645378285150a22ec4db83d104a62e6c500895712a2202c37286331a82283434187730ee2156c37183590b6e2e7a112c8b70f7107de0fb8065140a26dc4cd8a6f1bc6207c1eb89ff00ca017c66b865d14060b640da88c9185e285c5428b9b101627a4500420b903e29bc66b865d077e231c6e1852d0e2507de0328a0513aa2a920e3c9f91b3e1e2c2b785b9118e38444d3886d143e142c43b887b0d6228645cd8957071e28c416386808387280446f8ab882cf2a9450289b70da2094c45488ad05961b3c68f40e194021da432e81a303522d2c329867507ae202a055c65d0f0a358a035c15302a21314055406593fe0194501819b00d613441a0834315f60f4427c87d30ed219741c582d9057a2c4401e81c28157102c4088dfc813b27e42b787850cba36945a18a850f5a2282035c06b13fe019450180ab00ca280c500825f013a1eba055c9fb06860d040b5409d9a820e2c12f865d09f20f440cd815302a20894376809d02be05642f2856d0fba277c0e3846a813b126c36c8bef1c462e42035ca0300d60b644ff406b80d6019450189f9118e017c2b789dd0f0a207c36b8d910ed219741e88a0113fe18cc4fd816706860d0457d879b0a7a2b2c6dc82750cee19fc120820a80d7280c216806580ca37744ff4065940227fc035825f00ca09e46e6406b93fe01945018a0513f227740da88c9140218cc3c2806b0ed2197440f899b0dae15bc0b380ab08f202744f48d27150a0f5c5a440ab9406281402f89f913ba06d4182856f0cba1e144d3806b05ca207c50088c9071618cc3b4899b0dae0fcc70782f905fe258c479803d0cfe0fd43aa89d1139626a434387cf07a6105c1d982c311f1027611287690cba280c23c845107d216f2035c06b14060b942438493140a1b5c666848f1b6210ec693406b8cba2814501881f05ca121c24986d713f21e144ee88cb013a054c4648d27184228041eb896313d2265c5a485730eaa27444e586b30d5e2a1429085370b5e36f42be860480cb28144cd86d700be207c03289b30f822acc63d8bc10ea627fc4aa8a03036a23241f587e101c10196500822913f21e0c6e7805f00d627fc6ee822913f2097c13c8d8f17fe2fb41e587491b821cac5bf8d31194a340c5f38e070bbe359c6f08d53189a0194535871b16da103a032c05f00d627fc6ee822913f2097c13c8d8f1aa6359c38e8d0317fe2fb41e587491b82345c3958be716fe34c47038495144e08941158a0302a60e2c16c837316020dc43198ca518d22c143b4865d1bc2))))) (q (q (q (ReplayFast.packedGroup 6 0x10ac2ee89a713a22db40da892b0c3e20cc62a84ff135229c46df8c79144e03445be80cb0192052c16c838b066a0ce403e80928297354c38d88dd1bde29ac3e281f3144503466818d170796370430f8c5514e21cac6788c69189a27fc34c869701a104c638e804502ba281441d8a010cfa37846e78d6716da019402f804502ba281441d80631b1e345c6818c7717fe2fb41e587491b821cac6788c6913fe2f9c5858b7f19b236fc5138a7113f2177c6268e190d3203466aa87c51756052c6ff4093818a032c0648ba7015e0d545de867f0fd2024c5654063940a1b5c4ea8b3b192e178c596404580c604c4032804502ba307c068413180ca01143bf86cd13fe280c03182d102ba19743b4859103be0d1424383d10a0a280407089a5045103865008633134a0fa450684bb06ba0a7c2c2404593fe0114606806281a327fc50182d108ee00ec1c5834306820be4184830303690116500805f008a1e144ff865d1406018c168815d10460344070887509760fec4d2863314060b441e880cd1436089c0f889e71506243c098846e81a3359c681806513fe2f9c63b805f17fe2fb41e587491b821cac6788b0b0e3a0574501806305a2034402283371aa612544118dcf0c661da432e8de107a2286c11383e9141a19fc25d81b916fa336446e87c5085e07dc32e8769162226943c28b291bbe22fc4e986d305da1eb43d5835d08de06ac44b41f79b1e0e2c5d58c93162e1b14206868b19da33545698ae90b3a07da0dcc4bb09f20f440ae882300ca1da44ff8d151652377c4e9818905da33a41fa87ad06ba0df42ce844f071a0bd2022c06518ee017c5ff8bed07961d246e0872b19e2340c5bf8cd9188605744ff806313f2345441a8dcf01a2359c5f38b0b0e421c7447b8045066e0572022cd5311ba1f14217804507c2269431987690cba280c16883d1019a286c1138c3b07d228344f4812d125e24b43578e1a808b354c4ff806313f2345431980650ed2017c32e8a031a062ffc6f083d1044e28344f48d3b0d6a1aec6038045072633541cc40d1932e0574258883b00ca1b5c31987690cba27fc501806305a203444fc8d61196e36dc4bb81df090e298461240d180c6280c4ff8d150f7e03441a9406382ba06e40318a0083730c344ff406382ba26941a28a0313fe0b64032805f0cba1da431980630efe335c1148d3503be30bc1ae8a850372283212ccbed17fe187a031c15d00c6359c19b871d1aa6340c03289ff17ce31dc02f8bff17da0f2c3a48dc10e5633c458584950cba26941a28a0305b2363c6e78a2704b218cc03287690cba05744d28345140627fc16c84b105be1e142b788c71ac232dc4bb8a61184a36e435886ad18150b7e0ae84b5096201946e786330ed219744d28345140627fc16c819b05be06c429c88d90e3e14c404382310f121f5c61242df82ba018c19b871d1ace363c5b68d5300ca31dc02f8bff17da0f2c3a48dc10e5633c45bf8cd90daa1f145d58d0313fe2f9c5858495144e37846498b1713f2177c6268d171c321a645778a5f0d1a15ec35e840c84b309643c288c705be25543e080e110ea322c19589ef0d6e246c08542df97fe2fb41e587491b821cac678871d1aa60b7c30f8c5485bf345c68189ff14e21b5416f425997fe2fb41e587491b821cac6788d171406340c4ff89f916fe336453886d50f8a2eac16f85c5119a1b14206868b19da23145c783d104b235ba16fc7c51756378417b8c931bde0b7a031c065183e018a16fcb1705bd0e4e6a48d671add018e4ff8063061a057212cc4f913fe2d3c6958d2d065a0cc40c38bef0c8e1f4c04185cd04de0962186cc6b1405059e60c8a0305b20d0c6ad406394020194031816714010bfe4848d49072508d66dc8a0682cf280c1e883e5046a26943b4805f0cba057441a89ff05b222a417f894f10160c345a1889902ba27fc16c838b13a627344d2876900be197441a83f510aa217403f88790e6a27a457a894f1296202c01e85f90fc21c5c0578c1d02cd0c3645489ff05b21da432e815d106a32f423086f1007a2064316816685ff18cc1f48a0d02cd08d60ae8341068608d217bcde10f8a2eac649890d0d8a10343458ced0d1a37c45358a5f0882375a176c633134a1da432e847916220fa450689e9097631bc42b859d03b908d6032805f07ca08d46a98d0313fe2f9c63b8bff17da0f2c3a48dc10e5633c4585871d14060bfc5bf8cd90daa059468b8a7102ba18cc6f087690cba0e2c16c836b1ace1f14176830d00620bdc17a8479191a28346e78cd51a7610bc4848c070d8a35bc204840c861b0f940328a0307a20bfc4fc823506aa048461842ed87ca354c0328c7700be2ffc5f683cb0e9237043958cf113fe280c17f8b7f19b21b5438e815d1ace1f141b582d9071608d46818be71616059468b8a71106a27e431989a51bc21da432e83f51a76301c6b78b1d0aa6103c186847905da0fa45068dcf1a5612ec6498cc110ae2c5c2ce8ad306150c364ff803113f213e450183d108b2009c38b80cf061a11ea207ca0307a20d540908c30846b197436b8b2d11122cec36d85e304690f9619b815c87c3274c45e439992120e4e64982df8d8a0b7a1c1c80307050e3e44685510819057650189ff02ba0b641c5837087073804206414b99262e3c58b8d6f100630cc206814b1c010b7e676868b0819) (q (ReplayFast.packedGroup 6 0x10ae62e8635132a1f4a207c48b101625a45a5440993ee196a1a9c3d106a50f164fb865b0cba094c4fc856300060f940c784090d6221d433b86a9091604941e8846f081e1ac41f2825313f2158c22c84a3078a076c340873a878b0f9412989f9081e21d433b86b10812158c001843303b60f1416c89fe878b094c4fb80650482063c1f2848b07a21aa409284a30d060b4c1e2842a88df17dc0f9c4f9020e07ca22cc2d913fd10ae56284f9020e3592207cddd13fd102612988c713f10fa604385b909f229121f2c2530f0a27e21eac96704f32a141ae863b0cb1094e4fb8a0304a627fa132ccd102d5094e16c83d50716063c120865d0812099416c83d507160dec50083d114a2063c27d877f19ae09e412983e9159e0e6c1d3839f17fa0f942b3881b0d6201c45cd89a70916071c4ab849302a60b641c58a29007a0bcc57a8af30f86250443d8877181109e613c83d505b20e2c1bd839f074e0e6c0c7824108ce0f942ac4279831e0f5416c826507a213ec5288cd7150209e4129440999a205ac1ee86d905362874504835a87d32a0413c43e581b6331446d871087ab0d041a1878315f6280a1c8cc3717da0f2c3a48dc10722187c5434391986e0ff45f683cb0e9237042d28c1685c72a1c60b429b89f22fba130c77f154226dc50b410f88020e7c08741c7891615fa0cbc13119fd062e2d08c4d186e26b41e48979072105466978a53193a36ba079ca8d1595027607987551a220272079c241032e27e41bb80f31a220272079c74d05060f6204ec0650482062c0a8809d00fa182c0cb865b038e25fc3c48013001e2ef461a826113f223042f089ff162a016c22b80f318e109866c78c3717fe0ff45be8c5f0b4a168462689f508262214218813119fe235c32e8de113f2231c2b782611b9e17544ff8d0300b60b6406a853d0cee2b4c6938d171a7107be24383d4822f16946c2409d83de0b8c0a889ff1a06062c009800f1a222ef408b8de1140a0ddc12082d91bba2f7422b8acb0dce122c6e7865d0ade09d409083330f8e0b4c0e183d90f06345c3a188ef0ade197413a87e10b8628144ca8d5300ca2df41a68c691a5e23f404e8d8f036a359c46485d51b3902762b7865d0d46230404e829b15c90b8e4ff8151090e0b441ea422b940a265457b8bb08427281437089b7104e27543cb41ef93f209040cb409f93ee027c501418d977a25a204fc09f05ca0e1c0c6809f05ca0e1c63a809f05ca1dfc1ca89b703de19742ec85dd042617642ee892b1401084e50083bf0b0107be2dc881f0a4a23242ab418d98ea27e2052c1ef0841027e4ea86e1136e02940c689f700fa01941208c23013e18d4418878e831b0f9437089d516461dfc4e085e312562802052c3e513aa1dfc37080a50cd608ac3ab8b230bc624ac50040a587ca0f5c50189d50efe1b844db89f7014a275447288e7168e19743ab8180814b121c2bf82e705c635e40c68b2307d20fec25b807d07ca0f5c052809704250fee1288b7887d318d43c7883f14010f964fb89b70dc201141f282411846311a1f2c65d0dc22754591804500fa26dc570877f0ebe094404f80a5012e0f94180851119660b4c24c43e5945634941f24097812e02540e443e5896612bc52c405f80be27da1d6c25104821d721d5c3b917fe1d2470943998efe27021c8c3b9127d0e361ac85db199d039e1be80e716b10d4e200842486a325444a583ac869b30dc4d683c918be16945ff8bed0e9234c4686434984a201521a3ccb914ee1c9a184c03519010c1606c803504962c0c5148391158d0c0e03b80d70f910bfe1c387c8852727e42ef8c7316fe0a4c4ac805f17fd0bde54c896885db19745c442df921a33046418286854302846f5429f80ca12da143cc450d1a216c1c7422980fa093c27181ce83ef06dc51641f38b960c820f8ca011b9e29ac1cc41d59b9e280468b86d50f8a2eac5388b4f1ade2e3c4628b170d8a385c20641c1861a29420dcc56f1b750576670815c835710bc17f415d89ea3324248414b91ee2b046714139891a1aaa098cbff123904ae4fc856303aa17f2070c26f075503464ff82cf0716174415d87a707ea2ba44c4409397e22bb2031ca0313fe34cc05e89e2808b280c0498045140a121c4ff82d10dae018c01d847712d236c41c58373060a0be2031c15d008a281441d8065140219f46f08dcf0e3a27fc04987211ace1b5c5f38d0300be2ffc63b8bed0e921da403186431b1e373462089f916fa2eb46db85dd1a622db43498bcd18aa31346788c43161623dc51380e1008a01944ff809302ba281441d8a0100c637344fc8bad0ed21b5c6db85dd12561974501838b0c66266c168834d06a2117c57480d108f22c444f389e9057619fc0958a3b17021ad40e082fd06fa04e2070cd5311ba1f145d58dff19262e3c58b8d6f1006365420686990de630ac67640d1940627fc52683f28127024c0ae80451406034450189ff05b2057459880bd0672356a068c4451b9602f414e82a106920d1c18a89fe812701145028a0102ba20ec03286d7140627fc02f865d0ed20b6404989b71a8e335c69083d703be29bc50b828701c1024e68b8d0300ca31dc02f8bff17da0f2c3a48dc10e5633c463489ff17ce2c2c022815d140a20ec50080631b1e18cc3b4865d0cfa37846e78d670dae280c38e81310f0a36dc2b78d61175a) (ReplayFast.packedGroup 6 0x178c2f2828d02ea22b445387970bc6179414685e113f227fc1c582d907ae2ff400a835906ee061c5b08b051a163314204417587a22ff40b9c3d10bc227e41c5818716c22c142678cc5145200c41454015915a229c3cb806b0bc617941eb85e1002a0114146889b113e1eac14a8a3f10e621a40ba8b790ece1db40b9417587f2241c1ed827282e71dfc32e8cd7142e1e645cd89510dc500564ff82d9114e22b400a8a010b161e5a00ac5e113f217942f188ad029a05244ff838b05b2229c500879707360f3c1e8827106f6257c5fe839f051a0f0c27788db1626096c124855914522fa4179801500e206ec579849f04ee0aac0b9401584b60f441578015143a2edc0d28174855f11d46738b53141612e214cc83911050a364ca8bc881a703640694287921a0a1a145c8ab098a0ddc4918b46841b354c38e8702817f0d6c5b440b1880e21ca051c9ff08ee02fc05183d707e5028e4fb80451b9602fc4ff838b007202c40c4820d140a153c31a89d5103630a44fb8dcb017e27fc1c58039041a281405886e10312028c04385cb03ea046c1ad8077049600ec05440b1817e27dc4ff838b0072011423b8dcb041a28144ea80b113f21e142f0881b0946271455b83d70f1a18d4178854e83cf092c0848bb509ae2f8205fc9f713fe128c0f38445017e0c546ad41e7816227e405185b5093602c44fc87850bc2353c460828b0586083450289d50946079c14580b113f2126c2b7878504ea199c4de8c91065d079e4ff81e70fb630e439641e793f215bc46088010ffa0a640f3428b8946122c4b442318dd2139a106c49b016227e43c285e10146128c03585611a9e0f442da820d0ade23043c285e1046215bc33389bd19220cba118c993175222a464882630ead083624589688083051c02041058b96092c6ec806080b327fc2228dcb08ee00ec14682fb0c4e0d5402c810518fd02c64fb824b13fe08c406d80dd13ee02c4502839b09460f441868bfd096902c64fb8045140202c44ca89f70496379c4ea881b0146128c145843310ce21944308d410f2e15cc10686e90a660f5c648856d13ae25a2118ccb913fd02c605884b106860da44fb84a300c502c650084d513ee092c4ea881b0146128c4ca8de7086608c4432887f10c202c410686e912fa12bc5b48b9719220abc4ff853b115e209444540b184962654219886713aa20541eb8969090a12044ff803b016233140c38a92895b2db431f40a3814628da17bc1890dc22fba051c4ad140a20c44fb89d509462804051824b0516379c4ca843310f221f443f8b69096622ec6a089ff1b9611dc1c5803b05f220942658ac7112a14ec1a38863072a1e3c2b9835d0a660f5c2af82f6899701b44ff44b393ee2814145824b132a20c46f3843310fe2da461a886b13fe111423b838b0076102c05e85d30ede189c0388614851727dc251824b00fa0e1c6e9807503c630d44c782ff07e22ef41aa828b12d2217c2e58a4b021213740e440a3940a27dc4ea8065014512b625984cb18a212b2259ca0109961984259877f00d6275437089b71552229444385e3125626544c544cb93fe11dc25182bc896b236c1e1402f828e00ba259ca3713ee061c257829b13fe372c01d847b145112be4fb838b13fd12b60c384d089470b644ff449b89360b644ff449b93e627fa249c59713aa079428a443396ee0fda044c0890e461f220e7ca0513aa10cc5024195940a01c41a18195039e078425e449193fe0b44574448f919216e425d8b9e891b0604636447f931a281216ac9ff07160d5416a80310e2d11c61cf8d9288df207c605445990622812219c831161d0a3e14786e2846b19741ae8a850ace08d41f7441f8b622cfa204c03114510f9629386a910162f0c54243c5848226721c4c95513f215bc3c28da50d6d09a612080a884a7378420f80cd0c9108ce2dc8389159a21ba0c7c65310ea299a035c06b14050236356847c80d7063c1e886cb07a201ac16c89fe80d70234500823304d221ec43b825307ca102403581a913f2231c50085e10cba2b944a889571812103a134c9f704d2094c26a8a3704a627e42dc808709f2270c03584090ade0f944fb818f048227fc16c83c51bce197435686a909460f44549812519a607d40dd846a878b27fc16c89f7010e065412989f90b6a1c8c204856f07ca063c1208c5d114228ec57885e9138e350432e8a330c6e0e32134c9fb13fd023611989f713f627fa035c25313f2231c2b783c507ca27dc032818f048212ec03580870b5e06541ae80050f5a02340c7881f09a1023627c89c30e46317402a87c90b96339419081d310ba023404a893506b60dc4074889b086501ae0c7806b103e1342035c25313f215bc46383e50bee0f1425d89f709f2270c2a2835d0c0e2d44117806a846713e4500825313ee063c1e2840906860d0457d83d104660d0c1a08afb068a094c4fc88c7081215bc1f289f700ca063c12080050f5a30bc49d8879010e13e42158723068601542e581f503a604940468935038e149a119c34507ca08cc39189f6846708cc57d8a010976116457d863504d20b644ff44598fa6265413482d913fd08ce22c8d7513f2231c500856f04d20d741958a8b0baa08cc2d789ff0f76175c39d875101e60f6430386290cfe28a222cc2d913fd09a64fc88c7140215bc0e38c2d04d232ec56587ab0d41))) (q (q (ReplayFast.packedGroup 6 0x2b62093c06b13f215bc56f878507a227542f087ed1a9e144c4be80fb8cde0f9202bc3d101aa122c5ea8a0107620f443d989ff08e62ff44fc857f029a0524500818709f205a402b84f90246152c4fc81f9024d015e23a8c190986231c40f83d109f201ac500849317ea1f0c19580fb0bc227fc6a089f713aa0e2c02b878911ea2b0c5ab816312fa15742b583b5156a266202bc12307a213e408388c7030e2bf40c28111037606cc02b416993fe0f442bf8149029a32844fb40d5940227e44ff81930912162c57c814d076207e44ff83d112be11cc27c81230a9612241088bfd140227e406a8127068618244fb40d596fa26b402f8c37079201ac63b897907a227645f683b91b0a27fc681848915f2162c0a6833d1aa631344fa8c1b1a2e062c63485a10f7a29c4387895f08e613e4091854b17fa061c5008dcf13f2207c23a8c1917b603545a78c85085e05a4460816313ee330c5b68d67076e086c2498d6f198237845fa8b1d041a324c52f87c3162e1a340ec832b0b060e3a111cc5f077227645f641f9830e09b46b8808713ee28dc263412786c2061c64889f706860e2c643807117b6283c6a0812717460e320b4c9f9118e27dc4ff839b07160f445fe818713f213e42c5812308ea315c2a58a1d17b60dbc507811f02d206120c9c65d1915061609189ff030e13e41e88afd07d2172c29c803717ea02dc17a416393aa1f743ed8533151d034e06989f88267122c22b41198326058c09286a68223106c08387c30b962dbc0fc40d98bc6046c4ea8bef030e04443138a45087600c43db80b51451010e4ea88310266282c0c3829a802b06244fb801504b6061c5028831031227546478123167206141358a4513ee046406c80430cba033c111836700e627fa12dc187140a06046d44185830e28140c489d5030227e42f08785138104660c48187057227dc02789d510621e5c08c80830246122427f818510620d7c33287dd05962ef43ec81070f860d6c6918395097504660c4818713ee021c0278185030624d4244883113aa1e5c0c0865d04461d6460984fd13fe19c41eb838b015a2d943ec80b901ea0dea040ca01009e098c4ea89f904d622ec4188081072a006c011854d0232140c5e382c5010e21b43dd8c8f0dd61ba4299866319220b2c25d4081940227e412d80a3009e098c32d89f916fe31dc6b3812d00be09ac0f28123047612246f086650fba0b2c1af8c3717da0f2c1e483b90b4a33c44bd85a1189a27d43de88d71b9e28042ef80470e3a345c4ff8d031c0a2db46a2817514e21a3c5738cd509ea32243e28cc1085e35744848d6f1a92324c139808104ed096e12d848904c609ac4ea8831092605cc4ff8c8f0092048c040827715cd096e4fc80d90086033c1b3825a84e713e41c1426793fe2c1438b8a2908ce11cc06d80dd09d6283a131ca0504c60f441e184f884c728141b683ce84ab27e45e585c083ef28140c381f70fa508ee4c2894515cd085647488ed170107b637b86f9105d04b61c589fe809f17844fc8273002a01146b38dcf14021d3463b80a317da0f2c5bf83b9184e177c5b6823b19e220ac218821711ae168461b87470e661cfc2f28215114e22ac44f812d1a9a21444298d530e3a011c24a8bff0e921b543e2817303da1c746b38bed0f7610f449182431bc2013c6268cdf035507b61ac826307de1ac435684bb03da27fa096c12d13fd05ce6a08532825b00544fc874d18ee028c5f683cb16fe0ee461385df16da08ec6788045042e09cc6b38dcf140220ac21888d703120b641c58175025a37841e884f916ce354c38e89070daa12543e281ed10fe2da46778255071600540ba82d90bca08540c483f50f5614cc1ac8b8504ce0a6c0b985f306b5095612a897d09a20f3c0d58bff1ade34ec53c425587a20b6450085e5002a229c455889b124614cc2c68173090235a2121c6fd0dfe21a20f6ca0104e60f4400a89f909f22d9c483838b05b217940c488a71136179c42e807f07ea1eac29981ed170a13440b9829b051617cc23d8ba6844321e432a412d802a22ac50082150bca261c44f889b114e062413987c1044204b434d8255126206840d4838b05b227bc085880f187613fc4e182f900620a2a110ca3f0a820882096ca0113f2028c00a82150bca261c13982d90e8e1ccc39f88ab167e01246a1828b12be090c23c843d0af204b2139c27314010a3650284d9178909de5de810684e7005450285e51a8214ca12dc9f902ea27fa11bc5331409005600a89fe834b2c4c1248558802b00542f285e3114e22b40998a00802b00541eb825b140100561c5804500d617844fc817501462fb45b68b7f079630dc1e485df047629b460b8c77077225ec10b88d71ace0e6c2f285e305b2005427f88a7115a06946a9871d092a280412d8971130e0f0c6f083cf0cba2ffc3a48d3b0daa1f145b086350992373c11b825104920fec0d9804f189a31840d58b0507fe1f4211bc5e30bca261c6f08d530bc227e45f48237035635bc6818d9484e3036c242850d18e1096e16c865d115600542f185e50bc227e41e8839b071613fc5fe825b051600c451480dd12462d1c2c086290c4204940c38b051959096e2f089f90bca178c1bd83c3073e0e9c5058d41168e061c5f8862917e618820d2c4ff16cd005600a8a0082eb036459a401593fe0b6445388ad0f2e) (ReplayFast.packedGroup 6 0x18bc56d87ce817327e420589fe816f1e1431881f3024a03ec56f40b59402265408588750581024e035800d13ee207c1e8822705ca19744ea804f10a200fc52a89ff025a000c57483f5057e2bfa021c06b001a27dc40f83d1044e0b9432e89d5009e0da4049803f14aa010c0018ae900aa0fd415f4043816a27dc03589d5001a197402380930e1227fc289876d12e6295402787790f0a0da440f8a0109f20f4450480430ade1fe465a40b593ee011403589d5001a197402380930e12207c45f897314c2129452a8a01090e13e41e880b5016e0e5415080ab14b102de0308493020d02d6006804705ca19740928126812701ac00689f70cba013c50084f907a227e442880430236048468e84f9001a27e4070836b13ee280424380cf01b6037423d8493055a27fc1cd83528087275424380430b96124c08340579366254c3c8403f92ee25f4385400d816e00fc4fc806b16da10b46a989f7001a27fc38e8d6717fe2df46f28c7718be011461b85a51b0a125467882d907160dc4463865d1a061e1440f8d8f02ce015c5f683ab0daa1f145d585531402373c05a80931bc22f5c4aa818e816b2ffc6988749186e33dc5f28c2f19ae1ae2049cc93162e1c746a98a7915de04446b78a5f128a25843468363071d01761ec8bf706b100fe00689f7007e0e7c0da89fe807f27fc4fb803f160a0f4416c839b17fa2fc201fc0b713ee1c8c0228dcf007e06c46f08187001a27fc68181b514a2066c0ba84a500ba032406585d90bba082c236405d80ba2fb46e5810480bb00346c7842d1aa6359c38e80b717fe27dc0228c3707fa01ac63b8ad10b4a361424a8a270e92168430f8a8718361f145d58b6d15a21d240358c7713ee011461b8bff0c3e375438e8d670cba207c6a98d8f16fe07ec577811100ba25841308c4c80cf049464a403f885a354c035803f00ce2fb41e580b70e92190c6138c7713ee011461b85a51b0a00344bb871d1ace1254678896d12ca1974582881f030e363c5ff8d1709f20f445008dcf144e024c4ff838b0736058c0da8a5117fa066c1bf8c19094a2fc460281cd1a06035405c85d1057602d442086b10d5a2a1438f846f04c20df46f08b7f05360eac6988a43120633dc06040d583360e2c32e860f04422a1405a847901e614140478355004a32f41fa885d158e21fc1388ba681832eac08840b9830e13e41e8847901e6023c1aa82d5004a32f414e82a305520adc08a82b302260e54599811b053629744dc8bf8816b100c342803d0e5e28a41f780c10172110a049c2d913fd019e00689f7038227fa02eccf90bbe363c0358c77050e112441489ff164e29440b38bec807f00fc090811b024a01ac05b8b2d0cba2c1440f800d13ee0f444ff82d90736058c0da8a51098e0dfc4648c19094a0d7c018805d12e614cc3dd886908ca28fc0438c9517fa024a02ec9ff07360e2c035865d030e1d5c5a687890efe05d451480610172036c16a843708ce283a01fc06b0cba2c140c3800d13ee13e41e8804313fe0b641cd837f17fa2fc2006c0b713ee13e4035804f13aa061c32e800d02420f4401f8043040a07fc58289ff07160e6c192805d1402043c24980670846040c2388c7080bb27fc0ba85ca808729746658a2c807f19744ea89f713f228dc06a88c10ade29542d68087091625544ff83d30c8a07d4083838b07ce34fc2e5400d93fe00344fb8187098a00fc1aa800107a213e437684cd17b6197402782d907162ff41bd88c9143a010c3ee8c9b007a28a46b68a3700ae0f4c327813501e1010e1c5806b0cba2754027853305da2a3c5a689f9053635b41f3403f80e204746318804801b27dc0c3806b09f20f441af82eb030a02dc4fb801106be01ac63b8045186e2ffc1fe80a30e922fb432185a519e210b46c28d530cba16840c389d5009e345c25283691ace1c7424a89ff1a0600345008aa9092605cc6268de1151e1d645a6896b16da34ec4fc8b7f0526354403987c514f232ac2ef803f13aa27dc4188c8f02360804021835f0c4e28b4591816b04ca097c02e81fc808727fc4fb838b0086178c4ea82d902f227dc4188c8f0cba036459c806b171100fe5218cef053235bc6e783a90aa605a2006c0b713ee011403589d5009e27fc0188369094a0bac008835f001a19740c383d10266212c06a8571007e2c146d3853305da1d5c5a6829b0e8228a43c4806101b602d421b861b05a906162618bdb140213344ff8031190e2ff41c589d502e62a3c5148d6d13f105a6467830a8223354c68b8aef19f20b7a05bc0b702d227fc16c818709f2076445d89f713aa013c4ff81871062196c1e884f91402124c5fa87c30326020432e838b02461224088808713ee280424989ff0716061c091848909f20f4404089e103e606cc0c2411190d225cc47a8b4d0222061457e41d9879e1c420c9c6e10e0227020c2c1bb16bd05a64fb8169183229444ff416993fe0b6423a816393ee00340098dfc816f13e41e88b6714020f4427c8489016e124c4ff82d902c502de5fa8d9b016e0ad41594163891205a206ac9f90f0a27542f08b430fda08c43758c9080af27e402b84f907a2207c0b18b5b01a9058e4fc865d136e207c3898cd7181503565fa87c3197d015e4fc806b07a203545ea80570e261e142b78a3315be202c40f8a010762302c4b9896d196e11343ab866f0bb2)) (q (ReplayFast.packedGroup 6 0xb6401587b713f215c42dc88c704662a8c122850b05472a144fc85b906ba286457a8a00809b013449c402f85460b641c580a308ee0abc62888b5005e0dcc188845a855f0f5c68c8a00854711dc1f9406580ca27da022c04513ed0a86379800d0d1500a600680288537281437585a681c3038450240cb819628120b9c17314090a6617b8a04813f027c5024195801a0652131c00d04c50956006825484c309845024295891e28120fbc00d03ed010e0218a0480af015c5024293936e28120d5c00d03550a2e7058a04850f00343624279801a1a4213bcd09140909c61df8a0484db00346854265978e281212dc00d097905f60be8a0484a712a4502423190622812117c00d063105be0b78a048437207c502420b94de28120f2c1e51409081e5da8a0483fb147c50241fb903e28120fcc81f140907d600683e283e3207c50241d9801a313a0eac00d098107363728a04838f00345db41c1973e28120d8c00d16c106962d68a04833f29d450241938ef228120c7c00d0785061600684be82ff14a450241798a5e28120b5c521140905a62988a0482cf26a4502413f91be281209ecaab140904ee4d78a04826b25bc50241338dd62812094c8271409049e46c8a04823f2644502411d91c2281208cc997140904164e58a04818f2744502405395362812028c6e9140900ce00684d08053281416c838b020a028c23b803b07a204fc32e80290efe00cc1e880a302c60b640088d3280670dc41258c51098a071c08c4029940a0f44082813f0cba27ac23b838b05b200ec17c80a302c6372c222839b099e13e461a834118a2131409e81c700660b6c1b98129090a00a408f8bf100a2031c6b94051802200cc14e805100a60aa2088c467034a186a082c4d1008a30dc6818133140a0cdc38e819b1ace354c1a28bed008a30dc681874305b201ac63b810519e2044447f8495079e345c5f6810519e231a43e08dcf0e3a359c6a98bff023a289c2178d8f0f8a34bc36a8219075625ac5bf8db31899047632e874917fe345c5f6810519e228042e28dcf1ace354c08e89550cba2ffc3e08a010e3a359c5f68a050322068c0d48207126618bc66b83d10ca60fac13c8c4d09f227e45bf8a2d1ab225ac36383ab010e1f14644806914f20e4c0f88253082a35a208ec12716fe0eac0968903023904465f682d9026a04441e78a04822319744aa8cd70ca6044209aca0517da0d143e08a01033604d450287c114020d145dd8c2f12ba159c3d4413582220cac3e6856512aa1ffa099ca0505b20f3c099877f03360d146178cd70cba0f446f08a0109f2241c09a813b02fe08d464a87c30e0e1c14034413b9b9e28146b383371aa61c745f683cb0792371c2d2806b18ee361424a8d1719e231a469787c5085e1dfc1a28c2f19ae28041c5835d027629c40ea8b4f1b1e35bc11781ab02ea335209dc74917da0f2c6e38bff18ee187c6ea41359a5a258425d8a17142a161438387e70fc504ce68b8a0500d631dc5f683cb07920b641e78dc70b4a33c46b383371aa61c746c284950e922ffc6f08dcf189a16844fa896b0f7a1f14217825919ee29e41c98d6f03e2324c0d5890d1bde37c4362840d0d161a342208a5f06663304106412d92aa26fc51c412792aa19743e08a0106561adc645856f0ca202ac3d6880d0efa246c4dd899f18f9047638e8d531a2e28144fc8b7f1a6233dc53c83931ade2334362840d05361a2c1998ced198208344624111808a16846268dcf140a359c19b8d530e3a340c3a18d171a5a23bc24a806b18ee30dc1a2810519e231a469787c5085e1f040cd839b05b227e45bf83b913ea1ef40ea8d8f06d625543ff83d117fa2c142b88254820b0f2c1e489790b4a242c1894103969e036207dc8a31a9625e456883c901e7017c61b40f1940a1bac4168c7a81c32804688800d801a280a06ccd670e3a337206ac38b07cd03465a5865d019621e439a84bb15ea27fc2b181db118e373409d40cb936e1c8c11940c193f21e1457240b993f21e1465140b78686334205ac64317fe31dc30f8dd481272fb45ff8b6d033d010e370877f0ead00fe02289f6801b061c40f800d140201ac1e8865d044e011c0498785007e010c05a89b310fa29843f98592808701ac500800d05ca1974049803f016e00344fb80431b9a27fa05bcb7d07a2089c4ca804313ee02dc1be89ff0716080c03b839b017209446a88ae30992129448f85d105760de41ce83f51bce2a1412b840301ca329a05cc9f7008a27fc1c580431402003427c83d113fa01b425283bd01a102de0358a010cba00fc05b842d1aa502de6e78d8f001a0b944fb871d1ace340c4ff874300d631dc0238ad117fe31040228c370b4a33c45858495144e0e2c6f08b6d0e9228041e8822709f202dc1fa8de70f5a2ba45f68cef187a0eac484864911ba18bc3e286b917560fb46498d951ade2e3c52f8df30d860e3a05bc9f7071601ac0068a0107a2089c32e8995103e121c27c87cf050230f4001803709760afc05b8b3d0b5e21b46bb8cb6807f238401f40b780d613e421287c30b260d2465b403f807e237c1ec4093801a27dc02189f91b9a27fa021c9f7001a010c05c804301260f44035800d13ee011c5008995103e089c172865d13aa013c24387850e12144c01f823112e61bac0968b971962298405a80b70ad2158c3968ad9147a) (ReplayFast.packedGroup 6 0x19744638a0307a229ec24589f707a627b430085d501d203bc0f98645024a0d6c0028c9484c309441208db683cf289c0f342539212094a0f3c90903cd094e6f6823c849b27fc0c380470051079e6fa823c835f0904235415599da08f2086cb9d035e04320a0c07d03ce281209bc155026e0502122c30513ed039607282790f6908f60728287100501be02f806e81ab03544fb423987ce27da11acc91071907b64fc851b140903b607689f683832d644fb41bd88c6280a0bac17513ed067e18189f682f70bfc4fb414b829636fa0bcc4f90c4a28120aec3d7033d00a601489f6816f02dc4fb404185ce010209cc26f027104be0328889140900360c3800d179504b6032860a820301945968a0481ff05746cb40f9847229e207bcc2b13ed03d61a287ca81631f045ce84d303ca0a2c097828d0fb602c2065c05f020203fc59b863504a502f63fa87f70d3d00ae023865d19ae038c4fb819b025a007c00d806b005601ac023839513ee066c1e880bd103622b445489d3019616143e184f917f502f64fb838b05b20f4468a89ed0e9606d41b8804d061e02f2015c02b096e30dc6818cef00d6011c5ff83fd13ee1d0c38e819b1ace0e2c16c8de118ee013c0518ad113da0e645f68d871b9e2e5c687861f19e2354c4808b0b11ba12543e281ab1ade365469d802f0dfd00ae4fb838b05b20f4468a89ed036a0dc418780bd0055032e142877f0cba21dc43d887d097632545cd82cb12a230243af81ed170902f62558bfa814b30dc1714007940227dc1a080e3000e08f402f83351766280c59580f9017a27fc6888dcf1672363c6b38d530e3a03dc4f88c77186e34646e88bed07960f2407a86430b4a361424a8a2719e206d41d384890422257c239838b1a2e04746f081051362177c0008b6d1a0631a4052843514520bbc6958d2f0f8a2eac6ff8c9301b224345a7880314e2103410b82a116fe33b406583d9032605ec37140bd808e280a003c9ff017a0d041498bb301c600040bc879f164216dc07b878f071607c40e0887d10f621dc2858a9d01f22ff4501823d01ea197459c89b106fe06d41d381050efe2a1466b8261192a08d42b38b9b024a269c6dc8461142210842398007198d06be4d8877f020a1a8c13a81bc817b280c1a08293017a038c32f856d048a06bc4ff84450416066c6178a8515ea2cac6178a85059209343bd830715121a944a887eb149d09363258aa3134e1a8c1ae89570fd6161c1478872848b27fc1c5856d01ee02f432f8a0306820a4c071844516561dfc0f88aa3142e0b2c39c8c00847b0d044f689f90bb217743498a00814b029421241ef97da0eaa072c2a10819038e1a287ca805f07bc2dc8345008e1974530850b00d221bc54287f5080900ae0f7806b18ee00bc5f683cb008e371c613804d0d9a30dc2d28cf112f61b7438e8d67068a1d245ff802b1aa61c841c582d903be013c6c78c7518a635fc4fc8b7d0b720f641d58b6d0f62235c24a80e301ca011c32e877f1541039635c8be5117234bc3e28bab0bde0392071c9bf09c901360f78345008e19743bf838b05b209140ef804f18ea27e42dc85d90bba01344df8641161236ac3a788751bf613945fc827f0e7a245c510404d848a0b641c5804f18ea27e40f785b903be0d141a1834100d619741e8804d16f2094407180470cba1dfc55040e3847a21e428587b1052e36b4071863506ee31745b2423d83de359c38e802b1aa601ac63b802f008e1d245f683cb1b8e309c5ff82d90716013c63a8b7d1a622f346788de908620a7c61b8dd511ae12544fc8b6d1afe314c6c787210d722f9445c8d2f0f8a2eac2f780e4809b07bc1e8802f008e1d245f683cb1b8e309c5ff82d9071609140278c7516fa34c45e68de900d631dc678843113f22db46c781df0e3a359c1a2802b1aa61ce4026823d008e30bc3a483cb1b8e309c5ff8b7d1a622f3467889f91aa61ae44ac8d0311b908f63e28bab047a17bc2aa88d7185e246211ec1ef05b20e2c0278d7f18a60392026c65d009903966f0839b1b9e324c486824d1bde37c4326843f088209241f380e5047909366498279081a33b4150424583de01ac32e877f13821d8412882c90ece0e2c16c8a01048a31d44f6424585b20e2c0f881ef0056011c1a2865d0efe274c44c836b048a13fc53f89bf090e163c1e88dad0c6a0884550824d06fa0c0c5c6835c849b28dc504824d17f61f0c29586e313b612ea126c44f06b6041c1568091062e012c1704245808e19743bf8aa1008e19743bf87f90fc2285a0f8c8c9113a0dca0f7c02f01a20f5c68c8a0081a307c40688b2b1401067e24587b281a30b640f88293008e19743bf838b018e041432b8c7506e627e446485b90466142c13e8a6110ee1cd4202880b1402073434980d1033e16cc3b3862f12862122068c0d1140900ae1c582d9066e0cec149802b07ae0c042b98277109a08cc4fc402b805e0ce419a80470cba0cec19b838b05b200ac0178339066a0cec19b82d906ee091457d81ee80570fc4018802b0b9210ec57d8c7506e609144fc863d009a1c4c14a42458cba143c1c582d90efe091463a8277009e1d5a122ccdb05260e2c16c89f9118e08cc4fc865d0efe368c0cf856f1545067e4fc85b90526142c0cf852505460f6439c824c809b1dfc16c8b63081e2802015c04d0efe00c42e482930716)))) (q (q (ReplayFast.packedGroup 6 0x27dc4ff839b0716206c0c382e5020600840308013001e0f7c04781c7001a06146d0836b09fe13dc10181e10b96082406980030922042401b857514ce0fd417c89670aed018601f8a0113ee27fc1c58103008e061c05182e50cc2008404a803f13ee27fc1cd838b020601ac023818701460b9401084f709e2033c27f8a01007e27dc40d81870042018431783bd0b961f040018a6910a10186081802513ee27fc1c580610032006c24887290ba5018601f89f713fe0e6c0878103004e009427884f709fe0e2c40d8047030e0b94010806109ee28044fb839b030e129c1b587b31ad2119c12a895501c90186205813713f224142ba80ab04920e5403040cf898a055c0ea81c702b60f740ca82a7026e092414e8256812b061412d83d707ba114445a810b004a0be465e831f053a172c1548da1022a044c04a8a5d083e165c51680ce821f040c01389f709ee13fc40d8047030e1984245848308aa07541b582550aea194c0554103830e27fc6da802881eb28042e288cf047a33b46e788c481cb19743c283eb10ea12ec50088bf07c2206c2ba828714ce1eb427f89ab030a18d463782a5116622c448d8b54816f0e2c0ef81f10eb500be463802e809721d4270402180d602dc4ff80f507a237844fb804b02c60b6416d8d531b1e29441a08d331ace01145ff8c3707fa008400e8cef074231dc15d81170b4a125467880e5186e2fb45ff8c770c3e37e2072c6d50f8a2eac2a989091b9e324c67680e481eb27fc07a80b712aa1f044fb89ff0336012c0028d1513f2033c40e832b0d6d03d60148186819f25544fc88c70f0a15bc24b83d91976371205bc0b705b227fa05bc3cf13ee012c1b8838b13fd012e13180b700960f4432e89f7009e27b407a40b7809622fc08783d1020627dc027818704fe13e414280b7126a0ad42bf8025019e15bc164404b821e0f4408189f9030e012c142410f800a0e24087877f019d043e00283890cba107c0674103890e061c01489fe819f061c0678487005227fa067c1870206048413680b7126a0f440ec84cd160a27dc234857f01ea009c025841903560e8c087404b89f20f440ec84cd030e27dc025802913fd012e010801d160a0e8c0258453086a033a087c25506460c5a081c19d07a213e40c38a2d03fe07dc0ec84cd160a00cc1a189f7020603d40d588510b960ab4213810f070210020d5c187005227fa0cec4f9030e28b40ff81d9036606ec4fb84cd03ea292c5838c7082070f443308211033a24d207ac0e909f2063c07a812318ae06f40fb8be281eb2ffc3d180e90e3a13e4626806b18ee061c0c780b701ea0db416c82e505ba24d46c78d011a2e01146f08121186a0e4429a8b0b18d230dc5168bed0406187c13a8b95054503d60d88635030e1b2c3c281030356061c0db80e90362061c2668b0513ee13e46da80f5056a07cc090826d004a27fc5148bfd198907ce52c8a2d086a06ec0d987c8836f00a44ff4103844e00a44ff40f58e4631d2074c4f9189a0b6c6a9806b18ee27e45be8785135a223c07485e11b1e2db40228c370b4206c40c780fb1402373c31a80f506860d046b38cf10e3a10c450181b710a60b942b0847514362fb413a8bff08f21d2446b84950daa289c3e28bab03563784649890d047a33b434680f714be0ffc08141b79406061c01489fe8357231c50089550f820334624832b0e7903a64fc856f0f0a13e40748a0312aa093434f892713f230b40c780f50256302a074ca03008a37845be89ad111e27e42b7806b0f0a13e462682db1aa631dc61b85a1030e06c40c783c918b228046e783430682359c678871d118e10c42ea85f5035601ac4fc87850ade231c2fa80870baa2df461b8c7705b61c746b384f9031e06c40c38de11aa627dc00782eb037a088c0a089ff071600a4018885305be32a40748a28835708bc0908c3506422fb410181bb036606dc1dc891312ea050409888d71912125436a87c5035635bc6ca8a791a02121c57f81f285bf01ac63b8c4d16fa26b41e485a118b233c4447843111ae12546e78a0113ee080c0dd81b312260b7c68088dd0f8a06ac6b78b4f1b2a29c46448d170ac204c216fc38b006202a216dca03066e1352078cd8f1b2e23f45138909047a33b46498bab1ace1f12058cb9d09a622ec30c80b1115e210c07842d584a23482164c5b90f02180451440b58e9202d2162cc77028107260e48a4903a50b0e03b8021003e28945b542c18e3a346a0b2c8dd02c90afe1478c9d02950a3e6b3828e85772fb41e587491b810ade38e8164856b0da40c742af9aa6040a059c07d072e02ca151cd1714e2373c6cb82a30e1e2eac5138c93121a08f4676868d19de297c4a28cc1055d0ace3e187c117e90abe6ae80d88547359c3e242438e02090c3ab42a18ade1e1423e429f9ade230a14bca0305b2356a02ec05d13f10a5627a8cae851f1c7447b428d8146363a0aac90902a90a2e4668154840f2fb430f4141989a2dc209ec9f50515042646488bf168101e6022824b00fa27fc1cb803b1ba601e430985cb0212050410381c9027a2b82145ccff0e921c92143c5750e790a16136827f89f20484083427d86b611ec03b8723015909e61c58251015a2d942f5847a84ef172c1148d9884eb2fb41e58dc70e922ffc30f8a871a0909be0ac87a113bd029e51280a681df01c405440e98f0a) (q (ReplayFast.packedGroup 6 0xfc6608ba51ade35242a9804b041a00044fb839700fa27e406a8a5513ee00dc00e801b13f2178405380b8800327dc0008015021e280c024808113ee005408c812304d6014408a81891406280464881f702e62d1c1c582d904ce198c01e8c9a810302041c58174810327dc091826b023206245738c6d041602140658354800327dc00a81190246280c087826b00a204540c4800105ae04e45a3866319220e2c16581750366099c01e8235010106ce57381c518da0e544d1401593ee00540278a02802b27dc06a801504a209043ba401593ee089c50180d51402048c104810f03ca0e2c0d9801504ba29140e28087141228da113c0d5024e323c50041b3824e280c2448123140206cc06a8c8f0447041c1eb81b0844320341a840b189ea1c3a006c00d0161086e006829a8427003426941f9801a07e2065c00d019501e6006807881c30034070410d801a0432068c00d01a105ce00681728417003414c409f801a027a0e7c00d039d08260068212813b003404e4043801a010a0fec00d0455015e006805683f7003414941c3801a070c50241ed801a07b20fbc00d1a822812004c00d001228120fac00d0f2507ce006883683cb00343cb41e1801a34620efc00d1a210766006827083ab003434941cd801a2b720e4c00d124a28120e3c00d192d07160068264837f003452341bd801a10420ddc00d1bc505f6006817c836f003411841b3801a0ae20d8c00d09f905be006816e8357003459c41a7801a086a0d2c00d1825068e0068282833b00344044197801a082a0cac00d126d064e00681e4831f0034595408b801a022a0c3c00d0f390616006857282ff00340fe416b801a207c5024169801a07ea097c00d025d059e00685ce82c700340e6415b801a2eba080c00d0201055e00687ca82ab00340d24143801a064a09fc00d164104f60068cf2827700340bf4139801a08da09bc00d02d504d60068168826700340b34129801a04fa093c00d08b1047e006813a823b003409a4119801a143a08ac00d0265044e0068b9c821f0034094410b801a11fa084c00d024d0416006811e8207003408e40f5801a2eca079c00d023103a6006879e81cb003408240c7801a031a029c00d00a5038e0068aad14090356006865681a700343c74051801a0142067c00d1b9103363318946807f31a46b3803f015502f65858c43051d02de6a988dd058102ae6b38cae814330dc62685a1027902661e389f6812b2fb41dc8c37189a16841e289f5032d02464fc8bcf075e3052046cc9319aa0552035ce1f0765018603e832d066226144a28276809b3304619829e809733e44868ddb047900fe61b8dd514e203fc70182948057011c62f4029918a2c5c70a823c801b0034501402799260b045d5402193f20f64632401393f20f644f6400f81e62ffa006c00d030e00a44ff400d87a213e400680e3031d003627c83d113ee061c0c7800d13f2003c01789fe801f0f44081800d0cc203a2006c045004200fc00980030206003c27c83d1031e31443588a0106820d0c0ec863516ce133400681870cc227dc09c89ff071600ac4fb81030cc2061c00783d109f200fc0098021000627fc68a804f00d62264448802704fa2fec67487c30485009e1e884f900d6040c0c7803f002627dc33082e50042000c2e583a313fe345402781391652298c013402b80960fd418e8b13145200f457a827d005633a2025c38b0b962174563887f04f21bec57a8453007a10d4514403f87a20b9427c8a01090e040c0c78c511ad2198401089f7072a2f4c128803f08f603544ff403f87a213e4081818f18ae335c1e881030cc203a2009c0450206003c27c83d1031e315c0358b6703b218d425d803f030e27dc500842b00421984009872305ca012c4fc878517a201342c282330e0e02f2026c3d102061984074402f805e1bfc026404b93ee003c27c80450e46040c1e8818f06820d0c0c382e50cc200840358c75009e22644ff817504f2298c54b82c6807f27dc03580210206198400783d109f201140c38b671402076431a801309761c8c17283f50f5a12441ae837d06b62fec3e1803313f231d467488910b0900ce5e8832a802712ec39182e510ba117411083f500fe0d7424889ff06fa091c2e5845306b602645fd80a114ba1f0c0e9887104a202da007ca01001e27dc046803301c6024401f8047020619840358c7713ee1e1443a8045186e168402585d900c232245c38c4d137e16cc36f85a909da01fc13080130391018601983371aa61c746b3806b18ee02445f683cb001e011c5ff87491b8231040228c370b4a33c44bd806111ae12546c78dcf144e1b543e28bab01ea03646818d94811b27e468a89fe8097011c01980e3020619843c2808d0346069c463804a811b00cc0818661008e1e1443a82e512ce076431a84a10156194c046862f10160252055c35d019a042a04ac569171500ce0c380328123040c0c38147028609b2030c3cb1b8231dc30f8dd4807f061c081808f006607641a18341037e07145b289fe801f003c19b84d4802706a431783d4801f003c31a81d8801f040c023881b030e27dc1728661004227fc00784f9007e12841b5801313f2214409c85cb004e26fc02686fd11c500fe0c38032804f27e44fb839b030e040c5168091098a009c5fe8254802728043c288750aea37da007ca01007e) (ReplayFast.packedGroup 6 0xe2c039819f0e3a33bc2d08bff186e0ff44bc8c4d16da05c44fa8413001610c42ef808111ae1d245f681951bc207946a98dcf014602ac03f81eb1ace22ec24a8d03016e10bc484823d19da324c6a48d6f002a145c01f8b7f0e6206e2055c5ff10ce179a051c9f7169a07943ba8af5035e38840b788670bcd019e4fc80b90f0a086c1d6800113f215bc3c28361012e197402f800500ce026a021c78514f900de4fb804f0012280406a8037014e028c0404037833a0e1c05589f71402002406a810f032a01f404b8b6d014619745a6870d13fe0c9c01b8d030e3a02ec4fb8d67014e16840008bff186e0ff44bc8c4d02e227d42098c4301aa002432e8d130e922fb400584310bbe28040f284ff012e373c501809d0242060c63b80430e122b9c11d82230d762dfc05e84871b160a542148d17085e357455388450a8602c205dc0bb13fe0d840048a0103620f5c10740bb88f605ea051c0a3140502ae4fb8001146e02e411680d513f20e1c4608785012e0024500865d1382136c512860d000a0e24060835d192a122c0be8125027a323c111404f93ee013c50140a79402035405385e50bc60732053c0d50201025e06a80970202025c50080d50bca178c0db81c6812f049c500801f003633bc00480d503ca13fc0fd8201014e27dc500800901aa07940fd84ff00fa02ec055878915222d34061810902fe135c04b8a44818727dc500800901aa07940fd80bb000202ac3c289f90bbe2dfc3c3877709fe268400f801b19de1d246e78bff14062fbc0c08775014630dc00583fd03f625e462683c113ea104c2188c770282235c0998d671bc22fb401f876d11722db440983ff052a0a3c6c5842f121208f46768c93164e2a9a053c1b10346040c08d8b47014e002450080d5032a37846a9800117fe30dc1fe89791b9e280c3c28a5d16fe06044d683c118ee359c6788a5b02821c7446b8d03092a02dc2178909047a33b46498bab1a920a346b7803f0029029e05389f9001a2fba05dc9f7009e280a055ca01001203540f281fb09fe029c4fc800d17dd029e500800901aa07940fd84ff118215bc00686448127359c147829503cd020661b800104e9002608a805119222804004813f124604e2004c9f7019e04642d0800117fe30dc1fe8979189a02045f683cb1b8e27d42098749001227e42ef8b7f0126340c62187a30862235c0538d1714e2179408a805119222db428b8d970e1e373c4ff865d059602ac217838b193628045a28de102ea33541d08909047a33b46498d491ace35bc07c8c331aa62dd403e81af18ed02c62238028814f27dc06781190b4200045ff8c3707fa25e4626808117da0f2c6e389f508261d2400489f90bbe2dfc0498d03188627fc3908b6d0a2e1aec27a80ab13ee033c08c85a100022ffc61b83fd12f231340408bed0796371c4fa84130e9200244fc85df16fe024c6818c430f4610c446b89ff0e42179408a805119222db428b86bb0162197464d803d071615b41658a0305a205b46e7842f032628a46f083a101b6037458280a70176354c03e82fd04de11ec127820b09e6241205dcb4f1ace35ba053c9f71b9e28046a48c93121a08f4676885119a900264fb80cf0002020432e80d514aa1e142f08bff02321e8c61b83fd12f216846268bed0796371c4fa841308621d2402881150312373c5008a0313fe340c58580a71aa6043c07a82d91ace22fc0e7871d092a0e2c6f08c910ade269c30f800903ee05cc2cd8b6d014208d4066835f116222cc05b803d085e03bc5de80bb16fa36945e781dd12121a8c11e8ced192635246b78d950086145c39b83a5081e04dc60540bb93ee27fc5828073145234a406d80bb018611b410285cb0c361c5a04dc9f71b4a27fc0008a03000a0e245428db9013603f408382f500622ef202fc05f13ed032e3c2865d07de1464337867303862902053c9f70cba014408a8a011922029c01e81c90469029e4fb89ff072e01f432e80d514aa02a2040c0a31405009e6f0801b003e082c6778909004e09ca02fca250471010e32e8043007f1d2461b8c77040e33da00acd031b2900360c48181138100064ff8a0113ee003402f85a1186e005408c8c4d110a00045be89ad079225e4065818b08620ee45018d670e3a029c6818b0b18d2196c162814a801b1c74065800d1ace1f144fb8d6700022df41dc80150232017c61b8a030cb631dc0a089f7002a00044fc80a71a0604645be805f031631342d08c371406310c01f865b18ed00fe4fb80ff14e2322414a8985129223445b6868e801b00345018bab1a920a345018047010100362a9800d000227e400a8051022a373c648803f02e5032e50180a317d9029e50180471a2d023668188dc810327dc0938015023200045be8bed0772017c61b8a030cb631dc0a089f90bc2313402881150b42035468b8c910b36359c6818d6f14e202046a9882103ee198c4a38235028622c4459884f024e2ca400486790cf62e0c3ca811d1286302a040c9f718ee30dc53c8b4f191226144a488d116da1a3a01fc5e1032619946f0855d0119003600a8051022a324401f800113f2178406a800c807f27dc501805f0cba007400d8a2f128a1d2400a8119186e00045be89ad079225e462685a11bc2011c68b865b0146340c5b68c7717da359c3a181d719e2085c34783b70e3a23bc7028a711912))) (q (q (ReplayFast.packedGroup 6 0x77c38e80dd1bc212540128a2701b235bc046804b11262eaa01cc9f7140600144ff838b007100be0238ad0800b0114002402b808e2b42012cd53008e2ffc01f80c2800b00bc63b8c37008e2ffc1fe8a03000a28040ef802b0b4a33c44bd8de1018215bc6a98dcf019600dc0a088d7016230dc002802f140233bc66a89f70146280c0238bff01962df455d84ad00ee359c63b83fd1402044c01585a519e225ec38e88530b4203d46a98dcf0d8237545b688d7092a289c01281fb189a33dc45c815105822eac01482af0d760ffc6078d00806f03d40fd811918ca06ec0818036804b0304463856f0f0a28040c281f3020632ec1ec805d004a17f2015c02b01962df2012c04703b604ac3f883b4800b011400089f7000a020401780c1008e2db4500807d0cba1d241c38a0305ca31d45be8053018e0394047802518ee2ffc02b8bed01520b4c027803f17ca019c0fd82d50b7e03a451d810b00d5013e00089f7005e023c002804700ae30dc1c38a0305ca31d45be8c7703de373c5ff8de5078225ec2d28cf111ae314c0f88d8d140201f445c804f000227dc50182e50696284a027c04f13ee030432e80c701ca1e145008cef19aa0244043837d0d621ce456b8af50382093c51d404f83be013a054c00113ee00bc501838705ca31d45be8047018236345098c37011e015c5ff8c7703de0d3c6f283c112f6169467888d718a601f432e87850932072c09a8249049e1934033809f9172373c50081df1bc202e2033c9f717da03040238b6d0cba1d243c28c7717fe00fc5f2809f172617b467d4057800227dc50182e518a60e1c6c6807d08be26d40f1824b131e171c20e8bf10c4e05840e94005804a00bc500804717fe019c61b85a107fa02a45f682070e922b4405a8a87179a104c06e803f117200bc50080c10f0a035406d800113ee0e1c50180051b1a02a432e8a01004a019c0c4873300ae33bc66a82030d6208a457a80e7177d015e0128a01005e030400285dd00a204ec0fa813900ce30dc0548bed0cba011c05a8dcf18ee2ffc1fe8ad112f616841038749179a2a1c20988d7017a032c3c288c70f7602e40f68de10426015c0de82a1019e2cfa06ec0c11402058c06e40cf844a041429f404f9bc202e2002c9f70cba030403e87850012001457889fe800b27dc500802500ce02a432e80c10f0a002403e804f0bd60012027c65d01821e14004808f0ade013a002c9f701820e1c50182e50f0a28043e48a3b019602f42fe8a25000a181c6698479130102f62b780c0815327dc03e806d13fd023e00080111405019e06780f3030d009600089f7070e280c6c68a010212121c01780c10252040c1ec83d705ca1e140088c531a4e084409a8251157e1da405480250c4e232c04785eb158a07440e5835b03fe138c20082ad0709016e3a681a4805f00044fb80a300ca168461b81810e92373c500804717fe27fc681838b0e420b3c3a180c113fa31d45be8a0303be016c6f0802f1aa637746268bed069a025458580bd016e02c45138bab01ee012c06c8b6d1ad5016e00089f713fe0e2c6bf82cf18a627f40328181048201f4096805b069e019c18e8d98810f27e45008cd5075e23ea023ca03008d00862b7816303b20082007c0a31bc231340438bab0052324c58b823d19da03dc1db800f0e3a03e466e408787960f241dc85a519e21b543e288471af635f407c84e9033227da027c9f7000201f41c383f106aa1874043804e81c727dc02883d902720c2467540dd82aa17740df408993ee022403b8cee811327dc07a8113049603744fb824b01121c8c2fd8cee81bb2da46778913006a383206dc44d0349035608a83ba819b359c15f40cb800227dc50182e50e4631d2061cd031b29030600089f713f237344ff400f99ee003c34c40bb8daa02aa05cc0a313fe340c39086bb012502c636a80ab81460adc16081e6814f077c50040a39b1e000204dc8ef161608642094097917234ba040c9f701c62c6a03fc91301ee2bac44040678a3a27da027c375119236ea021c1f903c9005e4fb848905b2012455886be802327dc008801705d22af201ec9f7033627fa01bc5dd0bb207f200ac5dd0bb20752004c9f704a209043ad4001940206ac4fb80970012280406a8a03002a0d7c2f286690fba15b464d8b4d007a000468989ff021e06540d8838b03ca0f5c27f870d00ee01c458282d900e628a4694835b01b61c5c30d820508720c6c229828905560bd462d8329029d00064fb89f90002002406a86690bca1f7464d80b902b205b410e8785007a2d342b6815f012e28044ff810f07160794077805f09fe026c09280ca802b27dc0048a0101aa013c087819d03ca13fc4ff838b00ce27dc027803701aa0024500819d06c2043c0f280f514060e2c00a824b186a00ec23b849d0e1a01fc0b7886710b100564fb804f01aa002432e8b4d021e0e2c500819d012e01cc0cf835b000a005454285ab0b2900564fb80370012013c06a80a7000219745a6838b00e6067c38e8cef0b422ffc61b83fd12f231345b6817113ea104c00584310bbe020446b87630e922fb46a980a3116222cc68181650012035450081951bc2043c0f28d53014e30dc6e7800117fe359c05b8137085e2544484823d19da324c6a48d6f002a145c0218b7e814727dc01b8009009e035405380010cba2d34500819d021e) (ReplayFast.packedGroup 6 0x7c40088d53189a221432d8bff07fa25e43a48ddd17da0f2c6e089f5082636240708de10e8a031c0728b7d0122025405d401393f22dfc2ef80950daa0b045d585530096036453c8b6d100d004600089f713f60e2c03e83f1006209a2007c00718ee003c07d8cf0801f000c051800113ee00642d0800505b2003c6a9845f18ee001c6268885079a23fc5008053036a0cfc0088d6706961c740ad8de1052e2fb432181411a8a033400980450b42000400c89f700220b6422f805314020a5c32e8bed067e055c1c5807d18ee03d40038c4d018e039401f8c8917fe005c2448b25093e27e45be8355163e308401880e916da2e9c22581330d1e2f4c5c98c110b7e31e435c860d0a7e0882009cd97195e2eac2a98dcf000227dc1c5807d0096324c1458def1be229ac220843f066600541bf83a716d2004c309401593ee00642d080a3000a37bc6f88441087e28bc5f68b7d16da1a3c6448ce11a060132009c249049e1932007c5a10146000c02280010032001463b8007189a22141e688ff1402014c0098bed0e92190c0a086d5056e00545b6801d1ace0b040ad8bab1bc2154c02580d914f200fc5ff80171b9e2df4007401d8b4200640098c77000e313444283cd11fe2fb432181410daa00640518005056e001c63b8bed0c86050450080530582056c5d58de10aa6012c6e780ab1bde37c4535844106660abc6818a70802b000c00c80a3056e001c63b874917da190c0a08a0100a60b040ad8bab1bc2154c02580d914f2355c67b4013800227dc16c8477057a051c1c5806d06e201c45de8062800f19744fb877f0226004c003802513fd001e4fb8013000e0904125805305aa094401086951402044c0fd8af5035a21b42db81d4802700644fb8001000e090463b824b17da0f2c1e486430b4a33c408b805305aa093c12881fb10fa21e40538de1003a280407a81e103e600540b18215002627fc5bf8df10bbe2c1416c801706fe2db46e78d5300de02c200ec9f70efe21f4003824b018e039443c873504a22a8464a84bb0dea1f844a886e303d2076c57a8a00800f27dc00e895101ca031c01586e310f221dc43d887d140203d40fd81f303c2040c00980070efe2a8420b8c09192a12ec37a81e901be076c57a8cb913fd00ae4fb800702261dfc4ff80258336065c0bb8c2f1929001e00e895102261dfc0fd8053018e039434e8025000227dc00e8b0513fe0b64528837f0092280400381e10c4e0f5c58f815d17fa127c2398bf100e2021448884f3022100964fc8d9f0b721c5414886e310d9007601081130efe07ec5cd8aa10976280400e85b710d90086012877f032e00840d486390cda15b401585b703aa2802015c1a90efe065c31c866d0d5a064408981fb00a6031c072886d0e2a21dc2dd803d00d21f941a88a00804300044fb877f032e2c140fd80210342159c3368705005627dc0cd89fe805701a44ff82d914a20dfc500800703c20f5c58f82b312be127c279847300e20442012c9f9118e15bc089877f032e076461780130c7a19b2010c9f7032e044c0fd89ef033627fa00ec1130efe03d40ea856d0d3e04340bb4019808a30da002cd17000727dc015804717fe032c5be83c11402006407a8a030e9200140228c37014237540dd8c7707ae000c06889fe800b011c5ff80cb16fa0f046f48de50e9200ac5e6802d0862235c4fb8a01019600144288025004227dc6268039008a2fb40658b7d000a006c00e8a2f0e92011c5ff8b6d100d009601680191aa600144a28097004900b60238bff01962df46f28749078200ac5e68045014900ae4fb80cb16fa001400d801d145e011c5ff84ac804b028c6e780190e3a359c6a98495144e2804002894505822eac01482af1a061aea00cc9f7000a214400c802500a609841c3807d00a9006600089f7008e2ffc0128a0305ca0e1c63a8b7d078237a46f28045186e169400c834d08622fb403e800518a636343aa80b500aa019c46b8249049e193404f4019800227dc50182e508be006450182e5090e063200cc045000227dc5018005008e01040178387059a01f402a802d015e03ac6c68c7717fe00ac6208749040e2f346788de908622fb400d801d145e032c5be8b6d12b2235c00c8be5049e03b404f402f93ee028c0028a03059a31dc0238bff005631043a48041040e2f346788de908622fb400d801d145e032c5be885116da256446b802500a6069c1af8d67128a00646e78a011aa6011438e815b186e12546f085a1144e1b5405882c112262eac10d802903aa0abc62683fe804b0094017800313ee00940d38a01019600144288019006a244c10d804f0bba016a027c9f714060904172800510a2007400d85af0e462f442a4805f13fd00d6500802f02ce37846e7802500ca16840238bff186e0ff40d3818f12f2032c5be83c1189a27d4209813119fe354c36a800b0862235c055400393ee280c2438a0101ea069c12082e5000a000c01a81451bce30841fb84bb12420a02017c9f7004a0014120838700fa0152012c9f7000a21443c2812f000227dc0028c77005e011c5ff8c41186e1694678897b1402280c0128113031e050446b801b003a28bc0658b7d095a1d2467b83871b1a01f400c80550492093c04f80ed165e27fa012c039014631dc017804717fe310461b85a519e225ec5f680b511ae354c6e78a011ace)) (q (ReplayFast.packedGroup 6 0x313401e8de117fe002c02a8c5f007e36243a48bed1b9e2db40158035001a000c6cb400d8e1e00ec12982c1006d000600480071b9e00640208de1000201244ff804704160072000c01b001e001c3c2802100620f64006800903f22ffc0058055003225e43a480291b1201046f080011b9e27fc681801d00a21c74463801f17de359c27f8ce3002e298401d85a309ea028c013401b801e2ffc02a801912f21e140048007047e31dc0178ad101aa0184019835f003500be00c800f17fe01544bc8009047e31dc678800b000e373c4ff8d03009a01a4017807913ed008e0078bff00aa25e4004823f18ee33c403480528037002411f8c7719e200540078bff0016373c4ff8d0305b200b40178075003627dc0228058803702cc4fb4019800e07ec08c804314010006004800f1b9e27fc6818011000a016c6f0806917da006400e825f0002006c011811b01921232000c00111a9006600c80b480d3003c004823f18ee2b44030401d803a2802015c02b1401004e0098a0080cf02245004065980627da031c001000603c2030c0190281017e022834c807300e4122400b8032002a02ec019022d00160028a7080b7077c5004057803233da02ac01907f9014e0028d4480a30014634404f9bce27da026cdcb13ed012e01c83f6809300e40bc40478072061a01fc0190b4900ee0518a26806f028c5d54033827e2802018c129140100b601d89f68043040c50040178072034a00ac24b13ed00461c589f6801327fc00c85a11402003c5be8c5f13f215bc01b8c4d13ea00243de80251bba31da004c5a100320014500800f17fe0ff45be8c5f0b4a27e42b78037189a27d420980091a0631a446381130f760cac0058d8903be37846e78a7100420072004c5a1003227dc500800f17fe002c1fe8b7d18be16944fc856f006e31344fa84131b12077c6f088c707161e146e7802d00a20f642fe85d5002231dc0a08031002e168400c8039140227dc022800f0226001c4fc87850ade00b402883d90bfa231c65d80110716002401b8bff07fa2df462f85a5189a27d4209800b1b12175463b8141006200ec0778015031230d409c835f00fa185c107821f01c60d6a00bcd53002d00c65008045000a351400781df1bc22ffc6e7803f003a338401040118b420064500804513ee27e40078bff07fa2df462f85a50ade00dc62689f50826002c6e7809d1bba004404a8d03005d00b601c8a0103be37844fc88c70ade00dc0898785000e373c0c381e5020613fc02e83d9089a0604322801c801f28040ef89f70002196c0238d0313fe0b646e7800f08be0c54016400f93ee00e44ff811300622ef4024800f000e0052007c0190b4227dc0028a0116fa27e432d8c77008e03ec6788d0318d227fc16c838b0226378462688851b12373c3dd89f3006600945388021001d011e500803107ae0782018ca01000e00c40b580128043280405181df1bc20e5400d801f19ea0082018c9f7000227fc16c80310912115c0a68149157900c64fb89ff05b2326432d8d031b9e00b600c85a118ee03ec6788c4d110a00bc0168140805f28040ef8de10e3a36246a9802f16f600c2020c1df140100f650081de807303d45004029808a00645f683cb0792371c2d28bff0052029201ac9f7008a27e45bf85df100d00c66c480ba805b2fb4321402997da187a010ccef01250076501800f803a340c0078d03003a0082012c5a1003227dc6268bed077227d40a08cff18ee196c098400f803216840228005014627dc5f68b7f001e31a4626888507960f244bc8d89077227e4582871d0716355c0ba802b014229c40178093065a0cc44c28a43017e067c1b289828043168400289f700321d0c5f683cb079225e438e8c4d0042196c04e8dc713ea104c04d801104ea00ba010c019000a001c01088c70f0a2fb41e583c912f2313463b864301aa33c408b814101b631a4538818900a200b401280290f560f62014c0030032028c002802118ee0f2c1e48643022e1e145b680d501b61c746b38e05144e01445388c69118e15bc07a8b7d004a17741ec813f0f7607243e781ed00521e142b78d2d129233d43ef827b0cd900a614a8093175601fc0268028805f000c00280a31aa6359c7028a71144e02dc0588bab14d600a419982ae805b028c02289f7160a00ac0588d5301262614521847b01062da403d835700c100ae4fb838b02ea19746778cd500ee035c3588a29015a24a2012c9f7000a00640518c7707960f24321811714e231a432e8785071600243ad83d30eda017c1d789850125008608f87d4803b27dc16c838b049611dc01d8dcb068e0be200bc0b10586244a00ac3d7177a0d7c045401383f604640f2400f8b4227dc00c89ad07920ee42d28cf1082631dc3a4865b17b22a1a003c9ff003216844fb80a3000601145008007189a221400787490cb6377404e8bff17da359c1fe80e107961c744bc8de11b8227d42098d890022354c24a80131b9e00544fb8001000e2804007865b05b20e2c0f880e11bc202740088dcf002e06d40c0878306fe0e9c06480c502a62e640ff82050c3611842808bbc802f27dc00c85a1008a354c626888517fe0ff44bc87491bba2fb41e58dc113ea104c6c487450eaa1d4c120838b018e039412c8677014202c4048807319a9005600c85a1008a27dc00787551402001c04e82d90716) (ReplayFast.packedGroup 2 0x50189ff001e00f46f0874900022dfc62f8bff00aa0024001823f18ee01740278015000e373c0088169005a1c7400980650046018401c82b10132019c025805710fa168c031400380022dfc0078007001207e400980251a0600144ff805f00a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40000a090000800a00010000000040000900840000000a0000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40000a090000800a00010000000040000900840000000a0000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40000a090000800a00010000000040000900840000000a0000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 53, 55, 86, 91, 100, 103, 122, 156, 173, 175, 187, 204, 207, 213, 215, 234] 0x40000a090000800a00010000000040000900840000000a0000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
