import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1358ba)) (leaf 0x3705e0a013a2684601c)) (.fork (leaf 0x3303605c0a013425044) (leaf 0x3d0760e81ca388620a4))) (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xe21bc3582f) (leaf 0x1622bc568ab)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x146685508)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0xba16c2a81d) (leaf 0x1ee35c5b877))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1b235469895)) (.fork (leaf 0x13623445883) (leaf 0x12781e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x12fe5827a)) (leaf 0x16e2bc548a7)) (.fork (leaf 0x1aa1642a815) (leaf 0x1e23bc758cf))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1b633c658c3)) (.fork (leaf 0xf21d432855) (leaf 0xc658523e)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x165ec4298)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0x1ca19422825) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1c23746d89d)) (.fork (leaf 0x1aa2d44c895) (leaf 0xfc5f13e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x139842)) (leaf 0x1822844f89d)) (.fork (leaf 0x1a21842884d) (leaf 0x1de3b4758cb))) (.fork (.fork (leaf 0x102131) (leaf 0x1ce35c648c7)) (.fork (leaf 0xea1cc29833) (leaf 0xb5d64234)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1488e0)) (leaf 0x16a2cc51833)) (.fork (leaf 0x1021842f851) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0xed5d3254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x13b66f280)) (leaf 0x1d62ec558a3)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1f23d4798d5))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1ec3985b) (leaf 0xd55a3246)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1538f6)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1d21e434865) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1d639c728e3)) (.fork (leaf 0x17627c4e89b) (leaf 0x1328b4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 28 1 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(prev h 42 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 36 4 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 6 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 51 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨(up h 40 [38, 48, 104] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 39 6 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(pinD h 58 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x11862926c)) (leaf 0x13e25c4781f)) (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x3d8770e81ce388630a6))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x19a324628c3)) (.fork (leaf 0x10616f) (leaf 0x1ea3cc6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x14ce92522)) (leaf 0x1622bc48831)) (.fork (leaf 0xc217c2b84f) (leaf 0x2023fc6f8bf))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1b235c63857)) (.fork (leaf 0x19a2744680d) (leaf 0xe6dc6250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x13666527e)) (leaf 0x15e2b4558a3)) (.fork (leaf 0xee1642b817) (leaf 0x2023c4768e9))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x19e32c6388f)) (.fork (leaf 0xfe1dc33857) (leaf 0xcdd94242)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1706d929e)) (leaf 0x1722dc54839)) (.fork (leaf 0x1ce19c31827) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x110197) (leaf 0x1025fd3f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x13b8c6)) (leaf 0x1c62cc51883)) (.fork (leaf 0xb615c29813) (leaf 0x1e23b4758e5))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1a232462889)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11d88a)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x15e6b5568)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xd619c31823) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x16625449883) (leaf 0xf4de2258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x14167b4f4)) (leaf 0x1da2f45682d)) (.fork (leaf 0x1b617c2e85b) (leaf 0x1ea3545a875))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1ae35469853)) (.fork (leaf 0x2022043f861) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x15787e)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xe21b43584d) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1b62ec4d893) (leaf 0x10d613424)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 29 6 (by decide))⟩,(up h 79 [75, 71, 15] (by decide))⟩,⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(prev h 44 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(inc h 38 3 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 54 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 23 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(prev h 49 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(prev h 41 4 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x11562326a)) (leaf 0x1be2844f88f)) (.fork (leaf 0xde1442780f) (leaf 0x1ce38c53867))) (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x19631461883)) (.fork (leaf 0xde1ac2782f) (leaf 0x1de39c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x14968b514)) (leaf 0x1e22c4578ad)) (.fork (leaf 0x1ba1742a84d) (leaf 0x2023e4748b9))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x15a2444688b) (leaf 0xe3dc037e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x133e6027c)) (leaf 0x1622a453889)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1fe3bc738cf))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1d636c6584b)) (.fork (leaf 0xf21dc2b837) (leaf 0xc9d8c240)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x14e8ec)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xee1bc34867) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xff5f73ec)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x13a8c4)) (leaf 0x14227448821)) (.fork (leaf 0x1a615c2a853) (leaf 0x1d632c5586b))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x10d1c7)) (.fork (leaf 0xf61cc31853) (leaf 0xb9d6c236)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x15a6ad292)) (leaf 0x1e62ec59893)) (.fork (leaf 0xce19431823) (leaf 0x19222424809))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1f23646a899)) (.fork (leaf 0x14224446889) (leaf 0xf0dda256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x13de744e6)) (leaf 0x1622b44682d)) (.fork (leaf 0x1b21842c857) (leaf 0x1ea3cc5a875))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1e234467891)) (.fork (leaf 0x1021f42e83d) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1558fa)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1d61ec3786b) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b62744d81b) (leaf 0x10ae0e264)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 28 7 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨(up h 39 [40, 55, 7] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(prev h 43 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 37 5 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 2 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(inc h 48 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(prev h 40 4 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x11c63126e)) (leaf 0x3785f0a013e2584701e)) (.fork (leaf 0xa213c26811) (leaf 0x1e23a473869))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x1021c434831) (leaf 0xb1d5c2b6)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x150e9a28c)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xbe15c2781f) (leaf 0x5b036))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1be35c63857)) (.fork (leaf 0x19e27c4888f) (leaf 0xe95cb252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1386694d0)) (leaf 0x1d62b45588b)) (.fork (leaf 0x1ae1dc2b847) (leaf 0x1ee3cc71873))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1de37c6784f)) (.fork (leaf 0x1021e434839) (leaf 0xd1d9c244)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x176ee65ca)) (leaf 0x17e2f45d83b)) (.fork (leaf 0xd219c32849) (leaf 0xea1942a845))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1101df)) (.fork (leaf 0x1722644a889) (leaf 0x1318b2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x12be50278)) (leaf 0x16a2b4548a5)) (.fork (leaf 0x1aa1d42a853) (leaf 0x1da3ac668ad))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1b633c668cb)) (.fork (leaf 0xf21d439835) (leaf 0xc2d7e23c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1626bd296)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xda19431825) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x13a2644a893) (leaf 0xf8dea25a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x144681286)) (leaf 0x17e2bc558a7)) (.fork (leaf 0x1b61ec2d853) (leaf 0x1ee3cc738b7))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x18628c41803) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2b9)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe21b43282d) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1d239462865)) (.fork (leaf 0x1ba2844e81d) (leaf 0x110619268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(inc h 30 7 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨(up h 40 [39, 38, 8] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(inc h 45 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(prev h 38 7 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(prev h 56 6 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 35 3 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 50 7 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 42 3 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(start h 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x11462126a)) (leaf 0x3705e0a013a2684a08c)) (.fork (leaf 0xde14427847) (leaf 0x1de3a4738c7))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x2023045f8a1)) (.fork (leaf 0xde1ac3384f) (leaf 0x17e2ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x148689510)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0xc21742a81d) (leaf 0x2023e47b8e9))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ba35462895)) (.fork (leaf 0x19623c45883) (leaf 0xe2dbe37a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x13e8cc)) (leaf 0x1ce2bc538a3)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1de3ac738af))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1d633c6588b)) (.fork (leaf 0xea1942a835) (leaf 0xc7d8830e)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x168eca29a)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x390360680ca18822024) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x16e2644b893) (leaf 0xfe5f525e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x12263d272)) (leaf 0x1c22844e899)) (.fork (leaf 0xb615c2a853) (leaf 0x1de3ac718cb))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1e61ec3b873) (leaf 0xb7d68236)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x157ea8290)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1c23646a899)) (.fork (leaf 0x12223c46889) (leaf 0xeedd63aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x141852)) (leaf 0x1622b45288d)) (.fork (leaf 0xb215c2a819) (leaf 0x1fa3d4798b5))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1c2344678c9)) (.fork (leaf 0xf61cc3583b) (leaf 0x124818)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1548f8)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1d61b435863) (leaf 0x20238440861))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1b62744d893) (leaf 0x109e0c264)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 28 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨(up h 39 [40, 35, 55] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(prev h 43 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 52 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 32 5 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 47 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x11a62d26e)) (leaf 0x1be2fc4f88f)) (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1d239c728a9))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1aa334648c5)) (.fork (leaf 0x1021c43786d) (leaf 0x1de3ac738e3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1468dc)) (leaf 0x1622b448831)) (.fork (leaf 0xbe16c2b81f) (leaf 0x85))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ae34c63857)) (.fork (leaf 0x11518d) (leaf 0xe7dc8250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1376674cc)) (leaf 0x1762b4558a3)) (.fork (leaf 0xee17c2b817) (leaf 0x2023c4688b1))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x19e32c4784f)) (.fork (leaf 0x1021e43b875) (leaf 0x122814)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1736df2a0)) (leaf 0x1822e45a839)) (.fork (leaf 0x1ce19c23827) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1be35c6789f)) (.fork (leaf 0x1422644b889) (leaf 0x1035ff3fc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x129e4c276)) (leaf 0x1ca2a4528a3)) (.fork (leaf 0xe616c29843) (leaf 0x1da3ac728cd))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1d234464889)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xc0d7a2f2)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x160eba296)) (leaf 0x17a2d44a835)) (.fork (leaf 0xe61ac31823) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1b634c6589b)) (.fork (leaf 0x16626c49883) (leaf 0x12d8aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x14267d4f8)) (leaf 0x1622bc5582f)) (.fork (leaf 0x1b61742d81b) (leaf 0x1f23dc738b7))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1b635469853)) (.fork (leaf 0x14622c41803) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x18ff1862e)) (leaf 0x1822fc5b8af)) (.fork (leaf 0xfa1b43584d) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1da3a4728c5)) (.fork (leaf 0x17a2744d81d) (leaf 0x10e615428)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 30 3 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 15 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(prev h 38 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨(up h 43 [47, 59, 11] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 55 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 34 6 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 50 4 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(prev h 41 6 (by decide))⟩,(up h 87 [88, 85, 23] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(prev h 63 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x116e2626c)) (leaf 0x1be2844f81f)) (.fork (leaf 0xde13c2380f) (leaf 0x3d8740e71c431853066))) (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1a631c61883)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1da3ac668cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x14be9028a)) (leaf 0x1622bc54831)) (.fork (leaf 0x10915d) (leaf 0x2023f47a8bd))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1b235c698c7)) (.fork (leaf 0x15a2744888d) (leaf 0x1288a0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x134e6227c)) (leaf 0x1722c454889)) (.fork (leaf 0xb215c29817) (leaf 0x1de39c5786f))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1da3346284d)) (.fork (leaf 0xee1cc33857) (leaf 0xcbd9031e)))) (.fork (.fork (.fork (.fork (leaf 0x107127) (leaf 0x14f86e)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1ce1a433827) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x130830)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x125e44274)) (leaf 0x16629451883)) (.fork (leaf 0xe615429843) (leaf 0x3b8760eb1c43285506a))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x19231c62889)) (.fork (leaf 0x1e61ec39833) (leaf 0xbcd722e2)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x15d6b3294)) (leaf 0x17a2d459835)) (.fork (leaf 0xe619431843) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1101d9)) (.fork (leaf 0x1a228448889) (leaf 0x12c828))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x142854)) (leaf 0x1da2b45288d)) (.fork (leaf 0x1b21e42c857) (leaf 0x1fa3d4728d5))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021fc3783f) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x15687c)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1d61ac3182b) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1d639c71863)) (.fork (leaf 0x1b627c4d88b) (leaf 0x10c611266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 29 3 (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩,⟨(up h 39 [35, 55, 7] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(inc h 44 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(up h 126 [128, 122, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 37 7 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 7 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 3 (by decide)),(pinD h 54 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 33 5 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(inc h 49 4 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x11e635270)) (leaf 0x2f85009f1342584701e)) (.fork (leaf 0xc214426849) (leaf 0x1d239c64869))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1181c5)) (.fork (leaf 0xf61d439863) (leaf 0x11a804)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x15369f28e)) (leaf 0x1762d459893)) (.fork (leaf 0xfe17c2781f) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee35c4b857)) (.fork (leaf 0x19e2bc4788b) (leaf 0xeb5cf252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x13a66d280)) (leaf 0x1d62ec578ab)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1e638c59873))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfa1ec3985b) (leaf 0x123816)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1528f4)) (leaf 0x17e2ec5583b)) (.fork (leaf 0xe21a432829) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023846f8d9)) (.fork (leaf 0x1b22e44c889) (leaf 0x106605262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x12de54278)) (leaf 0x1171a5)) (.fork (leaf 0x1aa1742c855) (leaf 0x10f1ed))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1d6334658c3)) (.fork (leaf 0xea1cc32855) (leaf 0xc4581300)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x164ec2298)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x1ca19431825) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1aa2744a893) (leaf 0xfb5ef25c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x145683504)) (leaf 0x15e29c4782f)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1e635c69893)) (.fork (leaf 0x15226444809) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x63e)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1da1b43284d) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1da394628a5)) (.fork (leaf 0x17a2744681d) (leaf 0x11161b268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 31 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨(up h 40 [38, 36, 48] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 46 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 39 4 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 35 7 (by decide))⟩,(bitC h 17 1 5 (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(bitC h 53 1 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 51 5 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(prev h 42 5 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(finish h)⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x113e2026a)) (leaf 0x3705009d1342504601c)) (.fork (leaf 0xde1442784b) (leaf 0x1d239c718a7))) (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xe21bc2782f) (leaf 0x1de3ac578ab)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1448d8)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xba16c2681d) (leaf 0x112a23))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x19623445883) (leaf 0xe25bd24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x130e5a27a)) (leaf 0x1ce2dc548a7)) (.fork (leaf 0xea15422815) (leaf 0x1fe3bc758e7))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1d636c678cb)) (.fork (leaf 0xfa1d432855) (leaf 0xc758723e)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x14d86a)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1aa2744a815) (leaf 0xfcdf23e2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x12163b272)) (leaf 0x14227c4e821)) (.fork (leaf 0x1a21c42884d) (leaf 0x1da3ac658ab))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ce33c638c3)) (.fork (leaf 0xf61dc39863) (leaf 0xb6d66234)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x156ea6290)) (leaf 0x1762dc598a3)) (.fork (leaf 0x1021842e851) (leaf 0x12620c09803))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1b235c6a859)) (.fork (leaf 0x11318f) (leaf 0xee5d5254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x13be70280)) (leaf 0x17a2b45582d)) (.fork (leaf 0xb215c2a849) (leaf 0x1fa3d4798e5))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1a233c66891)) (.fork (leaf 0xfe1ec3583b) (leaf 0xd5da4346)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x17e6f52a6)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1d21a432829) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1ce394718c3)) (.fork (leaf 0x13e2744d81b) (leaf 0x10960b264)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 28 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨(up h 39 [40, 37, 55] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(conC h 8 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 36 6 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨(up h 42 [34, 58, 10] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(pinD h 52 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 32 3 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨(up h 40 [38, 56, 104] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 1 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 47 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 17 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 39 7 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 58 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x13783e)) (leaf 0x17e27c4b81f)) (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1f23a4738e5))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1aa334628c3)) (.fork (leaf 0x10a16f) (leaf 0x1d239c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x14d693524)) (leaf 0x1822c4568a9)) (.fork (leaf 0xbe16c2b84f) (leaf 0x2023fc7c881))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1b235c4b857)) (.fork (leaf 0x10f18d) (leaf 0xe75c7250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x136e664ca)) (leaf 0x15e2b45588b)) (.fork (leaf 0xbe15c29817) (leaf 0x2023c4768b1))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1be33c6588f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xced96242)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1508f0)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1ce1bc33827) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x117197) (leaf 0x102dfe3fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x128e4a276)) (leaf 0x15a2a4528a3)) (.fork (leaf 0xe615c29813) (leaf 0x1e23b4758ad))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1d232462889)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xbfd782ee)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x15eeb656a)) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0xe619c31823) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1be36c6985b)) (.fork (leaf 0x16625c49883) (leaf 0xf5de4258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x141e7c4f6)) (leaf 0x1622bc558a7)) (.fork (leaf 0x1b61742d84b) (leaf 0x1f23dc798b7))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x20220438861) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x18bf102ae)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xda1ac3284d) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1da39471865)) (.fork (leaf 0x1422744d895) (leaf 0x10de14426)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(prev h 44 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 15 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(prev h 38 4 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(prev h 23 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 34 4 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 4 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(prev h 49 7 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(prev h 41 5 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(inc h 62 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x13683c)) (leaf 0x1be2fc5089f)) (.fork (leaf 0x19e17c2784b) (leaf 0x3d8770e71c431853066))) (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1c631461883)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1a233c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x149e8c516)) (leaf 0x1822c4578a9)) (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x10ea1b))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19a2744688b) (leaf 0xe45c1380))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x13466127c)) (leaf 0x1622a452889)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1de39c678af))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1da344668c5)) (.fork (leaf 0xfe1dc39857) (leaf 0xcad8e240)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x16c6d129c)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1ce1dc34867) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1ae27c4b893) (leaf 0xffdf83ee)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x125643274)) (leaf 0x1c22844e821)) (.fork (leaf 0xe616c2a853) (leaf 0x3e8760eb1c43285506a))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1111c7)) (.fork (leaf 0xf61cc29833) (leaf 0xbbd702de)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x15b6af292)) (leaf 0x17a2d4598a5)) (.fork (leaf 0xd619431843) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1b23544c859)) (.fork (leaf 0x1a224446889) (leaf 0xf1ddc256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x13ee76282)) (leaf 0x1da2f4568a5)) (.fork (leaf 0x1b21642b849) (leaf 0x1f23d4728b5))) (.fork (.fork (leaf 0x102139) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x1021fc3d86f) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1857032aa)) (leaf 0x1822f45689d)) (.fork (leaf 0x1d61bc3582b) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1d639c718c3)) (.fork (leaf 0x1b627c4d893) (leaf 0x133836)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨(up h 39 [37, 47, 103] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(prev h 43 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 14 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 37 6 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(inc h 53 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 33 4 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 48 7 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 40 6 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 60 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1388c0)) (leaf 0x3785f0a013e2684b01e)) (.fork (leaf 0x1a214427849) (leaf 0x1f23a4738a9))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1111c5)) (.fork (leaf 0xf61dc3a873) (leaf 0xb2d5e2ba)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1478de)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xfe17c2b81f) (leaf 0x6a054))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1be35c4b857)) (.fork (leaf 0x15e27c4788b) (leaf 0xea5cd252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1408d0)) (leaf 0x1d62bc558a3)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1ee3cc59873))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xd259d338)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1776e75cc)) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1d21a433865) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1181df)) (.fork (leaf 0x1722844c889) (leaf 0x105e04262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x12ce52278)) (leaf 0x1ca2d4568a5)) (.fork (leaf 0xea1742c855) (leaf 0x3d83f0780ed1c83305606c))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x19e3346588b)) (.fork (leaf 0xfa1d439855) (leaf 0xc357f2fc)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x14c868)) (leaf 0x1ee2e45b897)) (.fork (leaf 0xca18c22825) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1aa2644a893) (leaf 0x12e8ac))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x144e82502)) (leaf 0x15e2ac4782f)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1fe3dc738d7))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1b635c69853)) (.fork (leaf 0x15224444809) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2bd)) (leaf 0x17e2ec5789f)) (.fork (leaf 0xfa1b43284d) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x17a2744a81d) (leaf 0x110e1a268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨(up h 40 [39, 36, 104] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(prev h 56 7 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 35 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(prev h 42 4 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(start h 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x114e2226a)) (leaf 0x14227c4b88f)) (.fork (leaf 0xde17c2884f) (leaf 0x1d239c638a7))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1ba354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x148e8a512)) (leaf 0x1822c4578ad)) (.fork (leaf 0xfa1742a84d) (leaf 0x2023e47a8e9))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1962ac45883) (leaf 0xe35bf37c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x13365f27c)) (leaf 0x1ce2dc578a7)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1fe3bc758af))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1d636c658c3)) (.fork (leaf 0xf21dc39857) (leaf 0x120810)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1696cb594)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3746d89d)) (.fork (leaf 0x16e27c4c897) (leaf 0xfedf63ea)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x12363f272)) (leaf 0x1822844e891)) (.fork (leaf 0xe615c2a853) (leaf 0x1de3ac5586b))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1ce33c63847)) (.fork (leaf 0x1e61dc39863) (leaf 0xb8d6a236)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1498e2)) (leaf 0x1e62dc59893)) (.fork (leaf 0xe619c32863) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1f23646a8c9)) (.fork (leaf 0x16224447889) (leaf 0x12b8a6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x13d673282)) (leaf 0x17a2c45682d)) (.fork (leaf 0xc21642b849) (leaf 0x1ea3cc728b5))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1a233c64851)) (.fork (leaf 0xf61ac2d83b) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x181efc2a8)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1d61b43584b) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1d6394718a3)) (.fork (leaf 0x1b62744d88b) (leaf 0x10a60d264)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 28 6 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨(up h 39 [40, 47, 55] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(prev h 43 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 37 4 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(prev h 52 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 32 7 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 2 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 40 3 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 59 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x11b62f26e)) (leaf 0x1be2fc4f81f)) (.fork (leaf 0xc21442784d) (leaf 0x1e23a4738c9))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1ca354648c5)) (.fork (leaf 0x1021c437851) (leaf 0xb0d5a2b2)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x14fe9828c)) (leaf 0x1161b1)) (.fork (leaf 0xbe16c2781f) (leaf 0x87))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ae34c4b857)) (.fork (leaf 0x19e2444788b) (leaf 0x129822))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x137e684ce)) (leaf 0x1762b45588b)) (.fork (leaf 0x1ae17c2b817) (leaf 0x1ee3d479873))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1be33c6384f)) (.fork (leaf 0x1021e43a859) (leaf 0xd0d9a244)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1518f2)) (leaf 0x1722d44c839)) (.fork (leaf 0xe21a433865) (leaf 0xba15426845))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1b22644b889) (leaf 0x103e003fe)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x13c848)) (leaf 0x1ca2b4528a3)) (.fork (leaf 0x1a61cc2d853) (leaf 0x1fa3b4758cd))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11e80c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x161ebc296)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xd219431825) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1a62cc49883) (leaf 0xf7de825a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x142e7e4fa)) (leaf 0x1de2c4578a7)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x1fe3dc798b7))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1e635469893)) (.fork (leaf 0x14624c41803) (leaf 0x12681c)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2b5)) (leaf 0x1822fc5789f)) (.fork (leaf 0xda1ac2682d) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1da3a472865)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1348b8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 30 5 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨(up h 40 [39, 38, 48] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(inc h 45 5 (by decide))⟩,(bitC h 23 1 4 (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(prev h 38 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨(up h 41 [45, 57, 105] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 50 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(prev h 41 7 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(start h 2 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x11762744c)) (leaf 0x1be27c4d897)) (.fork (leaf 0x3383705e09e1282300e) (leaf 0x3d8770e81ce38853066))) (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1c634c61883)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x1de3ac678cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x14c691520)) (leaf 0x1822c457831)) (.fork (leaf 0xc217c2d84f) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1be3646b897)) (.fork (leaf 0x19a2b44e88d) (leaf 0xe65c5250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x13f84e)) (leaf 0x1d22e454889)) (.fork (leaf 0xee1642b847) (leaf 0x114a27))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1da3344684d)) (.fork (leaf 0xee1cc2b837) (leaf 0x121892)))) (.fork (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x16f6d729e)) (leaf 0x1822e45b839)) (.fork (leaf 0x1ce1dc33863) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x101dfc260)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x126e46274)) (leaf 0x16629c51883)) (.fork (leaf 0xb615c29843) (leaf 0x3e8770ec1d63886506a))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1b232463889)) (.fork (leaf 0x1e61cc31833) (leaf 0xbdd742e6)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x15deb4566)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0xe61ac33863) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ba36c698cb)) (.fork (leaf 0x340580a012223846010) (leaf 0xf3de0258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x140e7a284)) (leaf 0x1da2b45282d)) (.fork (leaf 0xc21642a849) (leaf 0x1fa3d46a8b5))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x2022043f87d) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1887092ac)) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1e639c718a3)) (.fork (leaf 0x17627c4d81b) (leaf 0x10ce12422)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 29 4 (by decide))⟩,(up h 79 [77, 75, 111] (by decide))⟩,⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(prev h 44 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(conC h 9 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 5 (by decide)),(inc h 54 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 33 7 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(prev h 49 5 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 41 3 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(inc h 61 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x11f637270)) (leaf 0x14227c4e899)) (.fork (leaf 0x1a214426849) (leaf 0x3d03e0780e91c832054068))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1e61ec3a873) (leaf 0xb4d62234)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1546a128e)) (leaf 0x1762d459833)) (.fork (leaf 0x10aa13) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1c23646b8d5)) (.fork (leaf 0x15e27c4780f) (leaf 0x12a8a4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x13ae6e280)) (leaf 0x1d62bc5588b)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x3e87b0f41e6388690b2))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfa1ec3585b) (leaf 0xd45a1246)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x17aeee2a4)) (leaf 0x1762cc5583b)) (.fork (leaf 0xf21a432849) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023846c8a1)) (.fork (leaf 0x13e2744d893) (leaf 0x107607262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x13d8ca)) (leaf 0x16e2a4538a3)) (.fork (leaf 0xb215422815) (leaf 0x1181ed))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1b63346588b)) (.fork (leaf 0x1ea1d439865) (leaf 0x11f80e)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1656c3298)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1ca1d432845) (leaf 0x1422741081d))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1c23746d8d5)) (.fork (leaf 0x16a2744c895) (leaf 0xfbdf025c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x145e84506)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0xc21742d84d) (leaf 0x1ee39c6b877))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1e636c69893)) (.fork (leaf 0x1922a444809) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1da1b42682d) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1da39452865)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x111e1c268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 31 6 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨(up h 40 [38, 36, 104] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(inc h 46 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(conC h 4 (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 39 5 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 57 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(bitC h 53 1 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 6 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 51 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(prev h 42 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x11361f26a)) (leaf 0x3705e0a013a2684a01c)) (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1d239c718c7))) (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xe21bc3384f) (leaf 0x1da3ac568ab)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x144858)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0xfa1742d84d) (leaf 0x3ec3f87c0f71e43585b076))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ea35469895)) (.fork (leaf 0x15623445883) (leaf 0x12789e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x13065927a)) (leaf 0x1ce2bc548a7)) (.fork (leaf 0x1aa1742a815) (leaf 0x1e23bc758af))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1d633c658c3)) (.fork (leaf 0xf21d432835) (leaf 0xc6d8623e)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x165ec4586)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xda19416825))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1aa2d44e895) (leaf 0xfcdf225c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1398c2)) (leaf 0x1c22844f89d)) (.fork (leaf 0xe214426811) (leaf 0x1da3ac718cb))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1e61d439853) (leaf 0xb6565234)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1566a5290)) (leaf 0x1e62d459893)) (.fork (leaf 0x1021842e859) (leaf 0x11620c05803))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1b235c6a899)) (.fork (leaf 0x11218f) (leaf 0xeddd4254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x13b66f4dc)) (leaf 0x1d62ec5588b)) (.fork (leaf 0xc21642b855) (leaf 0x1f23d4798b5))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1a233c668c9)) (.fork (leaf 0xfe1ec3983b) (leaf 0xd5da4246)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x17def42a6)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1d21a432849) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1e639c728e3)) (.fork (leaf 0x1b627c4e89b) (leaf 0x108e0a264)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 28 3 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(low h 123 [124, 121, 127, 107, 91, 59] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 36 5 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 6 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(prev h 51 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨(up h 40 [38, 56, 8] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 1 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 47 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 17 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(prev h 39 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 58 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x118e2a26c)) (leaf 0x1be2fc4f897)) (.fork (leaf 0x3383705009e1282300e) (leaf 0x1e23a4738e5))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1aa324628c3)) (.fork (leaf 0x108a0f) (leaf 0x1be36c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x14d69328a)) (leaf 0x1e22c457831)) (.fork (leaf 0xc217c2b81f) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ee3646b857)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0xe6dc638a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x136e6627e)) (leaf 0x1762bc568ab)) (.fork (leaf 0x1ae1642b817) (leaf 0x2023c4768d1))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x19e32c6384f)) (.fork (leaf 0xee19c2b837) (leaf 0xce595242)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x150870)) (leaf 0x1f22e45b899)) (.fork (leaf 0x1ce1dc37867) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1be36c6789f)) (.fork (leaf 0x114197) (leaf 0x102dfe260)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x128649276)) (leaf 0x388590aa14c29051822)) (.fork (leaf 0xe615c29843) (leaf 0x1e23b4758cd))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1b232462889)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xbf57723a)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x15eeb6294)) (leaf 0x1722d452835)) (.fork (leaf 0xe619c31843) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1be36c698cb)) (.fork (leaf 0x13625c49883) (leaf 0xf55e3258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x141e7c284)) (leaf 0x1da2b44682d)) (.fork (leaf 0xf61742d853) (leaf 0x1f23dc798e7))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1b6354698c3)) (.fork (leaf 0x2022043f841) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1578fe)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xe21b43582d) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x10de14266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 29 7 (by decide))⟩,(up h 79 [75, 95, 111] (by decide))⟩,⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(conC h 3 (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 44 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 38 4 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 23 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(inc h 34 3 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(inc h 49 7 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 41 5 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x115623444)) (leaf 0x14227c4781f)) (.fork (leaf 0x19e13c25847) (leaf 0x1ee39c53867))) (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1a631461883)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1ee39c6b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x149e8c288)) (leaf 0x1622bc56831)) (.fork (leaf 0xfa1742681d) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x15a2744688b) (leaf 0xe45c124e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x133e604be)) (leaf 0x1d22a453889)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1fe3bc738af))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x19a32c4684d)) (.fork (leaf 0xfe1dc39867) (leaf 0xca58d240)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x16bed029c)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1ce1bc34867) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x16e27c4b893) (leaf 0xffdf825e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x124e42274)) (leaf 0x1822844e821)) (.fork (leaf 0xb615429843) (leaf 0x3e8770eb1c43285506a))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1101c7)) (.fork (leaf 0x1e61ec39863) (leaf 0xba56d236)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x15aeae292)) (leaf 0x1ea2e45a8b3)) (.fork (leaf 0xe61ac32863) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23646a859)) (.fork (leaf 0x16224446889) (leaf 0xf15db256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x13e675282)) (leaf 0x1da2c45682d)) (.fork (leaf 0xf21642b849) (leaf 0x1f23d4728d5))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1a233c48851)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x184f022aa)) (leaf 0x1822f45a89d)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1d239434865))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x17627c4d893) (leaf 0x10ae0e41a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 28 7 (by decide))⟩,(up h 79 [80, 71, 15] (by decide))⟩,⟨(up h 39 [37, 35, 103] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩⟩,⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 43 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(prev h 37 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(inc h 53 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 33 3 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 2 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(inc h 48 6 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 40 5 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 60 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x138840)) (leaf 0x3785f0a013e2684701e)) (.fork (leaf 0x1a21442784d) (leaf 0x1f23a4738c9))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x10f1c5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xb255d2b8)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x14785e)) (leaf 0x16e2d459893)) (.fork (leaf 0x1be17c2b84f) (leaf 0x6704e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee37c6b857)) (.fork (leaf 0x19e2bc4888f) (leaf 0xe9dcc252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x140850)) (leaf 0x1762bc558a3)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x1ee3cc69873))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1be33c4784f)) (.fork (leaf 0x1021e42c839) (leaf 0xd1d9c336)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1776e72a2)) (leaf 0x17a2ec5983b)) (.fork (leaf 0xd219c32829) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x116a2b)) (.fork (leaf 0x1b22644a889) (leaf 0x105603262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x12c651278)) (leaf 0x1ca2d4548a5)) (.fork (leaf 0x1aa15429815) (leaf 0x1da3ac5686d))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1d633c668cb)) (.fork (leaf 0xfa1d439865) (leaf 0xc357f23c)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1626bd578)) (leaf 0x1722dc53897)) (.fork (leaf 0x1ca1b432863) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x16a2644a893) (leaf 0xf95eb25a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x144e82286)) (leaf 0x15e2ac5388f)) (.fork (leaf 0x1b616c2981b) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1b635c69893)) (.fork (leaf 0x13224444809) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2bb)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe21b42682d) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1ba2f44e895) (leaf 0x110619430)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨(up h 40 [39, 38, 104] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 56 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 35 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(prev h 50 7 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(inc h 42 4 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(start h 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x114621440)) (leaf 0x14227c4d897)) (.fork (leaf 0xa213c2380f) (leaf 0x1ee3a4738a7))) (.fork (.fork (leaf 0xde0bc15827) (leaf 0x2023045e8b1)) (.fork (leaf 0xde1ac3382f) (leaf 0x1ee3cc5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x148e8a288)) (leaf 0x1622bc568a9)) (.fork (leaf 0xc21742681d) (leaf 0x2023e47b8d9))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x15626c45883) (leaf 0xe35bf24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x132e5e27c)) (leaf 0x1ce2dc538a3)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1de3ac7386f))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1d633c6584b)) (.fork (leaf 0x1ea1d432835) (leaf 0xc8589310)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1696cb29a)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1ae2644b893) (leaf 0xfedf625e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x122e3e272)) (leaf 0x1422744c821)) (.fork (leaf 0xae15429843) (leaf 0x1de3ac6586b))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ce35c678c7)) (.fork (leaf 0xee1cc31833) (leaf 0xb8569236)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x149862)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xd619c32863) (leaf 0x12222408809))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1c23646a859)) (.fork (leaf 0x14224447889) (leaf 0x12b826))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1418d2)) (leaf 0x1da2c4568a5)) (.fork (leaf 0x1b21642b855) (leaf 0x1ea3cc728d5))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1e2344678c9)) (.fork (leaf 0xf61cc2d83b) (leaf 0x124898)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1816fb2a8)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1d61ec3686b) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1d6394718c3)) (.fork (leaf 0x1762744d88b) (leaf 0x109e0c416)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 28 5 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨(up h 39 [40, 35, 7] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(inc h 43 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 37 3 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 52 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 32 6 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 59 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x11ae2e26e)) (leaf 0x1be27c4781f)) (.fork (leaf 0xa213c26849) (leaf 0x1d239c72869))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ca334648c5)) (.fork (leaf 0x1021c437869) (leaf 0x1ee3cc738e3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x14f69728c)) (leaf 0x3603c0600b11582a048030)) (.fork (leaf 0xfe17c2d84f) (leaf 0x7))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ee35c69857)) (.fork (leaf 0x11718d) (leaf 0xe7dc838e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x137e6827e)) (leaf 0x1d62b4558a3)) (.fork (leaf 0x1ae1dc2f857) (leaf 0x3c4770ec1d034058070))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1be33c6388f)) (.fork (leaf 0x1021e43b869) (leaf 0x122894)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x173ee02a0)) (leaf 0x1722d454839)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x20230440841))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1722644b889) (leaf 0x103e00260)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x12a64d276)) (leaf 0x16a2b4528a3)) (.fork (leaf 0xe616c29813) (leaf 0x1da3ac728ad))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1d236464889)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xc157b2f4)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1616bb296)) (leaf 0x1ea2f45a835)) (.fork (leaf 0xd219431845) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1b634c6585b)) (.fork (leaf 0x1a626c49883) (leaf 0xf75e725a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x142e7e284)) (leaf 0x17e2c4578a7)) (.fork (leaf 0x1b617c2d84b) (leaf 0x1fe3dc798e7))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1e6354698c3)) (.fork (leaf 0x18622c41803) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x2b3)) (leaf 0x1822fc5b89f)) (.fork (leaf 0xfa1b43582d) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1ba2844e895) (leaf 0x134838)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 30 4 (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩,⟨(up h 40 [39, 38, 36] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(inc h 45 4 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(prev h 15 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 38 6 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 55 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 34 7 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 50 5 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(inc h 41 7 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(start h 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x11762726c)) (leaf 0x13e26c4b88f)) (.fork (leaf 0x19e13c2380f) (leaf 0x3b8740e71c431853066))) (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1c632c61883)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1be36c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x14c69128a)) (leaf 0x1822c457891)) (.fork (leaf 0xc217c2d857) (leaf 0x2023f4768bd))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1be3646b8c7)) (.fork (leaf 0x19a2744888d) (leaf 0xe5dc4250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x134e624c2)) (leaf 0x1d22c454889)) (.fork (leaf 0xee17c2c857) (leaf 0x1de33c5786f))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1da3746684d)) (.fork (leaf 0xee1cc33837) (leaf 0x121812)))) (.fork (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x14f8ee)) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1ce1bc33863) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x16e27c4b817) (leaf 0x1308b0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x126645274)) (leaf 0x1c629451883)) (.fork (leaf 0xe615429813) (leaf 0x3e8770ec1d63885506a))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1a232463889)) (.fork (leaf 0x1e61cc31853) (leaf 0xbd5732e4)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x15deb4294)) (leaf 0x16a2cc4a835)) (.fork (leaf 0xe619431823) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1a22c448889) (leaf 0x12c8a8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1428d4)) (leaf 0x15a2944682d)) (.fork (leaf 0x1b21642b819) (leaf 0x1fa3d4728b5))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ae354698c3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1568fc)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1d61ec3584b) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1e639c718c3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x10ce12266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 29 4 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨(up h 39 [35, 7, 103] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩,⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(inc h 44 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(prev h 37 7 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 4 (by decide)),(pinD h 54 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 33 6 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 49 5 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x11ee36270)) (leaf 0x3785f0a013e2684b08e)) (.fork (leaf 0xe214426849) (leaf 0x1d239c54869))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ce324638c3)) (.fork (leaf 0xf61d439853) (leaf 0xb4561234)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x153ea028e)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1be17c2781f) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x12a824))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x13a66d4d8)) (leaf 0x1762bc5582b)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1e634c59873))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1ec3983b) (leaf 0x123896)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x17a6ed2a4)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1d21c434865) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023846f8a1)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x106e06262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x13d84a)) (leaf 0x15e2a4538a3)) (.fork (leaf 0xea1642a845) (leaf 0x1161ed))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1d636c668cb)) (.fork (leaf 0xea1cc32835) (leaf 0xc4d82302)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x164ec2582)) (leaf 0x17e2dc4b837)) (.fork (leaf 0xda1a432825) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1aa2d44a893) (leaf 0xfb5ef3dc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x145e84286)) (leaf 0x17e2bc4782f)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ee39c6b8b7))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1e636c698c3)) (.fork (leaf 0x19226444809) (leaf 0xe05b9370)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x17e2dc5789f)) (.fork (leaf 0xfa1b42682d) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1da39462865)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x11161b434)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 31 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨(up h 40 [38, 36, 56] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(inc h 46 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 39 4 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 57 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(bitC h 53 1 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(prev h 51 5 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(inc h 42 6 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x113e2043e)) (leaf 0x2f05009d1342504601c)) (.fork (leaf 0x19e1442784b) (leaf 0x1d239c71867))) (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x118a2f)) (.fork (leaf 0xfe1bc35867) (leaf 0x1722dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x148689288)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xc21742a84d) (leaf 0x1161f7))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x15623c45883) (leaf 0xe2dbe24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x13165b27a)) (leaf 0x16e2bc538a3)) (.fork (leaf 0x1aa15422815) (leaf 0x1de3ac738cf))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1d42a835) (leaf 0xc758730c)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1686c929a)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xea1941a825))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13e2644b893) (leaf 0x12f82e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x121e3c272)) (leaf 0x1822844e899)) (.fork (leaf 0x1a214426811) (leaf 0x1da3ac6586b))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x19e31c61847)) (.fork (leaf 0xf61dc39853) (leaf 0x11b806)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1576a7290)) (leaf 0x1762dc59893)) (.fork (leaf 0x1021842c821) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x11518f) (leaf 0xee5d53a8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x13be704de)) (leaf 0x1da2b45582d)) (.fork (leaf 0xf21642b855) (leaf 0x1fa3d4798d5))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1a233c66851)) (.fork (leaf 0xf61cc3585b) (leaf 0xd65a5348)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x154878)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ce394718a3)) (.fork (leaf 0x1762744d893) (leaf 0x10960b414)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 28 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨(up h 39 [40, 37, 103] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩⟩,⟨⟨(up h 23 [24, 55, 87] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(inc h 43 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(bitC h 58 1 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 36 7 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 52 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 32 4 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨(up h 40 [38, 8, 104] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 47 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 17 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(prev h 39 7 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1378be)) (leaf 0x1be27c4b81f)) (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1d239c728c9))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ca354628c3)) (.fork (leaf 0x10c16f) (leaf 0x1da3ac728e3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x14685c)) (leaf 0x1822c456891)) (.fork (leaf 0xfe17c2d857) (leaf 0x5))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1be35c69857)) (.fork (leaf 0x11218d) (leaf 0xe75c738c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x13766727e)) (leaf 0x1d62bc568ab)) (.fork (leaf 0xae14c23817) (leaf 0x2023c4748b1))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de33c6588f)) (.fork (leaf 0x106a0b) (leaf 0xcf597242)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x172ede2a0)) (leaf 0x1f22e45b839)) (.fork (leaf 0x1ce1dc33847) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1be36c4f85f)) (.fork (leaf 0x13225c4a889) (leaf 0x1035ff260)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x12964b276)) (leaf 0x16a2a4528a3)) (.fork (leaf 0x1a61cc2b853) (leaf 0x1fa3b4758e5))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1b234464889)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xc05792f0)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x14b866)) (leaf 0x17a2d452835)) (.fork (leaf 0xe61ac31843) (leaf 0xea1541a815))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1be36c6585b)) (.fork (leaf 0x1a625c49883) (leaf 0x12d82a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x14267d284)) (leaf 0x1de2c4578ab)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x1f23dc738d7))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1b635469893)) (.fork (leaf 0x12622c41803) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x18c7112ae)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xda1ac3282d) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1ba2744d895) (leaf 0x10e615266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(prev h 15 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 38 5 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 8 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 55 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 34 5 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨(up h 41 [43, 57, 105] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 4 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(inc h 41 6 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1368bc)) (leaf 0x17e2844f81f)) (.fork (leaf 0xde13c2580f) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x19631c61883)) (.fork (leaf 0xde19c2782f) (leaf 0x1ba36c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x14585a)) (leaf 0x1e22c4578a9)) (.fork (leaf 0x10215d) (leaf 0x110a1f))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19a2b44688b) (leaf 0x128820))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1346614c0)) (leaf 0x1d22a452889)) (.fork (leaf 0xbe1642b853) (leaf 0x1de39c6786f))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1da3446684d)) (.fork (leaf 0xfe1dc39837) (leaf 0xcb58f240)))) (.fork (.fork (.fork (.fork (leaf 0x105127) (leaf 0x16ced229c)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1ce1a433847) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1005f93f0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x125643484)) (leaf 0x14e29451883)) (.fork (leaf 0xb615429813) (leaf 0x3e8770ec1d63285506a))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x1151c7)) (.fork (leaf 0x1e61ec39853) (leaf 0xbc5712e0)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x14a8e4)) (leaf 0x1ea2f45a8b3)) (.fork (leaf 0xd619431823) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x16228448889) (leaf 0xf25dd256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x13f677282)) (leaf 0x17a2b45282d)) (.fork (leaf 0xf21642b819) (leaf 0x1f23d46a8b5))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1151d1)) (.fork (leaf 0x1021fc3b86f) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x185703604)) (leaf 0x17a2d45689d)) (.fork (leaf 0x1d61ec35863) (leaf 0x2023e440879))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1d639c718a3)) (.fork (leaf 0x17627c4d88b) (leaf 0x1338b6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩,⟨(up h 39 [37, 55, 7] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(bitC h 45 0 0 (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(prev h 37 6 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 2 (by decide)),(inc h 53 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(prev h 33 4 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 40 7 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(bitC h 39 1 4 (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(prev h 60 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x11de34270)) (leaf 0x3785009f1342584701e)) (.fork (leaf 0x1a214427811) (leaf 0x1f23a473869))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1151c5)) (.fork (leaf 0xee1d439863) (leaf 0xb355f2bc)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x152e9e28e)) (leaf 0x1762d4598a3)) (.fork (leaf 0x1be17c2b81f) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ae31c4b857)) (.fork (leaf 0x19e27c4788b) (leaf 0xeadce252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x139e6c280)) (leaf 0x1762bc5588b)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1e638c69873))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfa1ec3986b) (leaf 0xd2d9e33a)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x152874)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xe21a432849) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023846f8dd)) (.fork (leaf 0x1b22844c889) (leaf 0x105e04406)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x12d653278)) (leaf 0x3483905a0ac15029442024)) (.fork (leaf 0xba1642a815) (leaf 0x10e1ed))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1b6334658c3)) (.fork (leaf 0xfa1d439835) (leaf 0xc3d802fe)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x14c8e8)) (leaf 0x1ee2dc59897)) (.fork (leaf 0x1ca19431845) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x16a2744a893) (leaf 0xfadee25c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x145683286)) (leaf 0x17e2bc5382f)) (.fork (leaf 0x1b616c2581b) (leaf 0x1fe3dc738b7))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1e635c698c3)) (.fork (leaf 0x19224444809) (leaf 0xdfdb836e)))) (.fork (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2bf)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xda1942682d) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x110e1a432)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 31 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨(up h 40 [39, 8, 104] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(inc h 46 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 39 3 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 35 6 (by decide))⟩,(low h 82 [84, 86, 90, 66, 114, 18] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(bitC h 53 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 42 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(start h 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x114e22442)) (leaf 0x1be2844f897)) (.fork (leaf 0xbe1442780f) (leaf 0x1ee39c71867))) (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x18e31461883)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1ea3946a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x14968b288)) (leaf 0x1622bc56891)) (.fork (leaf 0xba1542681d) (leaf 0x2023e47a8b9))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xe3dc024e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x13365f4bc)) (leaf 0x1ce2bc53827)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1de3ac678af))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1d636c6588b)) (.fork (leaf 0xf21dc39837) (leaf 0x120890)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x14e86c)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ae27c4c897) (leaf 0xff5f725e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x13a844)) (leaf 0x1c22844e891)) (.fork (leaf 0xae15429813) (leaf 0x1d638c6586b))) (.fork (.fork (leaf 0x760d419813) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1e61dc39853) (leaf 0xb956b236)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x159eac292)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xce19431843) (leaf 0x15222414809))) (.fork (.fork (leaf 0x10613f) (leaf 0x1b235464859)) (.fork (leaf 0x1a224447889) (leaf 0xf05d9256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x13de74282)) (leaf 0x1da2c45688d)) (.fork (leaf 0xc21642b819) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1c234467891)) (.fork (leaf 0x102a03) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x15587a)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1d61bc35863) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x10a60d418)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 28 6 (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩,⟨(up h 39 [40, 47, 7] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(inc h 43 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(prev h 37 4 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(pinD h 53 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 2 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(inc h 48 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 40 4 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x11be3026e)) (leaf 0x3785f09f1342584701e)) (.fork (leaf 0xe21442784d) (leaf 0x1e23a4738a9))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1ca354668c5)) (.fork (leaf 0x1021c437831) (leaf 0xb155b2b4)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x15069928c)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xfe17c2b84f) (leaf 0x4f01e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1be35c63897)) (.fork (leaf 0x15e27c4888f) (leaf 0x1298a2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x13866927e)) (leaf 0x1d62ec568ab)) (.fork (leaf 0xee15c23817) (leaf 0x1ea3cc71873))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x19e31c4784f)) (.fork (leaf 0x1021e434859) (leaf 0xd159b244)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x176ee62a2)) (leaf 0x1f22e45a839)) (.fork (leaf 0xf21a433865) (leaf 0xda19426845))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1422644a889) (leaf 0x131832)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x13c8c8)) (leaf 0x1ca2d4528a3)) (.fork (leaf 0xba15429815) (leaf 0x1fa3b4758ad))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x19e334658c3)) (.fork (leaf 0xf21d439865) (leaf 0x11e88c)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x161ebc576)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0x1ca1a432863) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xf85e925a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1438d6)) (leaf 0x1de2fc588af)) (.fork (leaf 0x1b617c2d81b) (leaf 0x1ee3cc738d7))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1b635c698c3)) (.fork (leaf 0x18624c41803) (leaf 0xdedb624c)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2b7)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe21b43284d) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ea3a472865)) (.fork (leaf 0x17a2844e81d) (leaf 0x10fe18268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 30 6 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨(up h 40 [39, 38, 56] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(inc h 45 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(filled h 14 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 38 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 56 6 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨(up h 42 [41, 46, 10] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(prev h 50 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(start h 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x117e2826c)) (leaf 0x1be27c4b88f)) (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x3d8770e81ce38863066))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x10116f) (leaf 0x1ba36c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x14ce9228a)) (leaf 0x1e22c457891)) (.fork (leaf 0xc217c2d81f) (leaf 0x2023fc7b8df))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1be3646b857)) (.fork (leaf 0x15a2744680d) (leaf 0xe65c5388))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x13f8ce)) (leaf 0x3a05c0b015229852028)) (.fork (leaf 0x1ae1642b847) (leaf 0x2023c4778b1))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1de3446788f)) (.fork (leaf 0x1ee1dc39837) (leaf 0xcd593242)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x16fed829e)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1ce19c31847) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x1025fd260)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x13b846)) (leaf 0x1662ac51883)) (.fork (leaf 0xe616c2b853) (leaf 0x3e8770ec1d6388650aa))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1d232463889)) (.fork (leaf 0x1e61cc29833) (leaf 0x11d80a)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x15e6b5294)) (leaf 0x17a2e45a835)) (.fork (leaf 0xd619c31843) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ba36c6585b)) (.fork (leaf 0x12e25449883) (leaf 0xf45e1258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x14167b284)) (leaf 0x17a2b44682d)) (.fork (leaf 0xf21642a849) (leaf 0x1ea3946a8b5))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ae35469893)) (.fork (leaf 0x2022043f879) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x188f0a2ac)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xe21b435865) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x1ce38c51863)) (.fork (leaf 0x1b627c4d81b) (leaf 0x10d613266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 29 5 (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩,⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(inc h 44 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 54 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(inc h 49 6 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 41 4 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(inc h 61 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x11fe38270)) (leaf 0x14227c4e891)) (.fork (leaf 0xc214426811) (leaf 0x10e1e9))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1e61d439863) (leaf 0xb5563234)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x148860)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1021842f85d) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19e2bc4780f) (leaf 0xecdd2254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x13ae6e4da)) (leaf 0x1d62bc5582b)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1f23d4798e5))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfe1ec3986b) (leaf 0xd4da2246)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x153876)) (leaf 0x1762cc4d83b)) (.fork (leaf 0xf21a432829) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0xd613425843) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13e2744d88b) (leaf 0x10760740c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x12f65727a)) (leaf 0x1ce2a4538a3)) (.fork (leaf 0xea1642a815) (leaf 0x1e23bc758e7))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1d63346588b)) (.fork (leaf 0xea1cc2a835) (leaf 0x11f88e)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1656c3584)) (leaf 0x16e29c4b837)) (.fork (leaf 0x1ca1d432825) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1aa2744c895) (leaf 0xfbdf03de))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x146685286)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0xba16c2a84d) (leaf 0x1ee39c5b877))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1e636c69853)) (.fork (leaf 0x11e23445883) (leaf 0xe0dba372)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x17e2dc5783f)) (.fork (leaf 0xe21bc3584f) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ca31452865)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x111e1c436)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 31 7 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨(up h 40 [38, 48, 8] (by decide)),(bitC h 51 1 0 (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(prev h 39 5 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(inc h 36 3 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 6 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(prev h 51 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(inc h 42 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9ca20ecb43051910661df8272882f22245ee88628823241c6fe8900881b05040a1827a880b1a7405882a087e336944b643ef99c2333c33443ed8d3a19821f5c66107d31194231827287af0aac6c582a687ab2aec699422d9a6a2c341168b1087a7115c229827287a3116c22c827286af2b641ab43cd95b22dd21e5c42b086209ea1e4d1e923f10d361a6904c878b0d3482543b1869a41221d7c34d208d0b5616a8f64875b0b547b143ab85aa3d821d4c2d51ebd0e9e16a8f5c85c30b847ab43a585c23d521d1c2e11ea50e861708f50873f0b847a742e985d23ce21cec2e91e6d0e661748f34872b0ba4799438985d23cc21c3c00b1e510dce18d8ed286e30c6c768436b86363b3a1b4c31b1d990d9e1728eb085e70bcc750436585e63a7a17ac2f51d250cbe17a8e9085bf3a0c19782df1ce90d8e1978e7086bf33bc5258c1486bb34bc059835b8a6204ca1accaf106af2e6c5b7435588c209ca1a9c883120904de09b8d2e86a3417c830834f949a0e74699434da0820004821434b9a5e04cc0168138864b2f845f18278806b0fe401a840085ff112c262838709790bb67548eab013b1e1404e8d3485d33cb414f8f2e85c33d2c4478f4c85bb3cec6c28f3c838f3d9c0e38f6885ab3d6415f8f5a85a73c6478b8d7d1dd9048e78081191e05002e0058f131e023c0c168800b06260c6c78981231d863b4c772800b06360b9478981231e2a3be477d8eed1dc23b441a58ec085a33b5c6bc8ed882473c0c7808eb91ada3aea005c34d02460c6c76a83131d8e0bfc75b82f31d4e0b5416982dd05c20ba4168800b23ee47d471b400b80163912168c2d11ca50ba61748e5c85c30b8473542dd85ba39ea169c2d31d150b561768e9882470c6c18982e505e60bd47748eeb1dae3b647698ec31d8a3ae475d8eb31d423a4c09182df05aa39cc73a8e6f1cc6068c73041239d0639f473f812306490d3618d831305ca3bf477f8eed068e3b947698ec506973ac47548d651d550d1e7768ed71aea3b62197c32f1cbe0a54730432f85aa398a192c81b1a5d0c6e76482ad1d950c4e17282ff1d690b96189831b05ca0b7c16a8e851d0e39fc7398e751cde398c0d08e6086370bd474a431385e63a8a17fc2ff05ea0bb474b42ff85e63a9217ace8d00063a3a179ce9b053a3a72176c2d305ca3a22169c2dd05a639e216ec2e105ba39a2170c2e905c2396a174c2e905da47d48f98e3485db002c72142e985a23942172c2d305be39da169c2dd05a6399a16ec2e105ba3962170c2e105ca47cc8f88e3285cb002c72042e185a2393a16fc2d305aa3992169c2dd05a6395a16ec2dd05be47c48f78e3085bf002c71f42dd85a2393216ac2d31caa0b5416e91ed23d638b216ec00b1c750b561688e4885a70b4c16a91ef23da38ba16ac00b1c790b4e72582d19a56391a005cd271c7100260048ddb00150b3e0048dd900150b2e0048dd700150b1e0048dd500150b060048dc90015001e0048dab001500160028d51000d0afe0028d4f000d0ab60028d4d000d000e0028d4b000d00060008d4900050a7e0008d4700050a760008d4500050a560008d4300050a366968d291a7909ee6958d271a7509e66948d2d1a7109ce6938d2b1a6d09c6652800a84db328c005426b9942002a134cbb70015092e5358006848329a4003423f94ca001a116ca63000d087e52f8006843b2974003421b94b6001a109ca59000d083e50e8002841728640014207942a000a102ca0f0005080644d800683fb224400341eb90c2000a0f4c85b000507963db800683c71ebc00341dd8f5a001a0edc7a9000d07563d3800683671dac00141b18ece000a0d7c75b000d06b63ac800683571d5400341a98ea6001a0d3c751000d06963a5800683471c0400141a18dfe000a0cfc0070df600120cec0070df200120cdc0070dee00120ccc0070dea00120cbc0070de600120cac0030de200020c9c0030dde00020c4c0030dda00020b3c0030dd600020b2c0030dd200020b1c0030dce00020b0c0090dc6002a0afc0090dc2002a0aec0090dbe002a0adc0090dba002a0a5c6d9001104c63598008825b1ac4004412b8d560022092c6a90011047e2a38008823b150c004411b8a7e0022088c3b10009043e1d7800482030eb400240ff8756001207dc3a9000903de1d3800481eb0e9400240f387460012072c3a10009037e1cf800481ab0dac00040d186d20002065c367000103261b28000818f0d7c00440c586ba0022061c357001103060d88004817f06bc00240bd835a001205dc1ab000902e60d48004816b069c00240a1834a001204fc1a30009026e0d080048107067c002408182ce000203fc163000101f60b0800080f7057400040778196001203ac0c9000901ce063800480e30314002406f81860012036c0c1000901ae05f800480d302f4002406781760012032c0b90009018e041800080c301fc000404f80fa0002026c07b0001012e03b8004807301cc002403580e20012019c06f000900c60368004805f01a4002402d80ce0012015c065000900a601a8000804f00cc0004025805a0002011c027000100860028023000d007e0028021000d0076002801f000d006e002801d000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x4e609c8d2e86a7242c1a9441188221abc487828c8e93322462946f38de63a021b5c36b1e151ba637491bc8e8f1ba48dd474586d63c32176c2ed1d591b863708ebc8e87011402583fa8e0f0f041db870718a51d060598349054109b66998c8118ba09b41ea473f8506361c14347338c2a180c69f472da332322c8cd472b82f603041424729a16610cc85a47279fd626647f64725a2062d1488240f787f203dc1fd4723924208ec146800504f51c86813833f20491c7e7fc8ffb1fd63fb47ef8da71fad1c668598ac7216918d61f4863509691c5e2008d5507f91c461c0848a8e1f34d4237870d9a6a112427f84928e1703ac36583108e13323c6294707991e34ca382c3810d121612381cb41167a3502380c3810cf2161237fc1c5062e0c3237ec6110376177237dc8ab116209e237cc31d060d1bde133826504e51bd63cc882e8847223447e4387838a0c1a1b8c17f064e07ba1b3c73b0e7a0d1e2118d328637230446182788627154c2f2858485d30a5438742e5917a22d413c42e18102034413942dd95ce2b8c13c42d59a5e04dc6b5813c8247131c2618d3e822b2dcc70f8b6e80170b7437a82d505c20bcc7a482e906e20d9c00582e506260c6c7948f171e563b5c1a381151db23c643f28eaa822b3ac476281231db23b5c78c8f171d723aec08a880b1a5d048e7698ec11da23b9c77c81231e1d0d9e1b38ee1070e0b4c77a4371870e0b4c1b88ef91e22002c79546f5838e3dca16ecf851f061bd416e8f748deb0bcc7a283a5075a0e760e38f7085e70e7437a836b1e220bcc1b88efa8deb3c9c1b58f0b1e023c0c7928f191afe3c5a1b5c2f31dee3bd41a382f585be3b72179c2df06ce3b8a16fc36b0dea1bdc17982f50de60b7a37bc2ed1d5d1bd63708ebe8de71bcc6978e7f0e7a39f2379ce7d00be39fa378d033000e40d2377d06d000a41ba376c6ed1a5e44d429b91328ddb44cc29991348dd7463c2fc91908dd346e433e91b68dcf476416791da86e7478400491e286e30d9c77383730dc20c4c761436786e21b9c17683668dcf1b8476046e5812e2e1c69a46e389562dba370ceb9016e3aea36fcf171e322144425828c8dbb024404246d99a6a112c1ba84928daf1c4c3ff46d5855a09ea368c88312051b3e00083bd06ee0db2362d1750b7645da35ecc6b18b11ad63df87130e1d1ace3de87bf04f106be48086af035e0a320f2cd350d62388458941dd9a5e07740f288308d632c2c69a46af91fa07f4480443d888e10f413d45fd8bfa00d2356c2a9054202ac13d82bd057234fa355c6250d5302ac13d46a7847607b21aac45d06a91a86032806905011a7e03b807105011a1e62a8e0518b9129e69983cb04f6014c25340f3896a03cc25d4685838a17b40f8468197962f3413c465f9a5e20cc0ed865d907e0a3232dc401006a16342c2810f017609ea072c0e504f5196669f8337055e0a9a327cd670509192e1588177050d191e206827b0086044a321c18f0541190612380848c7f179c2aa85848c7316c42d9827a8c6f036406d82728c6715a42b382728c6334cc21184271aba14cc697462f9a6a2c447078b1283b734bc41981db105d18b61e583fa8c572c3469a46298cf2154c336462785620aa2312c2a1054e027c311c2b304f518868ba8c2b22ed187e5a78b55051918765ec8c528c370a046b082848c3316cc0bc858a8c270d04306c1b708e1182e46981f31b1e07b2303c6410c760c1229fc44d0a7d017e02f873f1a6518161c784d5096d148634e85208bdf1de43ff44ab95fa12aa2f5cafb16e1178e8df86a5238117863e18b7a8bbf1f2457e8b708bb7267c4cd8d408bab24146f089028ba71a2424545cd97ae2f5413c4421884234ca2e5cf9f1f6917267f582b71fd916d65d18b7a827704ec69745a9962a34d22d3c5c11a7d169660c8e1118390b1e8d182c72349168e5c584f88b3f367c183459d8672142a265d103099644122cbd17522ee30e461d828c8b2304f4697457b889a19922bbc44d0ccd15d64538c588ae7435c8754571914e323c62b42c1a27e0b048a0455fa386157a2b6c67b0cc915ae2a98662840f29141038c1a8ac334cc308842085970b2c8e6455f8596472a2aecc2518463502299cbad0a6634ca24cc8a1111212622a4c6790cd5151e3358d9d0cc107a610781e88a8b20d46f088368a87305c7158c1a8a831ef43b7453f8cf2199229ec67f0a77092433345398cfe199a29acc8f18ad14ae8ba85b522ed149e55f8de515791486124866c8597471c16591c88a2f145c697451b97161f0c5d38b728a332e2c27c44fd95f213f228bc82f1be620c228ac94d129609e21afcbd306bd142e12f83048a13229c62f44fd95ee09e227cc7c317462dca278c251060d13b647e8e0111fd13ae3ff8df30ff907a60f482788963092425844e39a662ad2259c9cd094512c633d8668895f2bf44a687c90edd12b65788b9b16f112ae57d8278895331c44538c8f18ad129e69984251b6a1082212c4251a6512961a0830e89472e2c3e787fe893f0eec1da8272893b16142c680bb0b6209ea20cc3c70831126614f893f10d6218a20ec925124e107224ac31904a20c2a242c88911f9120e14f886b1156218a239c243061d11c61878da3061111be26484c504f511a64508416886f2f6c5ee8278886b1534336441d967e1072214c46908d6) (ReplayFast.packedGroup 6 0xce418841af8da61d9410d81ae914315442a78272831b05c40c68762913f22e444ecc8f18a5226e1fd8daf07fd226615980ab0549225e3bf883d100522564e488af1381224e51287a88d5f2f14357485381ba214a448cc2718520a3243fc227008a1e2243ecd6709210aae1548d6f055521e64578c6b18bd1abe51387a88aab1554357487782fa17dc1c087051b96160a43ac3750ed921ce0bc81f490e334d433f8091091521b634e866104c60984139486b807e216a434c3790ed92196111822708dd218e0c5876290c315942b1827290bf17dc0be81ed1b1a07ba42ec223044e09ea42dc3810bee0fe242cc8af18e2315242bc55b10ab19e4336485386720c740db83108c4f02c404686269073011411381f2906f0c9c0b881ee84af095c0b8827e841f2e242888d348417083c1058c14906b443c88884cb21ee43648714833a2b245a21d5d14f22560eaa418d107223120be86f90f89053437c8794827a172433a412d08d21450e8684690a886cb0d941d048239fe24012410cff12015207e3738fda903b3f147ed47ad9f8a3f821d3c3a71f69071e0e38f908e473de47c846ef838e3e2a375cf791f151ba637386ef1fb91b9e37386eb1f8d1b9e1d386e71f6d19666ce86770ce219621d3c39f074e3e821cfc1c7073e3e320e3c389038e3dea01bc00f001a0a5402c849f006d021614e80d9011e097404246e1923208cc391453797662b5a16fc2df0f590cbe16f8f07065e1b8478f438985be0e2429b8f08858f0b1c37446ed8dda1ba2390c2c70e41206e3768720902f45c48c14815a2e64602407d171230120368aa9164901745548b147f9a2460ec23fad10122291fce87f91148fe3440488947efa1fe444a3f5d0d721d91f9e85790c48fcb42c486247bda162431a3ddc35121310d36808834c8f73404c1a647b79fd23ff23dacfe71ff91ece7f48ffe8f633ef47e8400b80163eb23d7c00b1f551eb6783838885bf1eb416f8ede8f5b3b6c7794373a3a20dca1d6d1cf06e50e968e891d4873b473c8ea40d781ae3e521b1c0d71f25002e06b800b1f2d0bce1b18f7c81af1eb41ce83ad074a035c1798f468f5b0d8c7c0474786c63dfa1b9d1d306e50b2e8e282ca8dd346d43744721a3661ba2379d1b10e8d1bc68d78746858f463416346eda3160b1a299d1890a650f168c383c4876344c41d843afa25e0eba160d12d05821bb489c42c1858245121a8d05d06a10ea682d83a8874741641d143a1a0aa0e821a6d02306990e56810839486d3407c1b44365a0360d92377cfc30dd73ecc373cf9d074f3e241cfc1c71eed0e2678e832e838f1b840e383a7073e3cfc78d8388838f071c7b546e19e0a14de76d8eee85db39bc17643c99cda0bb21b9c3c906e61b9c8ef437386e6479a1e4c3c90a6e1b9c8ee453786e64792163c2c723421bac8cb42c7858e46aa299c533233e1bac8ca4533858e46a21e2c3c5233a1bac8c943c5858e469a1d8c3b10dda44f21d8c2c122910ebe1d786ed22750ebe160914687570eac376913687570b048a1435187560ebc1a8906a875f1bbc83c43aba0fa421a1d4c3a907560d4483443ab8dde41da1d4d07d21090e8e1d183a906a2419a1d4c6ef20e90e8e83e908287430e841d1835120c90e8e3779072874341f4840434d869a0e84390903087431bc481f4395878a0e54390902e872b1bc481e436987620da4390902c86d31bc481d4365875e0d94390902a86cb1bc481c436386c60eac06b8f4307450d8e0e38f6e865f0cbc1d483a1072a3d02197c1c71ed90bb61b486e105da0d9419783630de50db65e8886f127e1d72072c5330a6e34ba01ac001080200d4072836c87d71a741f54641853a02b432047ab862e05f414247a98002291450f47a7838a1be2368c90b0da11e9614e808d010905a614f855102e605a2327c29d019e02b4042464b856205dc327864a8f47113433c853f1b4619aa35ac2950d691a9e02286a68f430a7405880848c4f0a7432045ef830e189a2a0c7c70bdd12be14e854088cf0a7425743ed88ce0fb23cfc31908e5105e14f841688d30a7c23446dd81c20a74057844f049e1b7209ecd2f007200bc09e479d897e35ac25c479b96e237e45bc478b860e3644185478983e236040f947878cd2371c33247858cd6368c332449997ba1262293c5271a65033615680cc800f001c506448b891634d23bac001143d1b4e55a8d32859f0b3c3694773855a1eea3b8cb131a691dbe5878d348edb00041b6476b962234d23b4cabf1a651d9e55b8d328ecb2ae46994763853e05a2244c4891a6912362468d34891f123c69a4493892634d2248c4911a691d8614e80848ebf0a5401b43b3800a0eca03cc00300f11d7614f886286c3001c1b0441f883e34ca3adc2cf1a39109e2138d32801300246914135826a34ba099c1331a5d1d6641a8d2e8eaf0a743b74755907234ba3a2c82f1a5d1b6e41b8d2e873320c4697436b906634ba17ac0090db5035e1cc80d71e420b4c78b8f191e4621146978f031e0e3bc417a8ed701da3b62168ced70fbe3b6206bc74506d63c0c78082d106d63c043a280d705ea3bcc76d83690dc20bb41b2832f0de60d8c7368d571cdd0b467768ef105a20bd206bced701ae3b623a9c33b06211d465c387cf16e11d3e07480e304e51d36697834900ae04ca3a5cf9912263e6a357c55704e5))) (q (q (ReplayFast.packedGroup 6 0xe6c3ce4a718166299a537c37b04f529b66d6848e8db7197436d4a6b826635c409a4a69869e1e72533c4bb1b6612e2532cd350926358c246456180ba1582531cc1f1bfa3062530c0b30975297e0598d2e94bb272c3c187fe94b72d5444880038006135413d4a59808e07ba316c3b90c59295e0ba827e94ab2d54529c003051916a669a8a27199616a2528ca490ee9293e0b88a4d864e09fa523cb8b16e128f60ba8584947304442c64a37846a08e40914a3598e2317a259c71d096528ce5e18cef197928c601c803103e528be05981348d3f34d434f8097091d28b6510834b145703cc13d4a23a13a34cc85e90bf0e3242244124a219a5e05040548138943f3e647cd8233047609ea43ec531016612d236cc44b06ea21f436c465d907a197205ac1ef016a07c21b5cd2f06d637b436d4a1d97162dca50dc27f01720a0a50cc37b0801051e39d836a828b05140a38d3e942f044413d456b8cf215aa50ac5e50e09284e1be8582942305f4507c03f133b070c0f749698cf625a2244cd35013212243448dbf0915266e33f848a8ff32e8c3ed8b6e89c3083c07284e116f11eee15f828c8e5b34d466789768ddb1cb4376474793361fe21d5c99d13360eaa1e2c72d07890b064cd82c087930f243a34365922e0d921d1c91707450ea648b83a886c7245c3dd42f387920d8a176c3c905e5071e17683c9038d035e1e480d6903f0f24176881e8dd30f2417686e88ddf0bb41e486ee874f0f2417683a6873f0f24176839e87130f24176838885a70f2417682d28dcf0f2417686e71fc11ec600587b090371cb440d42c78e5a0b1a390c72d0e4114ce3968532901b2674406480b933a202a1d7c99b075d0ec64cd9125076128364ce9150941726748a947c78f8e1f2c13c4a09831e1d8a503c7d515fa2dba502c9cb13bd00ce0f7803303e9280e0e581cf04e527fe69a838109fe112424549f984f618e41be858693e70c346bd830e8f7f1efc45e82e893db1efc45e88b093d7075c0ec827293cf22fc38449e58b923fe24f1cc6118ce35024d6cd2f03361cbc32f49ab935a26ac14649e19a5e14c409c8137015e016413949df93ea22e44e0425d948a09724eec76f1c1a1daa4eac047064e217a4bacb8712e9274601e889a939f34cc39d8c950da5133e26784d71a7d122669a80990d1212224e3c3190f1514ee34e853a938b06fc37c49c39e32211478b42df9a6a436c26582de937f1a8c0c882a2937b07444dcc339061926de19d80d3061526ce5c387cd16e126c618e81c5061d26be216842f1a7d26a65cd8b7a871b0f2c1c68426890f0e0c243809d0c55269e5c18b70934b05f44d241e38d12078a4d2c0470bee07e24d1cd330e5243024ccc2cb0de2157c4cc49a18cf6094430d499f8636314a3d7cc6918b9002e1e487af001608ac7c3400b86c6002a4ced14b17b245321e4cf3b02fe3cf2176c3c900920bb24cdd1290a22449a4ccd1d706e5265e3ea87930ead25fe06981c312fd182630485dc932b34cc5d1897093231d2c7ba497b82fa07ba439c1c312f506ce0d981b10e89047611188728237047408d84ba922b034c48a498d99e22f4c65e498b84f20b944c3498981ca2e7c25f49878fb21cd4174438f871e13143ce496d92da30724c2c39b0a4a12fa4c1c7d50fb209e2241c2790b9a222c241497f80b225ea4becbc9197925ee01d875e8347068c0d08744834b1d640d287448e3720fc38d88ed1003379c40049799082210c6a049779a6a0e0c4bac7830c5525ce697828d0e62197a4b8cd33191e1cec17281ae92df34bc41e878d0eb125566348954895f1e4c257487b98e21422433cd33191e1cec36947fd84f20b9443d886687270e4c3b645118a222e4469a41ad807e1d7a0d5c1ad03561ff2485cd2f0f32145a052c90b110623fa043c0a5010d25b610f8c1483bb19bc33641d583aa07724b5c0bf04f525a634d866c92cf023c32749238672248a4b2c90b0519258e8be917f0a56459c8b5496187860ef4127444794461dd21ccc44707ed078e04c894a83ab078c0ea8398865f1e4c17242dfa1c643dc88542d385be0b4c197495fa17a257684890a684573e641158f9a92b7440c26d91049237246c6994867864a219a4acd15b22d5255e69780b3026525562fc893c92a73f047e4494b82fa09fa4a4c67b0cd925060a18d2e8c3f440c30f9104927b05f42c5425d944a1dd2127c25b04ba09ca126c24d049e09ca2b8cc710ae124b67cc89191f35245e827838320a116be2d78916924f2644493492b8e7634ba0eec1dd0ed524a64948d2e90cf09e4433875c92530d040994927932e3502492d0fb221d021e043876092470744182450b8676142a48fcc890845246e5258c870ed1245e2d68d3e922b0c74309490d932a0a321a1c3431a7d241e19d8d2e91f331c44538c8918ad23de7e48fde91e31ddc3ab48ef860a363c18548ed8e3620fc40248eb9a5e20f43c7875891d30944473c67f0cc523962f386fc91c334d45178cdf0c55237e3c189d70ffd237645f86f891a3273446848db8d4606443a048d9907a1df440148d78bda011c1fc48d5854a3624153485384be214a468c8a3138123360f88d8303ed232669a837f098a124a45dc69d0a7919f6665867d0492199a459c78d107a20ea458c71505d122b61588187055507060e08272915702dc05987449153) (ReplayFast.packedGroup 6 0x308e25d84b901ca0d3c3b44c1986720c123afc0e900ae1d7a60bcd33174606ba33ac675059d304e364892298230fa43324c0f869e0e444e74c0d9a5e02cc5584aa9991e2aa2228c45115d234d22d5c1910b5501ae25f806b0969302e27f844909f5302618b88a8925334bc02e8928979b05f418b824d012209fa437cbcd10dd301e12c8465015e1e925f2c17b0b66162a4a9c72521dd04ae7fc871f0e4e254a092c12b024a162a4dec5f917ca2f642c24923937a35cc4914c058b923fd2600c677059d2ffe39c86d297fb30547128c1697f327ec446898e97eb45e48bd862122ae20ca5dad17522ee30ec5da4bf386760a9c04f82a097e30c4c2f2879497df0ac41424795817616323a2c7950e892fae39a842297cf22445208c1e97bf0cec1504bdd862e2a8a5e8c073054d2b7e0538ade979f0ad41578d3e9797029c2c84bc7802e00441f44bc3917e2efe18b8b46868f34cc2138d5d068d2ef649f894304f1125619f89ef0929222e551872b04f51d76445875c9777241c4774897926a2632426cb511bba225a423c847109a165a48bd0170656405206bc91701ae2ee47c740d781ae3e9a5dccf991f36365c7c34bb7a19643242288ae91a692ed68ba86cf22ed2ece1bf85828faf1e640d247d38fa61f5c13c4bb18452089469f4baf84f6188c04b8bad95c22bd457f80cc975731747018c52974f1bdc58687629743037418e83088b3f0cfc19d892b12010c262cf8308972334d45c4876a94ff0b7453f4b6d889a2b1c53f8d3496d733dc0044b6999e224d4666897c96cf33fc34c8c1496cb1f7c2558b6e96c70b9447e4b5f8e76108a454c24311512d763e089c096b7442c886872521de20a239ec3190c6e0c1a02fc73d00be34ba5acc88d191230525abc04905d12d4e2288ae51a69108e4fd842296a31dfc41e8804921734bc5d4890a969f0a146b38286969b11bc5a44b4b95e22e7c5b74b499a6a12446b38492968f0c1c6bb830c8f6f19ec55f47b38f6e1ecc7f58fed1fc63f5c6d34a0b961a19e43c249b78632203612883109017097c4db47478e8e20321d8c3b110190e8e1d8880a86d30da41d142f385e63e9a48bc0d71f512036505880c8753282c8b043518752245c1a8909a96830ea484b4b3f875242521d7d121075d2c5e0778b168f8b03b43e28d2e8fbf03b43ef8d2e8fbb03b43ee8d2e96331a0458c4ad382ce058c5554acb97c20e0c3ba4a058f822812553c52501ca14c459e8d2e93bb064c56549ad81e21f424d2c45f154d23760cc89ac91270c9c4d2487391722372429c6cb10a506360da818c8f772b8c449454997a62f642a44483832a120a1c9c56307251ad639a86b48e872b3421e8ad30f751b3e2e287428a9f277469a445d81b621ca1cbc54f08ba0e5c36746af95c61aba391c3c90e451e5e3bc84678f2e119a59ecb870f862dd259dcd2f014e04e259cc01d003211ba59bcd2f027635dc09a4b2f8bbe0c92592c0e10ec12c8e88f83ae96431cec47e4b1d97b22f4c331405b80b61d7a58dc5fb059d0f3607583cc963309e41728887126221ba1e6c0ed079916b62f885ad0b1921a64348272962f03c4139486f90de1d724f6c73513d91efe39a87be9597059c56d8a4915952c4e6998b1310cd2c5636586669627290c4b843d786760f5a3adccdd0eb52c46128831905052c3e3658a92961b15642ad827290ab215442b855904e514b629684fa890706240b2893109050f365c383cc961703840738272961334bc09c8d5b02752c1e3408686960b1d1c405465582fa1952222d0892121110622084451a7d2c0e1cf83a70b9608ac7c34b01970e2dd22c8cd2f027235742c84aff80ca01a414148799782321c43c4a0da2160b06506911b05812be600f80190c46029c46a4af7829e21146974af580e201dc1414ae180da01cc1414adf803e006419d862495af200c6ee880492cb243c4b24945928e251413c4ad19e323c5c0a789c31a5d2b165638b71170e2b12567cba316dd2b0e0368ac2888b42cc22290b495971a045138774888342d422090b2906342cc6de90b4875720c41d54ac795d22b1a564c115158f113469a46558caa18ec563806f062e0a12563c6550c760c5c13f4ac5889a34d2561c07305012afe3318dc50cd12af66998ba30ecb1cec3b24abb8fc61f842e64ab99a5e2e8c3a24ab791822f5c6294ab597462e1c5bd41f783ee35640fa4ab3951a2dba558cd2f067604e23abc7c90eee24cc3ab4aaf837e070c1394aab99122aa61728c52954f113469a8ae90ea12a96080827a954709fc037828495433f7c7fa4a47974634ba3e8c7d1148d12b61ac8df709592a7e11381f895272de46fb8b6e92eb333c4ba4a9192ea34d2311c2b10c452a3e33f866c951b2bbc57982788eaf2bcc3cb8756872711641ba83b507252a2e01e83f88c53113434e862895130c346b98304950f224460e4a859a660d1c6d984208a8b1514697469186760ad434880b3054d269e57289a6950709cc31b875e914b1ce4452871305d12a065728a7f970e2dc235ac8a50d69190e351864294fb05c40fc4a7b81c2294a2d3d17522ee1b142d34a79863a07c21fdc3fd1b5a0fea316c5e50c591c461078b870e2234d211ac235047234fa529c0af0ec11d0e2e1827b1872294a07bc0f70e8609ea53bc20f16e929d688f916d075e29ce505915e8f3b)) (q (ReplayFast.packedGroup 6 0x1da2698c933095d346e1288d1a9a5b289c5484d2b89964362694c73916ad2fd68b3916b17e9346e2e885cf0f6d1bc6378855e8cdf19bc3398d3e99ab1a2c66f8584976f2b645cf8b3c96071f3c68d48278d16332c2c240ed99aa03b4581481f976e209a3f5cbb70fd515ce5db8572838f03b40e347b181da335440f46e981da335437446ef81da1bba1d3c0ed19aa0e9a1cfc0ed073d0b4e07682d28b9733542e546e799aa03b437345e399aa1ec2005ccd500163ef47e942cb8bc60b2a2afc5e30abd349e5db90d29a4b33547dd4d2399aa3ee2690cbb721a9346e68d8a810b9e174433d845f0a41347e191822503e923865c788e09a3b05f433d858e9a37173c2e88ce09a33292c60f466b8cd636843314d17910630a4625490d9326243268acb870f9e2dc201bc03f006d344e0b987629a2333ec5ac475f807e1d7a687c17d0cf61612686cba910cd060e0c187629a172e1c3e789a89a131f3c4e049998bc61c844cc4d0782ee07dc05e828494b317e46358a58835f1cec0ed81ae9a0b2e8c5b94d0397a61d22410c82106d134060238cfc99ff36e41fb4cfd82e633de2fb81ee99db34bc5d181468a5f0444060827a85eb14bc17a418583b6305a0b5c18502d61d8a675c5f707ed339e84e8831213d1c7e7f2871e8ac315846994ce59006377c4034ce38d3233fc5ac4ce184a21eda66dc17310c5336669a8ad9170e1daa66acfaf04a63ec24f2cfd71fc62792669c67908aa198a668c45f0d3a316662c8660999316346c38588998f00e413d49e7a216279a662c55b0ab22c5a631c69d18c53306022843107f532fe1c08b0d00460fe265dc4490d9622ea65cca7322d932de2a98cb58d3a14fa545c50f151515d66388574996722e43a44cb186762c2c1854cab87020c4a0e0c1c903810a1e32582869953208c1b2462d84f6010c3164ca587023292042c0b1089e0212653c33b161623ba652c6790b19328e139863707d21e822ffc5ff02450aae05080c1055522963e688a4994320a41d542878c4609ec04b8286993f12f46b784be993b0cec07588ee993719ec1424c998676071418e80d30d920c42125c5530cf624f210ec21d0496298a4d8c33b01a626c2244c50f0911325e0bc81f2992309e4546877499171a743a0438981da34bc78089c3073d0b461c480ed9dae3b6416880ed1a5d08fe7e58fdf1809084e109823f14c515de34e857699031a742268a0a98ff2e0c63ec2dd0f352f7e0598bde98f32cfc8554c7795de1dd249ec5e7127914f634e844d0cfe19946e8853c98e709cc632c0b10969318e2a986c708be252262ccdcd0ccd314649b893904f1313e2a987b6858b0f2c16289ae8d6334d43588e1f0edd0e261c482d313863c0a626cb170a4a302a454c1d111511a7e69a844d0cfe025c34f84c91b5a1232625cc1b1c263072624c31704a20e1a623c383070225d2244cd3507021222622c80510062b5c024832b03dd2cbe4d98b2e933b00ec4ce4c43808200bc0f648b18e721f344584c0f87361a8c43e4be397a600d2203c38110b6101c1fb4b1ba16610f485a4981816611ca450c7df17161f445bd80eb148d1d0e1b48ff52011145e8598743216907c602281f109df00e4017813488971f7c10784e916e10d662258272819309443658b46806b0d645548afd191e314c45f889f17c600d4697850b0a2e090c343835915522bf401a8d2f17462f8c6478c53113e2ad469a898316f6142c07884f309de35ec107873b117e2eac2fc867f0191145e18b86cb06110326697829d062e0c3458d833f067a145c45587930d3a11cc25d80f3181e1324621862304e609ec0c182a4806b323c5d5835915522bf462988bf113e1a1c2fc80c90fbe03ac5b8820f17162e1c69a80351286094c344831701d605f43d580330c462db446440359a6a03ac5b780e501ce02cc19d829d0bf21a742398035016634d40758b6f01ca1a7419d85f911421a740758b6f01ca02cc19d88f1199a32f412f844d13020a9c25d8bf30262130c237804517c20c5c5a348a1862e090c33f830d04860c5c325844d0d761b0c07984bb18862eba01ac679006a032c127834f01ce22840658acb00fe2c2a064c89f0676323c62988bf086500d669a83810b0a05e40b98b0b0896032448b803480ff01fc1504be185ce1aec361823503e1279e160915a8a17260c5674473896a36fc25b4433862e11ca1accbe10d0e227c6478bab13ce10cc697850b067617e45f0800102ce065418b8243061e0c343ef8b6516160d640728171006602cc34e86570ca612d40798a09069e2b2c3124c43808a28dc3c44c21911a3082285cbe1113e10cc69789e701d61b2c2854c41867630fe12189f2987b0c5c0be87ab006607d455180bd0c72284c13d497592ea34d2560c1730b09245e24580710925063e69a8783158105a60c7816886d3245c1b44365922e0d921cac91707291ee648b87b8869b245c1a64acb99e22d62560cd35199e18aa219cba315f610cc1078ac088672e8c5f0868715f62b2c522843295972e8c57d8a92956b1f0c55a4ac18f862dea219c73b0bf22f846478ac115961dd454a8432892334d413d846f06f61242219c73b191e219c56083b708661002321c64304b52f8e0c48be3155130d645c89f5120130ce69780d3029204e2617c20f09f130b62878d34984f2f4c612cc8718b9) (ReplayFast.packedGroup 6 0x188a6a2cd2f03363512385c25f06761c2a71acb9f16e938ce33c83d10cd5353e33d8b0d0cc530fe18b8c3e92372e6c48d488589ee353a0d2cd2f0f3233ec4b78759034a22446258c1f110a38c6520865c9c5f1f243e682789c5b2e6c5494e2b862e09441864e25848632721b6c88906d9252e33d894a9c432c346874e1f96861dc270ec5cb0f59386e19d825f11dd208e3d885c91045386639a88fc8bc32e7c2f04bfd8d962ff270bcb870f862dea6fcc08d16192ff612f8c9c96b333ec5248bd516b12cce5998b3117f934366998a4b1a19349e85f8d268cdf1b2c6fc45af8b5e19ba70acaaf0ea50fae0e183ea9a030c740df8d009aaf22e46ab47278e4e3fd2600c39b1801219e6998ba310cd19be3378b7c8f5f3c640aa8f168de72f243d7455f858e0f1416586f3074a157c1b94b2f965e00d26d5c3cb0e2d369e2988da69b072abc5a34b95831236aa5bec58d1b06161a01bc0e7006d2de65be8b9516f1384e11a827a9c232f646594e0f8d1619e4315415986820c420abcf1702ae0562706c45f18b1382e19f89049b6f36dc69747278e4e3f5a704cc691c0f2f0462d4df38e72173236acdf306c9170e8ba91770b2e17142e186d499af03840738b0b02e62e9a51fccd71a5d087e51f821f183d38164478c1c9c072abc1834cdb808a33aa436c1b519b50b8622f8cd110da098c1704e0184be1b2c62c4a6b81660d245354dfd807e0ff26fdc3a922d937e629283b71ac137de18a831099d333a44bc4cd3961a334a6f9c78d104537c612f85769bdf16246e68582903f4224699909f0e52207a6f6cd3305ca1cc652289ce86d71cc41b541a7834e1ffa511c68d0cc91b3e61d86ce9063349c4188a229bd7429c6dd4de9867610ca6f3c14d1a7d37962e48ff49bc72e0c5b84dbd8a9a338267bd103220a134426c8d3e8483011c67b421f8482087a2b1c2510aca158c6de4ddf846a07b26eec5f91991376e1928dd985ca314a6ebc335061d1ae62fb8a0e8a0740341ca43298d72140c1944d1d8a9a18e468e4c9b82fa326a6eac0b507952a965e480348097012c5524dd39f46348a6e5cc571c4e314a305c2330c1537260df816898e70d546394dc38856286268dc24d1a35370619d84709b4f11946d34a0982e228222bdc67f0af536fe3708f9a9b7b2c5c1834c6588ca3192499c5f71a391dee3bd89329b7742f46934db786920d726dac0930795269e3ef89a69b67092434e856c887310e45e74db184aa09641394dad80d201dc5334dab8f9229fa3d2c0b10f4924ce49989969b53440c8828d4b09b2134411a43b388560eca518ca31027d369e05784b48e83062c3a04da596b645da6c0c74f14a50a061408d81050536862e58fca9b3b26f462b4d9b91aa03cc3114bf797f62fdc3154d9784861eaa3c6c5cb10391aa623786a8854b028415247558f1a1d526c8c3c51b1f1bcc2af4d8d8d3a25226c5d093214d361e85390f71b0b42f469390e287eb17dc1fa81ee9aff00fc3c44d7d862e06dc0fb42ad9f323e6c50f82ad123135e65088b0c8d0735943418d790ea1284618b8a10933329cc8d689989af30c5c3418b8719122dc43cd8c530f8a34bc45f847106751aa625f84bb07161aa21b4d00906d1022604487609aeb12fc0358a169ae7017c2118d2e9ae302c43d080f3011209ea6b7c39109690a2631182889adb011421883fc93c702cc5f94999a2da45f4299899882b3056469f456d97b22f4c2b646838d96278a15ac2430d060ad43d54d6987221db26accbc10f5d300603583ca86530ca46004d4f89d20fe269ecb170621278e64489e31172353a443c8871a4d278e6b489e287ff10046ac83fe92932c344a449e3862e094418380ef01e2117c5868d3c8abb319c4f1855d19d230726b5c67b02fa17dc58685849ad3322445f8d4e9acf1a9c4824d6597b22f046b1c5f71a1d353e6298c570c3a2f042fc8d0e9a570c5c1288d4e96b7170c2e2827a81930c5c06447d3961a1eda39bd0e521ee2d6c695910a85d31f4c13c873705d128d65e988af1469336e1308cda912f333c44b4d6188be141406e84fa99af02cc5354ba980be0b52196c32d0a26300251ec67b14792c4e66e8cd71a811d166978d3316261cec5d48744903f209440f4d5d81ba034c3ef8acf1a5d2b36498893304f127de4fb80088d5722b43554a3b82ea1d8a223ca3b088d10461a9828d0e5e10423b3ca3f159a1d9a6adc8831876312a6abc9ef13812db622f8b6c92e73e1c4b94d5597462dda0d3c1a71005257e0798624910f427c69990890e52257a437c8b5110e21ba6a9cb870ffd35465258d109a9f0d0438549738dde25ca6a6c73905d123863c188e09a97256c13d8d49a20613548824d0b98d2317a4b9c5cb132203b2490cad91a151de64b789728007440c882895b0006187a257c779095d0a2e3b1828b05091dd65138a450ee91da6513862a843f087c3b44919923224841464d47865627346834755833e067432e87551bc625ba6a2c65d11ba1cbc6f7875496f72e7c5bd4d43910a0a3268dc1710ec5239e22a88e6904f05f44134b139a661cec5d481db16252c0e4ed89d31a81173e58185d11892173c5c38d1b15ca1f145b845cf84a2117c2e785d11a7b252434e41dd8d1e077269dc31506620c32458c8bd116134e688184d1220934de6188c371a811da669983d51bc6)))) (q (q (ReplayFast.packedGroup 6 0x1002751c34f149612e243dcc8917a621ea24ec27b06fa1272750c23f06d112ce04e8099096517be88682c08ac334cc1dc83490ac10e161c282728ac334cc2f783cb0ac13a7e04e848a97e30e045f8443b806200ac09a42c585620acc162843b088609ea73fc0971cfe0a02537cae516791b961078d3508de29b424986e514dd2626262838b13113a763fc88c1118612aa74dc87f04f53a66572875080df01bc73f44db89b2136a4bacd3515ca25d25b4c4ab16d13a5e2f38ac0827734bc0a0813a8cb7245c32d4a33999a2bc4519432386460a1231fc17d0c7d3a5634e887c9d27315c714ce2918a93a461ba849f1ad13a3e195831d0ffd3a3645f80759912316a032c07100ca12ea033c07500ce12ea306c31d0c193a2e139849f00b53a265ec8c891755016e501805a94db34d4536848c9cff34d403b8a6d1cfd04ae7e489e51fca04aa5e6c31d17993a1e447888d05413a1600e8019015211bc25d4e838f062e1c4014e819a662e6c52586d29cff01dc037848c9c6b1f0c71a4ab99a5e27ec3e1873b15711b9e292855f873601aa11fc2d107923e3c6e98fcb0dce08fc2af4e7d98d631524f3c00313cd34de69b91749cf702345264e79801a0f44151c0910ec1028606080a10545331e195817d03dd325e46680b5198d17865c58af10bc129962378a648dd312ec07286d28b9711bc4328c968abf0b441e48f8f1ba61bac2e5855f1f821ba42e488209b6b0ee46da4e778d3619922d9c17b0b66161a468c9f511a129360be8a4c9ceb2ba45728e6e9c97207c4144b7b95b22dea6dac5530d9223923cac7950b0936b60bd8db491ab10ac6d643438ae61fba199c24911a90cb635b832c858710ac21882c285930ccc1a142c385920b0a6d6c38b084d25964b28908978b2f147254bad8c462eb413d45ab8d460e6c2d54b5d939a2d72166c05508410ae66d6827a84c70ae44d7420d97460452104c2630412083420242c9859a0b2413d418d84aa0632739cd2f00ba0d2451f4bad81262eb2738c6951a7d39be124869d0cc90bd634a82f4982302c45334aa182f609ea37ecfc915420da22f4c5ed0df90cb62f4832c94a31a746084437886e29426ffc17b0c3603042c54bcb9a5e05045e54bdb85622f6a51fcd2f0a6228fa618cc3122e92f6e0bd861a89f7149427d425d97b609721cacff5072916f678c8f1702aa16f2511cbd918a519c63388a228b7b2b442de8156983f307c6ff8c1a936b26d462947cb95c62b9c18d861c8e2b1f2c38a4e6d8636372a735d0c10fd539a62a686990cc9399e38c90889ccb369c5864e63953a317272ec3171cb936766ce8c529cc337cc5544e5f84ce03844774e5d82fa07d26fec3bb1bf937ae36583170ac533e602381bf106d27f6699909f0e5237aa004cb9d19f227f40044e5b811209ca72ccc5d18ae22f41924e57a1c611046dd497b864e25ea72ac317049a2d1a495c92b1571361e8488d8686e72e3c0c742cb85960dca684c9cb1a1104ee054813a9ca71a741f4866c9ca32e1c5bb436182a20d82624c5690ace31220abc1571e31393e39d81da98932c5c6244d458332351226dc4d509b516d63ed85b49c9b0ce461f41859a6634bc4fa8ba3030938664fa8e189c772d0485543afa21a0eba327c2630c9d294e1f48a528cef19dc71d4e1f8efe387a290c67f089a1482530c69d14c135de0e28c491aee38aa5bbc7c31aa9291e3ef8b0b148e2dda3a0c2510a71098634e82610e81392e5138a509a33033c6974753862e1d4a4b6c88d12d90eb66778d18873b0e741d64e3f869202cc294895e98cb1a74632475396161d4a0acc251062e2c2c0ac4539889a14e20d2cd2f173e069238acb8f0e2a29726e7c05f1205239e4738dcf1c7d39266e786628a5b0edc2964e47806e0e4c37b4e4585a61baa721d0c11a45384e22f8e129c8302b43b04e3f88aa14e24dcc1b7137138f65db8f02850719fc04c82829c7719c40a24e138d321982485cd2f0e7627ec4854de5836e38aa695c1b71a55136e26d84d11c250a966df8623054a09ea6dfc111071612da6c6c44d024612ea698c05300f1157e7e08fc90f5a379221fd0fd221d08de7cc82371f3510e68bc855e858b2f3c21f843885870b1416189ae9a4315346b14cf39b7e3e62122c1bf04892f365578470974f33cc4be49199f3224647cd4b95802e004c5d347558eaa34ba3dcc015001a2f321d2c16317290d463dc8350869b0d341a843638f720d8a165c2cb07490e76165839c8fd734843f54d259a4243a2691cd2121cd0bce1798d2481af035c6924395a01e0e52651cfa51a452f8617e8be0993309246c64c4d876e3132631c24f1945087e10f8d329847299c6114a09852a12ac4d647fd977a1ff2122c2451411301e5728ab4946b321c51a4775978a1dd25ffc25f193124c61248c6291c32ffc699459f8672167a36cc6d91a691dee573877a90db156c43643298bf60ca2437c93110dd208e3bb8d308e6f238469a40cf819e301a16fc73705bd14be03b852e806f070c01b436590460d9271ccb0d1c6538de046827e9a6f34dc8bb4da580a6055409b4c098cf6198a2dfc3c30b7d19060488640873301141cc4089814602223afc1b7181106d60dc81b504e516fe0dc875e8b7b16fc2de827a99eb36948ba4c31986245da4fbccf513ed1c9e7fa8820847f1c9c11f44398872) (q (ReplayFast.packedGroup 6 0x34bc4fd898b173e068a783c5f307ed3c166478dca9dff3f8c7fc4e7d8d3211343c2483b8d0239f23f6c7ed1075388e3e287d11c46287277ecaef05c9088663482208deb34bc4fd86f480d301a403b84ba9df71a9477ccbc119123072590cc8f164132fe69a844d0cfe29b2641c04500f1235e06c863708320dd446b4c29970e20263c18808932f19fc00e8ef50dc91dde3bb899698432b945804bdf8d3a2f7a59ecc8918411146228844d167a34d25c0ccc10d510dee237837b07652a3e5c08b7493470ee46e548838d322a3a2a1cc291106150a110c0470bf2320a02ac055044e088205cc0b9017a07d23fad09f168242ac3de89a30ae6348c87d87f5160a203c8878b2314e645b48be8533058e0e746c783c522f245ac8ad82c1221632fc87b4cff8bf217b462d4791851a24343c8898e990733fc641438d928a355a166cd330796185c166838c803b008400e817710ba35f277bc2271af92bd618d8d78819b34d457a809700de033277ac5f918d621fa641c5f9008e0fe2630cd35013219fc0404b999906318462d47599a5e210c5cc8758997f424465f4dcd96e6388c5b84821951a38b23d8c7b10b92208265fc9fd21c5018e69a83811b9a32fc031804f0915345e6448d169de705f40194bef82f62fba6bccc8718a5351e69983b71a8d0bee2fb8dcd0f7235e2068c2fb17b23bcc777402781a2009c139424182fa090208ec5f702393bce2a982fa9de334d42378a6c9ddf22e4775cc8918a5047608e886508de011446641859a661cec0c247dd98e23b3a2b5cac9022a15ac69a46098cf210d2181c5e50c110bee3ee8d3506060bec7734ee98bf2179462d485b8a1e011c42d4ee78cf2113477346118bca18442ee4ee78d3a19b2772caf11c691c361c0870c9dc334d422488c88b9f17942e785dc8fbb0c0c3ee80ef01e23b8a3eec30305f61f747704ee388be3262770c7b715012a7e0228a9e83072a8c182416f82de060a76fc6790e020e04615858e9dbb02dc0598edb9a5e27d43ed892a9db305fc3804acb869e0e6c5654ed78702336a0c5c18b1915139e273820f0f353b560ba80171b6219ec5514489891234d2769c44d08de1302768cb0d04e60fa46b4c3771ad110d634c84349aef1b246bb41c983920f1c0d647819a5e1f6c5d181da8ee71e043b9405b81b600f402d4ecf915e38a237dc5890df638a22c4cbd518b90c866978799173e27c43ed875885eb1b0c17a4161914e323c6ce415f82c2057c39982f4859f0c84167455182e615442c44ea7898a12e2689c2651a250e3e04c8ea681471a64226838e8117022c05187609d9b09cc2aa8d1289c70d3c2714e778cf2153473b438d871a09ea765caaf0df13b26501859c9d8f17e42f28e28875b321c1d64a7789fe29da624c38318913b165e98ebb990e314a4cfcbd3190e267a750c2c10996442a0d1c7990345392672486669d1b0e6c29884c09ce3229c03a4e278aa61b246704e179a5e1a74059834901e604d4033827a9b3f211c69b480d862e2032639c6a318e5121639d8c950909044607d81110b05201e024880697cb0f1c43541e3864e078a346c68d1ce116ce5f28daf0b652e465c8838307f1365601f80b498eb19ec12887aa920f34bc3e18b9f0a890bce02f873b120e04ca176c2f31f32035c1768f751b2a3e6a57cc5f918e928664e58a188ac32be42b04d71848e35c22aece270ab90a2e6cf828a82b306dc0ac475384861d4a4b4cad91c2d0e9e1248968847f0e9c11f405b8022016a21bc3a71d41064e0c98436974f2bc45d34d618d96358273ccebb1a69387e12c8e78998f27346634c93838a3a322d5c6170b55235646a8d3291a31f0446845e9877217a2624ce1f1a690dce1b98d34972b374462447678ece34ca4fbcc9313ed2bae0078b948c9f116c327408788ca099c06c8086932f2bf44cb425d95d6097274dc4ff10d534ee12f8d3a8ecb1d946994d0b812e29b260cc01b0032287a531c021003a287a4b5c8a70d7920de023883692c334d41bd84c5169123c657e88f089eb321c68543058b1625ac0fa42e192620ef41e184f505c22f4c18248cb9196240a182c961076e34cc1de83c309ea13dc44f8707006a22fc7628305183234bc19f87c30e89222e0be831704a2222a520ca4114c5357e0be85f70e090b5e0918b4881033b1c69a407f810201fa145c2d705de0a2a600cd3318020e6c213463f8c7e34d26a3c3cb175b34cc2128d5f084d18fe33f82491a6a0264245848f143603ec5d643798d120de431f48e58aa623925f3c091048e09fa5d9cb5b176609ea13ec2b304f9066e0cf819b19122f9a50cc9cd1a8e3a6a4b5c03312d5040669a837b143204045a44ec786ea122a13ec09704f93b1619d824f06093b0e2f683fa9d832f4c7584ebf8fb63af65d181149577321c55d8c529c5338a462b4ebb812e1324247404b922e012c24946e396a62b945a4464f811e193a174c7c105d21c4c37142e98ff22bec1744eb99a5e14c409a44919a6a143c02184909c03117c7004eb787722ddc6994eb587960b0c04b82809d672bcc7164eb1990e2eaa757c243062e192a756c01700220fa434e84b48c6334cc07286311abe1092431c243039605d44314eab81ca14a45b94ea998d21a1a753c2510cfe286a03acbc100e9336e2188cda932f25344cb471b97161c6a752c20f1716) (ReplayFast.packedGroup 6 0x191a325c2670c952c56572889695db321c7034641876a35a2304c44d0c11114622f84508c23156c68944f5978213d202dc3bb00b50e9e2a683a68a2f038c320419382ce064a230c4610a2d12be57684ae8bf70044308450d8a1a17ea1bdc38b06f52c060078ed495b72b6c5e24185830a34ba55ecb8b09561e6a535c52914d52a3e6998c8f157923463d988d094cb0c7478e49518a060d32468cf150699228e298873e8f6b22e4782447f9fae17243da42e991a2228c5d1847f12a20ba2169c2d3079105067eb85c91dfd02560a08095022529763cc8cfb17f1293e1be8716945b24e43b64947928e1db24fec5cd18a513be5e98ad2845f36a4117823119ed10ee21d84ef03d926d607f830489e30c5c278494f990e35624a6cb8b0f9e3732320c4570c8124ae21e8cea9107004c70f408b811609ea1d6c63916b60eb2418c24917b520ae04c867f105520b669a838108aa196a415c255149d209e2ad8a3c904b00540068db11cf50306060861a900b0704766401b8042006a400cd2f00ba36da3b1c38b01f612da39fcd2f01660cec4f18a2c8b0b03fc2c244fd9a6a11244b04093803e006418c86230126090c39f41819a5e034c19d8bca82db05b40c085690ec5064e0ca84fd03251fee69a844d14c91d7e4fe88311b7518a6364862886ab0d5472d40679a5e02a40338b088e17117c58a46f59b76349c6738824810330b404046bf9a5e1f543c9892a8d7b19ec73446b79a5e2e7c37a465984e600fc745464b802a004c3658d3c8c230054308425984b236c4308c3771ad512be4a684ae8ba72e4c54745d197821af226fcd350122174a26ec4df09ba2ec22dac3c10d8e17722b0c3b903a2184228bc01500263602127c7cf14b905a6127816904e511fe4a789f516b904be128812e88db2004402442181c21902140cf191e2e2b44425851680df0344037412f889a220a094c24f1c8101be365875e80cb144427f8d04808301bc4e58249065601041588c9a808311b4020806f1bea272c23f85b51a6a0cac32589f5117204a469985310d3a09242b083b901661adc35f85d1191204bc21083cb085e10b4162865500ca1964140464b8c961c2c12486cb06022e1c33d817d1cea09fc580809d103217dc62247f7a13e34cc39487e68e1709243db464b97b232ca2dac69d049214f42bd8bd9196511fe2368d330a621a74059806f139609246fa832b0b6a01bc1248cd108fd16d65db8b9f1a6a114433f864b0036324450e8d351a6637341078ed68037006c1c58ed288db1a7403782490e1601bc75f845f0b6a11b2385cd350a7a15ec5ec889e8b6b1b1c1248cd0899f0df413d423d847a133a23fcdc70d8e36cc659412f80be04bc74388fc88db321c55a87cb031719ec73741298492313a037c32b04be01bc0e286c9168d01be5fe87c30676097c195806f08da11fc36186bb04be1a744f18bdf0676039c07081290d3a02cc447870b1ade16d41c5818b0f862b120c5ca6100d2062c13d8c89024e04643fb87c3047628dc69a8115105620b447f45b58f863a54562447f8c2611c40df81c3117e11fc07285311a66323c08a861d104d11fe5fe87c307d21a7412f80b317be223c3858a611ade2c9464487fb022a187469a847f14a111b6059833b04be386c236812919aa16d47564827996a34d23fdc82b105a23f23fbc3cb19051c2e699886717460d3c22884b48b6b0d3c433406f97fa2edc69a806f178e004400a869d141501be5fe8bb71a6a0cec19585b500de1fdc5fe8987173e1f0c14f8ab28b6b2c2c23881c3155e0fa4320446d9cbe360a037cbfd0f863732020c04117fe1fa43fd8f231a0a1b2c2da846d104d010669980cf01a60cec02089cb17fa2f3466a8bc7176e26d469a404181a60cec12487e90ff60cac02082490ff60cac0df81c3155e3354037830107d2353a037c0d304922ff45db8e351a6a2b1c757867f013201bc14140418e163c940698bb71c6a34d456380409e4b14c4059869d027e257c5624f2397fa13e24dac50f18c104fe0a18053027d010628780408c7f223448440419a6a18fc04c81430082044a413cc8f04a226d45ec8c0883cb34d40f2876b0706209a790c1b70949261e45e89868c8f27ec3234f1f898a03ec3418d349e3b071418448b38dee1b243d346478e762e8c459406f9a6a143c037848b06fe191a78dc68b0ed52a2e7c3874b15153c5609585029e271f3c6a94f11862e380a6e8c6671ba2199257ac16702c62bd275bc2e11501342e1e08eb6940f2e8c50345df9716177a05cc17701720a12648c46f1a1609ea4b9c9731039292e34e8a4a80d302ac03482a69497113435448e19492324233acd331496325447045fb863e1aec2fd867490e334d422d8870831b15940c64ea78cc62f642a98eba8fcb2e1c63e47bd8f7a1f9467390aa828f051c69746d39a662e8c52286d29adf09cc1f48d6e96bf32545af4cd58a6202cc1c88eac8dd70b443754c058ee20e0c66a4369980a0da210dcd3310ce323c10d8abc81bf037c07d84be8e631cc46994a8b9f1e374a455c0df1d4d1db62e68eee8b4b0efc3b643c7878e2a2a25ccae908be1e6a1bdc02100360dea100c4bf0972039445541fd83fa08042d24cbd97a632ca56eccef15ba32f2787c331067a34fa786c9bb16dd3c2e6478c569e131a642a687a286070ee418141a382ce))) (q (q (ReplayFast.packedGroup 6 0x19e4e0825f0d3a34cc700806f00ce3afc69a8c111535019e34e825f1c0234cc4d28c5905d6093c6668d2f0f9e03440db8b8714fe045475588c316ae08f460680670bee325a666cd3511722a6a650c45f089a3afc69a4c85934a31622b2c5cd04c20a541f4416b8aca05aa29ac8b90a69314661d85c50005126e697846f00a2126a535c783170e1b5c53f491ba13a34cc71d891a945f02ac2648a668dd31ba469949c197a63bba374cea30dd11d7e84990a70ebd16ce33d85b2927717dc63d88390c710ade7f682b71fd5246e7218e67178923ee69a90db0996328247ac44d08de299a472c91b1a651ffe023850f0702216c6dc8cea8e2b1f8468945b5837616d229fc2dd1569134e2558b7080df1f3c037414994d634ba037c14900de14fc47d84d30d962e3c75f8b73199a34bc07280d11c0e3032269c33901a206dc406406f91f614fc699806f1ce6214c269406f91f60524037853e89a72394269406f8e2a01bc666474f983233d237ace1d17a114fe37a8d350a7e24ec1298cb68a7f1bd434e893b04a634d429f8bd9196506b60d68d2e8deb23ec47a8d088bd31bd4871453d953a1ffa0d6c3490e9d06867eb8c84829305246c087cf11f6272c49d88f5138105260d686c9035a14f42f48d3318a22e8c69780e511f6017c5178149034233363e788e514fd314629e87cf170e2dca2f4c5530bd114f647a8c51035a24ec69a82530a79314647d8d08835b23ec0d688b9113e1ce46848bd518a130460db8d350f9e26940328e9d18523164175811c9537321c762861d1969202669a8c291dae11ba0d6cd33035a23ec47284d301a22002269c7cf022a2e1c4088809034231f20afc44d002e15640af41ad91f606b449c88b91a1111664368a47002219620d6c8fb1a6606b422c8d3509a6097c0db80d10cf221b434e844d18b219941758559023a304432c44598d3a34d43e7889504a224ec744853e835b34d4699805f10da2a6c22d845907a2127c0da80d103592a6e54d8bc11ddd2a6e69987cf1b9a1444614848b17b23bba472c937118234221e7c3cf0d8e23923ffcd35153613fc1c08e9f0ffd137669a84ff09b921d66dd8bc6877b0ef443a4ba79c5a3acc5778e6c942f33345d34917870219e448b448b8bee34d433c838119b6245c50b408f9a6a143c047848a9b8b38ec6e24bc5a1222f126d0cc87175520b62a985e5078220b226ecd35070219e4614891709b932166d08c848e9f34bc29482610e9e255a5e5c1bd03763b1257bcd2f01522bdc09a4bc5978a2f2a250c0e50a522a4a24dc49b094204ca199c0b30d3a0cca703c1a10291093e6438ab682932e1c3e789cb0292093a6d4c04700923c4a5f2c38117ca36a2560c55b158130a669a83810cf2124a5f9c2490a79122e69a83810cf2122a59bc0d12001213e12f8bf28b1b2c342c640319ada139466d402b909e00ac0188d2f01662cda227caf1089d213e4278039005e34bc0598b368bb32f6445f85d918a5213e2fb81ec828f27d40a346d782ca059c36b452d88aa13fc29646d59fae172436a4149829230a2423c8470b2e213c69b4dc58e52390a37ec5c90df932167ef8bd18b921d0a4d4cfc11a79029e69780a71351100e1c08402933702644cd4a5f990e3a0211ec0e517462e6c52f80f2846f3e647cd8237047a287a272c20f09ca2dc25c9d091172520264e5880880bb017c02e44b7896e371425e475d84f20c6c3ae49a997a21642416cd350cf213fc416444f971626a21d0d093074110d61f4843486b3179c687409b889e0d62041c09b010607ca3ebcd2f173e1f6c4f887d696d732145b54d93903a1e345688cf286170c3c6c9830a9beb06ec2f6887e8b6b17b42da455f8d32157a545ce6b19ce1faa4c0c2d115163dd2351c39b0d4614c44c04bdb9f0e2f6a5e5ce431796339e67390a69b8f016c1394db7862e3bca6d7cd2f01660d2a6c1c6c91b0536a613985551d2d3666697805906b9293e2158a4e9b0724c44df87cf194634d454042a38162113c1514771935e0ff210ec42b06fa0ff2109c21d04261dc26c0c69d1c01328e12f862897732e24282879a937f092462746198166236c6cc89be85a30b446e98ca317721baa24ec6190939137626e885c9ad332a450f878c9a7b38743a185c885a70b4c1e48f011dda0c9c7904d279a5e3c044e186ee945f34bc1a48a2e976306dc72644d389de1db2266c85d099a134c5d8405d80ba23f245bc6990736369a3e3c8b71c311b5e3e389cd0dad0cde59289e485770cdc15d80a7054d349616e87509a470fa435e435b80ba0d6a689cb9b15e62dba648c37d076531ee2c58daf0b0d285e6528795142d2b567eb85c91fbe0e5229bcad50a6e31ea641c67b1ce9061669787db03092f6e1698f8f19462a2c7ba8e4491a31c8c6d0874b1ee9178e2f188d092a31eb459287b313ca25424cbc44d132d071e16981c69797430c6914bc7a18634923f5d0c30fd52d068608d248f7b2d043de4bc5968242b259fcb3f0f792e4e59f90ac85db0bb47e64b5d85da3f3a005c2ed0015035e06b8fcc964b035c7e747ad81ae002a076c0ed0f592076076881c8e4703b47e542d185a21c8a1e4c2d107910d563a783548f63324469a423f847e1ec20b4caaf02d104a6006812882bf0054748415b82b6057a523c49f1da1073658b8a4682db07340b646478f86) (ReplayFast.packedGroup 6 0x1bcc5e483171a6a13fc1218517188222fc0e181bf155e315438385f707a60dd408083f90bfa0784143414998d6229c62d40a59a6606bc697409b907a3392013cd350702179441385530d12373456485110cb621c420c40238046389c0b040239a6a1a246998023070205f46af8bd90626227a011cd350d1234cc0118c8f1abe21dc5ec803518a60f1c479835e80471b2404d82531a6a1a246998c8f062e1ee40e28d5f0dfe05245a382010aae1554013833f0f8a095469780230e76168c5d18ec30ece029432f4149862e0e1a04dc09b1c4e0582065c0ef01e2334a04dcd35029234d41c080cb0d1234cc04d8571191e229c62b8a2317c612b42fc84e909ee13cc32d414985f6357a04dc0cb04aa34cc4528c8f114e2f4c62f828f114e323c5e98c5f1a6a0e0434480e101ce155450a817f02ea11a420c809b0956112c0a4428f9a5e1cec5d18b6508d2222446542559a6603ac697873b1a6a03c407785e50aaa1c146478175162e09545d184e28197032c71381619a6a091c6998d3507021a240be8160848f0bec6af40cb819634d43298d5e840317943448a110f72155206acd2f0d8a33d46d7813d0a4634fc5e78360819734d46998247019622e46af8bd91af1032e6998247191e34d41c086891abe05f42fb831717b2160c76084890486365c184827d0002035406588ef051e22fc19f833b0b3e34bc353873b090a1acc1d6852f04010ba669a845709bd091e69a85e51abe0de4244863f1a6634d46af855706f20ba469a868906f213fc12389ff09662f92174c2e9038a1d4c697463f848e28442aa45a795e238b2244c68904861ee4788414d8166169c2918ab11b5e053467a4439879226021d4cb5d13c90b3e643873b05ca27ec31f406f80de2752104c087148d07ee6808a4682132e8c3e18778820719cc167406f922a1224037825f1826040c36581090f3e34ca0e8ccb922fa14cc3f88a0d160a456c1d4916b087104266438ba3175604545eb8a72820701bc3ec825f18260ce424489151512214c0e783e903a231c42fc8b5715ca3b045dc8d33148e036404382090f4210143c581030212061c0fd83cb07ee01e42674b578d3a097c19c885307d231623ecc06f091224543bd825f18262d5c36587d90f3e34ca5b7cf0922cd1e7e02d879f01b22dac523479f80b6097c19c879e96d72c3443147a5811a318a3cfc79f03960fa43d28a4696af01bc2448b1504be1a7419c8a8910a6073c1f48c5895ff1cd4545c8cf12111f666d0820d0fb21732539cbd51305297e6358e7094a714c4059813e940328045d28b6a92cb1cec4b2491795c61e6a252c0d309490af68c2853284c70af413141d3a1122f1448b41d183a2074c7144a178f8628724ecc7d916dd26665788ac71ced258e2e68baa922b01bc48a8d2e90a7072c1328a888eb72e144ec875a8e3331c47494715999e2f4c5de8adc888b1a2c66c43cf9cd62a2c38c8444829331ac63885f90cb501be38a806f10a634cc0338149173e2b643ed83cf170e2dd2429c1490fb601bc033885306ad0b1e8ab82c682931c544b1806f0292019c3e7835692c736d469941498e2a019c1e783c700be052238ac06f00ce1c545db866f00de1c540338ad9156a34ca38ac06700de39cc69983c700be05241ab87150fc61db224ec5f70939245e443899880df019c48b8b9f0fb634d403787ff143a214a48bce7300dd0b1e48b89630a661bc416382ca940b1bc41654999a1c61fcc87b8b0511e226620e3c22b038d26664078b2313310b1e16389c1902e265c29591669337456c48b4833a13a34cc3f38e67167d2056419917a87530ea440a499794e6205248bca7322dd23c687e91108fe743ec3f947b3a1f644423d6c7ad0f65206e8d6881a8e4346b439046f1a35a1bc2134cb6f04d22dc2470cc6b132d1ba653386e89093238413c475d8b9a1d72423c00f1a3500360068a528e1b1f345ab40cd95fe2b84066454b8e1a34d2229c9171a690ef649a8a16828f051c69743038f9223c2151c99b1a6904a607081288347058c0b281a282bb152c181415b82ba056a12ac4530779091e12382a282db09540b640ed8b6e03b2308c1bf0c21016e006805a8e47371448d45b785a21c8a144c2490cf60a220a2c5b70289071e0e38dd28d6b322445c8c5a88ff15cc3f844038bee100a1e3ca5f1a6501be699806700de297a1e2cd9f1092211a0e4c381078d015e02b81c880cf019c6c143ab95ca2ad21adc0af06b50b7e37b86088583459c87782df10520b048ad916b12c614cc163839d1b1e0f148bc8bf522ea45dc62883aa8017002c23f461986921862038c35b1a5d019e03380d100e2200450289390d6a1db230ec05b148d098e13183ca80e301c469a89c10d3a322445c87a30c39272e36588348e9b2e5c5bf8b7288b343bc3a64071836e270412f806701a21a7422c80b108ca1e845338c59013a01c436186bb05d6133446689cb1b5116ae31c85aa953703942928114906b14941db8c0a8e9b20d43a690fa94d743bc3f987ef21f6132c86c8bc4918732244b6474d9682339c5e34067938234cc03388c300ce34cc4e08a6b1a5e034c0598067115e34cc64389c104be1a74700861d18a62aec54d8d35022a03943a6886307d215b2535c8af04be1a7464286cb15762a6c1278a6b1a69230e457825f0d3a380475f8a9b1a69)) (q (ReplayFast.packedGroup 6 0xc5c08d41e181aa008c13e82490cf60e8c5db853b0f6e118c2ad8b0b03c10e8e13e824919a10e1e075852c84ab1534128867b02fa0c5c12a428f82fa0c5c2fb828e86eb0cfc02e42ff85ca2faa160ceed07a509f613e88a717a6322462942b39a5e0cec124869d0a6202cc0af801b0c4a2c2c6d7427d82fa09f412483a708c60c5c4a580610d7205a213ec0d5004609f42fb8317048619ec57882c119de2f4c5c382ff0d3a090c6448e2501660cec22b8e8705650bfe69787c316f50b0669a8ee7089a1ee408d8559193226b424442b39662305213ecbd31ddd077e69a8b8719ea2ed46248030823709245f7817d15460f2c1c08be71bfa35aa06acfc11dda10e47e48f8701aa046c33d8c8903be1d2c45382b3111a09f4800825119c234f45ec855b0ab205fc62d8b0b06c10ace0ef874b0cf6008c7e08eed08723f247c38fd70b92092429d8fdf08ca1c9c3e9878d006e05fa13ec7cf070e2db20efcfc11dda10e47e48f871eea094437587b717b2156c2ac8eef20020c5c1ba8cb113863c04076417f9dda349a08dc17f023611a469a417f97a632245d58c8917a603540118fc11dda10e47e48f871eea05f4375811b1a6a1a240bf83f9111a33c418b9001183a34f46cb82431d5e09f47cc8c1905222ecc0ef830c82ff1a247e08fd70b923f7c3938bd10f1a05fc59b8c1914c63c0418b87b904862ebc29880b305fe0aca08dceed17a603540118fc108723f245728aa705820fe45658c7502360a6475642c197a63f5c2e48fdf0e86400465940d581aa19ec1608d35089a14ea1c3c7cf139a09446ab8b1d15a6251a1b0c8d31c1623ba160c0d50582035433d845f0a750b0664482510f6e2f6451185d91dde2b4c45a84f1048b1f1453f40d581aa229c5e98c8918a5046e08d8c7481ab035417d8d5e81ab008c1fc8d3515ca2a9c06a8bd3159631d42fd811b98ca0a445578e2a81ab0354121831702fa1ae433d854d048a394a06ac49d07f2008c77683c91f82035c21c90010bc603540958503062e3e1c7ba86eb230a34d486c8ae5154e046c68188b5117e0c244d384f3141203bc64c411ba1de1fdc84f8e3b070e1c8c3f99167056a090c7eb8317200205f48ab8fc12112221c1b083a30cf62fbc55182c10d3a0c5c0be86b90bee090c1948ee308be0b8405880ef1ae213ec08d88ef008a0cf46ef42c1a22e2c8c65c88170582207c36a82b71832125a24ec2fb1abd125e67a87f488d31a2443b43f99172340a1e7c5990b42162a152c2510d3a2a8c31282a50716044464841619f82170c60c8160856f3f044ad8d49056e35a21c3c7291cd50ace12183f884ab2a8c24e40d581aa19ec12882b304aa3602159c0d5039a33842ad85591a5e2c2c70d42558a7615dc5638e511a690786697833b0a7636641f441cd8cf6269445c82511d4d03565e98034805703bc07881e0804734cc01181cd0d961b241d2820100563c1445a88bd05ca0b743ba402b84aa19ec69981cd0d96008c36483a504a200ac35e8ae908c611944d980d484032b6471640d5890a1734343831702fa2abc2fc8200805709546998387039a1b2c0118b870d9213e41d29185222e1aec3618eed22ce12147e084391f9240047c38f750dd60dd4128867b0f560c5c6978d33191e1a745f782af01aa1a740be83170cf6440c1178d4b19ee00ac2f884971cba17643c240d581aa43642268cb50dba282c2ec80e71bd103568ab90ef213a0f247e080d7087204ac2818e3b0bc620cc69983cf12361fcc58282510cf61eac15982b51a5e02cc19d85c9062e3c0c23489251fae2c8c14b8cb90c22205c40d82cb0de214cc8be85fb16160352242cc8f114a258a234d1570792035c21c85e30256140c41985730fde2c1484e8fc91fbe1d0c48d8925164632e4163881722b6206c50682cb21ee1bc4871853322fa1d7c8ba86c5195216f44b9445795b22e1c5db8b751a5e1f7c70d444b911a34cc64a8d2f15721cec4fd86d30f262d8a0e6cd33070e0954670855b0ab219ec12880230a762ba42328b87039a3c420bfc78d132205fa1fcc3171c290f4e6978f01138625ca1c3c2551a660e1c1d6c69d049219ec4d28dd0870f227c4d28bd903150dd67818d3d01da3c6478b8ad1109633ca1b0cfc1124a1ecc881910512b643dc5aa8cf321c61b543af428f955e080212ac28f04aa22e46998bd31d750a3e12a802312623a6212acd3300460a3c12a86cb06bd0a3e69982550046301c1478d2e86bf2e1c57285a7165d0a3e7628251117e2efa12ac6c91a660954603802284ab0c5c0e28d2f04a22d1a100ca0f049a30f20f0c39702d104063e28d7b1501008e08080231a66078464788b91b9505fe776817f0f19078669a82510c51067e2e48fd71f823bb436a8ca902ff24b440e8d93033e1b7a0b0c78d0b9232a2080c1610202094469a802314be0bec65a4161820234d45f94101804634cc08081611a6a34cc0808d2f0f862e8c39d8c950da607143648e2b0a420cfc5ca81db140e26520b0caa502fe0582080c0231a6607840808d771549040669981010b4d07860118d3303c235dc552417f9a5e1f0c69985a702fe1b3478241619a5e1f0c69985a702fe3c140e2816082031b3408041e1848632742d341af98d614220bfc8bf187e0cfc3a240ed97a21bd44c880ec82c30c5c1848c3f0f8a0cfc3a24101991e) (ReplayFast.packedGroup 6 0x34cc1288317036e074c3dc8aa30e562a7c1dd803f0cb20f2c12583fb01e2146a1adc67b0cd610842ac80e91d910c8e2188bac85d31f0c6f189ed05d10abe157832285f323b414642c79a6a11243448e791dc209ea160c04f0fa50ace5cf8a16853334d4226809709921232123cd3301aa34bc298824705310a9601f8e208537011418b885e853334bc69980d502c20c5c30980e704ab06dc18b817d0bee2a7c10940e981ce0952071c0e301d236c46a7428f862e3c82123c1b7048d046e364811a84ab03845b58b0a849709ec5098d33079609ec07a8bac848b091469a42478cf617dc0be8d2f01a20c5c1288929006e2a7c13f804d04250916088837f092504d63508ac30269084e18b817d0cf609445868d6b1546079626781df82f61cac63d419f948e0586697834101c20d6a08dc5530ac1035608d816101aa09440cf867b0d961f0c7348ac4833f058408d802304a234bc2fb867b0a9a05f42c585fb062e00dc4a583cf0b2a18443c2806104e5058606a811b0cf6008c6d186cb0d92058410982471a6a2e1c27c8d2f0a62067c447888d17bd067e1d2831702fa2a8c2fb8c89033e2e1c27c83a502fa322445f88b5117a0b946db82dd14fe17343d482070fbe0e0c125419f9d76288c6ce85cd0b160df439c872b04f61a9c481416181aa046c3648c89230a1b2c88b86bb0d86368c33d8023048a1ca48448eed07923f040e880d7087204ac1b18fc9213e1f9c0b087c302fa17dc18b8c7504fe0b0c04e81df1a6a43645db8b870ae6172434e819f176e1a745c383170bee05f4644867b13f622340f28299052e28443088a5107d22f645338ad3022231f431188b51acd067e7eb8ad51fbe067c3a1872720020b044fa82f9060222e40598c451d0e204c47e4213890a3a241d28d351969067e8449157033d079644689fb170e1f0c64484ed15ae204408a41df8bee0e046fe81d282c303546d1867b004634bc0be85f7062e17ec63a803704fe02740e98d35170e0584298833b17de02cc0ef8611037e0a5c1528daf02aa1f7c62241df8d3a34bc19d827316160fa46d78d7082c303543658245004634bc01b81d31a6a436484f872921123bb41e48fc101ae10e40958fc915b205840118d2f006e03546d183170cf605f413f8aa318ea17ec2fb833b17de0a6c14c82970c2209cc58580610ada34441a78d2f0a620d2c1d384c082c33f5c56a85c91fbe31e4721816121c6221c3a190011a2905868ab811b01aa1b2c88b824521123bb41e48fc103a2035c21c812b06c6008c394909f0fce34bc01b81d321b215cc69a87250fe22c1456c83170cf6368c0be8aa30bee3c0c36491850d761b0c8b38f87087e2c8c65c82c7102e456c40d8a0d059620bc378881f0a6645f48ba86c503be2ed42de87cf032e1bbc800816083a717dc33d83810f7238820cfca6b160a43bc84f908918f2459c8ab9091110e074c22c90e322ea45dc59190f7187617144f382c6827b039c6cc411b82361b2c06a411b823604f43e18a80827b34d406a86531abd046e697811b027a035401183170bee05f429880b3067610ec0be86490ca6195c31e858b01e6222a09ec3d319122f4c5d5411b97a6035408d82510bee04f41e98c89175504f618b817d0c7a17ec12a894b187a0a3c02282fd05e2013409e81ec82370f4c08d8bd31ddd046e06a86cb01aa194c2088b87004609143948eed07923f0406b843902564004281908907a6169c84f8c7901aa17247e484011fae3f7c3a1888716821eb41b18b3f1cd62bc41289117230a3c0c6978f870c922b7c0cf8d2f08020f4c578825101aa192456f867b222e008c12287291dda0f247e080d7087204ac3d6908906c640042818b3f0b4e427c63c8e6b0b923f247eb8fdf0e86221c5a08411170e32245e98cef230a3c0c7c3874b114e3ba410986ef0daa207c872811b21b20e0451e82b2833f3dd412385f70dd6067c86c881f21c6046a0e8c0d70f59046e8ab91670e4a10fc591882f03a22ed45a1877f02360792208c0d50ca6357c69a440187a62f4c5ac84010f2e2aaa200c0d50ca6357c69a43f98bca0ee41be842b08010f4e36480d483eb0cac4e681f4874f044413d43a3917e22e46f4424581aa1b2c3648b8b04fa09144f6879b05d2091c69a424581aa1b24365827d062e1aec36180231a5e0cec1d18cd50a6202cc1d38d35048a1f345698b6d1b650ba664483a515c60ba2122c3a50b9a1d2465988bf116a091423843a78d3a19ec18b825117de31d415787b9155e292c6c685f11b6d0e8e5c5894d1c4637346f487cd0f9222fc1acc5cd0e910ba62e68dd884fb229c38c424b8b062d6c3508ac315460b6409c41e184a2239a0aec4ff05d103560ae8ca301a9053e0a78da504f507663c7854482ab34bc02981551d71057606a815d1c4d060e0be818282bb035401181e104a219ec0ae81d703b210d20a7cd2f029e2cea109cf191e2e2b443d7884b0426332463d837d1541084e5688d5b0d9e290436f41e181aa34d41258d83170e2b944538bd3191207843e1884d048634d418b86ff067e10442a983591296121c04e8cad0425078606a81e11a5d092e06a85e702fa071418b867b0496154c1ac8251154626d20f0c24306761bfa06ac27d049219ec2bb81e11a5e09f412480d51a6a33445db41e184fa092433d81e10aee34d208dc67b0bee))))) (q (q (q (ReplayFast.packedGroup 6 0xe0418b811d169108566998c8f173622c422787c91cb20c946ed8a43042a31da12cc91d0f1104f609e8d2e8153113459c8e85015212f41a78ce284ab1f143e78612849f21bc5b4424ba1de132c492421393f6084a123c3350246327a122cbc91d51088e11589a8842f43bc47d4215952a149a109ccef126a22343cc8bf912da264c3c841f58f06354a0a6cd2f067605320f2c77d1096200a092cfd71dda3c042db812483bf22d41b641cd8a62278c35441bd8f8a1f0c5dd418d831a34ba09acd350e0604d20ddcd771a5d06d634c80af1d1906b669a83730f062e3c51482f881371df404d418391620e941ac85cd0f760b920b6c7c50f86200209acb130ed504967ef836882233c3c6fb8d3e82031f343e4868081db2f0435a40e3905e3a8206ac4cb087d018606888a880af25bc54340519eea16dc7e080ec809b34bc5cf88ea80330064026402784a2009a026c01f11323624355402782020354026802701c6015c0288ca10d820a6c0928c870d8e04440304125862e05b202bc0d5009a015c080802700a2321c65080e30cf6313c55f8e0d0d2a0184088c7cb1569018619485fb0bee044409a84dd00c1038e02887c10bf617dc0be867b1d7e34145d18d350a2211441c0869f10e2091442e8e2100c306d46bf40518bee05f41288a11062e06dc77b82131296013c1878338804f094469781010bf6035402681ad004e018419485bf08be14a409a80510d8e1b040928bd90ab61914586835508c202bc04e84bb01e6133407181bd1d75049608080d505360c5c0b640e38bee19ec3c48a191b51014602b80d500c201340138d2f020216fc643845f00a204d429481ad0bf617dc0be867b024a1f3c70680e3163a1f4c0ef8af5053a118405788c1037a2e1c16e831b013a2c240fa8a45188a212c4288d4316cd018601380d500ae040469781ad0bee19ec02687cf00c2321c5b681bb030606b43e78b6d190e0a6c0e68751074a2b8c18d831702da154c51141cd990e06b42fb817d0cf634d434f83811abe32ac6f78d651b3a19142ec8b5b183e2914534831b0b960a74152418386660d241d6869d1cde36cc05982b1049e176457a887f14fe060c4af41bb81aa015c0808d2f035a0734026416d82fa19ec55181e51ac5009e06a81011a5e01340d68d2b004d04d62fb8d3502220e0471041259a5e16fc19485fb0bee05f433d8df50aa60c4c0dd85b50f0e198c1be8d1f0c02183c092846b085234fc402816d0a3e085410b813504f5009e0be867b129a38b45cd87cf12422bbc5798d35004e0c6c1c08c871b3906b62fb828f1422038412a410184a20402028cd2f0cf61a747378e3f0ab201440d641f584f2111a0efcc870cf6198c58e855318a5040602680570202321c33d86cb1c4e117c58e8baa8203015c02680d50202077c7138c87170e13e45d583a51a5e15946d941df80ae013464381df134a07d465b8d3483eb36cc5d541df809a321c69a805703be2e8c3e1844d03ea1b242b541f59b662eaa0efc04d190e34d402b80d51a5e11341ad86c91b662eaa080c1010f8601340ef8b871a09077e69a8381009a015c6438e271aca2eaa080c0570cf601346438101115e269475386c91446077c68a8c8283bf013402b8101134a321c33d88af1d4e1b245d5856d17aa288c17581df1a6a0e043e780d101aa34bc1a089a5139a126c65f8b49013a144436b838c8203013408081f50d920e9424241f581aa34bc1a08de48203015c69a804d0702321c7138d651755015e0268101180e015a0e9c243062e3bdc143405780ae074c02680d51a6a0e043448ec1003a0a6c387405783a6015c41641d383a60404603804c83a7074c5ec81010f86013406a8d350d1207d47608c251d8a341456785f9037a2d4c00e817d10721b920fac55303a704040268c071abe34d2080c1d317b204040268553113d074e69781011abe34d474c8d2b01a906e620e870283071b94755410181aa34bc18b85f702fa0d046f286130ca61c040808d3482bb2d6c2e085bb1bcd015e06a804d00ae301c5e583171a6a1a242d1854b10f60472088cd350702057202bc04d01aa044402b81831a5e06e45c785bf0bee09746138bcb133e2a7414e8541198e0fcc71041b98bee05f469a868909fe1c145ec8859184e2f2c41c8a9d058e27fc111809d03ea128a0c1c55301aa06ec0dc80571a5e16fc2fb817d0cf60c4c12c837d062e060a0dcc04d146a044202bc04d02223a6469a85df17161f3c2f58d2f01aa015c4cf411181aa34bc02681b915ca094408841b9836e0c5c2fb817d1a6a0e0402b8ec114220fd408e86d90dc6093408840578d12357c3dc83790aae15545858056831b20fc1b5412da1de249208dc05114610446450828e80c306340be854d0cf639a455f8d230caa06e449d404d8236074c2fb817d0cf6091c69980d504a20c5c0db8c750d72007477b8d7d12962a8c12a827b04520184026837d0222160c09680f504960ca43258d470a3a0b22125cbb714ce1a7208dc1d31a66035408d8251062e252c04e824b139a3c4c4718ece84970354699824b02fa17dc18b81b7153e09444a58c750cf626e415a8339055e188c35d86c3135e10cc1be8dfd009e0952125c1d31a66091c5c780d518e21c7408d8251062e252c04e84eb118a38a20e9c0d5048e34d42fb8381104e19ec0be85830bf6) (q (ReplayFast.packedGroup 6 0x30520fac6570c9234bc58a833b04be2b9455380b313c62a0458787c5163e029c51541dd9a6a097c57281bd16e106b60158d2f1a6a34cc1af8bfc83532fdc03a41a78de2114415e852b22ce25620cecbc10e121dd4172402b9a6a00ac5638ae715c60672015c02b0d961f0c69a8b8716e106766d98aaa833732245e0807517da306a0ccc6d11bc20d4a015c02b1a6a25a20cbcb27165a2cac2a2819b0cb900ae01589d7114e1a746448d350f8607d44718c5b17b22f4c258402b8d3a097c69a87830f86065c0d68b8718b217dc563846308ca2dd4557802b1c36335c653881900f63112015c7c3035a34d45c3825f032e1a7462c8ac71aaa427c5ba8b97174a11942318aaf03ba1ca488b8eed07923dd41688b250f5a43bc01591671386400478083f90a060d443fb81991eea3bb41e482d1164a270c78083f90f5a400428183510f8606b469a8b8704be065c34e8c59158e35543fb909f03ba1ca488b90ef0056459c644878321b218845e08bf706661cdc3178c5b21120b9463c88231c863f5c092842112ba361487b87b316460ec4407843b073a1bc42288dfb141a17bc881895b10522d54679881f06ca08fc7c34199a2ae06640ce83391bc906767ba90011a6a316456385f7033a0fbc5088b0c833b3e1c77683c905a22c944e18f0107f21eb428183511a6a2e1c6aa87f7213e2dd45cb8ba5222e459c3c1822d033a0ba4844419d9dda0f241688b2513863c041fc850321b234d463c8e4308422c140d3819d11b2187c4ed89d31a6e06a20d3c3c905a22c941fc850318f2390c2cb8919101e10dc21d895d073a361437890f708a21ecc53a41998bee34d45c390ef0f0643640cc883f0e36069c622908913b6274c0bc8c791a6e000c22c423f867237920eec25f0f86065c34e81ad1a6a2e1c6998d55158e31620d6c7c3032e36020d4ceed07920b4459289c31e020fe43d6850306a22cfc1a18b05101e10ec1ce86f108a232e459189251c862f1463c8125213e27ec3aa41979a6a2b9415285f708be34d46678ae517a61a7412f8c890f060b24292819708be0a7411f419785ea17dc69a8ae504be32240cc8197107e1cbc0d68b87188e3a0c236832b009206a444281dc85eb25d45c38c4715a608b43b582f5170e149446c8b5116aa0cac0248e6314ce12fc44280b10722380a17ac28d057e1ff45128a11129200c40778d70859334d46038d32854b34d45c38b7083bb0c1c45f81dc847f17dc508894883bb128c4778339120100ae0158d3512d100ae3e1825f00561a6c69a8b870a9a0fbc1f689770d05044643787e4805734d46678ae50f060bd41cd8aa718ca0cf42fb825b148e00fc1648a810736319412d8a470386153411f869b04be117c4c282a500560774268831f0222301c213433d876e2a0217acbd3006a34ca11fc61505e9019e1cf8fd7038e068411f900100ce3e1a17ac33d05e9109e6998603085e109a251c33f13ea23ba24ec6cb09e603c407788610cc1115e2658a0d12b243bc86d82170e4620a440a824b075e32e421ac817057a10d2224c8751b0a123406a8456886b112421a82ca889f113c15e8435073a1124310917889371f0c5404497921a0a34440898e89271f0c5c38b7a891b132c23f42f98bee19ec0be80b900662a8c17c827a88b30d0c5828e4308b112266798a1f131225ba242c7c317262f1443a90db12ba2e1c682909e88af2c14591845688d737ec40b843b05961bc4310845088d304044f68c6915ce2c1a22bccb9132e115c2288a0488c31b2c0db8251062e158c7094459901e249421d8b23073a32e422886f0802f005c0df8846857b45fc15e4457a2fa1c82228d17d0579113e8ae916a889346146c8443ba30a206a21ad1850dd910a63f587f2884315cc3f9441f9cd61fba20ec7eb0fdd104673587f088031fac3f843f98b6e1c7a1e7cdbb21c90d864638360829f053c6974223879e088a164c54f059104260848d2e87eb25143ae43f387f218b20adc6c302b506f63e781bc870f1b2c1c340cb9af6032a009c8b917850036009800c87af37fc013425b84b637221e9cc6f0eb50c0e4a183028253005409443cf838e23421e1c2491d7e1f0c5d1837f062e26e21d6c8e11a690e9e36581e0871b0d44419437f8d96045211ac0370bee2b04139415b868a056a0b5c037155e3952051cd33006e0e4c05188b70f3a14c41cd8aaf04e6132426184c702d60f2c13d823500a6011403c841f02a21cca048c3171a0e286c0488aae801332340044379870219e42fb8ac1006e0f420c8c86f06f101560c8861700a90de65cf89fb0f861e646e68ab30e6a1fb43df4373862a375a1b6c3810bee35b468e436b8cfe0e043dc85f71a3a2abc6db4369971637321adc2c31d6a05dc14243558d921b2c7598e2d1dfa3c12071c81f01c50cd669a8cdf0ed106d669a8ad90d32291c1f481b50f0a2d1478d43339a6a337c5718d2c865322dc01b8a46864b195c1af8c0f1a650c4e12f8bfd037a2dc2080cde302023aa20a9c25f06761a6c5be85ad1b9205a42d88b0b015a029c2c883d704f6054c06385ae84031b2c10042f986fa3472175c4fd0f61012e025840282d300dc0b442af9c5e0aba164cb910edd0b1e1e18e9a856b21ac0b442af8e26237a117c22f1cb9071e0e38438845f08bc50642a580560e5c6e4830903860e6c2928c7284bb) (ReplayFast.packedGroup 6 0x12144ae824b16460ec40a791170e52002426590ef1f0e3f5c8008eed0c4215bc4078a8106f6436c50f8d8506ca43dc40f8a0d042e37ec227414fa2ae32e454090db1b0a43dc506845712b2207c21a83650e9e45e209ac06d0bee0e0434e844d0a1a097c14e8afd0606291c5578031016e00fc6fe88f514ce020c216842f098e3c3c15041338d3a002422680bf04be20d407880ef10a902fe3e180091a66219c10d873b1746291454780eb04be113434e80bf0d962c3c1bf80650a320e043d185f70cf2114c1cc8bd9119209ec55482bf13c606c436d40eb97a600d205fcd330012113434e8549006a22ea053cbfd0f8634ba050cd2f107a0762039c3a10bd101c68ab813880db1564231864080ab153402a85aa80d30584298803704c2236c5ef88010d3a02cc4478d6f19122ccc1e640498802254c214402b8d9609446048cc509e1003e69780b300e2373c1ae4009801234d45c388a7191200ac00786cb1a6a2e1c3e48ae716e100ae6298bd717aa0abc2e6400f84a200ac6978009001e012444688a7191233845ec855b0ab2316c585815906c1003e01580091a5e012412f833b0d3a02cc62c82a708c6119413787d3001e32c2024c8a719122f4c62940098bee34d40158d2f014201cc5c3803719121e0c298815700922b6403486cb0676002469a8ad90f06156c0b98b0f163e301466c400987d2291c0da829d02c2038405787610266017c0048ad9163e2c3a004ccd919ba0774446800916b20b945b1818f18ae240c4f485d304e204d2034cd3515b21e0c19d88ef1cbe1f140758b0d16ea2afc58f84448093069c6448d3502ba2b9c039802b1a5e00dc05f8157014e2b8c1728c5702a62ba4034888d0a6217dc5c387830092069c644815d1a6a2b9c57182e502a62ba4039802b1a5e00dc0ab80a70bee2e1c3c1829f037e05cc16e8c450ab606fc697803702ae14c434e80b302de03cc0aa814f04f60b9c57b81a919f90126523801502c20384057876113c204cc1a5806d00be240c02482e3035606b42e6870d03da08cc13d838b06fa18d44de404988e20cac74781e500921b843c441dd8d3a09d415341b58a9a06d20d6cc891bb106ae2fb817918a609ec5ec838b06fa18d451c84b68353017c38641a7805634bc19d415d991205743e287c90f9a17340d3802b1a5e0cea0d3cc53117e0c5c238418f8f9a1f242e68c891bb105ae2fb83290aa21664308415d80e600ac697803702ae029c3658d35170e2dc20abc26504ce291a0a9c7cd13f9029e039802b014234bc044855b0f6d01a6039802b1a5e14c405f80a11dda3dd41688d3520020f2419b895104be0cec5fe869d0166335428189e302d6029c574806901e609ec1a5804505ce0bf467e8b0a814f17dc6978531067602cc34e825f13c6069c0c791670d761b0c743911721de455c01b8f751e06322486c8d3502a61a2c0ab86bb0d86097c697833b0d3a02cc15389e30a622e1c5b88b0f074a26cc3e28aad0b9a30344ab834b014e306c063841b02ba09ec6d387630b19055e84f87f706862c140ab90890fa20d2c053827b07161d8c6df8da70b19055e3948c791c8643bc3948eed124a2c8c65c81391382283421d90f705963614378895d08a245d48bb86c51b7e170461c8157055a019a0a9c25f1a5e0cec34e80b313c614c469a8b870f061dac4bb8b710f8a0d2c053815282d700ac697807319aa0cec72f816a834f44148818d391a9613641a5804517c1063e059833b0c860ca205fc3331a6a2f0405f86cb00ed02fe64483331a6a02fc57382e51b95060e87b87b3164617dc117846a817f34d40158d2f0f06094469a8b87002606a2044ccd5194d01de1d28aaa80e700ac6978c891a6a34cc0c78073111a01dc1d281ad03062ba457182e51cc22aac51185cd0e1a17dc6d185fb062e05f433d8d6310be07bc0f68c7b06fa240c17e8aaf047602fc044827a830734cc0c780771a6a0e940d68da300e622345c3802b1a5e32245b889b30f8a17345548ebb0f5222fc1c185f71a4205f45088db7104e081c6f78d6b07d202245ad41399336270421d81a7059501de050802b1a5e097c19d8e1b1cbe039c3e940739a66063c69a8b87005634bc644878304be0cec0fa8183074a1a7405989e3054e06b42fb80731a5e0804059869d06762e1c6448ae915c6398455586e917ae01dc717837f1d5608f413d834b05ce0bf40f8407396f22dc425089b303ba1f142e68cdd05e604e475d8c5d155201cc45f8a45088e0c3c13683d506562be40d5843d0a6d07d6050825f005634bc19d8d3501661a7415381f515d209dc33341f5805634bc69a8b870625077669a83a5035a34bc10080b304be0cec34e8e870d761b0c5c38c890f061dac5b884a1152225dc58789b30f8a04e41a585cd00e6031c13d8aa9047a181410386510c7605745be41ad97820ccc554418f805634bc5fe415384f60e2c26a8dbf0765028669a8ccf17a600ac6978c890f062b940d68b870e5a1dac0a98bfd162a2b4c0ee833b0d861aec324863d0cae194c0508cd5064a3a5455380b303ea0d3c1a5854301c208d20a9c1ad1a6a2b946678bd3005634bc3c1876b045a2ff458a8ad303ba1b0c35d86490c7a195c32980a114e229540fa40a19a5e0cec12f8d3515ca1cb40c78bd319121e0c677871500020cd4102823516fa02b40508e8702a6))) (q (q (ReplayFast.packedGroup 6 0x4740908bd3089a097c0b68339191213bc33c886d0bee04d46298aab116a2bec093879b11de3b9c1078711009e127c0314121823a113434e8a2f14de262442e81b70bee397208ecd2f100233541308b0a822f400477683c91eea0b4419b85032112427463c8d33190e049488b800d036e002412f844d0d3a0474591824b02460e240598c8b13c607fc10c81211e060e7c78b87af1c2e045c6f44123a13a08ac80081a112ba21d400e8152823b1a7412f90011dda0f247ba82d1066e140c844909d18f234cc092911712a22cfc006822b0012132c877814f023a236c1308c8b13c6223c0a69089024a04740a78d3317461f0c006825f0d3a278c13080090a1a113409281b7022a0e0462c8cb50d8615640328b0b18520dcc2378123008a110c675414d9e0605343a3841d083e25741408066824334cc5d1873b139e1d94374834f099211bc239843d008a048403c415380322c6a0a6d1670166143434e844d04be321c0db80ad18b217dc65a86c30ab230945858373029a203c21d82cb0de2114465c915717da15e460d883908de3a8a0a8ccb90876114437882ca823b053c88b8d2f023a34cc1e1800c823b400477683c91eea0b4419b8503213a31e400484cb21de254459f800d045634bc4e18f0100ce257420e87470f86143434e844d04be34cc0db90db18b23c24361916700ca01c46148a0d098e047487b83151cad053e6998bd30069052622681b704b904965d8800d801202b400688a71912314a071c4ff024902fe12f844d0d3a0732056cbd917a6097c65a403999122f040a4400d801a00e46978bfd027200340048381007234bc5fe80d5015a2f5c5ea8e2f017e336c09240ad801a17dc00486790702038c56080391a5e2ff406a833b19122b4c05f8cc119b60ed424f8c53161602b445a834b151a138209cc3690f921f341ac85cd116a1a1c54c8848824b083c6e640bf807234bc004800d17fa02fc06a80370105046606a85f701de3acc5eb8bd50b9a0b947178dcd1a52083c20340e38012003401c8d2f017e2ff406a80e319122f04569811913461a1c45a8bfb17da2124625829d111e184424f4119801a00e46978bfd01aa002405f80370bee330404140e384be39dc1c9845b02d1035669983c701de3acc6f940bf801a002433c85f7070200e46978bfd19122f4c2d38d33017e0de45608c53117e03543298d5e81ab00dc2fb838117fa0cec286825f037a397c42a8d3b1b9a127c3478697135e3a9205fc4ef191228cc5de819317f6162201cc00d00722ff4159800d00722ff45db8d0d0f86002405f8bd9178237341bc808a817f003401c8bfd173e32245698a93017e314a045c20f091630a2041c25f089a1a74059853113c6282c00d80e1011500e601c800d173e1f0c4e18f7520023bb41e48439066e140c4a88009024a02843de808301aa3c047c38fd71dda0d9460c891919e6001404b8317027103561598bb721b6445c6869089178a03c48b383a10bd2123406a8b2307622edc86d91170232038c038413982fa0a2208ccbb71a1a1f0c032844d01de30a45ec8bc1091503c612f8e7713320e4c12d845b1c6a127c10782b481df2b4c75d88b5104102fe45a8a8c8107002465d8039801a1f0c5a586cb00121154686825f0d3a20d407880ef10a900360068d2f0012322434e80390f46156c2ac8a2316160e8a03fcbd315f62bf4555404197821abc03b40399a5e02cc12f833b0d3a2f7c2268bd3006a34cc2988cd5039a0114029834b1d7203845858039155e01ec2fb81f2801b02fc39487c30012132c8778f871dda3dd43759001079210e419b850312a2097c286844d0d3a28bc03f86cb0d86053c04186a3016621f442781cd008214c401b8a7122ce0f2c60c804500a628dc0d080790f7a046442281511d06363486d85f3068604e4672809d001a282a09cd117099643bc8448b81090a104c12581388107053c03f86cb222e002422680bf0d3a28bc39487c313863dd48008eed079210e419b850312a232247c38fd71e0204943de80831716356428c8a1705d2455c84f8ba51312436c78487a31c76287c8b38bd906ca398c3438d8b08da31b41e284488273427c591895d0762361487b8a0d00e311ac03840839dda0f2421c8951066e140c3de86cb222e1b0c226869d145e143412f87290f86270c26590ef1eea3e1c7eb90891726121420f824b16460ec478487a300da459c5ec855b007e02c453384c5046e0d941d0808322ae04e450690f71b0a0f3c86d881f170e3412041d11708d6283487b8d8502a60f3a01fc5f70702282c557849f007e37f410e8cc1085a10bc1e58d9501060b643564153a1b6207c3578076829f01fc36587c319122f4c09980bf001201fc27786530bee049c45a81df127e3b6420b4133971617ac2ef8dd8824f17dc1c086530c7a1b2c226850d04be1f0c2558a8109ce202461481790986131c2c782ab0b723c3a03fc009089a22ec004844d017e1a74517825f09de04cc19d8bfd1c36397c0598cd5109e07345388089024e0464557807f0796011403c829f168e19b40f38abd08f611d41fb413389de1f0c6448133029e2e2c2f585df1bb5053e12f80090c12459c34e844d1dce04cc88b90011dda0f2421c8951066e140c2a480350fee02fc39490ef0996427c4e18f75024a38ec20f8f01145e1f0c7c38fd72112) (ReplayFast.packedGroup 6 0x1c08c80090702026c33c85f7089a001c0068b15007e14c41c3806d006e08d456581390dee02bc53d80d50cf2113432986490f2a130423b880881ab00dc03686f70bee2b04653403f9a66085406a8d51058e00fa08ccf091a2235445988b291a660cec03682351cbe2c3a088cbc119f62b4c5558687109229245f48b3c82130cec09e409b8012026c1c08007021219fc36e806d0469026e52f809a821300241c08d6501363ac4699409b800e0034004809b111a032e78485f70702113436e8a1102fa35ac5868a0b1dbe3bea051d09d1a66107420f8e6712b9026e004850d089a001c0068bd319e2026c29883810bee01b433c80a301d20032051c23502d632244468acb183a369c32686490d2a329472f85bb048d026e6998bd3006902266998c87111a27ec453821b0c8e2592031c6991a6614342268e4702b6028a003c0070012018c00680891e1234bc3cc8b9f0eae33ec3e18c89034627ec05088dd16b21734566896d092d02264858d33089a34bc5cf87c3162a17845788a771852122c2a6808880c7001c0068009077a2f0469787c31912343412f89fb0d3a06440d2849d1395001e0038009070235946448baa800f00242fb8111000e21b434e829b003a0462003c1111eea0024226800d2002001c34e8a2f0211001e00680070d9600240658f0900c634bc4fd888d191228043e18b21159e13e439d86bf19da0b945c688ff041616241388ce880c7427c64481110e52459c69789c31e023bb41e481c7164a3dd41fc87ad2002140c1a89117099643bc50087c30f7a026c69789c31e023bb41e481c7164a3dd41fc87ad2002140c1a887bd001a27ec08887290012032c7849167000e1b2c88b844d099643bc50087c3170e018c1748d0522ae422484f8c79090a107c1258b05164632e44e0843b05961bc4228917522ee30c461c8c3b186e19747418b03172e1a74517896f1769026e86d83430e46092c59183b100e2283487b8d8512ba422438d8d590e9a455c65c89c108760b2c378845122ea45dc6188597186e2c0c04d4111801234bc003844d0f860034699844b174601940db837f04b9032e00386cb1a5e1f0c32981110195046650888f50162291a088c00d162a2f4c2fb80090cf20e042268c8909de03a409987951012314c10788b509a5032e697800d0196112a084cd2f0f86270c7808eed1f0e27ec244843681e30dec13d406397820034569811080571a9469789fb19c61afc0844007800e002422680631175001e01580f1001219e40038df0821332244b68d2f13f6042452281fd059d001e0068d2f111a32242fb806d001219e41c0844d17a633c40748c1d1582313462984ef001a1ddc49a89fb191217dc50087c3117e22d417284ab0b122dc4134898d04d62e343888cc312f23504493809d1606201c12c800681e30024128860881d313bc127402b80121134697800d089600ac06580e917b223a2074c009001a34bc225802b01963c2407886a501d103c63a0800881d334cc6438d2f043e1f0c5d1818d111a191c39d89fb01d20a340fe8908819734cc004844d001a2c547608ec5185e22fc12e402b80120034225844d036e032c01540e99a5e34cc5d18ab90f2637b2065c00909fe34cc0068b151d820522044cbd31a5e32244fd8d450425019e6f5812e807f1b2c1cb82de801b003401f806717fa04e2006cd2f00ce00fc2f0800d00120acc0db825f0d96032c2ce40838796061c13182a880cf00240338c89015a2eaa033c00d01e203a40068067001203c4044808281d306dc19c84330bf603a2041c03710da17dc0db825f067201b40598cb50a62020c58585790235022601f800d10da019c078803701121b2c08e819e81e304848ab8009007e02243658d2f00ce0e0433c811d01e2459c84490011dda0f247ba82d1066e140c5db90db001a08ac1c481a117261f0c5cf8951167e445c39480a10232427c4ae844905322ed2090c009007e02243658d2f00ce04743658d2f01e22f0468b87c3173e065c587411d8f862d2a08bc53101c22c2c24f839106463b4a05fc80f16460542044c00d06723792033c03f00ce1b2c06a4067801a0ce46f2403f807e019c63888a71c51019e00681b70d3a0024226825f007e02240b6811d145e17dc0338a1d1312217472e4089801200340db825f007e0ce4699886d017e34cc0568c25152e321c2fb8679036e1a74226825f0672045c28c87c3075602244f941179a5e02cc61188651cb902fe6c08cb50a3215646978b0b08650226195853c80cf01b422686cb106a215c58b403f80ce00fc004825f196a3a22033c03f00c72f4c6448baa807f003408b8729024a445c8008eed07923dd416883370a0608ac8448009023a270c0448f0100ce00fc5918485049500fe8008eed07923dd4168895121120cdc2818b3f022e1ca4877800909960034115811d1386022478080671726107c092911700c61d1c226869d145e143412f8729222e422426590ef067202fc08e844d0d3a28bc286825f02da0ce45d1806d18b221b4361837f00ca00fc4048187080902fe84f895d00da31644368f090d86459c01f8071016210145068a67030e43dc2378d851dae11e486d40898a1a1a74226825f036e33541308037017e29c4585808904e6011421884c3098e0dcc36181291a7e11f423b8f0680c70024092800d022e)) (q (ReplayFast.packedGroup 6 0x34cc0118c25180e2f2c69a8ef50cfe13fc175400d801a001c52f8026801b003469780710f86025c003867f04a2143402b86c30566028c6998eb50702038c1ff404d800e009c00487d71a5e1f0c4f8804d11221e643ac8321140233ec5e088b901da068c4a38a5d167a2e6463385db1c61029e0038027190e2e9a051c90b0011015e697800d012e2e7c3e1800919f6015c006809700e234bc5db85a71a661784772820f089a202202bc0571216002202bcd3300ae001c18b82510cfe0e4c724845b155e0be2038c071001a025c36581e11a5e00243cc8cfb000e009c5e088c31a2e19744834071814634cc006809700e2028c699800d012e019e003867f08aa09440538e7f07961b2c27f800919f634bc0138bc105d601143e18b9f0bc20fec2fc8c9300ce015a053cd2f12d1028e006890b0011025e6978d3512d101ce64482fe801b001c0138a5f001901c606889ca801b01cc038844d000e19fc12880971cfe028c038800700e6025c33f8251089a39fc0048cf10019028e17d857b0d4a0036003867f004e2f046448ea905f61ee42fb836d1422003452340579a5e002400380271782322444689fb11ba015a04bc07300e2001c69782510146001c3e1867f0012009c5728ccb095e263454086cb09fe001c18b802717823aa43438aab0bf200046608dc3189a09ec04b825681470bec65a40899a5e113433f802b0f86001c0138bc100ca30944a785f912c233043d8402b800e09440048d2f0f862e8c226867f004e2f04603837f0e8239240154071800e009c52f8071000e009c5e08eee810709445ee4071a1de3bb41e480071f82035c7808d2f1386071c09590010a0607441a680731a6a4364044809b0fee427c7ba838900a21c8c210872901061b2c35d86c3222e001c18b90ef0012009c6448469111a27ec844895d1b0a43dc4788b23076201c40c18a0d02fa17dc0db88bf1ace352a041c089000e0944004867b01061eac14888ee813734bc00380271782321c04d8af5156e14fa04dc0070012094469787c317460dfc01386af1782026c6438d2f0f8600245008007004e22344fd8ced0d7e1cec420884305ca2d8c57684610ab9026e7288ac71b7a00ac62c4089800e34bc0048d3515ca009c6658317170e09442578bc11556289c315809d129501ce6978009011201ca041c251062e17dc50882c1129501ce00380231a66009c5e08c251d7617e445f887f006101a64b087b08063001c0138bc11a663aec45f8d2f00622ad43578ae705c900c63e18d3316da001c0138bc1184a008c69a83ad0cfe019417584f880332f047584009800e00240138bc11ddd002612480190062002403980070492002401883491bca2ec414780690f8a06dc0138bc1184a029c1d68dcc80e70d2445680b30d3a09840394069800e00c400480b300320d240138bc104921a7413088ad010601a40038019089a19fc0188009069209244568c8b111e1a743328619004e2f046438c250bb23bd42378a6917da306a041c0731ddd01a600480690062001c05980190692009c5e082490d3a09844568eef00e734cc08b828e80d3001c5528026807f43bc26580a30e52107a004c007004e297c01f8019000e19fc018886d02fa17dc3dc81d314220e14004405596de01c201fcd331a5e00fc00380311a66009c5e0889f176100fe5d18019000e19fc12487c30062009c5e08055190e00c400380271782301c27c8c53007e309a02ac57706fe3aec6128d05007f22fc1d640198032001c0138c891ab100660038019004e2f04777401980620ce41248d351762379418b81b7061e1f1400c80e101ce029c6998007049200c4013869d04c202cc2988069176e35ba00cd0d921123bb41e480071f82035c0a090010a0617247eb80310672379404d88f70e862f1418b8249036e0c3c3e28bb1222e08ac0e88363167e34d46978039176e0f0c36a90ef1a6601cc40f869d08421ca487b8829003200fc3d983af0762020c02a9166814f001c1248b870062009c5e0835716e230941bf8ac71dea039434e80b31b35020e01883391a661b0c35d800704921a7400c8083036e0c5c0388c210c7a3adc31887ab0bee05f41c58a9f0c4500e600380271dda00e41c4409b800e009c77682d1007300e47ba408b973a27da01fd09f21de42242e48fd70e86361c01f4031800e00c40138bc11ddd013e003802717823bba018c04f0062001c6448027178225ac18b8243004619fc2fb817d07021ee417d8a1112663b7c62988bf1b6e0be41438c4b01ea223c3088008809f34d40188007004e2f0418b82431296027456c8b8717ee1a1a018c0071912009c6ac8c89000e009c5e0896b0bee28440be83170486008c33d8c9b00da1a745f780310f722abc5238db715d60a4c47a4031800e32240138bc112d617dc50883170486252c04e8d35170e013c00380230d3a19ec12180270d96117c053870b00fe19f4018404f8d0e01dc5718bf6807f43bc01f40318a4a2e1c18b824319361b2c22f894b1dc60ac4243804f006235c201fca0d0bde0adc7254007800e1f3c7778b6d1b6500362fb81730c223b7c7024009961a127c1e88868800f001c01f809b001a1d5c4378110800f003404d87570b9a2f545eb8e2f0012001c057838717822f641bc81391b9a2e1c04540af9a662e6c33a403f80120e0404d8679001a) (ReplayFast.packedGroup 6 0x1bc4538c89111a033c0334069991200746294067979a2abc19f80451125019658280be80c7389c69984831a6a3ac45ea88a51c5e29fa02bc0f30571015602184311a6101462f281c910b60efc459404f883203da026c61102e6223c0fc804592262412020cd2f01a6228c6974023804634ba01fc25f0df227142ec81c31c6500de18e80d30676193c2388bcd117e00043a48bd7006d00e66448d58806f38bc1b4403184be328c7088cb4805f2e8c2558b650ff21be2015cd331a5e2e8c64787df16ca22f405240279a5e2e8c727402382760dd4510401d8ef62fac2e6401981a61f7c75e8d2e802f260c106401393d60c22006c0070d92001c2a9800d1a6a1482006c251170e001c2a98c4f001a07142e7400d95ca001c1e08d0b1d3206ea004c77b00e62c62003c007004e297c0038017001a0074128867f003200246448013062e009c4d188b502220a7424f817104fe0274233804c803b001c00c8013004e34cc01183411a56029c1aa8de4802f34d4006801900560edc00b40198062004c003801d0dba0944226867f001a009c18b850d00320eec1da849f155e05c40178a5f0071006600383170062094400e867f0026009c6998023036e0064683803680732d3c68381f7007203141ec83df0be60b5a017c3450d8600ba01cc1ef00660f6c1f08b4c806300742268013006214c400383170cfe094436e800d093e05c413f848114c100c600980311a6500760038013003a34d4695831704aa2e1c0138bc116e22b8c03b402f9caa0344406402b805e004a00ec0070046009c0068bc100260edc6448d35170e01dc4d18ae300d5004e006801d1a660edc6978013173e001c0138bc115262bcc5778aaa803b004c48580088027001c0138bc11dde43bc02784cb008a436c0158d330e52427c7768d2f13863c040e383c9000e3f0406b90010bc61f9c1a1812b0a0600fc0db83170a1a004c226800d07760ed46d8867f1cfe0edc88b801d0f8600e402082230e46092c59183b100aa283487b8d8512ba42241ee83e707ca0f8c4388a7d093d01160158d331a5e00341db80568057013c0158d2f007e113433f8013036e1f0c0038027178230940328ef500d100fe02784cb003a43bc77683c9000e3f0406b8d2f13863c040e3812b001a009c5e08f870046297c777817f0e520edc8008051222e178c28187bd008a427c71d803f00ae3aa486d90890e4625741258d85164643dc1d88a0d00a901160038023001a00240138bc1008a2ae42098415148a02dc6718472809f013c6998d2f001a0edc69a8057970e001c0138bc1122e01da027cd35003a026a022cd2f00122d7c1978ab8803b003469787c3003a34cc19e8d35000e19fc5b683bb076a36c40138bc11912297c1228ad318a6024445a84ab09ca2022020cd350cfe08a4113822510ba1b944b08b730a0e1a344c4401d800e2a940134013800e009c52f801c801b0034003831704a219ec5f7400d800e009c52f800d000e009c5e08eee801b01041288045009e004c003867f001233ec69980271782113473f83cb001a0d3c1cd8d10801b00346998531001222340098007004e0d1c21280530f620dec61585931df1013e0208d33001a004c1c38045002d0136004888d019501160038041001222340068d330a62004c0138bc10152018c1e5804519e22b2c77c84251856014c0784045801222340654041801a0104009800d0012223407580ca8083001c0138bc11d7603bc45f80c8806f0c5c12a8007004e06dc5e08c25006e0eb47554037800e009c0db8bc1184a3bd4237844d14c100c60038027004634ac0204013800e009c52f804f1a6a00c40098017800e009c5e08adb00ed004e003800d005e00c42988317006e009c0048d3504a22e1c5e08ad30026005c0098007001a00bc018804d1a6a011434c853115ca195c2af879d1e3e129a00bc05700ce0fa4328863b02e2005c142829680cf00bc003802717822b4c01b8d35170e002403388b505ba01ae5b887c50745019e4468c89178201d40338bed1839019e44686a50cf6066c3c2834f1cc9015e4468c891a6a2f046788ae51996195c3248acb183a25f425f806b14b616a428a4013800e00346448027178209440098c52809b001c01380411a6900c600680c9117e001c0138c891782314a017c0070046009c69a8d330d5e2f046958076801b013402b8031005e00348b380071a5e34d45cf87c3001233ec0138bc113f61adc6a280a111222cf41a7850d062e094433f86990a7239f4361859b06b60d9a026c04d005e34bc5cf8af115250136006916700ae34d41d380571a6a00c4017804d00cd015e0178d2f092500c669980a3005f001c0138a5f000e00348b3802f0062011618b825100da1af417c8465155d00c6003802304a20c5c0db82f8805f34bc0178031001a459c003849b1a6a0e4c226867f062e0944066836a80631f0c0038027178234cc0118c071a0a30945e583ac805f00348b3802f00620e6c292845f001a459c34c84b5016e002455c8c010b361b2c2a34031800e009c5e08d330046321c62e8dcb117e3bd4018402f88be00348b386991a5e015c29286e700e20b34006916708be1a6469780570dce0f2c4c285250736002418b80eb13f601fc2128f1f00be09ec48f8045005e22fc46640719a5e301c0448d3480af117c00380271782)))) (q (q (ReplayFast.packedGroup 6 0x34ca020c00d1262117c06e80408097001473d8aae808319ec3658251163a21cc3a44027804e05ec63d403f849a295c139403586322abc1204031864e011c2f68837016a013c3c4402b8cf62092013c0bb0181005e2c580771bdd003e5c4850516e1001600286cb000a19bc007806f1a66001464788b9030a14a41708d60801f34cc647831d000a03745328071000a037412f806f1c3634bc251887314ca34cc6478ba10bb2314c7738caf1a5e34d46998ae5174634cc39d8c8f182e34bc39d802716c20752002c00f000a32f46c1800f800a2f4c00b8ae5112e003c680802b001e3404002801704be333c18e8c8917a62b74035894318a62aac45f80010c6e0c3c19d8bb71a5d00ae0188035003200aa018cd3300c62e1c3cd402b8d922992007c005002e097c2fb8047063a01bc6448bd3114e2eac36481c517fe29945448d2f01b2036c19f800f006e291a00bc0170bee011c18e800517a634d4287867907022b040158031000a005c69a85f7070219e4560802b0082169c699403180fe1134699808f006a10642a98bf100961a12015cc8917a621ec5d5850f11ae014200bc031063a00ac00281df17a600fc56980e90d0e015c2558d2f0f36083c00b403f807e1b240158a6501b2036c0fd4031805600140ef8bd31466094c4a1806b15a61a1c555884913ba0e0c018406b8d922ffc3d38d2f0fbe2d2a01fc00519122f4c0d7402b80de00140ef8bd31a660c7401f80350d920714015800517a634cc01f803517fd00ae12f8a65061a0cfc015403f800a34cc18e8af11a1a28cc6ae8d2f04a626c401f404180fe34d201fcf05117e3702018cc2d0441005e11085811912296445f8dca801317941dc83770012102438b400f9a662e8c24c8731002d002623183770b4900160048031001222e400780051912288a007c553000b0024002831d1a02090412f830107d500166448009117200142a98a22800b00244e4806f191222e4042800f010a0024020800500f5003e69787db13be24e462b876d130e1cd44678c34800b0024037825f13920104068803f067634d456c806b030222e4043808b07a6322434e85310166278c51f8daf1d0e0a9c619827b00be003c00286d1121e24440dc828d13561dcc59a8f0c810f322445c805d8d3a02cc51f8e8700b901ee19d806f14be00fc4e48c8904be1a740598e8700f61f6c4ef87c7145901ee19d80d10a6202cc09f869d04be278c5ef818100c609ec03d87631b7e19ec2c340858012360a035c7db13be2e7c49b89d91565010669980410d9226fa020c0411a69013628985f50d76040a01fc9ef125e22543f087e30ed900de0df804c8013389c004806b006e297c6448d011ab21ffc6998355007d00de713800900d600dc0438d2f173e285c3ff403f811200fa01bcd33191e17dc023831d0cf20e0412f850f1a1a239469780d30676025418785d9006e1e54495406b9c4e00240468c89010a1a742268c81015a01ac51783bb007a143c18e85f703861ffc20185751ba901ae0428c8101b600440568d3310ce2e8c39d806b1d76291445a8ded0a162f3419f81b2811b01ac697408981b2036c71c4087806e1ffa03fc5f7008e0c7468086790702143c226815f011e2abc24f88cd016a012a035c0d3089a097c4b3833b196a15645e64041914e3aec45283a50b99002669a8009176e010469a80091c4e34bc069831d067611c445f8ad919be01d45fd8a908073034c03f40098112002469a804119be389c0468d330072389c52f80408073340403586bb0d8601b42fb8047063a1a7412f8c89178200e404b88bf038602441788aaf1926268c1f48c63010e02c45fd809d054e299c358809f09b60f2c0f685810e2d025e680806b0d761b0c03686370bee011c18e825f03de02d418785810afe15e41988a51077611746fe8771081e102c1e580ab09ae12da046cba31e0a045445e88b50faa0b740ce4089801201047138d2f00af0cec069831d00ae11c469988bf1e0901060208d01063a17dc2fd824114222abc0468c6280cf103403340778706383a034c5f9149d010669a8041176e0c747138d2f01a60cec23881bf03860fa4744818a8083097c69a869d008201dc7138d3500822e1c03440779a020c742fb80891a6601b41208a1100ed01ae34e825f18b2118c03540699d12320c3cd40578d3a097c19d80b313c614c403482a7027e119402b409184be0bc42028aae80d718dc03540898f862e1c5d18b7706fe2b1c62c407f8676294a03bc7a5155d01c612f8873060e271451183ea80830c647138009008234cc647825f1a5e0cec5ef80d31a6a11c445f807d18a6288c1d28071052a1732038c783170e1a7469780b304be0cec15380d307d2294439f868b09423aac57187cd0fd238bc0f481eb07e1010634e825f1a5e278c059833b17be034c29880410b22018c206855b00fa01ec6df860718f5018e697869d04be04241f48040803b1194313400980de007469a806306660022034c0d3067633545e640639a5e0074031831d1c4e34042fb82411422033c45f8a471e0a34ca00ecd3500d201bc031831d1c4e322412088bf003a314a035c25f0d3a3b2c2328c5880d3018c697831d0482033c2fd8aae80c701bc0318d351a5e389c0344065a22e11fc21f806480d3229c034405582860152033c05504f5018e031806d01a6) (q (ReplayFast.packedGroup 6 0x545af8d2f019e25fc5234015991238240038075008e17e452f888d00fe00540368c890846017c03a800714be17e467c807f005601c2011cd33005e2d7c68c401599f2094418c8d2f019e14c4069897f04e6008c1c8803f02ee00540f68905120608c405e833f092a017c30d86c30cee04da01fc3cb084a0ff4029836f04f500ee0108b8718f900de039888d13f60014003802b04a201dc36185f7008a00dc0178a5f142200fa01bc251000e0014015867b02fa322418c85f7008e00b42fd8063009600ec01b8272808b00841ac88b518fd00ee0038319007602ec0fc88a7008901de04d809f0ab615640e1873c80c300840208b830f362b8c57382e500c205941ac4061804201045c1879b000a001c63f829500562c3464140598082009e003831900ee001c0428d2f0072001c03b806d0cf6153434c809508ca00d4010802700fe001c03b806d0cf6153434c809508ca00b401a8ac70042127c4d983a502ea2c0441d85b313f1009e01388a500c20e942e64027810a34bc003807700da01fc33d854d0d3202542328021158e2a9c03d804d04a20e6c21280590156009c0ba8b01021a042c31c889b020231ea042c67b0a9a1a6404a8021170e12e203dc2510d861a4c048404d809a19ec16180b51b5a02da01fcd010bee00fc0268d01005602c4023849f05860ff203bc251000e008469980a9158e0c641d289b30b9a0182009c0fd002501be6998eb117b2320c3a8406b8312058c69240698bae288a01ecfd70df900c664385d0804301fc0038d3504a2078a00fc01d005d00560bb860a801f01a40108015007a01a4007803d0cf6154c03b40159a6a19fc00a80850d3a3b743fd844d1155005669a80990cfe11542808014801f22e427a8249001e023c08a400f8d3a007c11e8ac708ca118c0078879006100f60348c8f117209243da8535144617e433d8c8300d60df400780c1104e043c1fb803d014101ae33d8c8f1446022c0354069818a030c69a8d33003e0084034806f00d2030c69a824900f62ba434e867b014d01ee0208de280df01bc699842b15d22b6434e8a9b11aa037c2e3871680df01ec699801f00422dc410783f280d303140618d35018e322403486830cf603fc45c806e80d3322469988b900d2315a063cd3300422b9c5748ae315b20c6c34e838b153635d406f8c890181031669983b9191222e45118d3304920ee41dd8c890cf622e41be8dcb1d8e209c05040c380fe09240f140c198ae372c5118ddc80d701ac62b408597360d5c5b98ac91a6a083c33f8099002900c60e0803080e7059c0b18072806f0c5c01b4071808e021201fc00500e1009e002803e801b009c006401981ba0062041c005010502fe1288bde81770c644ce40098012338205bc005162102d600289a08127001404940b1800a31d2057c0051f82035c17682d31f0d02b640780ad08a202bc1654005800a0032057c0090de1023e004808e80cb002403240ad801210ea055c0091a4502a600486bc814f00246e840a58012389a051c0090ce102860048a50813f00243e9409b80121eda04bc0090f0d0256004878481230024334408f8d8e313a046c44105762c6a045c0ff1a1d02260038c5d18a622fc52c408786721832042c49f155e2a0a040c31904a219ec0138df914350186016889c801300240038319005a2f4c7754051863209046808063005617dc0e1849f00a100b600388bf114e090200ac061091d004e07c827e80230ddc38b4009801a1b2400485670ad218dc00e89eb002600b44db40098012020469a80850d92005400884631931021600e86c9010a004a040c6c90a410026364852101a2002406c80db0d92118c64c400981a60c6412886c90011007606c801c80ff0014006407b8a0a0fca004c0090101014633d800500e2024c4188daa8013010469a8ae51a5e1f7c02886c901b6036431982ef04a200b4004873d000a19ec0ba828a80a32b3c69940098bca0ee406d80d90c660bbc69a86c9008217744d38008805b0cec006807b1a660ee40428d350cfe0b6c17b8251000a0cb41c7850f01320a0c061844d00a23bc406684910862044c0168a85029617fa03dc08505b60bdc6978ba30fb634d433f800d1db6051c002850f013202dc03f807b110600f401f408580823a62040c30b1512075c31b407f88c63182009c319002501ee422811280ef179c0be8585127901c618c857d0b020ddc1268e3704e501be714806b94462552031c02b0bf600d2030c0fb0545015e5d189830229014669a867f089a123a027c319094900be006804f17fe00bc697805704a201ac02786c900a20cfc4fa86fe80a334cc0b381631a5e1cec5d181db12e100be0068d33009e34bc028806104a21b2402081c5005d01866978d3300ae1cec027800d063209443648189032a07140308063132901ae0068d2f009e094436487df0fb61e9a02bc04f0d920034128805680c734bc5d1878103b61f7c1834061867e27d454440578632018449140519c4e013e02780511a6601047858687117a0e943404051800e34cc2fc8c6b008e25ec45f8f04809f013c00380051a6a01442fc8c6b008e143c415805701b618dc1e88c6080af34d4286850f000a0c641c7809904a20a0c33f811315c2031c226808114da0a8c7658aaf0262047c07d86c30f1234fc11c827a80a32f04343404f8f6a) (ReplayFast.packedGroup 5 0x1f416280a1005200944e884e112ad004600880130492001c33d89d5004201bc744869d012d004e0088d330042001c00c80868023001c02d801d161a218c30e400d800e19ec526809d02fa0c9c551802b00422e0c3a485f7155622fc01980bb1c422b8c05c827b161a03fc00b40098cf6001c04d8bd90ab61564777804b0e7900066448007000a000403180310632004400486fb005a0034699888d18a62f5c5ea816113f60052008c007001a34cc004801103961872008c005000e0c64000802d00c6003469980090062322401a87dd01a21bec2fc801300b62c34002808104a20c641a083110d8601340088b01104e28ec1be81ff00cd004e6978013000e00140008063006200d44f7800d1a66002402d8251111a008c04f4035801a34cc003800900b600040028319005a018c1288031111a32240278d2f13f6004c04f8023800e0c640168c890d8609f437d804d0bf2005414f8011893e00446e3401584f22bfc4c5401397aa314a000c009008200346998001002606540b3803b02c1004e003800101b2002452f81b7008e2f040188c8905ca33fc53c83710406183456983f480030024018800d1a66001c5e08c890002001c18c8171011100066e38001155500260068d3300120ed400280070026001c18c802d008200c44468c8914be008c06880d3006e34ba009c02b006900260028251000e0c640068d33111a322433d806d005a0054031800918ae31c42fc8a4f007e010c44d801302ea18dc0228005000e32240068d33063200b400a80630012010c48980551a5e108c02f810700f101162ea8941008900fe0038319005a00540068d33111a322401f80db0045004e021888d04fe004c0828045122601546b98078808b17544828903067e2ea201fc319000a020413d8b01041100260038319005a22346448015001a34cc036804d0d8600242ad8637004500c602083a50041003601f80451d622f54020802117ae015c6978053068201fc45380310cf632240348251001a315c2fc800700321b0c35d8319111a01ac69780cf0682094433d81cf140608440e583e906ee0b54051858d028a1032035c47113de2aec03585cd1cc22a2c6a64053807e00840038019114e00c44468c8900450116128803f114e00c44468c89000e026c5ec855b0ab2227c31b89c7004500fe0108041007e2f0435783a5155100fe003807f00c500be687867b02fa162c07f8d2f000e0c9c12880d301060f5c182827b081a310c16a82f10135008e002867b04a20c642fd80630096224c4898905067e27bc2384015800e008c0038a5f00ea17e467c807f002a00ac24f401594be001c03a85f919f2))) (q (q (ReplayFast.packedGroup 3 0x22e40098d331912001c34e80b30072189400787db13760172002c013213e34cc00080111f0e002c0039001000a0c6412880410676034c7e0880b222e02bc35d86c30282140c1a887f70d3a02cc348853100722b7c4f1808d0c4a352c00d90d9002a0cec003831901a611c445f8c891b9500568ab802719ea459c00b8c791c8610440328b051b0a02b44ae8cb9007a2c8c00a812c802f0014003908911f2018a00ac0211c7a2f6a009c007000232240108013113e26946d94013800a0c64020833b01a6202c23886bb0d8622fc75d8f0b1e0a288c5eb8bd50bf2320c285802f095219ec069833b04a21a7405980bf054e) (ReplayFast.packedGroup 2 0x846998ebf200200f471d80070cf620c40498b1b1a1a003c8ab831921de219c005838d222e01648b38c892112018c016895d033221d40248003124a2c145918cb9015a45dc6018eba80270014009800700a234bc6448bab17ae2f546d9898316d9004e0028d2f00c1003e00f8006800b000419d8251000a)) (q (ReplayFast.packedGroup 1 0x1040098d3310ce2e8c522800f0002002413e837f00ae1f545eb800c800300042e480111f0e00147808bdb07523f5c7e088f7072a004c84e8d2f0082) (ReplayFast.packedGroup 0 0xa500fe09240028d2f0042))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000880080004000000800020000000000800200080200008a0200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000880080004000000800020000000000800200080200008a0200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000880080004000000800020000000000800200080200008a0200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 55, 59, 77, 87, 101, 115, 157, 175, 202, 219, 231, 235, 250] 0x4000880080004000000800020000000000800200080200008a0200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j11.mp hpred)
