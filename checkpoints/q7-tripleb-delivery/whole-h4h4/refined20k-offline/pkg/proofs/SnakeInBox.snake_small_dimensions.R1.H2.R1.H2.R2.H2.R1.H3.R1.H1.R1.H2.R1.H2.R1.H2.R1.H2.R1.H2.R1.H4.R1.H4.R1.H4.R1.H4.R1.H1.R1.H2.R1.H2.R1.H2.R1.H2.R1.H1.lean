import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x172ede2a0)) (leaf 0x1d62ec5588b)) (.fork (leaf 0xc214426849) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1b23544c859)) (.fork (leaf 0x1021c434851) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1aa334628c3)) (.fork (leaf 0x1021842e851) (leaf 0xd259d338))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1b21642b849) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1da3a472865)) (.fork (leaf 0x18628c41803) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1de37c688cf)) (.fork (leaf 0x102169) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023f47a8bd)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x18c7112ae)) (leaf 0x1e22c4578ad)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1ba3546685d)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1d236464889)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1822f45689d)) (.fork (leaf 0xfa1742d84d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x19e27c4788b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfa1b43284d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x19222424809)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 55 5 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 62 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x154878)) (leaf 0x15e2ac5382f)) (.fork (leaf 0xea1742a853) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1dc33837) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ce33c638c3)) (.fork (leaf 0xda19431845) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023c4778ed)) (.fork (leaf 0x13e2744d88b) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1b617c2d84b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1ee39c53867)) (.fork (leaf 0x15a2744688b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1a233c64851)) (.fork (leaf 0x1d61ac3182b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x6704e)) (.fork (leaf 0x1422744c821) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e62d4598a3)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1be35c6789f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1d636c658c3)) (.fork (leaf 0x1ce1bc33827) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x17e2dc5789f)) (.fork (leaf 0xc217c2b84f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16625449883) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1bc3384f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x4207c0e81b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x152874)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0xb615c2a853) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfa1d432835) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1aa33462845)) (.fork (leaf 0xd619431843) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1422644b889) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x105159) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ea39462865)) (.fork (leaf 0x13623445883) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xde1ac3182b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x2023c470881)) (.fork (leaf 0x14227c4e891) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x2bf)) (leaf 0x1622bc48831)) (.fork (leaf 0xb215c23817) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1c237c6789f)) (.fork (leaf 0x1021f43d875) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1d636c668cb)) (.fork (leaf 0x1ce1a433827) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ba2844e81d) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ba1742a84d) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1a224447889) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1aa34c4a855)) (.fork (leaf 0xe21bc3384f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 57 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(bitC h 43 0 2 (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(start h 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x185703604)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x1aa1d42c855) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021e434839) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a232463889)) (.fork (leaf 0x1ca1d434865) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19a2744680d) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xda1ac3284d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16629c51883) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17a2d4598a5)) (.fork (leaf 0xb215c2a849) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023846f8dd)) (.fork (leaf 0x20220438861) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1da3344684d)) (.fork (leaf 0xe21a432829) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x18e31461883)) (.fork (leaf 0xbe15c2781f) (leaf 0xced96242))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1da3ac6686d)) (.fork (leaf 0x16a2744a893) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1b235c6a859)) (.fork (leaf 0x10716f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xc214427849) (leaf 0x7a0d416825)) (.fork (leaf 0x1d62b45588b) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(prev h 60 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 90 [89, 94, 82] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x176ee62a2)) (leaf 0x17a2b45282d)) (.fork (leaf 0x1a21842884d) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ba36c6585b)) (.fork (leaf 0xf21d432855) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1aa334648c5)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x16e2cc4b837)) (.fork (leaf 0xc21642a849) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x15226444809) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf61b43584b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x2b7)) (leaf 0x1622bc54831)) (.fork (leaf 0xbe1642b853) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ba3344e85d)) (.fork (leaf 0x10317b) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x19e3346588b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17a2744d81d) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fa2f45689d)) (.fork (leaf 0xc21742a81d) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1de3b47586b)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e636c698c3)) (.fork (leaf 0xfa1b42682d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xde14427847) (leaf 0xda1341680d)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 56 6 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(start h 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x15587a)) (leaf 0x17e2bc4782f)) (.fork (leaf 0x1aa1742c855) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x106a0b) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0xca18c22825) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023c4748b1)) (.fork (leaf 0x1762744d893) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1762cc5583b)) (.fork (leaf 0x1b61ec2d853) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x15a2744888d) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1a233464851)) (.fork (leaf 0xe21b435865) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xda14426845) (leaf 0x610a212422843084)) (.fork (leaf 0x1822844e821) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e62dc59893)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x2022043e871) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1da374688cd)) (.fork (leaf 0xd219c32849) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x14227c4b88f) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x118a2f)) (.fork (leaf 0xbe16c2b81f) (leaf 0x121892))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1a62cc49883) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1be35c63857)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762b4558a3) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x153876)) (leaf 0x1de2c4578ab)) (.fork (leaf 0xb615429843) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x760d419823) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1ea1d432835) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ae33c648c7)) (.fork (leaf 0x2c43883906a0cc18c21022) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1de39c678af)) (.fork (leaf 0x1b22844c889) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x17e2f45d8b3)) (.fork (leaf 0x1b61742d84b) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x19626c45883) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d61bc3582b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x7)) (.fork (leaf 0x1822844f899) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1ae17c2b853) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1021fc3d86f) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1d633c658c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x10e1f5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x120810))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1a228448889) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1bc3584f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d22a453889) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 49 [51, 53, 57, 33, 17, 113] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x188f0a2ac)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x1aa1d42a845) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1c23746a89d)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1b232462889)) (.fork (leaf 0x1ca1d432845) (leaf 0x12681c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17627c4d88b) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x17a2ec5689d)) (.fork (leaf 0xc21742d81d) (leaf 0x11e80c))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x15e27c4888f) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b635469853)) (.fork (leaf 0xda1ac2682d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x18620c21803)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xc21642b849) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023846c8d1)) (.fork (leaf 0x14622c41803) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d21e434865) (leaf 0x129822))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1be17c2781f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1aa2d44e895) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c23646a859)) (.fork (leaf 0x1021c43786d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d62ec578ab) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 61 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x173ee02a0)) (leaf 0x1da2c4568a5)) (.fork (leaf 0x1a214426849) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1021c428831) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ca354628c3)) (.fork (leaf 0x1021842c851) (leaf 0x123816))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17e2dc59837)) (.fork (leaf 0x1b21e42c857) (leaf 0x11a804))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x15224444809) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be33c6388f)) (.fork (leaf 0x1d61bc3686b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xb613425843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2b3)) (leaf 0x1822c4578a9)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ba3544e85d)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x2402803002103c0700c010) (leaf 0x1b633c668cb)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xfa1742d81d) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1d239c64869)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e635c698c3)) (.fork (leaf 0xda1942682d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xba1340e80d)) (.fork (leaf 0x15e2a4538a3) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 55 7 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(start h 1 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 8, 48, 80] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1816fb2a8)) (leaf 0x17e2bc5382f)) (.fork (leaf 0x1aa1d42a853) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1c23746d8cd)) (.fork (leaf 0xee19c2b837) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ce35c678c7)) (.fork (leaf 0xea19431845) (leaf 0x12589a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023c4768d1)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1b617c2d81b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13a2344580d) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e234467851)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12c828))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x79072)) (.fork (leaf 0x1c22844e891) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1fe37c6789f)) (.fork (leaf 0x2022043f841) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1d636c6584b)) (.fork (leaf 0xe21a433865) (leaf 0x1288a0))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xbe16c2b84f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16626c49883) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfe1bc2782f) (leaf 0x130830))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15e2b45588b) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 59 6 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17a6ed2a4)) (leaf 0x17e2c4578ab)) (.fork (leaf 0xae15429813) (leaf 0xba15426845))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xea1942a835) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1151c5)) (.fork (leaf 0xd619c31843) (leaf 0x124818))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1422644a889) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1722dc5a839)) (.fork (leaf 0xba16c2981b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x19623c45883) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d61ec3786b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x5)) (.fork (leaf 0x1c22844f89d) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021f43d85d) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d63346588b)) (.fork (leaf 0xde19c31827) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17a2744681d) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1822fc5789f)) (.fork (leaf 0x1ba1742a81d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1a224446889) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea35462895)) (.fork (leaf 0xde1ac3384f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x13a2540e815)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 57 6 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1568fc)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x1aa1d42e855) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ba36c6685d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1d232463889)) (.fork (leaf 0x1ca1d436865) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17627c4d893) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc21742d855) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1d239c728a9)) (.fork (leaf 0x10e18d) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1b43584d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x12620c09803)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x16a2cc52835)) (.fork (leaf 0xb215c2a819) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023846f8a1)) (.fork (leaf 0x20220430841) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf21a432849) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023e47b8f5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1a631c61883)) (.fork (leaf 0xfe17c2b81f) (leaf 0x122814))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x16a2744c895) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b235c4c859)) (.fork (leaf 0x10a16f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x15a29416825)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 61 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 90 [89, 82, 26] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1776e72a2)) (leaf 0x1da2f45682d)) (.fork (leaf 0x1a21c42884d) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0x102131) (leaf 0x1be36c6585b)) (.fork (leaf 0xf21d42a835) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ca354648c5)) (.fork (leaf 0xce19431843) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1de3ac7386f)) (.fork (leaf 0x117197) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ee2dc4b837)) (.fork (leaf 0x1b21642a849) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1da39462865)) (.fork (leaf 0x1922a444809) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d61b43584b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x2023fc70881)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x2bb)) (leaf 0x1822c457831)) (.fork (leaf 0xbe1642b847) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x10817b) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b6334658c3)) (.fork (leaf 0xde1a433827) (leaf 0x12781e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ba2f45089d) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xfa1742a84d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1de3ac6586b)) (.fork (leaf 0x14224447889) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1b235469855)) (.fork (leaf 0xe21bc3584f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 56 7 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(start h 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x184f022aa)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x1aa1642a845) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021e43a859) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1101c7)) (.fork (leaf 0xda1a432825) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1762744d88b) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x11d88a))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19a2b44e88d) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xe21b43582d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x640a813024043084)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e62ec59893)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x116a2b)) (.fork (leaf 0x2022043c861) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1da3446688d)) (.fork (leaf 0x1d21a433865) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1be2844f897) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x2023045e8b1)) (.fork (leaf 0xbe16c2781f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16a2644a893) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x10416f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1422741081d)) (.fork (leaf 0x1762b45588b) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 60 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17def42a6)) (leaf 0x1de2fc588af)) (.fork (leaf 0xb615c29843) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf21dc2b837) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ce35c648c7)) (.fork (leaf 0xd219431825) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1de39c5786f)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x17a2ec598ab)) (.fork (leaf 0x1b61742d81b) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1a233c66891)) (.fork (leaf 0x1d61ec35863) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x4f01e)) (.fork (leaf 0x1822844e899) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1762d459893)) (.fork (leaf 0xae14c23817) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1021fc3785f) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b633c6588b)) (.fork (leaf 0x1ce19c31827) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xc217c2d857) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x340580a012223846010) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xde1ac2782f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d22c454889) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 58 6 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1578fe)) (leaf 0x1822c4578ad)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1ec3585b) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b234464889)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xfa1742d855) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1e23a473869)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1e635469893)) (.fork (leaf 0xe21b43282d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1322240c809)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ea2f45a835)) (.fork (leaf 0x1b21842c857) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x14624c41803) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1a233c6588f)) (.fork (leaf 0x1d21a432829) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x10ea1b)) (.fork (leaf 0x1be27c4781f) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1aa324628c3)) (.fork (leaf 0x1021842f85d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x10f1ed)) (.fork (leaf 0x13e2644b893) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1f23646a899)) (.fork (leaf 0x1021c437851) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x620bc1682b)) (.fork (leaf 0x1d62bc5582b) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1736df2a0)) (leaf 0x17a2b45582d)) (.fork (leaf 0xe214426849) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1be3746d85b)) (.fork (leaf 0x1021c434831) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ca334628c3)) (.fork (leaf 0x1021842e821) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1e23bc758af)) (.fork (leaf 0x16e27c4b893) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1722dc59837)) (.fork (leaf 0xf21642b819) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x13224444809) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x19e32c6384f)) (.fork (leaf 0xf61bc3686b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023f4768dd)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x18ff1862e)) (leaf 0x1622bc56831)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf61ac2d83b) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x19e334658c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x17a2d45689d)) (.fork (leaf 0xba16c2681d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1f23a473869)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1b43282d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 55 6 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 91 [92, 89, 27] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 63 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1548f8)) (leaf 0x15e2ac4782f)) (.fork (leaf 0xba15429815) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ce35c638c3)) (.fork (leaf 0xda19431825) (leaf 0x12581a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023c4768e9)) (.fork (leaf 0x17627c4e89b) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x19a2744688b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c234467851)) (.fork (leaf 0x1d61ec3584b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x6a054)) (.fork (leaf 0x1822844e891) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1e62d459893)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x2022043f879) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x128820))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xc217c2b81f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16625c49883) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xde19c2782f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1762bc568ab) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1528f4)) (leaf 0x1622bc558a7)) (.fork (leaf 0xae15429843) (leaf 0x20230440841))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1b632c4d85b)) (.fork (leaf 0xfa1d42a835) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0xd619431823) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1de3ac678af)) (.fork (leaf 0x1b22644b889) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1722dc5a899)) (.fork (leaf 0xf61742d853) (leaf 0x11b806))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19623445883) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d61bc35863) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x20238460881)) (.fork (leaf 0x1822844f89d) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x63e)) (leaf 0x1e22c457831)) (.fork (leaf 0x1ae1642b847) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1021f43d86d) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b63346588b)) (.fork (leaf 0xde19c31847) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x17a2744a81d) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1822fc5b8af)) (.fork (leaf 0xfa1742a81d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16224446889) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3646a895)) (.fork (leaf 0xe21bc2782f) (leaf 0x12f82e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xba1540e815)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(finish h)⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x15687c)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0xba15422815) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021e42c839) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b232463889)) (.fork (leaf 0xd219422825) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b62744d81b) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1822f45d89d)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1d239c728c9)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b6354698c3)) (.fork (leaf 0xda1ac3282d) (leaf 0x12d82a))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x11620c05803)) (.fork (leaf 0x1662ac51883) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17a2d459835)) (.fork (leaf 0xf21642b855) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023846f8d9)) (.fork (leaf 0x20220438841) (leaf 0x118e2a452)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d21c434865) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1be2844f81f) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x19631461883)) (.fork (leaf 0x1be17c2b84f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1aa2744a893) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b235c64859)) (.fork (leaf 0x108a0f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe214427849) (leaf 0xda19416825)) (.fork (leaf 0x1762bc558a3) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 61 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 90 [89, 94, 26] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x176ee65ca)) (leaf 0x1da2b45282d)) (.fork (leaf 0xe214426811) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1be36c6985b)) (.fork (leaf 0xf21d432835) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ca334648c5)) (.fork (leaf 0xd619c32863) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de3ac738af)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x16e29c4b837)) (.fork (leaf 0xf21642a849) (leaf 0xb5563234))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ea3b472865)) (.fork (leaf 0x19226444809) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d61ec3686b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x2b9)) (leaf 0x1822c457891)) (.fork (leaf 0xb215c29847) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x104a07) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x19e3346584b)) (.fork (leaf 0xde1a433863) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ba2844e88d) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x17a2b44e83d)) (.fork (leaf 0xc21742681d) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1da3ac5586b)) (.fork (leaf 0x12223c46889) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e636c69893)) (.fork (leaf 0x1da1b42682d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 56 6 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(start h 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1558fa)) (leaf 0x1de2bc4782f)) (.fork (leaf 0xb215422815) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021e43a869) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x10d1c7)) (.fork (leaf 0xea1b434865) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b62744d893) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1b616c2981b) (leaf 0x11d80a))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19a2744888d) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1a233448851)) (.fork (leaf 0xe21b43584d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x2402803004003004)) (.fork (leaf 0x1c22844e821) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e62ec598a3)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x10d1df)) (.fork (leaf 0x2022043c871) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ba3446688d)) (.fork (leaf 0xd219c32829) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17e2844f897) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x2023045f8a1)) (.fork (leaf 0xfe17c2d84f) (leaf 0xcd593242))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1be35c4b857)) (.fork (leaf 0x10116f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf616c1d81b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1538f6)) (leaf 0x17e2c4578a7)) (.fork (leaf 0xb615429813) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x760d419813) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf21dc33857) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ce33c648c7)) (.fork (leaf 0x105163) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1de39c6786f)) (.fork (leaf 0x1b22e44c889) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x17e2f45d83b)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xb956b236))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1ee3a473867)) (.fork (leaf 0x1962ac45883) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e2344678cd)) (.fork (leaf 0xf61ac3184b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x87)) (.fork (leaf 0x1c22844f899) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1762d4598a3)) (.fork (leaf 0xee15c29847) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1be36c6789f)) (.fork (leaf 0x1021fc3b86f) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d636c678cb)) (.fork (leaf 0xce18c23827) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x17e2ec5789f)) (.fork (leaf 0x10915d) (leaf 0x120890))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1a22c448889) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1bc3582f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xbe15c0f817)) (.fork (leaf 0x1622a452889) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(bitC h 48 0 2 (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x15787e)) (leaf 0x1622bc568a9)) (.fork (leaf 0x1aa15422815) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1c23746689d)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1d232462889)) (.fork (leaf 0x1ca19422825) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b627c4d88b) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xba16c2a84d) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x19e27c4888f) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21b43284d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x12222408809)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1722d452895)) (.fork (leaf 0xc21642b819) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x18622c41803) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d21a432849) (leaf 0x1298a2))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x19a324628c3)) (.fork (leaf 0x10aa13) (leaf 0xd159b244))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1aa2744a815) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1b235464859)) (.fork (leaf 0x1021c437869) (leaf 0x131832))) (.fork (.fork (leaf 0xe214427811) (leaf 0xee19c1b827)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x151872)) (leaf 0x1da2c45682d)) (.fork (leaf 0xc214426811) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ba36c6985b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ca31461845)) (.fork (leaf 0x1021842c821) (leaf 0x123896))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x16e2cc53837)) (.fork (leaf 0x1b21642b819) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3a472865)) (.fork (leaf 0x19224444809) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be33c6384f)) (.fork (leaf 0x1d61b435863) (leaf 0x12a824))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x2b5)) (leaf 0x1e22c4578a9)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fa3746689d)) (.fork (leaf 0x102a03) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1d633c668cb)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1422744d895) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xc21742a84d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1d239c54869)) (.fork (leaf 0x15e27c4780f) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e635c69893)) (.fork (leaf 0x1da1b43284d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 56 0 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(start h 2 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x181efc2a8)) (leaf 0x15e29c4782f)) (.fork (leaf 0xba1642a815) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1c23746d89d)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ce33c63847)) (.fork (leaf 0xea19431825) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023c4768b1)) (.fork (leaf 0x13e2744d81b) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1b616c2984b) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19a2b44688b) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1a233c48851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2102202402803004)) (.fork (leaf 0x14227448821) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1e62dc598a3)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1be33c4f85f)) (.fork (leaf 0x2022043e879) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1da344668c5)) (.fork (leaf 0xf21a433865) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14227c4d897) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xfe17c2d857) (leaf 0x121812))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1a626c49883) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ae34c63857)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x1308b0))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 59 7 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17aeee2a4)) (leaf 0x1622bc5588f)) (.fork (leaf 0x1a615c2a853) (leaf 0xda19426845))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1ea1d432855) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ce324638c3)) (.fork (leaf 0xd619c31823) (leaf 0x124898))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1b22644a889) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1b61742d853) (leaf 0xb8569236))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x15626c45883) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d61bc3584b) (leaf 0x12b826))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x85)) (.fork (leaf 0x14227c4e821) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x16e2d4598a3)) (.fork (leaf 0xbe15c29817) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xfa1742681d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x16228448889) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea35462855)) (.fork (leaf 0xde1ac3382f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xea1541a815)) (.fork (leaf 0x1622a453889) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 57 7 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1887092ac)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x1aa1742a815) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfa1ec3585b) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1a232462889)) (.fork (leaf 0x1ca1b432825) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b627c4d893) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xc21742d84d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1d239c72869)) (.fork (leaf 0x19e2444788b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b635469893)) (.fork (leaf 0xfa1b43582d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x14620c11803)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x16a2cc4a835)) (.fork (leaf 0x1b21642b855) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023846e8d1)) (.fork (leaf 0x12622c41803) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf21a432829) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1be27c4d897) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1a632c61883)) (.fork (leaf 0x1be17c2b81f) (leaf 0x122894))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1da394668ad)) (.fork (leaf 0x1aa2744c895) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1c23646a899)) (.fork (leaf 0x10c16f) (leaf 0x103e00260))) (.fork (.fork (leaf 0xc214427811) (leaf 0xea1941a825)) (.fork (leaf 0x1762bc5588b) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 61 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1776e75cc)) (leaf 0x1da2b44682d)) (.fork (leaf 0x1a214426811) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x10a131) (leaf 0x1b634c6585b)) (.fork (leaf 0xfa1d432855) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ca354668c5)) (.fork (leaf 0xce19431823) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x13225c4a889) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1da39452865)) (.fork (leaf 0x11e23445883) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf61bc35863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023f470881)) (.fork (leaf 0x14227c4e899) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x2bd)) (leaf 0x1e22c457891)) (.fork (leaf 0xee1642b847) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1c237c6d89f)) (.fork (leaf 0x10a17b) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1d6334658c3)) (.fork (leaf 0x1ce1bc34867) (leaf 0x12789e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17a2844e81d) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1822fc5d8af)) (.fork (leaf 0xba1542681d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1d632c5586b)) (.fork (leaf 0x16224447889) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba35469855)) (.fork (leaf 0xe21bc3582f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xde13c1780f)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 56 7 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(bitC h 23 0 4 (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(start h 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1857032aa)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0xea1642a815) (leaf 0x20238440861))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021e434859) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x19231c62889)) (.fork (leaf 0xea1a432825) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1b62744d88b) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1b616c2581b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x15a2744680d) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1b435865) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x10e1a1) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17a2e45a8b3)) (.fork (leaf 0xc21642b855) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1181df)) (.fork (leaf 0x2022043c841) (leaf 0x118629450)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1da3346284d)) (.fork (leaf 0xe21a432849) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1be2844f88f) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xfe17c2b84f) (leaf 0xce595242))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1aa2644a893) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b235c6a899)) (.fork (leaf 0x10616f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x14227c1081f)) (.fork (leaf 0x1d62ec568ab) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(inc h 60 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 90 [89, 92, 94] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17e6f52a6)) (leaf 0x15e2ac5388f)) (.fork (leaf 0xb615c29813) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfe1dc33857) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ca1a432863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe3bc678af)) (.fork (leaf 0x13e2744d893) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x17a2ec5983b)) (.fork (leaf 0xbe16c2981b) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ee39c638a7)) (.fork (leaf 0x13a2444688b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1a233c66851)) (.fork (leaf 0x1d61ac3184b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x6604c)) (.fork (leaf 0x1c22844e899) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1ae15c29847) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1021fc3783f) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1d633c6588b)) (.fork (leaf 0x1ce1dc37867) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xc217c2d84f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x12e25449883) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1de1bc3584f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xee15c1b817)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 58 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x18bf102ae)) (leaf 0x1622bc56891)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1ba3546689d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1d234464889)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f23d4798e5)) (.fork (leaf 0x17627c4d81b) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1822f45a89d)) (.fork (leaf 0xba16c2a81d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15e27c4788b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21b42682d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x15222414809)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ea2d452835)) (.fork (leaf 0xf21642b849) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1da3a4728c5)) (.fork (leaf 0x18624c41803) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be344678c7)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x110a1f)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ca324628c3)) (.fork (leaf 0x1021842e859) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1161ed)) (.fork (leaf 0x16e27c4c897) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23646a859)) (.fork (leaf 0x1021c437831) (leaf 0x105603262))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 62 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4b641b8c51106104ae095812d063911f605882710c4e2cc223cc4ed09f226b450d445f87ce0fb418e445da086414a1b8c3711d39116e1b88e9a88b30dc474c445586e23a5a19bc3371b61114e19b8dae889b0cdc6d6444b866e36aa224c3371b510d361a68da288730d346d04425869a367a207c34d1b3910361a68d9a86c30d846c2440986c2360a202c3611b010ff61b08d7e87f70d846be43f9801635d21f2c3731a3d0f561b98d1c87a30dcc68d43cd86e634621e3c22719f90db61b68cec878b0db4675436f86de337a1bbc36f19b90d66667837706b233021dac37719790ece5cd8928875f2e5c359417b973205ea032cb9900c90eb65ce80b1075713c408e43a78e7a22b21d1c41f06310e863e4883487232e842ea838d86c60f6205bc0b706310e1e0908b9c86eb3ac4759836586ca2e821b8ce9100023a4a019cb9d023a00cc091436b973e0eec03583c286a7104c238835308d10da667a8cf701310d866bc83271af50d366cb87d51b310d2e6c38bf51b110ce66d981a71b690cde6d2832b1b4d04666b28d6317da34e208acd4d022a353a005c00b1abe35346a7822900160d9c1b98d5f0232343c68f8d3100160dcc1138d5f023235846a28d471a7234b468e83871a1908a66918be91a4904666a78d4d1a0a2f74683400b871a04641b98d2106ce344c1b88d0306da33cc114833906960d341b08337001641448278c828017002c6484337866e327a1b0c36919510d361b08cb686970d3466343398672335a114c36b19c904661b98367044e0db41b78d351a6e348c6928d1f1a1e34446828d0719fe33b466f811906b20d2c65f8cc1197632bc1148cac8233333c6648ccb02320dd21c6c37306ce089c6a48d4b1a720de46988d1f1a220e1e67e8cf517aa33da1bccd391a462f94692437786ee32ac1918cac86ef0d2c65743758eea2e721b9cd150652345a1b3c22706e23402113c37306ea0d9c1ac834b19a2334c6658cbf198232ec657822719590dd61b78ce086e70db4677437186e20dbc1b58ce286e30db4678436f99b2000c66d436d99ce0c94674436b86720d9c66a4339869a0ce4662434d86c20d3465a436186d20d84653436986d20dac827904d19010dae0058c8e86d30cdc64e436786720d646614339869a0ce4659434d86c20d34652436186c20d9c826904b18fd0d9e0058c8c86c30cdc64d435986720d2c6584339869a0ce4651434d869a0d64825904918f90d660058c8a869b0cdc64c434b867232841a5834d208e411463c434d8016321a1a5c33719290ce619c834b2092411c63d434b8016322219ccc97066f2e64649400b972a3212004c0091876002a199c0091872002a198c009186e002a197c009186a002a196c009185e002a003c0091826002a002c0051782001a195c005177e001a194c005177a001a001c0051776001a000c0011772000a193c001176e000a192c001176a000a191c0011766000a190cb9b172e2eb218ecb99172a2eaa18dcb9717362ea218ccb9517322e9a18bcb8900150c565bc800a86272dd40054311964e002a186cb2100150c2653a800a860f29c400542f99276001a17bc937000d0bd649a800685e324bc00342e391ea000a15cc8f100050ace475800a85631f7400342ab8fae001a151c7b300050a6e38a8006848b1c4400342438dca000a11fc6e3000508f6370800284771b6400342378daa001a11ac6d3000d08c63678006845f1b34003422d8d2e000a115c693000508a63488002844f1a3c001420f800e1a340024209800e1a2c00241ed80061a0400041eb800619f400041e9800619ec00041e7800619e400041e5800619dc00041e3801219d400541e1801219cc00541dd801219c400541d9801219ac00541c7801219a400541c58012199400541c38012198c00541b58cbe00220cec65b0011064632c8008831f1954004418d8ca600220c5c651001106263198008830f18c400441858c5e00220c1c62b00110606302800882ff180c00441578bfe00220a9c5fd001105462fd8008829f17e4004414d8a0a00220a5c5010011051e27f8008828713f4004414186f2001209fc377000904ee1ba800482670dc4002413186de0012097c36d000904a61b5800482370da4002411786ce0012087c33300010436198800082170cb4000410986560002083c3270001040e192800081fb0c8400040fb862e002206ec3150011035e0c8800481a3063c00240cb831a0012063c18b000903160c480048187061c00240c1830a001205fc183000902f60c08004817705fc00240b982a6000205bc151000102d60a780008147053400040a18296000204fc0c70009027606280048137030c002408b81820012044c0bf0009020e05e8004810302ec002407f8172001203dc0b7000901e605a800480ef020c000407581020002039c07f000101c603d800480df01e4002406d80ee0012035c075000901a6039800480b701c4002405580de0012027c06d000900ce0358004806301a4002402f80660002016c031000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x35bc3cb8b9d1a9e354c69e836f1a4603a469242299a461d0469240d38dd20f446a78d4d04520f446a686e901a60dbc69f8d27079a1a3c1b483c506ee1adc1da8cb9178e32ea114cd391a7a08a41b740d39a46034c692471984221c5e17f82d28bcb3d642f28f5a8e2b0e541ce83188e272e945b488650cd1039607280e106311576356855c8e2328546358a1a8e1f37944218de68ab316c42e38b0b0ab11c2628983188247048c5ce470190760e8237ec12d055620fc19046fb96161bbe56c8c6d15a11ade35b8ccc87a30f446ab45318a62405a376c53120291ba61e88d5886d30da467c468f8d1e3422373c977173d1b961268bf704a11b8e7f98b0d1fe91b860b280d7049d1b7e78383ef1e111b6e71b88951c711b6651985fb142e254c18d46d790a2081c190800506391b5673b83031ce91b4e7228e471c6e38e47158c0f1c450efe1df8b9e8da328bc5148b9f07020eea2efc5df17411b3e5cf83c3178a0efa366c349087d1b2e24f86c9882212ec22346c596922d0c5d846c396a60d2429f46c18692185429f46bd81621aee31282708d6b069416c82ce8d3b17740cd85a687f32554353897487bf1fac3f8831a87ab2df435a43c785be0b221bcc7d310590dce0d282c886cf2c2c25c43618d8e0d361ef8ba086971ffc400831a866f0c8c34e42278ff61fd418d4127973a0e1c5ed8126822b11cc2378bae82273c1c1ff8f0880170d2c35d8337069a0db46ca836107aa0f1c005822706ce0dcc6ba8d631aee348c1bc81131a4a35943a38cf6822733f468881151a4a348c6b28d631a0a341c08987671739045668f8d0d1a3a34cc6a281151ab50f1e1e38d2d07f204646a043d587f204641ea8d451aba002c6bb46bb867236fa1a5cdd11b9e1aec1a58dc08d770db46c8843908a6102619c8dbc86db102435d83d11aba0db41ea8d468d7735cc1e88d571a9a353c6b88d6517de358a1e8c36d1a8635041bc836f86b234a21b6c359078e34ba1acc3d10d761af41b6836f0d6e0d6235ec36919f51aee3478d0a8d6f1adc5ce8ccb0d8e332235bccc900c6332a359ce83000e3a12354cebf000a3b02352cecd12ca3b3a34dcf8d09e63e3a34ccfe90b8e3faa34bd033066640d21f2d03b001240f21eac3c71a660f9434783671a1d0f1e1ea869706d20f1a34bc68f1a191a5628584d88d272e94290869189ee2cc2347cd050166341a346cd631aca1e9c3d0832080971ac45ca804a8d17023c042456d93d215b2344cb9f12a628cc35189748d0f2e9459c8b3b13921482342c32906391a0e5d28b4d10b22ce2340c35b072a0cd233fcba5136a196233ec7c9106519ee0008385067e0cd233ccfcd0ae63f3a33bcae915ad19d639086a10d3919ce3ea80b3111609c2338c71f0e420c6a337c4b906350aae41682ab1061172e5cf85cb06d505c631281710cdb1884335c0a9063905c60b8862a828b2e743cb81448cd32e945988c7516710e8e20e83a28ccf2b4c62c8ada8ccb2e8422f831d00ae13aa331cba516ce2cc2094c4610252119a32fc1a50b72073232ec7910641196e10982150631031e5cf83c306d6151c29f813f018d19665a58b3a818f031c18e45b58b5616d45d74655898628bc3b0465397ae093a328c19b02c207c40e8464f85020584128460d8c1a0a14126463d842a021231bc5b30a2214fa31ac50d0a8215a62b4856b063918ce06a80d9063118c65d083e309e518be4d489ab064106260028189030e0dea316c2c905a63044456462b850209e2310c27104ee02fc309c283063918267e68ab71f9d181e4fd8a01064118161258bd1049d171e2e38af1173d180e2b581630a85018e0318ba08c031bcc3ad44f7939613da2ffc94d063517ee4e485fa8bfb4064313901a8bf7253450b45f98e4a28822fbc72b1396285a2f3c835188220ca2f2c9f513e60c822c0c8db0b01178630a843e87bb0f745d045c994ba17222edcdeb1c010a1e71b82871c71175e3c987950ac5174e3b687770ec104960928b9c8ba3182c12745cf8af22eba2e4c8e7171516f63e78aa2865f3ff41978ffe8b6f302c16445af9eb211dc7ad45a59f9a3f3c5628ac70641168e0938b9c82432e745ec81208b373cac7a045919f320cb47cd4575a03a15d22c4cb9d060a04822c0c8b90e461fbc29688ac8aff2e842ee83dc86630cc48134575866240922b6c9c1143513ce2798ba08acf1c943ae44d58fc21f3c26a456396c22d6c5d8456192a225d22adc55b0f0d157e1658c09058d157645c87230eb9156e62087888ab31fbc56c45558e3e1baa29dc731143514de2218c19088914d641e8841176114ce7e6856d1f9d14c6808861720250cc68108331204514be519872514be14aa296c86d10d60c6a295c951143114164e385048a4321a4433831a8a0f1f9c56e4505938a0c6a281c82d18a620ba280c75b18961d6227fc5431832151227ec8b909bd13e64e588690e561baa27bc9c9063513ae5d083e1183a0f721f0c3e11741138e18282d089bf28cc398875a89b70e0c1be831889b314fc2a380c70ad20c7226ac32710c21ee43da44cb974a2184262cb4f166512e63e7882c894f0c9c3dc87eb0f69128610882d0893f11d4238831c892b1f8423f449196922be45c2448f974a2d0c5ad848889172d3c5a9843e89132ce45d24485974a316c59d448196ce2e9223fc7cf0f69)) (q (ReplayFast.packedGroup 6 0x28fc35686f911861d6a471c8b9117523765ce80e705fe047211bc23b046e1d72469c78f0dea1d7a468cb9f0b7201141dd48cd84ea2fe413b48cb8636225419b48c595c22b6a460c8b511771f8c45648b1839a2fcc0e947ed868e11c422346a790da1fb4353852c914f1a8c19b48a5850205b441b48958fee1fcc18d488d83420c62445c0b301621012420c2fd05a51fb63f687e9063520f60968841107a158a353c6a7066d2226287850d0631221e0ad81950ea922161de8c170781220e14180a904e9220637b878f0ebd21e6481876690ef22d43f788ac85df0bbc5d748758c4e1c72437cab3156a0c82427cb4d0dd1212e0fa80430ee520de13c8bdf04f5185e30b86e890631fbc5748adc8e131444384482f82ce17141a486c1186214f219ec33d0ead20ae1af87569053058c0e84827973e00f440a482386821d5a410c1f103ea127a40fc1730ea920762e28167103707245fe81ca903307c40fa831c902f039c27484b2902b2e7c1a485c50775204e5d28b4b0dd120464b18a14843f087c0ad82489013134451a8b9e900f3d9c2d7449194620ccc462849090073ec47e0444d9f4e3e1422647eb9ebe3dc23efcf351e9d1f7679a8f488fb73c3479147d99dc23bda207cee11df90f161e2840e8f5f38f472847899c7a395a34bc6971c4d1c367098e268daf384c71644498892380219cc3391bb91aa66e28ddc8d4b0ce46eb46999b8a375a34bc6970d52385234bc4490d4a380a224c40d089237b2206c339081a376219cc3fb0672371a01ac00f001a0c8c02e84db0069192e2798a68810b0c9406a808d04460212323c84903fe1b5a2aac9c70de20c9443187050aa918a6474870c8be72dfc49645f196fa2d6227dcb7d0f5d052627d814880cf13ec033404d89f601322f6c5f30be1146e314851a82fb18a40be45318c9617b2106c64704190d661ac878886ef0d646a983770d3235aa1fdc35907f61a5c6aa432f865e14c2376c32f0dd91ace35986ec8faf3f2c7ed47cb9f923f6a3e3cfcb1fb11f167e48fd88f873eb47de47bf9f5a3eea3dbcf7d08b11ed67ab8f6c8f673d5c7b547b19eaa3daa3d5cf2b1e851ea67818f188f4f3c1478c47a59e0a3c6a3d1c3751dd90dc672e83708f3f397c1b8479d9c6a39223cdce351c951e667058e1e8f1b3834710400b801637e23c5c00b1bed1e266a983fa86b31e241ac8d2a8f13349c69f43e5a0560f92229d02907c910e6815902e881340a481740d381a637821dac0d31bbd002e069800b1bc50db61da8dc881a71e2420484530872034c1b68d928f130ed46e64787876a372a1f2d02d07c90cc680f83308a63403c29846eda01a14c236ad00b0dd91ade80486ec865f3f9c19746b39fca0cba347cfe30d1d1a6e7f0868e88b73f7c22d44599f16116222acf8908a916467c385910d363e4a2c8c5911f3d0dd6756837488973aac22544259d521092207cea5081d0dc6738837087fb39b41fe43cd9cd60f321e2ce6707891aa66ff86a59bd211266ea840d8672370a1fdcd6906ed0ce634c8339089210346c58d6707f50ce619c8db68d33354434bcd271a750da665d836888bb32e41b443e588ba0f9434b903887cb0f94820445d88ba1a6434b90368d330f9481f432f865e3fec34c8ff0865f0cbc802468f8d1e3fe434c8fee8d1f0cbc801445b88b63fdc34c8fec88b70cbc800445988b21a6c7cb44598b223e8a22ac4550d363e5222ac5911f411136226869b1f2111362c88f9c86eb113422a83751d7911563548eca889b1a9476c444b889611341ba8eba889b1aa4764444b8d4a3b5a212c42508960dd475c444b8d523b1a212c6a51da9103e207842506ea3ada212c6a91d89103e3528ed286e30dc420786d51d01103e3598e8e87fb116c1fe86d51cfd0ff63598e8c879b11641e686d51cf90f363598e8a878b11541e286d51cf50f163598e88876b0ed422680d31b1e10921dac3391b750dde1bb844b081e0ff46c64377867236e21b4c3cd0d1e0da41e28377076a1ada0d6c7bd10c21d320aac327035a05cc0aa478585b2059c127467d907619f2340c0010d011e0e193850f02ba0552361cb4d0d85194e14081610ca6193a33ac3230ce91e0619280af010918f6192863c8cb319645d2462b82da18aa19ac001067e143419a4175864e06ac0ba8154801300245c546018e5218022e4c0090b911dfe192855489f30c9427c477d85b6128223fc32708fd125619384948ef735943cb8d628ef3119c60f84688d17037c19280ad082a086c345404b80962e7a3bbc75d188e1d8a3baca17189e287a0c9c32b0ad605bc0f8816303251dce0e68bf1039d0486090812481930ca40644007800e23ba3b3c00111f1195e199865682f71f540bd475780020cd2385c0b317361c2a36ec0030db91d5619381548a130cb4284475386561f7a3a8c32501090eee1dd8b9e8e9f0c8c01a43b987722e7a1bdc00506f501f6001807c8e9b0c9c3da431f800e0c7a1edc3db17410f0e1e18b9e87830f045cf43bd877a2e7a3a5c975173d1d261998b848e8f25e45cf43e387c62e821ecc3d917411d1659a8ba48e872ce45d2471f80122e2a38ecb3117491c6e59d8ba48dd72cdc5d246e996662e9208fc11f1739047608e8b9c8cc30c9437544058f022e721e8c0090cc10dbe5d2886f10f22cca069c40501a635b408c8d631aca) (q (ReplayFast.packedGroup 6 0x4e44c98b9c8fd723fc3b3444d8fd61132541ca010bff254c2ff4a7d8c123f0c7d78fb294f71b045cf4a7983a62f240e84a778fea2c2c56c4a75833e068c18c4a739616089c568439b87362e82538c13b063929be1248089049d25367158e408e671ccc4a64a6d83ea075250fca1f189a2852534c9610ecd002647380088c270a04309438f837200341c7803b14b5299639e8a6487232e841c0839094cf17ec18d4225844a1c72532c9c114ae1c42530cba1069a306c1ee455b8ab62e7252fc35b0826208a4c3c9b5130d296e18c86330e9d1f963f286a1066d296651986ad0eb9294e4da8a2d142d19d63f286748cf3037c52945cf9f9a3f3c33c85ce94ab0b7c0e646cd973e0efc60a83bc840b20245198a2d173e1b32100c201040a2eba529c0ad0ea1282e2bd831d158a282a528c809143529361aa837a949727447db4a4986aa11aa523c5fb142e254c2964a45982a110a521c57b063929061a38a38947b119c60d846494770d5418e4a39888e2f4c2204a35868e0c72517c17304e1249e491892694570d941b18a27955a31445534a2381622e7250ec8b70df21d6a2efc3dd07c2177c1b28aa29417000c1904a07973e0d240634a0392461d9a500c731129b28cc50b4879929a21e24fdc4cf13c5204650a881113f527fe58589f893fb258c4fdc9610a5927e64a8894a93ef0c0c46b80b104e127d65d0834d07c618c45e687110e7a2e7227ec6ad09f906860d0875502d6127a4f9c169039d01ee1c3807b02391cde39b870493e32da438e45a98b5223aa4afc41101b613944af49ef9bca379c0ff8207063927b627880b108c119763c7865c89170d2424549e3973e0d242d883ba8187072c06181cc8d0f2e945b4868693c328cc50c49df973e0d0c1e149dd91b623024edc7270ebd27662d886c093ab059c01e89998346072a11ccba516d22cc2119c239046614fa49fc93f087925e604b89990c2a24fe615843e91f30cac19046e38dc624fa3dbc6e311f11e8e4bc87b6889b3e944bc844c88b71b8c22d459192f216423c3c45d0f0d0f1648983c4884b244c212444b9226112a1dac9130f450db622e83b486d311741b6433986d2117419c40d388ba034a34bc45d06d21a5a352c36908ba1a92224c45d06d21122206c45d06d210321fdc45d06d20fea08cc45d06d204623ccc00b0f311e36005878c8d671b8c359432f8dc60cba376c6e30dd91a3e371868e8d371b8c34d47c39f4a1f0a3dfcfa50f7d11564bc845488b325e47bf845893a73e947d449d19f4a3eaa394c7290e5a0c6a4e7ca470e9127360bb87548efb0bfc3be49c5916e267a4dfc1cb00d207424dcc1ab035e0c624dbc3490976104421f49b381d603b438449ab859e2fac16847218e421fec45349a9836e06e418c49a78b8a072c02280490a0126961438e4493472b7c5728bb093430b7c0d281ca933f236c3fc88ac933b26ec4de831a88f711ec099831c903b0114174881c8907127c29b42999c6e0a6471c447b88f6120c5d7499b96162b621c2c38507160c624ccc0970c2a10f24cbcba510ca2dac38e4995833e0f1a4c9cd650f2e358a4c8c1b1131f0bf4167498d85fe033c166498b85be0694168498987d20fac5d749879452285a4c2c09105060942492c6151249260e7798ba11e2a3c5c4c0c6df1df625fe76d8ee492fb3c4478986df1db61f624bbc3310d6e15d44bb43df95de0f7a4bdc4f307b11e2e5738ada801711743c5800b03f2374a005c3b5001511766c381691b110da64bd83690d6211724bdcb9f08ba01241b449799f0613447c04977a0620f924bac7370e0619824b9c1a512e317542d3496d8e1e3702269c03900a716cc0b381ca806f014c01b874e899313242698bae905307c44144143828e050c233496b96d22cf24b4c4f314ae11aa39dc73b0d7e0cda47dc8fb12cf245c3b342f585ea2aaa4afc4bf09651f461b184e508d5129e18d87d1094d257602e80390e9d1aae3c886ab11de256e622875c92b31e4c3ca8bb080a300dc028874e92af230c356850092972bbc28349498362251e182855e928b0d044a242f78dce0bdc3a5494586ba1d5a268ca4909a22e7a4a1c03d0e9d0bd617a8aa29283034418e43f587ea0c72484c2fd121120ee41d8320927f3f1c3eb88f9127b3f547eb85331f7e3f0a47ec8fd0ecd24ee3088656924b025c49249398b82183e307865686ef3ce41accf4d1ec504661ac811906ed24de78889359dca3bea049c09308ea14da0fccde503f2379a243cf59090e3d6a158c7c915560ac441a49339f663f0a498cb9d01620472118c3790fa608c2497cde510a2379a496ce0f1c2d24a61b68ddb1bde37c46f28699037a1dec22e8358924f0d94235492582ce0922314c62914dd181e7ac86071eb524860b38544923f2bbc569491d92021d9a48dc39907260c6248cc22104460c6210dc21904360c6248acde51092379a489ce9f069e3a82118c231106924463a6831a921f2e74182811c921b3d447b3490983620b1a483cae315da2ec21efc3df15a524167e28fd4891b123418e48f98d661a6c19886b7081215d422948f796221c7a449c893064123d617f8b9c8e8f385c715423b95de1b9c62f8746846f2e7c35586e7046e08ec622876091e71bc433048f1858e2ffc16648ef8d561e443b048ed8b661a72382c7050cc123ae2e685a691d3) (ReplayFast.packedGroup 6 0x385c4a64beb85fe039c4784bd5899e2f5247bca5d11ed05560af8154881b2c3456843fb8bee29ca17cc0e9173a35344c9840c84530fec074cd231a4a08a40748b9c85e30bc417c8a268f7702c43dd4be993a63bfa490c5b312412f964a7895506352f8e04c824897c30c6405784608523117c148898887f70fec08c89931a9d2f7630a85b302ce2e6c384854497b72b0c2728ba8908306c442041cf8086013c0e747ff8ffe1d325eccaa918ce2aaa5ebc05500620efa5eac34912f12f4e3b0875f151a012417681ca898312dc26049998072266226cc31d068e13625e8c72f114d1de623a80a70ef12f360588bbe97970f347208e54978f010c0e68bc580da013c08f4bc388260c625e0c0b504e12efe2308c2b08c5128616c84a0976b2ed438e4bbd85fe2eee10889aa9227057429f408b887e022c223478382ee1e0a1e6c91307990f1648983c487fb244c1fe479f92261e7a1b8c91306e12ee630a81670a7a30c429f4bb796d22cca52dc91b14b52ed662d871a97671c945198a208faf186438d40bd8e1216c42d340bb817a02ec0e846e39f7e16447e286e30fae3ecc3db8faf0c123f52132c26504ba1b925d6c07500ee11825d5c46b010211825d4c4bb082212ca5d3c2d910812e8e27b8327138927ce78089828f731ee44f944c5974a26d4262490f973a01844874b9b82ce0b6410d808f04912e665d289c10e392e5e39188b7115924b60b2856b0a891b6e72286d30db624b2093cb9d00c2049a5cac61504912e4e35f872c97230a1c72043f59f9a3f3c5638b6e82273c1c784811307e92e3e42f89dc971b0bfc13b80bf04e11f86140824e86f31afc1bc47bb85fe09c20f5c1e703d61f843dd87cd12212e2e04d827697130a1413f8bae970f25445148774970b2e841f18bcd06992c0e5708b0315b9233e4308863063522be45788cf115918be783862f1e112e0e5d085e300c20f625c0ca6f0dc20c725bfc951130d2a9e2e385c5154e2b4a47ac8f511e125ae42c896a96fb2c2c2c28ad896f7105c38e4b798c321d0a5bbc837050219b2440cb2f187a22023cec79d1749244e73182ed1cc1034e48980d316ea376a069c0d31be52dd66f28de7180a374a5b8cf1f1e3a105a5b7cfcd14163f3a396c72d114d2d9616c80e7034a1c625b1cba106aa11ac09d83e081f7092407d824a85470d1c29e424384860a8c18d4b5f8c321d0a5aecc07048d2d66027803103a52d5e4a88b0b15ce2b72066c1a901991ce639a873906352a965d0806109da0f620fbc1f703e62eba54bc6f30cc12a5618e8613012a2a5454b8aa501912d5656d8c5515a12d4e5ce84e900652d465cf84bb06920daa5a2cdc10d5237bc6f881f91ba61a622dbc0db05be0b2e2db82ca96872dbc38f48eb85b2086c16445ad8b5a23aa59fc22710592106108884096731c8c4564b379616140a363c24f14de032c22f40638d8e018c5ce4b3581321d8a599c7d316162a8a260c4c1175d2cc616d80db05910de64708378965f1bdc3c787609657093c5eb82508f3b26d43ce4b29812a0c72593c9c114ae2852328c2d90ca10a5671b82951c712c962228bd7088d2c8e2798a57093e1de2590c96112c6148258fcb0b0a0d2c761648be7059d1e765a589d08f371e743cd8e371c7238bc6078e229637105c208871085371d7414d875a9513004400b83a306b6139423049d1974a1ba462e871a82eb057c0ba47c3973a353411481188f7f254454440698a8607440e580690ad11e8e3d187c288b311643e1442588b21efa1e6c3cd08490db61b68df29227034c6fa47c393a21f0a2c8c9d11f71112e2c88f5f1eed0dd6225891306ea3bba58cc44b1dd5274e2258ee88b2316444e944559ef61152561c0eb15851c9e074872717391d06074874117391cfe074873f1739177e27585de8fd7245c3f54b1783d207944b18a7292972c2c4a5421d974a08744f849c58e2a0c643848a5e92531c8c4e2445d845211744944b158c860b6c06d81b110812c4627284f309e22c3c5ce4945872610644a2495d81da1cca004cb1100110336066895c923b253c48e4b13974a2d2c599463d882a02bc047863c87f30fe45cf49c38c322d5a390c9550e41129e0f684a68ceb1afc33a473793861cda505c57d141524e6288841306821a023c0c22301d6107c3c04885899a24e21afc50d083a0d7c33d4707910a2e7a354c7870d5113e6379870709f12c3e51687251435048e5ce80a5024516ee4a88b9f0b762a2213dc7d50fa60bfc13d4b0d92c6258418d45c196ce1c6a092cb9d024a2f9c08f45bb8b8216ec5d7451782a62eba28ac5150a2e0c62584c85f0dd12c1644a88ac95ff017c1ec4af78e622bd646b886511c52bc67bc845485572c2c1554ad780be1d3a565c951173e2ebc2df8a8895930b7416a8bae958703b418c46af8d5a1abc1dd47218d7e1c8255fc2f506412ae64c483c28d3f1a7c19b4ab389da12ca253c1eb03ce215c2534ab181be038c18c4aaf8f461efa553c951173d112620684490bb607e46e945a3973a048c5e685a2954b01e403f824c95433d8c54fc9d31eea164254ec1390f2e2e7254ccb9d00c2162254bc08b013e0932084c10906312a56041809b04992a46010801905fe1882546c75f187a1d8241dc83f10752a265cf8965078626245d04a85901228b4519843d06922e7a47fcd651ac6)))) (q (q (ReplayFast.packedGroup 6 0x156e272855b01662a24230831907921e0404c861085630ac455f42998166156a14acef31e8a390c72a83cd0d3e0cb479f82951ea23d9c21284550f8a292c48287aa852b2e7c36f8edd1e8a2f9c3cc87d9078a12ec3d783c3052a0a6422f49478af615f418e42ef81ce251a173c2e705dd2f9e79d8f4d0b5e3d8a4b5cb4f12d504ae09585a297b31b7c76d420b828e082a3e0c7c115252dc63ec8798961324045014acf973e130c1dd4a63974a2d3c584499192a22b7207ac0f501e60eea4becb5b0e3525de0af8754926f2c34529491785fe039c16348fd922e23f23e6c7cd0e991bf638083210d721bf2468c7c9158e2f6244ec8d7115916666e985989093085c43282d905911c7e09486208d3f3bcc5d08b9f1dba1b7c49b469d945a1d6a2ccc5db0b31195634789768c230f0c1df8655173d16b610889908b3315d44b680e88b2f3bcc5d08ee71df625f22c2ca630e3d08f611e875484a3056c18c423d84aa093a0d0c6270cb1051e42488510641050e17688b9102504265868a57144103fe1a5869f063503ee2c985850b32165407d8ba50d0226d444e8ba5034226d451685850b261a0407d85970b3216543938a5316fe286c56786e912c2258c5d080ff09e61c6c10b88cf0b5a176444c862702ce0b6435a8b670d3a026411e824904a22c34305861104ae2e2419387bf0296051c0a1802708c601dc084469d85b2059c2ca85930b2e161434e8b9f11a200143298c0d17d9234639385850b3216540b386b517a62f9c468489d8dd2085c16c82c8834308440d0468182ce1b8a0d0c1a101f616642ca82d9059117f66098c3d0ebd06865d289b516e22e945a781a1042e1ba20d0cba10bfa05740d045fd81da164c56183a30d01068620880fb0b3216540d082cf05c20bb45d28b71169e1c6c31386e90b26165c2d685850bb2226460784e50df2039c5ce87270d022b0c3aa816b0bfa227408a8927123917f62728b9f17f2117c1e48baa83432e945b88b4f0e361ba443184cb181e104414e83030c4e13942ca85990b2e164c2c2869d01ce2e740768b0b0d0217f4561836507921d543ea8269147a30d42c985850b321f9c4df81a0986b20b435f831b123a2e7c1e184ba8bfb17f423082690ea9303e2c9858518892dc61088411174203ec2ca86b50b2616640b3868115861d5412a87850c29268654687610d62072a468c2ab173919560248654913b1c84467489985ae0bcc1674891804e072a441c15d13410aae3b7865d0ee20aaa3edc8910cb903fe07f88d08d6f1adc25b451782ba2b0a0a5c3bb077e052c28b47b7935a295c58740fb8e6203ea371c619169614fa07dc0fb174a217c26240fb974a26d407d45fd8eae2eb418c44498bfa1b8a074cc0f01d211223d5c5fd0f6d1e665b887da8d4b2dc43d5459b96e2166a19cc0e906711a5e0748c0f0d2d176e07486a4823303a408c4575981e176a2a1cc0f0f31002e607800b1c163882198c5fd066112de2fe8574865b2dc47934279981e381a101cc0f1c09061e5b88f2881f7164c2cb85990b2a03ec2d68ba081f703ec13c818705da22e445988bd113222745d281670b261614436886b17ca311c29f86110c32060c43282170b3207445858add0e362b843138c490ac60cb410185d91741061e0b385850b26061a13cc27901f60bb40b382171106185213cc1670b0a164c0c342039712080c5d741878a9a12da034c543030e01a2101c0dd040609e43ea88349107164c2c285970a92093c12482eb086d03ee5d281670b0a165c2cc8595186a2e940b385930b0a220c435886d01f62f94623853f0c2930d65298b7f12c2258c5678ba1173e14b445682d9133e235c5ce80b10e32084443a80cf15222e3422f83bf186a026412486190dd131262ee8ba0988f2c2c57387f915b9220e2ca8c468a9b186437444b7962614fa175c3c306d604fc30941878a9a220a07dcb9f02ce164c2c285970b2a2e842ec8c47042e312404c84b70a92092c12480fb030e0bac55c4c498b2a165c2c28c47173e2fe45d083e707da184c10b87850c2912de5cf86110c1612dc305861107d231244c444b7878612dc2608c4997120b943724c47933e2d945ce4c4596ce1c6c32c86190a7d30d661a8b9f188a0f0a61aca3f0d621d6a5fcc3c309a22e7c61a8bf9077d2cfe46d86bf167d31162688bf8956b1f2455a8bd89573130455c48939122224a621ca2d0e62285a01ac03d006930fe052811e987b13441dd4c3b82ba1d5261cc16b0ea930de39888ac830714fc0c18542986b2e7c26188d092ef17f437689769027058453c80cb049d187e5d289b51025186e30d861f03ed1e263c483cc986301146154c2f8b8e2b4a616cba5169a2c22615c15d185317140e54c2382be2e5260fc417136a111260ec14101ae0c7260dc4ef07a130665cf89510ccd0ee65cf85c50771305e0b38b948f1b303c703878c8da738c43694c15912a236c4564c138ebe30fc3b14c1182ba207a607cdfb042e37f24d2ce231c5e26925fbc54717ee150a606c04307da1b32604ca4b1f89301e02483ba911b1fe437d41a983522232602c65317d92ffe3d783c4810b02bc20a808497fb0b844424bfb85fe2ac44784bf980921d6a5fac0c101ae20da5f7c349078511363ee844c97db184c18e809504a12f7e2348bdf08d5229e1c08965114e2e7a4a6ce0f050e) (q (ReplayFast.packedGroup 6 0x19aa0cece55079906365cf804307da0efa0bdc0b11719012e0258a2d16162e940bd818d12a2310c56887fd05b208440c5418d82f62e7c0cb82d903be059c53c418b94a61dd439384e31739060e5d28b69164219a20bdc04b161601340bd8b87111a1bec5ce87fd05b2084458e417b974a2e845888d39045237046e98699162e28b45cf817b0e6214ec6218a630ff217144b289610a5a1ba4589887505b218640b3853d03160b6415d8182831707444df80d1042229bc124824f063a026460e800506aa2f4c1558a2308c505ee5d08b111ede34e41148b4504060b64108817b163a1ff40be814a82f72e845cf86df1de63b746e0836901a61e3413c8d3904522d141018e1d0f3639341b883b50f522c4458b90071ede28b47a28fdd173a35344c9877501d225944b08e19039e05143698e231c1e3964143894d0e1a0ff472a87af13a60f341e28eff0d3e1f6478a817a8307059c124824f05d610da0bec5c715b105ee1968799030e3cfc5f386a51ea22a7c3da880715e21164224414b97422e7c36f8ef31dba37041b480d30f1a09e470e879b1c9a0dc41da87a904220b6458b90071e8a3f743fe8ad112ca25840e781451c4626947078287129a396472a83fd079a274c772869f13e60cb40c38f3f0d4a3d443da880715e211642248a9f17ce1e643ec83c50f5e1c342ba8de51bce06ec0de820703fe0efc1f38bec809b2e845d28b17161606440268c430ff222344b08ad90a5a171c3748b1305b218640b3853d02a217a429886490c8a0b0c15f818f0305013616c8211009a25445c386fb0e662e743fe82ff05a101360c88b0b173e01340c685bf030901365cf821105b206445d08b11162e28b4585817b173e2e9410882d9162e2c2c3fe8ad115b225944b0814b0316063c06e83bb0b960f9c0e08613009a093a0a5cb0b174a1ff4568896112ca064458b86450c9a17b42f481d903ba07840a8814b1596070421a84370a7a0924467861e82f705ec5cf821105b206445d0817d05b22c2c2f685e902ae059c53c417d8c9a19140c5818f02ce28b40c189610eea0bfc5ce417b85a21c9c50b896512c2073c0a2819d038e062c0c785e910260f0c1b581830bde0f9c0ad817d0c2605ec41b419d962e25840a28965173e064458586450c9a17b42f481d903ba07840ab815302a2052c5658a790086058421a8429149a2a520c2c6450bd217b43264183973e2e9458b8a2d028a29bc409845f01ba25941fd4145974a013646784c48097013402540dd8f562e7a026c39b1741012e025819109622c2c16c8211009a25445688adb0ffa171c5708aeb02ce0b440e881cb137e055c0ed80dd0d6217a42f5820d12a2084416c8a2d177a2e743928bb3165e29740a489a101321bcc37c8a730c9e23ec105404d8096084416c84b1173e01340cb896b05a101365cf804b04220b6424d84ad096205140258ba5173e084431d81910952126c25184ad16161ff40d1819f055e2b4456c8a13141a171c5d083c30776073c0a983c907d207042f48b890bde20dc0be817b17ea013432c81a115be2b944f684c0828b0b445d0818317920f040a2418380962e845cf849b095a0f0c0a24149986a2e920a2c153009618ec0c884a909460f2417989890c3a11ac08a404d8a7a1852025cba107362e945d084e5145a2c2c16c8211028a25445688adb0ffa171c5708aeb02ce2c744d582c9137e07440e58b9d036a1c9c25780ed02ae076c5d985e914ba17d4033804d009625bc1d8806507c20d943b38a730de630d45e9414584220b645cf8145032e25ac4d54145973e17145d084e5173e0dfc10882d912762c2c5d0821117d62e743928ba50ffa068c0cf8ad115b228340a281a3033e0e8c3fe8a0d14262e7c1bf84e51616018c1e983d707861274478830305fe222c20284b908c208fc5864145828a19640d08adf15ca13020a2cfaf17422e7c1bf8b0b09ca073c3fe8ad90306067c10882d9161607840e281e305e609fc2f488f1106e17d42f7849d01ce05240be85cb077605ec0de801f028a0c7a0c1c1a3033e0e8c6e0836901a61e3413c8d3904522d141018e1d0f3639341b88edd076a1b7c4d28e5907fa274c3d38ef31dfe3c540c386a5141a284c1088e231ba6401c5168fbf1e8a3f740c181b5033a23c424e80e71586172c1dd8b9d1a9a156c1ad8abf037a01244c98b2f01d21e445d5832b1bca2dbc70c86070d2e38ac3d882948307059c0d1819f07460b640c18b9f038e07640ee85bb0975060e10e818309ca2c2c2f485ef0a3614641ad8184927726ac1648899036a127425583c302a60f2449d81a108d608742394a4983ea01ac3b9439b974a298c58587f9111a2c5c5688ad9073625842e3852d0dd22c4c43a82d90c32059c29e821102ce2e7c272824f14de1b84175845f092e0efc0218c1d1492184a61ac5d712b22d0438d406580c60192607cba50c4e096438d8619169e1e124b5c1db02ce29e249dc4e502ce0612260c3a3173e0dfc5ce85d70ab50a16108860b050a1e1211fc23f10e9061610e861d0c1611ac0c2853c843b2e7c55c84c11275073e5d282d90f3a274410e8b6912d61f4c5db86190cd21e14555836502ce171429e8b2101ae15ec5378ad108be0c743fe81cf07c12fe61ad87568a131e5c2844abf8cda2d8a55ccb9f06fe2ae2482c69f06591eae1e18bc90781) (ReplayFast.packedGroup 6 0x263a196cedb065909d60a0861304ea0c720a0c14107af0d5423143c79ea63d9a196c40f065a3bcc3ec42919712101c1eb428f85220a3c4c4438f878e37920f4c1e903ca2cfa0f6c015001a2e6a0f5c1ed10ce07aa0bac50f043205d2007c011001e0e3a1bac79f06e90dc61b88374876b1e7c1da443986e20ed2198c331087110261988408830f061c352467f830e3cfa1b6c1871e7909e61b6827881a7034c13c43fd9cb60ff2101cdf1040519be1bf8bda8cd71cbc4534659864613dc4ae419f833e2e921e9c21307a5193e6068b9e8c9b1fdc5c9464b8c862d92324c73d171d19161088b148c23239c47b460b92a62f422fcc5c716f90f162868944876726ec48e424386ca0eca116c09f1839068e1168242806b068c01a415182a20f12106cb0b00c62f3c106438780ae04f41c3422f86a21d5a07fc729045e03fa0ccc197174d06560cc81950631032604a80c8879b0f347e6404d973a2a7461f404b809a012c58587f9174a2d9c33489fd15a114c6720878887af0f5c309418b94ae286a026c18b009a065c17e8ba508f214c20c5c18b009a065c17e847985b22eea0c5c04d05fa2e7c0cb804b0f6e28b45ce8ba516ce089433f871b174218645a78bcf0b8a1e1442582810506184c16c84a102ce117c0c587410a7a259423c8575825e0f822b6c72b0e5e0c6a118cba108be0c741a883e080ff01fc123421d84222faa0d6c7cf035906d62ba86d682a31a5c14387ae809b01340258b0b02a206d451f81911739077635f882c836b039c17f86fb0ffa12820cfcb470e3506464a88a570bf105464a884d715a21cac5848226809b01345d2804b16ce067c108815117d606445d041519616012c5d2804d033e2d9c5ce8ba103222e7c1bf821105b2196438d86190b8a059c1428785031a29bc124853d050209fc309809902a2234422f8005043a197430881b50e4e23c20c8c21105b22e7c0c8871b0c76196430c87850b8a059c142827f15720774118419f80962e945b38b4f0e3504265168725021101360258ba516ce1c6c30c8b9f0cb217145a781670a7a0b6433482170f0a0a0c1408b0b0f6e28b45ce8ba1009a0bfc58e88f1033e1c9c06f84db0ada06345218aac88ab2dcc4918b3286b30d6422a460785da22c2196cf13065917d653a87168bdf0b7c0cf8c3089371fe444e446b893611aa2f6caeb118e273a2f5cd65027a358a2f4c54717e6150201ac0e30069172e0ca8c108b7f1ba45a78ba486570cac089414b82962e722a5c54b078916ee7e68fcf0b4a15f42bd86848b2f29d4164455b80860ee208ec30b02390916122870a8aaf0c2418b87710c95154e2c88fc48a9f01243ad454b87361eba26ec2ff0759100676e8b9f17423bcc36f8b70879f2aec4ac414f958e282a0a6c84d000d012e58583cf0dde1fe402540699df6076a025cb0b079e1bbc1e784010ffa084416c804b0a9e059c3128b0b00d21ff416c83cf174a14c4108804b135606d4179854f0aae0b2431d8167029e1e0c31285530a9614342ad86670b8e14f40e5860b175e13742148029004a12a45d084dd0fa205341f0406980d2171c4a88ada8ab725441e7455784221e0c07580ed158622241d184af1055153e1e78b0b12a21e2a298cb8702a62e7428dc2ff0941146610d82d2826f04dc5d744d79452254450b44c18822045423544b9844e1bba200c167174a012c1e7840112a212e458585c715b512e637189d088032544585879d15b6059c2e38400896f39641fe44a3973e0114567449b975611760388a70889337bc1014435833e1e0a214c3a317c110161f389de8803152c4e886190a790f4e0ad89cc879f012c2a78557173e059c2e285490c290f1e3238de683b73c441964185974a2d3c43186e880cb011452a404b80ca2234025414b86160eb2025c0651742012c5858b9f008a2e9453182e90b8a052c3fe8ad112ca25844b183bf031a14b41f3861f0dd2184c30c81670a7a091c0e480d102af024422f414b85d2059c0e5406580962c2c0328157173e01945d0804b0422052c27280db06fe130c59889950966068c1d1414b973e012c40e8f6f0422012c5cf804500ca2e841748dc11616374c20087fd15a22b644b285c7077e26341e78b9d1a9a1f0c22e86990406052a0abcba50dde08443fe8b31078e054e3a08b7e80cf2e945b485210cd101960258153030a036c10882e916161bbc3fe82d1174213940c88951095a12a456d85c702ce26644df81d102ae076c2f485f500ce0f4c607806516c6184c30a816705d2094c04b4185974a2c2c5c38b7f12a22e743a08ad10ffa1df20a9cba100962e7c022815306fe171456741538096054c0cb840082a7012c5cf804503222c2c20087fd15a22b644b285c7077e0eec0a984d7030910065cf804505d2059c61443d788022e221e9c0cf0ef90dee1f3837a879b251c7e7424d84962fc412643c18aea38621dbc36515450ec61088784873715d438642bb88220abe24f81ba84eb030413a42958daa12da11fc3b71db508c630c8b4f049e14f40a88b88841b089c337420b8e1a2ffa103ca9f1dca3d8c77d8f4d03ff3c441968f38829f053c0ab81d083c7165c19641e18ac62cf20ecc2310561073e16c819714f1071e5d0835507ce0f820e2c09d08d1051e6f28de713de0ca40a341c185b227520dec03d039506ee235846706aa))) (q (ReplayFast.packedGroup 6 0x64a521c1670c2a2d7460b42478506091a246c50b063a15a41a383e4890f3d6c243848c93bf0b643278a94928326fc4a045478686277c09d8b24885f2e841cb8a42885710ac2178546948717745524a39973a13b4030807a8ad7142c32183970ad5255604a824a848f0254123472d92aa0d2c3964443812a11d422149959742178c03089951705117627984e50e21111e045845d088d28a620b89b51649288e5ce84f1023d26e618c89b900be07ba509cb9f0b622fba19ac35d0669093604a824c923f1fbc48f465384220b6432949fb969a2e920d5c2110356057c40f49f9971a0c724f9cae70ccd16f658585bc8ab72e7c1f6855a92eb240c501486990d225d2355ca330d5527c64048a33078527965d2885916d212224f0cb0b13f12756435847e93a3026404b84fc86a32e141ee805700ba0c741a883188eb3016c018811e881726d41a3875888070bb445c808f035226fa148c28105060a44201840b063925a6047896e8c6326d45874293973e0f9c1aa8631143220244ef416d87e22e22066c715019904ce0b68292822f04cc08b8968887f16cc48943bb973e10fc1dd80990a9d273e04580c685cb0b94127463782ce18da4cacc2107b515865cf8ae70ac1220e2d98882931f136c5fc498d96162b6242bc31909b625ca3e6c8570f9925ce4dc8ad692df291422046db9c2e269471886da88cf25444f042718faa1f4c13841c5803e0064053849f08cd04965ce80a7038a0492040c079024a0274041844080f301e4040844092d71be4516875e83171c940c5495d8df228fc4f2494d8b8e2bbc0e8494597420d8c2728b83015a246a42ecba5136a1ba2330c85d0cc1243e5ce84ed01ce243a08eca9b1f7d02ae5ce80ab023924862858569124122ce38488b292772e841ed8c2707c11d465d284f70dd109ce047875081af035c0608272923b2e9443289f092230bb40b381ca91cf189c0588128892f219438e443d8882105c220843d150a125c50b48d9882e10443ba48cd974a27043314191946627040c848af974a2d9c5cc4759882e11c451c44d38ff22c0c4578bb085d30ba426946ff93f62e7a307c5c30c1d1b565b486ff111d196e2dc89728ad716cc4b94087810e0e045cf839712ca1cc44c38ba4810f2e9404389b511ed150651f86ad0eb1021e0438b9d00c2150428885131562052a2a0cba5010e2e7403089b50bba0554516882b07b2052c1ad8ab0812305942b58540810f1fbc36a873d174a26d42ee80870cb6294c5168b1105fa02445cf821112c2222c4b183f78a5a21d2048c53b11721cf452c8a470ee2229a043c087119a2e7c2d883f70d9e1c4c1f683e907ce084417e8090919b1b5439e8ba5136a135a36ac8cd0a26144432186d4911722941c8888a8d7705e435d48cd810e16d40aa86430da91bde37b8764913b236c471482582ca14f406880c103dd18161ee811b07b1055e5cf86cf051e1814372816502ad1f661f38a608cb7236443288a68c8b197454645b5883a1e9a1c8c3e7072116ae2cd87b08a4b0f9c30943f78b560fac367428f87ce0fb414743a98c260fdc5c44293833620640f740cd819a0c62147c293051d0e461aa83e281fb26242da83c2810f2e940438965072e0e045cf89b51401021e07e8107010e2e7403085131562052a14bcba510be1312043c71301fa2e944da8a63052e1494294834505fa084445285dd10f2021c336831d07d60fa4311861d159229ba14bcba5052e26d45c38b9e852f1c4c07e8107174a0d3c2ee85130a4a14a432289b511ee0a5c1a281b105fa190c1088ac305a6229416a82dd010e21e433686230c3a262214bc72311722e7c52c8951173e1ab45168ba5136a2ecc3a58a5d15f22bcc0a440878bba21e45308613063a017c12580870e1104c63118c1a81fb177407e889d0e7a2e944da85dd0fb222e4587813110f2184c14b805f02aa0cfc3f783190cb60c94057839110d624da1c8c8ad11b221d446642978bba1f645d2889d136a21e458781310e7a294c5888a6107b20e441d4836505fa0a5c435886d126d0a5e2ee87ef11721cf441288ad057e2364473829681fb2e7403084f102960f6407e8155156123de5d2885f169e1ba2473c8a505cf189c33640918c26229418e866d0122188c30e82e70dc91f665d2889d136a2e1c5cf404d973a01343ec426784be099c127489d8bba16cc44e415584260552459c3190cb60552453c8b9167122760d886430b4d20ae27984ed0a750a261448988904b06c42d34297959a20945514293852e0a4c18e416f82de07ba098c117026218c223dc281105506ee23d81ba911719b443cc059108f0fb45304845973e1ab45778be50e9520ae0b28604903b139425943fd9c820ff23ecc13d06391e667a68ee70f311f465d2886516d21d0a3e1cac7158a1a323d7cf15030d012e07d804a8f5716cc3cfc2d90f3d090e17a82428f4f0e4c5fc479f82ce0742034cba11de61b7c034479d91ae1fe43c647999df607fa1f2c5b302ce18542a4433186620f923c6c8b7186d1e265a78ba48efb0bf423c476791661d7a0eec8db03b916de0d285b68eaf2c6477f432b865618ba394c89512211c5e43c831a8d4b0b64352470b96962e92229c7d305e9102620484528dab2b0c0cc46a595621c5a34fc6a306351a5e422884717611a1608c8698881f3c541b64407832e) (q (ReplayFast.packedGroup 6 0x2e944da88db074e19d447e852c820703d407680eb018e135c39f8ba101ea031c255810289af236c3f1889d0cea20ec2968001063225dc3ea8b0b1069118e5168a570f6e031c5104103810e06ac561891f107e2e7a07acba514a6258c4b0858081e303c44da8ba481e303c439f80db09ae17145cf40f188c6036c5d28153136a2e8415382bd01b2035454d88f701ea0b040678b9d057a0a9c618815f12ee29c440f87ef11161f5422f86cf11b62c2c1a28b37106a0c740318843008201f4078870681eb0c6408180f50d9e1b941f6852488c7036c54d84cf01b2036c06a8a9b153a2e940a98ba108c6057c18c833f0f4d118e2318614953b2e944da88f688c70b0415e82a70492093c53780f501e60cfc383863308be02fc4bb413188be02a413b828b013e262409884ef0792118a54dc73f173e2dfc5d24a7182b230e2534c963066d27360af89cc94ab2e7c2dc83810c9d29460b1831c949b0d941b18bb6941b2e7c1a4855a837b16e43848167037923a646d8303075920fe19f8bf8903700840118ba10702117c1ab85d51709150616c881a813b23a446186f918961502041c09d010604e4542875c825b1ae441f812c94132544504403b820a040449f401181b200ec0084a098fde2b4a4fdc96115b527e64e0897293bf25844b1814493ab1f9c4d7cb0b15b126b63f38b0b15b117962f28003090d146616c85189343189c5b48789038a27e24c7c3190e1230ea4c6cba109e20d8c5c1412b973a0bfc0954985897629424b9cb670b82316c38e4955953e16bc7b140c9815203224a0c66d01762dda23dc21108f50a8e18e8569054524463f3898c8853189421448eb8ec6304c473c049173d231643a84f71749139e27383d0912f18643a8405180a20c62445c21105b6261243cc61512a921a600f8019082e127c51e449b90ca126a35fc31b0d7e232a41ecb9f0702301a164c2ed116e0b221b4c65313bd09e613c8de501a60da46e08c031bcd209e2e38afa875f2e7c02483ae900b222c5d040fd870203f21a8c351174102ce60580b2809b1e5c02646a584221a92084c9ad021100460088972828722dc0a147a7802e263a3cec85f12511cb60f2872c8f132d9c473476b917224421c8c39117411da6391889c8ecf21e45d0475590aa1e723a0c9af16111cde59d8ba4866b0df419a470b8fe62752375c9cb10d1055628981548bdb2d242f64693939229a2243c4871eb11a065cf84bb104d19ee04a896e8b8317045d24677803a00644f746738046007c4f745e78fce19da2a3c7930ecd151658088c48a6b1d7c17689a087ef13dc1fb448b89160e5c5d04503893e2f7a24bc545128207420f0c6c503c1122e2458497173d12c64028832892f0dfc5d0448b895a12bc245849717420e4c1cc8a7511d5001e44b8006894b233c47986f1021b1db460940b787260e6448c8393123629d43c1402f821a00bc05b44978ff21bea245c48b0ff21bea245c4ad095e005400686fb0ffa23aa189cb9d01622d4a063c3130b8a0d240638615093a25944a88b51174203741f385c502ce1524227c16705b208445c04333974a2da4349431392a22e7a11ec16704790a665cf80431499031e0638ba50956283c252849d064a218c4a88b9f174219ec0768a7512322b0c2e2834902ba156c361816b0dd5031e5d284ab141e12744b2895112c625845868b9f1742233c19386e9091601cc41380c7063108f62e286c0844b16c41b540b981722f020d3c497174900265d28a0f00121c6c2558951173e2e8452a80c70012282414c80e7173a2c2c3a080db01da2a343ca8793158624645b08b5b120e1d2411e81a7044908f64bb87d502e61f9c29a85e6844b06dc56c40c7867e1e9a059c29d055a08f2004ca0f14120a6452a80e7173a2c2c5d08951173e12ac25884a512ca1d040048627165a0c4c06d8a8d0f2a1e4c076867b158624641938b0d0efe1cdc059876b0ed2118451e8b61089e241c28187e70ce620f456c82ad05e60c0419985a90229002630c8a0f14120a6452a80e7173a2c2c5d08951173e283425584b1093a25943a080db01d60894546800901b6186457489fb0e16151c3f38ad88013031c2d880090c322e7c1a48789139d00262a38b4716821a0419f8ac31352057c4b88755001215143ea8a9b12b1031e3a080db151a1e4c3ca8619173e12ac24e80c716821f9c0048a70818f29141a480950fce05f40634a9b957a2aaa538c90715b1151e5cf8a45012a0d242d88a130a8e2d441dd845f0c260bb40b2824e82d7189c3aa8b6702d60aba52acb0b01b6282414c874101d603b43848a55101e20343ad4a558fce2b62526c3ed0e0d19ee1ad867a88a3117c464444f889e114438e8b69145f0bf451748c997420f845e783e285330264255849d053229144a88b9e85331bcc14c8ba1095625445868b9f064e2b0c19f87a6853303ac076870905311d2646487488533293407384ab094a12743a08a550de62c341938ac302161bcc5868ba1141a283c14c810712a22e7c4b2861914ee171c1e1836b07ce184c1d842998e36189c5d28b9d14ee2d845b38ae315da052414c846094ab25445cf8099095612745224a4d8de22c3426a8ba4948b0d242f0465580d6074a31bc615068218da2f4cfd1200e19522dbc6430b6d1106047844085470d1c2f44281928e0a8c18e41938502) (ReplayFast.packedGroup 6 0x59c03b8073137e094c12480cb052e03ce24f896e817722dc4e586f10cc20434388408181762e7c040896517420e04078c7f916162b42060c8291042127c02188b08177020425780bb17410136026811e81771fe40608081005a0b0415e873f054e040c04089650e7e1bec5d2813d01021bec1ca82bd054e18cc07f80f1174a217c04086fb0182293c52e89650e7e03cc05d88b5133d02ee1ca8633110603e405d413d946628042fb85fb027a217c45b8c14827b0af45d28081072a030401682c10e7e0a9c09e8a33064e308c0af84f70b1a0264305876f0a6904f618c8073182d040e5ce80cf01be25945008103174a1bec42f878d062e17b445b8a331746123c351875d0612134a081cc170c2a059c3c2823316162b7207fc097184503ce42f88d9091e28c426940f18102259439f89871749030604089650e7e28cc50c40bb81aa00b416082bd054e0e544e285b3131e220c05d80f3007e120a05fcaef1411020630a8265173a037c0718ba10102297c18c40838b6225c2040c21f173e03c41328b9d01ce2e94041816b019e22e43f78ba105820af415a873f054e02040608265173a039c40482a70e7e0af416080f1019e2e94041816b043e02045cf8ba1127e02fc1f389f11426171c4ea40bf817e2e9442f8b9f123a1ba438e86270f76028426b86c2817f02540af8977049e02fc18e84d706d503064158a17020622b4060817711ae1af2060c8cd123a1c7431380b10f762efc3ea80a106ca1564585853f0a922adc5544081864e1fbc5d08b9d1396105c27b8b0d0d420cdc2788063010203fc4048b9f1742171406040ff864e272c58684f70d4227044e488b9173a1d6c3ae829b1432026418480ff184610f442f88770566155c53584fb0f5a04f4538849e843f020c4a8894a82d7039c1a7834906822e7c5588a3309be2bbc19383f909ed020e5d08ba504ca2e7407380cf05820af415a873f054e05ac1a7834906820d1c5cf8ab11466137c193815d0bf613dc351872d0d12158403185c7092e29bc05388b70106288a0b5cba504ca2e74073873f0a4a2ac40b58a3312a217ec2fb834b043e171c2d98ad2843f25444898ae716162b720b5cba104ca2e7415382bd0582033c2928ab109e230ec3ea815d174a2e7c2e28783185629e40c689130a9202ec0248ab7043e14ec6168b4d082e05ac3a1453b973e308c3638a6f07860c74211878916162aaa10fc2bd0e7e0a9c44f885f043e1b1c04c89f10eb514965d08a5e89bf254439941598b8e16c456c40c1973e0d241e1845f02b230ec060854889af15645cf426584ca2e92133c97702be099a132c265174112764e3870488c72e7c2678045102909963ce861504ca0b0415e873f054e249460b816701320254231879d054e0af460b809902ce249430a878504ca0b04519895104661492231cb9f069217142318143074d118e04c83490b8a117c4f88148880727040c542e78786134417343a791d617f2173cb9f077e0124367875c84cb09942e382c1057a0a9c173879d182e18540b380990f0a08cc5cf83a7069208f444f854915d2269c26882ea874f2e7c11e8a8b0e8508ce04a86150b8e2bbc5738497068e08ca173c26502ce0b9c56f85c715c229ea173c5c70f2a1e4c5b08b5b0bae268c5758a7a84cb1e3c17387f904ca0b0415e833b158630ec3ea815d0822139406d82a711b61e7460b81ab0132025458589af106a16cc0b5864716a2075420186b109bd099616082bd05ce0cec5618c3b0faa1fe43c7879108c6236c13283a688c70b1447680c715a50e9e58582b086cf0d24364433b868216d2186c4110fd90b9e3fc82a7058a1cfc15e82c105ce2e7c442833b173e17141a485a90b4e17643ce861507ca1e1418682ea86772c2c56c430d898e2e22173c467146625443b8876f0bf617dc396831b06960d9c4768ad2853315a42a4426585820af41e289cd158503ee2d880fb0b4d08be19d822e82932f4c29a8b9e822f2c4440240f5808629b2078cba501e20b0415e82b50e7e0a9c51689b501ea059c1738b9d08c62e8458884d701da03ac24e84ab018e045c43288a9113e217c1328ba5145a26d45108a5d02ce0a642d981cb16161ac456e8b030eee2bac0a44299974a28b44da8a2114ba059c5688ad3061a171c57581cb0d6205243bb4265973e0a6441f89a70632026461d8a710dca099412f81290cd9045e5d2873f01e226d426b80c709560b9c5ce80f5058a0b0415e82b5054e045c0b383a6822f2e7c5168ba5136a2884531861f149e29740b3885d0e3a15345a38b410c4e092453780990a8e2ec429d85b30b4e03ec08b84968a772b84333452585821cfc4ed8535114216cc56944eb96b213ac038865489af1cfc5d289b501ea059c16082bd056a0a9c529815302062e7c1d3c5c5137e2e9438986e90dc621d41a2894085cf03c45d280f502ce26d451682c1057a0ad439f82a701ce294c0a98103173e17140e589bf0092287438986e90c2a1b8c38e8813068a0b9a07ac73f174a03c451689b501ea2e740738a53020614ec2798ba101be22e415e87e315ea02c44568153173e091438e89370c4e0c9c42e89f7171a2a4455887d508be0d4419f87ff02d217e43714245952e1bcc4f58a8d0aae18a4122410390da21ac58640f5974a03c451682c1057a1cfc44081030fde1cfc07a80c71172))))) (q (q (q (ReplayFast.packedGroup 6 0x3872005c0d3001503a607486d68d3303a4386469381d23862114c2290d511a46114878681fb03f45cf4107820e2e7a2f0c85b0bc116163f485848acf159c5d2458794ea161a05dc73501751a2639c86be8cf716cc5534525938214922b0c3970ac114a64e08528839b007c0e642b393820aca202c405173d0e0e398846680230e0c008466193f22e9232fcbb5174909961aa826484272bb451b874882ef084c0bb4659929e1d02295ca250a55195e4a88a3309ee1dd2281c79b0a050dc625b83708a07140c1b8465592a22b4a228c85f116e114208cc1190f0d0d0e711828706850e8645a88550e620e82319c0d3001638743cd41ef882607ba314c6190e6d187e5868adc847f08fc76e41c98eb22f140e4405580aa0c722d3ca330e62042a0d4c5b30352169a194c329079911c62388a408c1b06a44c7414b973a01840a54603906a20cc03188e88bfb0bfc0588276894b129418d45f99156291a1f1c6ad053503261418475019104865d083f307c5015602a806f024117863f98b968b6b178c1c6459f863200f442b4599919e2e922cbc08f0bc11636039881c8b0f24643c183188b0b21ac46d88a68b03025c306456796d6148438e45618c86257a2acc95b0ec111165808ae115b90f467798ba108b61ea45ec89d2813f16cc0b3824901320522044c09f01121112187c30f07a1155e27b8238871b2e84272838c89c7065c2714547974213b40e1453b92a61932217c7fb12c61cea08dcba1085e0e5c2768061023615fa294c41708e22f7a292c41708d211d21eccba106b60e541ec452386aa2e821fccdd30e1e0fe2281c6db096d13ee313871c89af253c4ba44d385b2165a1bbca9f120a0dda257c2d90e3112ae2858602849f28cc2fb416196d221642538690818b0584062824e892b20c44fe88e2839b00640108a94809f14b43b440318062013c0e64483893e19ec18e42538b321c32016c62704a500ae016802a88fb25942e3858d0ccd11ee3fa899088b71e947798efe88a328cc39885fb0bee2c1221ec2290d3105f658587f902f906765c8819c87f3376c22443bb961a03c21d0c8d7117507465a681d0817f2e840108023017d0996011801d04c90dee32e856686a30bcc1808bae844b08945cf40838702020a1a1ce2f1c890cf639384df18ee119a19bc95102150cbe4a889f284171664105402b80560f6218bcde51bce21344298bb086132c2c55541078b72010c083865e858b13842378bde8583104428142bd89ca12ac5ef40bf89ca02fa15dc9630ea10ad637886ea856702a443442a792a21e2a14ac64f055d099624f834306f508c64da823084a72da43dd423394fe1a4a118ca2d1435087e33a8580841b0d6c5df41ef86b60cf20e8c6270e85032e02c81f503dd031606280cb03a107de4b98ba481033bcc58c8eff0f4a260c2cd836d1ea21ed455787c51ece2bc45258fc51faa1a6c1978409052a116c7e88fc31f662a7c7b180811e99070e5d0835d1705062625d840506d105de0b9888682d7161c6174157903226e20a1c023003e058440c81ce827b07d40e7413197ca27ca08fcba510d622ba087cba510da2332040cee50101042e50c8c77142d041e03886cc81472db446f8b070b0902060348f3880e701cc5d2407787ce0fb454a407381461cfc040807701d601cc06f8b9d1382295c53287b714362e7c4048a448103020408380ed0e12028c457886b10da2c3407841078146270408380a313821cfc52b8811014627043314107973a041c33140a38146042c5d2885f0c2a07b2085c081021603b438480a3174a21b44358b0d01e104360b389be8217028c5d2886d10d6020439f8b0d021a167c3848323004e196427b8a17021504360518ba510da21ac58680f0821720244f1410790da21ac04080e30e122c3407840f982ca1f8206cc4e5057502fe5d0837f08a102d63138b5e8147020415e82b50e7e0a9c0518b9d019e038c06f8709174a0364078896112c602d44b18b9d0fde22e405f8b9f021e041c0858b0b02b225945d084f1174a27b45ef862710ea23145af8669140a0eec213849509aa03e205acab1064e02d419984f708f903663fc80a3173a036405880e30102037c5d2870905820af415a82a7174213c4078895112c62e7c2e28bc7021a1714058810f020e042c5ef84611616189c5af8ad90e862a2c24f8bf501ed04364b08ab1064e0fdc05c40f982d22e5207bc1630a7903665ce88d70102037c0718709174a24744e589c906962e8427887d10c320b0415e82a70f1a305c0b3809501e225944a88963161a2e7c19385c51026117c5588351137e083411840d58fde229a051c2c1054e028c06a8b9f01b225940b380f70b8a1da44df40f7973e171439f82bd058218540b38ba1173e0b14153876903a2267c450889b116e050c127824914de1b1c1a4809913e20c740a4800506aa06243c7865d01ee2e8446484ef09c207dc44240f79616191c1d040d98ed203545cf861501f203c206ac2bd054e036404082c1054e01cc4e88167111a30cc06a40d99252305a06ac8910e11028e04080d901aa1c245d0888d0c2a2e7c5ea82970cd2133c04080d5173e2f54389847b0c4e0b1415e82b5054e03dc5cf8523014614a432b84db02ae1b3c0e1813081ef03dc12440c18b8a0302081c0bb150503e60408c3305820af415381bd0f3e) (ReplayFast.packedGroup 6 0x1cc1ce873b055203e454a800d001e0d1c1aa873d174a027c22e893b027e0f92008cb9f080a070440488b905361d02007c005073a0c8c39e80bb0552300402f80250e5a003c5198011010e0a6c1f186b100a5021e58585830e82059c0e5401186aa031c39e80bb174a18e431f8a330bf614b460a89cb08ba27d40f483b0801f2e7c2d882bc801b02ec15f80ef00e60e7439d82a90c2a03e454a834706aa0014063873d174a300431c863f0b02102c17480970dca09fc0078355073a003439e85dd010e017c008847112f62c6c5cf400f801e009437f845d04461f8c46d873d1616160c2e684c912f21ab445c86d10571088e0f489f4801f0e7431c863f001e2e7c22e871112f624ec2e6816c83d31b8c0b640ef974a217c39e88b711b61fe445640bb80e603bc05d82211816088c5d289c50f3a01765ce805d0759026e5d2885f119a02c427883a109aa026c4b187e4813723142fe8b8d177e026c51d41ab82d2266205dc07301de02ec12b851303561fe40db8b0b12ee1f541938ba510be0b641128731173a07a43a8887d0c59095e0a789c4817703bc5d280c700e602ec0778ba510be01cc39888c113ba23a402e8b9c817706e417485b3044a095c0e08b9d06062e7c05d85e10bfe1142135c73109fa28cc3788a6684af069416c82d2844b06942574201834a1a92077c0c70e622e941088073029e03bc4b283810e2a2e7c1938a330bf6093c3fc831b0a7619ac5ce806309b903be135893900e608440a78b0b0c2a2e9410080ef013e2e7c112858509ee258c33a40ef81de24e40398211029e26a430a80c70e622e9412b8201018e2e9410880731272053c4d4873f161618541a4821f0449095e5cf8a3308ba17e43b488750b660b640b3865307620b4c4df849f152a095c1eb426b927201cc108814f13522e7416c8718813f27244e58895127201cc108814f135218543988a330a762e8c29684f70ed230543e787ab05d20bb4301809f039a1e3c32342258b6226a410881c10762183412a8518843f1fe42d8873113c2161445c8769067221b44088b0d126e187c3ba821f17aa2b8c57684d1044a20f449f8099012a1d8c34a82ab0bae0bc44b3420180e606620a7c0af082a09ca077c0c7174a27045b389390e6208440398997115e047c436863d150626a45cf8b0b0b620d24077829f029e20245868a16829f1014112861302e220dc3ea8aa313d22042077cb9f0c2a084438c80f9173a01dc52b89851425031e1cb84e50c862e942d983bf018e06942b580ef00e610442b08ba90e6216345cf84d1097a12d416c820105b203bc3218ba500e61cc449c81a510be22dc135839709ca2e9407780730822190c06386610ac222dc42f82d90b1a13445d48b9f0e6206942d983230e761ce435588d311b6178414e88c50de20abc0a7875a853b22dc42f88db0bc2305427b88c50bfe23ec47c82ae84d724643fc862c84030a143298a4304221e7c30a864b04022a5404c8433013e2e74002801d06aa14a44778b0b0f1e0c844688ab50e69053e11480c281df190c0d280ef05b20b2a077c643018e06941088917173a22642db8ba50ad60efc2d984e5072e03b407780eb0e122c2c2d4893908222714306832714e205743ea8491029e1f5414e826904d626fc157849f08d9053e4d582ed05c204540a786270c3a2a8c5d783650cc20b120a7c4b3000600645a88a330e42234c0a78b670aaa2a8c493831a829f13041b28aa9029e21bc27f44b3855e2d9c55189e70cbd12460ae861501661ad2236cb67076e11b21e4c0a90c3a0a3413b43bf8c86188c18085d909cd0af65cf83e7068a0efa15cc7010dfa197437b40c7818e24e432185130cde27845cf40c78c860e5c49c80c70c2a084427282b900e62b0c0af80b30d690ae65d489ff173d031e2b0841112722e9432184e5072e230c063850b0a262b0c33784b3173e134435685010e120c8c39c87250dd629643788b9f0d5a124426a8b0b09ee17fc18d88fb0cba1f242e48af315761d2c15c8aa8818f031c28389390c8613941cb8ba90cde12ec1a480ed01d606dc1108a71017a27841128a130cc2127c1e482bc8a0f2bbc5cf40c78c8613941cb87491752031c58585068e9327845cf45c98f92175c55585c91582256239cc4e5173a02c402e88dc8a03104427280af04461e0404c85010eb62e7439c8a110e87125432f474191b61f8c37e473f8606236c163473b837200da39ccb9d09e20bfc55880328a8f0f044b68692802f14bc5ce40159742005c00a891b0a8d1cde2858bf68e6b16cc0b3853d0c321702396c5b30ed51c1e40c831d00b61dca114c6b111cd080e114844904062dd421e404180821c1a386caef13a91c160da8287179514165ce8d4d1326176a160c50503ed0076272801d06aa0b02375c4bf09a2255a373ca4f144a2882362c6c50ac61d0a371cba106aa048227ac1970ef90ea65d08715131907763fb81dc82db05b41d442fb8d522692145c2fb0516029413b430f89ea0c3a1d5c06107551b5e5cf86ad14661b9a2e8cbaf171217422a1ce23050e38ac1fe45038a86140a1b8c00b0d521e6c4d28370892b2d9c4d043398e62125208cc11906710db678b836c8cff3c5c33f41879e2e061a367cf150cfd116e58c845a8d932c6478046bf93a6116a35ec9d31e0109e613c8e1c81a7034c70d46a981a6)) (q (ReplayFast.packedGroup 6 0x3f0c2804519844e1bea284cb9d060a28e2283c16f00460a8a280c40b0bd1139e2f7838488eb3d142d7847484e72d3c42c8b6904e5138628785e31112246c57f44dd842e216435d44d98c862d52268cee506da0e2422941f7974a27040fb44758f6211d2226c3e30899133e187833089932ba4488413f91ca297409f44bd9fba1a6a25acfd50d1d12ce3928466895f2ba457785c7139d11d6557847482df20640b7831c893316bc236c7b3078e1094236445d87c61172226c44d066112463d983c708a504660fc811888eb243423644718f96102c2998fbe87f33ecc1fc446d8f8a2bc41f18c0908bb0cc47ea844c88a72abc57884518f8a30241f18fd50812113634d830e88973d8c225444990063f4a21fc5910f8d10ce2c88fc68817292c3e343f994963f1a1f9cf511ed1002e005879a87c7401c359437da00e1bb2187d0070d6d0c1e50a8307142d0b061608ba482c305845d2401d80460072041c50b010502fe05f8ba0820b04145ce42158c460c3a0a7c215029d03a61eb80e883df0df40f742cd859a2e821ebc2030d25046608c844887932c2c3fc8ad8877f1ef434f43ab815a0eaa1dcc8930da90a26144845e87430d8c21443899e8a0e221cec4e506fe2ea21c4c80700923d421b6cf450f6216ba1b0cb0b08a50126024867e815302a423a8a3c817f0d5405f405192360142107ca4f0a5503be011802101dd03fe104820f01fd006600c801b01dd04060808a9e869b3cc42d7844c86732e7c02284cf0692118c61083b8865b16d45d04173923205cc30642f1974a1e543c986c485d306d40ee42579c46095a020cb9f06fe0fb4020413382660c72170c1db0cfd0b4e4a885a6840b2cd410242cd8eae099a029cee500a5095e1e0825680a71b2402942bd871212ec40b42b992ca287a155cba106c613c44ca429f80e6393214ec6270c5619b2111c18d0446156a14dc7fd0b422b4213ac5c70b66199a139c9b5167904166e98d4d1a72264c2ed810480ab01ec02a426b9c460a1c2a54267881e26041b642579c5607761438bca814b2e7405281dc80d301a4196424d925a1362112c30311ae09da111c9651012126450b407d83ea016403e421f80e62a620f4cee50d7907765c585a2824f2e741828126830f117c1e4898882db10545e1413f960e2d0a095c699073623fc1c74113909e2e92086c2d118020b32083c5b3137d04165ce8d4d0ef6151a081c19b0b72212a080cf4517cd03fe3178b9f0dbe2e82077c1131741031e02481868177080c1fc8dc08083130c020409f86c618942788bcc81370a0c1264087868e2ee2029c36d00933bcc77d4025869a30941ed401185b20432007cb9d016200ca006c0bb057e0adc039800d00ba014c0128b9f0b6202ec60082a9057e00345ce84f101620adc03983ad00ae003c00885130b46018c398809b064e018c5d28c2b02ba012436186e91396272427b889514d1014e0a789c480772e7c2d88a130d9a20242a74025818e003c05d8c0105520afc0068b9d09e202c415b8073075a015c00882970a2629c424f83270b46018c5d2803b018e02ec60082a9057e00345ce84f101620adc03983ad00ae003c008851314e20c9c0318ba50fc60094095835500a614a430b40538176300415f851314e201cc0068b9d0162031c5d282b7075a018c19382a909e2015c00780110fc600940958347081630b421f403b8b661cc40ae81cb00a62e74058812b007604140808347183e185a01dcb9d016204ac1a3803a80a722dc51982290bf61d6c37885ff11950096305826a8023144c538861504ce2a541aa88af177d003e00680bb056e01cc1d680630296017449c82bf1802228c454863d06321c244bb87d5161620b2006cba500e6031c0068025173e0044436886b0c7a17fc0074011804a2e7c00885dd0176163c2c18b0b001a031c39e8ba5057e0aa4600807300a60c9c04f8ba50bba014c009832716161cf44ee815d1876072c3ea81dd1746040c023873d0e2222dc5418a3311e61bc4043409f984603fc0af809913a2072c04f8a83146608a438885d30efd021e3b6876480a7053c4e240258022177405d858f0b9a309c2c18b0b001a1cf449c8ba5057e0aa460086390c7e01cc029834900e6227c42f863d063218540af8a71184603fc0e68b2b08be026413f8b89074e0454270802480a7014c5d28327010e057461d86c30faa1ba40ee84f6810f0d24611861512ee057c04a8267165615243b4826104ba2e2445789bf09c209d2029c14f1389009626385088023003449c80bb174a0afc039801113962724029808710d618f42968b0d063200943508688810f02ec03982bf001a014c39e8087004a22e44cf4087829e2712029c14f0e1100460068073002218f43844011801a02ec15f807300a600445cf8ba5001a031c012801306920e0449c86151166236c585821e80a7053c4e2402580222e7c05d8c0107022e9415f82a9020e172c0ae8c3b0faa236c3ce87f916163014416835507ce0d82008c00d018e02ec5d282bf00e600444a88a008023053c29d8ba2801f19345d18a00801b02ec15f82a90c7218fc039839d0e7603bc30a80f9152a0034007801114c20fcc0b683b08023003405d8c0100e60e740778615057e1cec15480f9152a003c3a78229000a1cf458585830bba00442ee80bb0b1e2c2c0778615057e) (q (ReplayFast.packedGroup 6 0x43c078811f1619012e05b82d90422059c00b89c10b82186453780f90f0a06246e98d391b8210f470780bb1c2e1a4406986db0a86002c1ba845b1fba2e8409580b70422005c4e085c10c321e1413f816705b209240c4828516162e8421d84370a7e012c30781bf0f6e06442458066837f2e7458e82150f7e0a6a095cf310b5e166c0958a570e4a06445cf8167069214f44c2822305d61b2c15c412b973a13c409541898b8a171c60c412b85b239347df81671b823ebc5ce8d4f043a02c417f82091de63dbc0e481e30eae099c1e68344816f005c58b80f112c214b446640819a9e0822033c211173e18540c44017974a019c00b87e709362e7c577895116162b5200ccd390a09005e03380191742383c69c80bb1c2e374c6e0843d0102126c5cf836304c6027c05b80168103388c1438e2b0a6204ac6a6809e80cf00645d08b0b162e019c4f089d516aa2e7c2e38965010218541a481dd0fa62da45908aab16f6059c32781bf0a7907767d78d390d22383c06980bb0db6002c03389e11dba0ed47798ba1173e1b7c3d48019162e27545858b5501023cc42cd8f450b5e1ec40048f6f155e18544b087e71f7e385c7118543050e38ac5f48bcb081e393414f890d117214b41088af1186e059c16c8a6f08a106fe2be857b090502064b08965030628b42e389e11c1e34e405d8e171c460a1c7158bcb1c9a1cc445c852d11c61074405880f044a1c2c300893680cf2c2c00c8ba11c1e34e405d8e171ba637040b3843d0c2a019c18887d316d20b647268aab0e0a0ec41088653048e379433b825b050206fc16740678c2a383c71182871c5614c40ee839b02560a7c33b86731a9a0b640f68211152a13c4058835308d900665d28ef31e8a3ebc5d08d390d22383c06980bb0db600642688af71c9a140c25b83d10eae147403380811e6216bc16687b1121a10941748019174227843f38b9f00122c2c56842e99ede27842d78ef3059a243457885331fba3ebc4828f391e9a2a847d9843305d113a66b28d6311fe1e841954081803213443f38b0b03062b42033cba11a721a4470780d3017600642688af71c9a140c36d84b70fce3d147ee8faf1f7e2c2c3e98b690df627545688aab173e3b742e38965164218542d7800916f63dbc04087e716162b444b08b1700cd020679880811f9a15f42bd864f0905134626880190fce1bec24d8b9e89a32e8469c86911c1e034c05d86db0016385c2a1837507a23bcc3ab851d00321f9c7a28fdd16161bec4ea8ad1173e3b7448285c712ca3b941b6838900123dbc2298f311e723d3427444538422185416c8a4306d210dc202400980120e72024cbbf06aa188200ccba10032126c04f80b7173e2e7451989510e4a093c2fd8518803300641088ba11a721a4470780d30176393428186db096e0f4477987570a3a0b640b38fdd1f7e2c2c58b8653165600bc37d895104ea1fd43fe853b09ee0b3c4df873304b20362017c61505b2059c12381ed1f5e2e7c76e89050b8a08f47728049005e084400e848b06d100be7b78475079a193c01789be80330c4400c42638c2a18941d88263177d006600c87f90df62e7c30a882e8033114c14f87f91fba1bec078817d12ca0b640b382110c2a29bc69c86911c1e034c05d86db0016385c2a1837507a23bcc3ab80191dba24145cf8fbf1f5e2e841ce864f1ede134224dc615105d0c46398849b117a235c3fc8b0b0fa62da437d89af0c2a03c441a8b9f12c20c444138afd0be620bc121c243176d114e5d08d390d22383c06980bb0a061b6c25b83d11de61d5c28e87f90df62e7c76e89051dca0db41c48615105e03c430a87f905b22e8437d8b9f12ca05f403984531ede0e72229c167042229bc7df87f90df6114c1e6864e844b2e7c0b388db044a2e72229cfaf1fba114a228cfdd1f5e236c4748b9d00ae0f3422840b785b2059c31284e50c2a0f1432981ed01b202dc53a84ea8a3b1ebc06386df12fd00663d780ef00323012274cfaf1f7e2bc460484590f960f8c204830f0d3624f47d985af154111b6108846c89271c841d9831a82570e6c4b6812a88db0b642fa438f850e0ff2074cd4f0e0a03a46b28d6311fe1e841c7441f8e62238a20ec6270cd10d1679c846c844b02c427488db0606084407382d90626089438f8621082e107420f83450a9a17d429e849305d51276379849c89a30f342684313973a0bfc073831287eb0d7c2c34291973e18541a483b105220372141cfcd07ea1474141887884ab153c11e410784aa059c08345478aaa18dc2a3450181f22a52095cd3902560e6a15ecfd50a0109ae2088643057908261438e231c1e34e41358bff0257245434c812b04121a32246cfb5086503160d282d90c2a16cc06281a505b2059c0088a6f091911760db89a91586053a174c43f08b903a60ee82e912da03a220ccae90fce2b621cfc4f709bd0b2e225893284ab190c0d285b30c2a07b416c816704220ec423c82cb04aa301407683470e1218342a48419073e04bc411455b8f1e304a1c2c15f07090dce16c83728aab18542d981670c6e069416c81ed0022072c013870917ba086c29f86e114de28d2257c4bb095212b4257454f8b6218540e081ed0e11152e20d85968a8f185410881ed09a514ee16c82cb0ffa2b42295cc090a5512462d7849081771a4405d427984f22692295cfd51f66) (ReplayFast.packedGroup 6 0x3f347e78ac70afa2b140b3864f101a203c140849f02020dea085cdc104aa059c2e282d9087a3f7429e810b1c9a0afc16180f11026305c3c28a6f137e29e44b2827f045a0bac18e817f098e063c21185230ba2047e2778bde82172e7c24d8fbf0c2a0d242e281670a7a3ebc2d78f450f622abc7798edd1c1e12dc5f4840f121a11d45788fcf18122b142bd812b028e3ecc38283768203025454240e9801201d45cf859d047902de00b872500ea2e7c5d08a57164e27044b289850c2a2e7c2e2802f880a08441b44017805e005c0048075173e04045ce8ba1016e0aa415f82c30b8a059c4df803509e20d2430a868b0a7a29bc409831d01622c5c07883530282258418c832707ed00be6a780171fba02dc0808e4d1a72383c05d8e171ba6370434280e900ea3b7469c86911c1e034c05d86db096e2e845cf86df00160ed477987a917d21ebc24d8fbf005d04065d08075173e042c0048101002e2e7405b84f1056e0aa415f811f02be2bdc080415f81620c4c5858b55095226d458b89610e3e14b427d411f8c2a12ec18683130a01042e5d08075173e1b7c76e8d390d22383c00580d301761b6c1da8ef30f52385c0808af70a862fa43d78009002e1f9c5ce873105fe02dc0588f6f09e23f7415482bf00e600cc1d68063021626d45168a530462258c4b0852d083e091420e87bb0faa1ca458584b11335042e7d78f31013e18540e6840f1f7e0f3423a410182022e8403a8b9f06fe17140334101974202dc5ce809f1ede2e8403a8b9f0dbe3b7469c86911c1e002c06980bb0db60ed477987a91c9a12dc5f487af002e02dc7ee8d4f1c2e3ebc7df810b1c460a1c7158bcb1dca0db44828aaf07122bc460487cb07c604ac1988fb3061e040434d84011faa2ffc7e68fcf0f86094a085c01716162d544b089ad15da2c5c3f380b716d21f4c5558243125617c40858687062a270a05bc075016e2e7c24d40b7802e02dc5d080750012047c320863b173e0dfc25d8290823f01d400b8ba1023e270451685c113ae0624229896514060fea005c0d30015047e5d08075173e1b7c69c86911c1e034c05d86db1c9a12dc76e80171de62fa41438e17023e388c7158bcb120a1b3c00583b50d7e1ebc1088f6f1f7e3f746a78b9d1f5e3cc479c81b709323f340f181a90bd6057a0dbc075173e08f208fc017023d057e1058400802f00242ce8075173e2e844ec815f002d06a67988faf09323f3c563857d0bca1ecc5578faf078e1f7c5788aa118123ecc095c7cb127a113207cc615078a07b453a40c796fe054c39884a0818b1ff43fc851a80eb2e945d0861500ea1bec44687e70ff61ff43fa80c50cae194c1d8847904b206240c8801101b1031603a86fb05b222343fa87fd0ff62e745de839f0a3501d630a8009180227842ce858b02ce0b6429f8347048e125a013c1e703ca1cbc36c4017973a0bfc49c812b018d00265d08009004e142c07c80c5173e0e0404183490b6206dc0dc8737174a1594108801706c61894124816d138a0b142a88075175a0a84156827d09de22145c440178e4a2e7c2d883490c2a270452b8985140e0bac04a8016818b2e84004802713c2031207ccba10012009c5ce80f9173e020c0db81b9018d03f625d854a81f32e84004802713c2031628585d50c2a03140f686370352086438a4027804e2e92063c68b1389009e0048ba1044627845d08009043a089412580c714ae27045cf8349070230cc39282110c2a168446689851022278c20283c306d60fa43098017012a023c22f870902ca03e4013853d05aa0b742af8577060203f2063ce0f1a7202ec70b8ba10012088c3878dd3049614442898201001a39343828b9f06920e0461982110b26031c0f18bd7108d031e7d7821d1ede3d142d78d390d22383c06980bb0db6002c76e83b5174200240068e4d096e1afc77286c9018e1ec45578b9f0702092c6198fbf120a0e2412d82628403080400c426395e214aa12dc5af1e8a3dbc5d08aa11e9a3ce42298f3084972e84004822313c208f45cf4249829e2712112cb9d05fe2e8400482231272003434589a90abe038c558870902be27644f08b9e844700342a3421d9742002411189e11742002410e85110a262b0c1ce8b9e844700342a3421d9742002410e412382460e1c18e421d872e18540b385b3034a0b64033853f048e0d1c4f0849683c70ca414141dd85da2f8a09cc7dd0595048e5ce81390245072602b83ed0bbd06fe10882ff0d6904b65a0897c802f059c1254009974a005c0048b9d03222e7c096849a82172c2c0c18ad08013005c4e0812d00122dac5d081bf1466254430a81ed0392137c169810b0e3a1cbc10b85210002134a0e4c61503da27045b580e7078a29d4424871c837f04b45cf849a825b002408f801682572ac402e410996d613e408488670cd1047e4e08455162e159a004cd391c1e388c14380bb1c2e38ac0048bcb1c9a02dc00b404b9562003a004c04b13c22e7c24d804b173e3b747728ba11c1e34e405d8e170d22034c36d854300160dd422d86c90a3a047c79880530c2a08443f38fdd1f5e3efc5858ad102b224144b28f3902562e7c0048ba082573dbc2488fcd1f9e15ec1b4411f97422e7c02587e716162b440ac896508a5043e09685ba8097012c00b89c1021e084424d8b9f03222e7410e82ff09be23c2087c017016f)))) (q (q (ReplayFast.packedGroup 6 0x246a028c00909ea00a60048197002a26d45cf8009170e2e7418280c6802b005c24d8ba5002e2e8401483c5002a18540048175158603e40f6805080532e7c0048ba1002a016400b85e300520d8c29783db07fe01ac0388023173e254457786d680532e745d08b9f12a213c412780150012005c0ba8a3300b2178c1b180e907b60ea403785890e4e17ec28c402382ce0b640cb81d2802b005400b849a802b2e9400a8017001205d45d083c50c2a07b418c801f9742178c02f83990719005600a8b9f0c2a005c3928a330046007c04a895108ce2364591816705b201fa011cba1002e002400a8b9f03220d8c519872502ea18542f1895108ce14bc46c816705b2065c0f68921004606a45cf402380460c6402f897b07b600a42a081d30b8607c440c846b07e2186a011c3410c69005600a801700120aac5ce401580122e741858ba1173a021c276800900c2005c00a807b0046064c18e40238c2a2e842f1802306ae0d1c151802509c204ec20d8440802b2e7400a80e101ca143c0ca83d2810f02445cf8ba500122e845ce80170e6228cc27885fb05a62544500824f082e0d2c3bc830b173e25445d08b9d00c2178c039819701aa05bc0b580868123002400b8b9d060a05d45d080610bc613c40608091002a039451c84ad0c0a03e408040918012065c0048017173a2e8427885e300c205d4048830500f615a430a816702de0d1c302847d0a79040618280610bc605ba06acba1173a0184182807b0c2a178c0cb850681232e7406f80e311120242060cb9d060a05d4060801505de03940d7821b11e103065ce830502ea03042868ab10abe06bc10d88f081832e7c5ce8ba109e20304182817500c21854048855f00f606cc12685c70ca902465ce8ba1173e13c430a8ab1067a137c1ae8341082e049404882a281832e7418281751742018430a850b09e203044a4807b0b160932060cba101be2ac438a81c2804304cc2e8401781aa0084004816705b217140cb80f5017e005a02ac19706fe017c0768942804300245d080d5174a015439285c502ce0b640cb80f5004218c452989b509e62594108815f05fa042c5e783910235005e2e281670692185400b40218012059c16c80d50b8a065c07a8ba1174a3dbc0fc86df00aa3efc7798faf1a721a44707800b01a63cc41a48615047a14f4010861502ce0b642e2819701ea1c940c88b271382295c4b28199089d0086010861503da059c16c85c5032e03d45d083810bba1c2402f8a6107ce113a010cfdd00420f340808dc10286150406082031c2e1b6c0958edd047e28cc4a88a290ee904ae09583b51c9a1ea42cd8475081e2fa42a1812f16d2069c17c8417145201841d2818282033f743928f6f174a34e434881011dba04ac0c48e4c82570f3430a8f31174a3efc7d78e0f0016034c21c87a90b3611d42078be9096e0d0c5b4812a80431854010844e8333261420241898b0a1da443683ba82730b7444240d5974a0352055c2bd16e204e2051c723147e2d9c4d886590146198c055812d033e18a40c4886b10da14b45f286a3088a066206acb9f036e0354446413384fe0b9206ac0d50c8604ca0bfc4110c2a110c186831c81ab01540db872302662e7c5d08a6514660354297895102fe23640b3861500120afc16c81970f3e29bc410881906aa2f7a0dbc00909ea00240cb8b9f00aa28cc39285fb12a2093c17e84a113fe155428c4133842206dc099800881ab254439185fb096615743b8876f0d4e03520dbc2d9080e00220dac72516fd06a63928100833325643b081dd0eed06263918801069614b424e413380e6066202ac055174904be70781b5071d02ae10b866280ab00240cb8b9d174213c402a8211174202ac0048b9d00c2059c2e282d901ea042c4b28c2116160d2430a8c0516aa14f40e7812f03be0f6a08dc613053a1f5c3c2410b85b217140b3821117420d2430a8653180a14f403b857480ab02ac0048ba1173a13c40cd8ba10bba0e045ce80610afe18141f682110b622e7418583490c2a209454a8055054a037c07180bc81570024055810b173e066c44640ab82162e7c446800917422e7418580610bba16cc0aa80ab09da0e5c08d83dd13c22924099807b07b20392055c5b300120e0c0c484f30155063e1aa8528815705545d085dd173a0c2c03080730156087c328807b0c0a1c1a0c4c4fd01320b64521410b973a002410882d90216138a055cb9d00c20e5438a8ab10155060e5d084f1038e120a0bfca3312a219ec2fd824f0695057e0c18a5282570d2429e89470fa60c22085cb9f14662e745d0872701ce037c07189510bf617dc26f8a730c2a2e7c51981670b661c245d185550a7e079c1a78844820328cc2fd8951049e0f7a074cb9d060a037c1d5400980122e9205bc0e300b9004e03a801307e901d6272835f0741005e227853c801301d40048ba1173e17141bf80668013005c392800914a6259403a8ba1173e1714229404f8e1208f2004c0751dba34e43488e0f0016034c05d86db076a2e845cf86df1de61ea4798859b0c2a0d240048f6f1c2e374c05b810b00ea013c24d8b9e809f005c0748b1716162d544b08101009e3932080c0e916162d544b289d50b8e3f747df8faf1ede02dc03a8edd1a721a44707800b01a602ec36d83b517422e7c36f8ef30f523cc42cd8615002e12dc5f4840f08ea) (q (ReplayFast.packedGroup 6 0x1c9437c8b4f145a13144da814513be038400f8761025a23f4463836f10e21e5432e80250f92031a09ecba513be294a08cc5530f960414198830f021229f408c40c1973a264c6a68dc11ba6388c69c80c102a1023e0478ba482771c9432241379812102c097413395122462097c1050212133a08ec3f315e22a841fc8471020a0cc4187810902323f3c08e8932825b2e945b0871a8257246451741278f9a1032092c7910d72156411a8838824719f4620870082373f5c1be41199fae12f2086cfd70d1d042e7ea837c82133f5425e41079f6a3f0a082cfdd07c504063d787b081ff1ebc3d940f987ae1b4a07ac3c10da503be0ed8f3a81c7048c5ce405180a22e7a04ac731012903860968ba4818b03145cf40df844210d2065c1790bc6032a06aca33066d01ae200806a818f1a5c3a940718a2a01c2062c38b0d01026e10886150692171401a843502ce026c0f6832f09b622240c68298816f171c327408f937a061203ac119017501c61c0865a80db173c1e68623038901a605b8b9c802b01b400a40639e8a16bc486400f8422003a02ecf450699003e5cf800f111a003c0068ba0809b176410a400f80ba01340d28b9f1466003c0048ba500c6146c39385fb00e1018e0078009173a01743928ba5173e28cc2fd807080bb003c02682d9034a2e7c4ff8106809b2e7c007800912a227ca025c64306e5003e0fb800e803f1be434e400f97422e7c0348075011e031400f8ba5127228cc2fd81a5016213c417f8951049e285c113818f001e037c0718ab10e122e8c53886a30c161564031804c801f16cc27882ff11e2043449882d700c6182c007401f818a16cc03a808f05fe1c9c397872b012a043416b800f813e18fc31c80b105fe168c02e84f1001e2e94585859d009613c45d2885901222da43e98239149a2dec5558ba308d2007c21586788097031c313865f082e272427b82270096233c3e7847f155605a400f84fe818f13c4052c17b014a28ec5df40c5974a01a45cf8a3312a2093c0638b9f00ea25443938b0b018a2b42063c5fb0a3102ae2ac82290b4a16ec37a81f50c0e1d7a047c069173e001c0d285b3010d014e207805301de03fc0a3825680eb01a45cf8b9d00ea06942d9808794662e9439285fb12a217b4390820f08ce093c32b88cf14ba089c247847f160625645d881690ab222fc46a8149045221ec0a687b880eb2e7c0038b9c80d32e945cf84e500d22fac058864309522c5c37d80070fea0c4c27b874280d3393469c8b9f173a001c06a80bb00d22e7439286ab174a2da43e980f511c206942b580d5161603e42088075018e0762034cdd304f212dc71181051c56067476d869106e21afc77286c90a3a0db42b58fbf174a190c0d285b316161c9435589931a9a13947a28a3312a227843908dc100d21c845d289b5169e132c0c281450cbe104424989010c4e0382034cf310b5e0074208893900a6243403487210bda254439286ab146627244e584f7119e089c19387cf08fe2c0c56182c90e7e021c41a82b10c4e175c15985590c8e08a43dc40698cbe189c77980a91df627bc03481511e723d3403f8459020202ac7d78b4d15ce044c4378863119e023c48187c08157302476d8b9f0b4a0cac05541018c8616cc0d286f50f1e021c29a85170591001e39286ab14662e9458b86fb12a217b43fa854509ee288432f86e714ba2d6c2b185d7117e235404384a511f60c8434b800681ab190c06a40fd8aae2e9207ccb0b05e903d65d28b1716d21bec3fa84f70cbd03ce5d289b5169e1d12037ce231a7235341eb806e81d30f5c71540e58df61fd43fd82c0818f1fd42728ba510b229345b487d311c22edc1b080c70e3a0b8c4d582270ce20bb4378870318261f6c44740e1924e11dc4ae40d5872e24244d988ec818f09b41378460818319dc05fc67302fd02b63fa81ac814713c40bd82ae80972e7427880b105fe2e945a688cf06360744244832713da12541ad804a812b1c9c39288f481232e945a689e480eb216403a408f973e08dc190886f12160bdc3f583bf1525021e37a855a80ff3d142d7835880f71c9c392814a80eb1f4c47083b880e325445ab824f044d01be715819c80d334e40ed806909d20542035c7df12a901862d783c680b70b640398840804b1974560802480b30cfc28880fa80ab084416c813d1809014625d83490c2a005c4e783850d8100a617e8211114900961e7865c8047023c079401f928e15e42b98136802f0d2407e401580b622c2004cba5003e17140b3801500122e8400b817505b2065c07a80250052015403a8009002e007c00a81670b8a0b640cb80f5004a00a45d0805500a2059c0cb85c505b203d405f802280a30d7c10d40299742178c4da8a2d0eea2c444b28391042200a4392815e80530bf40b8402585562e72011c10905fa05c200fcba500122e8400f8059002a005c2f1802906c60cb4012896507fe01ac0388023173e1ab411d402980522e7c0da80148053002400b817500f62e740048ba1003e016400b8b9f002a178c1b184f107b601bc0a98126803f2e9400481970052005c0048175174201841b184e5003e0e8c03f80510e26005203fc21105fa10a40b8850d072608ba03dcba1173a25144874061801200a40288b9f002a005c0b380a3174201cc0ba85e3173a243c284806109da0c140b78605015a) (ReplayFast.packedGroup 6 0x1d42029c91917f5002e083811b08120c3c0868fd100161122021cba100ae211a005c6091f5d000e00180090016010c58b8a8b0d0d010e58b8b0b13f629dc199400b80060024264800a80673d142d78ba10dbe0402005c00b0006003c0048ba10c2a059c2e281ed03820154132851f02ee07bc18c402d83de05dc2cf400b8016000c00480f107922e944b189610a5a2a3c545870b0575002e01680030012002c5d28b6713821c6c5458666805b000c58580090016179c16c82111742003c2e2816703822e9430a81ed16562c5c56886670ffa1fd4545801109ee1c6c6028627003a099450f851f09e607bc0a0831904ba30ea005c003001213244b28003050e34e43488e0f01a60d0c71180bb0e8e0ff400583751c9a2f2c22d800f17421b7c6e980091b820b6421e802d12a23b7477981e9126a0b842e286150ca6290c033864f005e3dbc0198487101210dc03080ff1e622bc43d18043174a100c04d8d4f1f7e0824035811880872e742018ba480673b7400182871c1e388c69c80bb0e8e2f2c77989351ba610f40078ba10dbe07fc0778f3108021edc040402d8006059c00785c505b225941088b0b174200241a486150ca6290c5958077054e03741b484cd098e108c213826506aa15bc08f8b88800707dc00188b7001e2c2c3fc87310eaa2e943ce885f111a2b445ce8c3702fa2e844b280b105fe01cc01988e909e2027c016834900da2efc1aa835b07962464173817b01c500ce17f80688007000c4f2887f174a2da442c871d139627245858227024d00ae04c813a802708142ac4007801e12ec050400383ee2e940018a3312a2004c5d0807b0056001c001402b973a052c073824f0bf61462001c003001e2e941a48ba100260bf45858033162e1f9c0158b5502b22e740348088805727542e38b0b13aa2c5c5aa8aed15c6014a001cedd0026393469c8691001e370410182fb096e02d47b78ba10dbe01ec09e8f3100062bc4031840f17d23bca001ce4d1a721a446e0820306e23b7417d84b70d7e16bc7a28013174201ec05a813d1e6216ac00786df1ede07e43d18003082e1054209865f0c4e00ac20980b1006a04ac0b6402b85f2095c7798207174a0bf40078119014a3efc7d785e306c6037c2c381130b3e00ac22b84dc8007393469c86911b82080c1b88edd05f612dc35f85af1e8a004c5d0807b016a04f479885ab1ede1e8c00786df032e07e417e8ef3016e2a847a681ff126a095c17c809f09e202c47df802d1f5e0d242e2813700da3f347e780a901ae251c5638a0b08be000c0218a0d00fa1e8440480aa816f2e9458b8013032e0bf40078119014a3efc06f8faf0bc605e4312833501962d3405680a90ea215a426e8265015e055a05ac4f50025029608c83f91f7e11c4299812e802707dc00940a186fe1aba009cb0b00261f9c2648ad90b8e003c1a48ad1162e2e840508013001e1f9c5858ad1162e2b645718aed0b8e0d240298ba481432e7417f8069174a022627880b105fe258426a88cf161a225c4628325177e0d6c48c83190f76028405c853e80a71c944b089651186135427b88cf161a1bc41d387950f26175c30881e080672c2c20c401383ee34e46e08e4d0d2202ec17d84b706e2003c7a285af00262e746a782ff01622e8477983d1013e13c401a8033173a2e945d084f101621044189804900a500ce7b7802d1f5e0d242e280331e6216ac557806d011205b405c823c811313c404f800f0dbe02c417f85af1e8a374c69c843d0d2202ec17d84b71616388c5df80a902520d941ad89ef1232095c13880a3059a2a8c2f5811d02a21e62036cba5162e2c2c313865f1392272c27b88cf0a3229cc11387cf08fe16f405a8965155605a41b2853d0c9e14944a34033973a13c45d280b105fe26d4108813d0cbe1c9c3138033014900b65d28ba109e22c5c5858b4d015a1d4427b821710c6233c32f802d161a2b6c31387d5177e0d941198aa880a7197c3138133092901264e489cb141e29ca009c5af1e8a374c69c8dc1087a393434880bb05f612dc1b8800f0e4a2e8436f8ba5000e3bcc1e88edd17d20404009809f05fe02c42788fbf00922e84009809f1f7e13c40588e4d1a721a4405d837105f612dc1e8800f0dbe3d142d780071dba3bcc5f48101162e374c6e0843d0976104424580e7156618ec05b8faf069217145a8881501ba08a41f483ef018e3cc40298063084a02fc007834905fe01b41e685bb05ae022409a87910d721b74428831e817f1f140828331061e0424604807f03fe24d405f825680933dbc09e8f3100a6018c578845902322a847a681ff126a095c33b86730c2a084402486270cbe105c0c78482816f2e9458b8b0b169a02b43a884f7042e166424289fb016e1252009ce4d1a721a4405d837105f612dc5d283d1001e2e8436f8f450b5e001c76e8ef317d2040458b8725132637045858dd31c463534037893505c2018c07080071dba393469c869101760bec25b8ef317d2003c5d086df13263704037893505c2018c1b883d11e8a16bc0808b170976122c0628013102a3efc11480c71e6203040ff84011e9a01fc3ee845908960462070cf6f027a2bc4798845903fe3d3455081191f7e14cc21f810506620c3c08483f9091a3ebc02e8b4d015a10043a884f702a2218c4678485025a2c344fd8b5b060e2b9418b40c7974a))) (q (ReplayFast.packedGroup 6 0x140078ba1006a2e9434580030702293400b863f0c7216542ce8b8503de0a3c10d80130631005e00180050422001a009c15b16550046005800f01220d2400185b1174a21645b48ba1000a13c41c0801116f6206c3bc84ab0cc900460078003012216c45d288590fa62da45d0800509e20e045858a4d1556197c5bc80610392019a005c00b042200143458ba10006003c01a8653037e0b645d0800509e2003c00183810b2a1674021839103de09445f6400b801600140078ba1006a000c345804e801700140078ba1006a02c42788ba50016085c48c81d10419002e00180110c7e18e4005800317420014278800f07022e944e489cb082e18e431f809f01622c2c0568595044e010c30f80a3092a2a0430e8a2b061214945c2828904f5002e0078349174a2d340028ba1006a000c2dc809f05fe02c413584f107021ba432f886310c2189c5df8b8d04e209dc1b283550016295414a831d082a05b4146828b0e12057458589891552284c55b84210a9100465d0800312722e945a68005001e00d40d2809f05fe02c42788381009a02545858899058e014c5fe8bfb015a02242d48115187629c458687d5030e004420b8a3d17be189c1db401180062e84002800f070209ac50b87331012284a005c0270e2d001e16c81a5163900165ce800b000a0024009800f00062e841c08005000e177400489390c2a1d9c0148011000a00240038029173a2e8400787250016230c0018381013a1be44b5803b0f2e032422f401185fa0844011807b00be1f62003c00500162e740048079000e3dbc0088ef3002e3cc4005870f1a7235345ce899300ea1a443548dd3003203d472684b704ae0b340318af1042200147d785af1e8a18cc1ba83d10b562abc5d0800f0dbe000c3f389e11dba24d40ff8f4d15420fe452a823d093616747df86b512660c0c08782bc802f2e745d2800b1742003c39280050692002446180030b620e045a7809d0df2007c4b5803b0d5e1e5c1f683e707d20fac26689e50c2a0844064831d02ca14f45fa857706a1001e5ce800b1742003c3928005000624e41a48009118616c42088643000e19bc00f89e10a260142008cba500162e740028649001100160028017000a0044012800a80232e84001893902ce0b640cd85dd001e0e043b385b90052004417e82110b5a18fc31c8023007a017c0ea8a6103e6061a011c00302aa18540078023116500965d281eb16d22ba43f38b0b163e187c59089cb0e3900160058b9d042218545d0800f05b2000c2dc838113c21f9c585808106d200bc0918a43000a2024015400b974a002c012802d004a02440078ba100160b64001819b0bba16e41c081c10f56059c30a893904361b1c0f68a6103ae1832016c00904e601da012c00f0006002c2dc8b9d0e4a0094005861500062e842ee800f07021d9c2dc80290022070424f807d00ae25a2012c00902ce150403b8229098a21cc00f40179742000c007807300b6053c2ce802c8023000c5d085dd001e0e045d282fd042226d40d08116801700cc001800b034a005c00785b9173a002424d8011004900ce0058ba504220b645b48003001e16e45d0868302ce185449c81c103da18341308b2a802f003c00587d3174a2da40018ba11616190c1ce80ed01d601c4555804f001e000c2dc8ab702ce18541a487090a91002e005865305b208440078b9d0012000c2dc8ba107022e94585804b0016194c00181a5001e16e425d80170065012e0258a55093e059c30a89390382305c5958bed005e07b4306842306aa097412f846480971c84573847b0cad00ce008817e802f059c004800f00062e841c0821105b20694321800d00b2012c4d58ac30a2603ec29c80b28017000c5d281a505b2003c2dc8b9d0f3a059c0e58229085e031c00b8087174a2e743ce8003001e16e40d282d902ce072c114842f018e005c00887ab069218543928ba10702002c2ce8595047a0f94056806d01a213dc4b0849f0eea0a4c5948a84801716bc7a28b9d0006003c2dc8ba5034a0b640b381cb045210bc0638f3117421b7c6e089930f3a39340378ef31dba24d40ff8f4d002e3dbc55082871a9a34e434880750d5203e471180e907fa0b34031863306ea0f443ab803300fe116400887ab0e4a374c0418fbf0aa6002c3e5805d080205446f3892f10a621342dd810b06620c3c25a8fd112663ebc056806d09ee258432f8775060e28dc2b140179742000c32180168027230c5d282b510b22da4392806b02c204fc25387f1091e2de45bd86a100261e543c982f1120e2c0430f407982c21f9c5858378804b04fc5d28b690cbe27244f28b4910b22e840798b7b01222de40078349000606942d887250fa623845858361149a021c04c8aab04860094033892b00f2022c1ea8525101213cc0928559143208ac1d740998fea1fec07e4089974a0794431875081032c2c3f38ba509aa2d345748b1f0c3e218c15d407d927222ca03dc29d0906105c32f4017801e04e41088003127218541c0839d002e0d9c4db845d01da02f4237847304820b3c2e6835080ef185400780030b6206c4081814303820b6411e8513037a008e0b6802280db2e945a680ad085e015202cc00300b2003a035cb490425019e1a4894704ca294429e4061814e1492029c5130a22014a02bc413082a05cc0b6400b8f96002a02acba5119e) (q (ReplayFast.packedGroup 5 0x84430c800716160014008800915ce135c23d8012800f2a1c00d8a270612131c266880906ca248c3e7856d05b2001c00c8167002a18fc2ca812100410076002800f1742007400b8b9d0006206c00884810e36186400c401d800a0074008800901aa135c0d18b568033003c00183810b72006200bc005002e2e8400280110036007c404818a8037003c00183810c2a16c400d401f801e000c1c086150b6212ec00d401d919a0012006cba1001a000c19c888d001b00345d04019842200641b4401b803200ba000c00100150066000800a802f06445d2401589e613b450d401193822e92004c009001707dc002400180160044254800b00222e94321801f0df61c3416f87f50ff61ff444680e51616190431d8ba109ca00640478017133a14640988be5042e121400083b31356189c1b2892705e62eac13a84e5003a00542608431085a0c742b880f68033002c0088643003e2e84272870d05be1bec3fe8019161612fc4a882750046006c00a803f137e00c41c9835b068222c4293844707c1008e00580110c8618ec585801f01ca1bec3fe8ba1097e254456d864105be024c00e831d02c625340fd81fd022a025c29b401f86722e8200cc00b002212a40058011174a2c2c32180db00321c34072888d0df61ff43fd87f505be2e84272801f011e005c4ce84b917ca085c2428001076609d44d5862706ca118405782691876246c18c8039006e030c06c401f8c861c3416f86fb0ffa2c2c25f801d12a21e2c56d85c70676024c00f80150639007e0b184ff01a2253200cc00b003201045d0401980162e7c2618011174a2c2c320863b0c862e841bf84e503ee012432f86270032277c14b821115b6136456885c70ffa128c16f804500ca26ac1de80c303020bcc0dd4019801600445d28643162e2e7c5858349003213544ea84d9095e258430c8054803302145cf84e708c5005e5d28643011e12e44dd85be802b00fc25f82df01b609d437787fd002a26fc018811102ba023452d40119742002c245895e8017002c5d08011111a0ce2008cba1001a002e0fb8011002e2e745d0803500160ce200bcba5002e26d44ef8a2d0ee9005e5ea801183ee0042009c56d01a900460088b9f111a00345d04011974200445ce82ff173e01a4005cba509e202c417f80cf05be002c37d8b170ffa1fd427b82d10cbe2464313820c80170bfc0428939001500465cf801317422e7c4a88ba513c209d4042801105be0c9c3fa88610f9e1d340d589c480232e7c5d289e1010a004432b4013974a1bec58b87f50cad0046191842f008e220c4e2400b819e262c11080cc800b00145d0800d00050016008800b05b2) (ReplayFast.packedGroup 1 0xc000809704220b6c60b4003802e2e740028003001e09aa002c00d0016003c5d08003070200740028011002e2e7400484810e36))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008840800400000008000200000000004002000a0000008a0200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008840800400000008000200000000004002000a0000008a0200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008840800400000008000200000000004002000a0000008a0200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 55, 59, 85, 87, 101, 114, 157, 175, 206, 219, 226, 231, 235, 250] 0x40008840800400000008000200000000004002000a0000008a0200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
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
    exact (j9.mp hpred)
