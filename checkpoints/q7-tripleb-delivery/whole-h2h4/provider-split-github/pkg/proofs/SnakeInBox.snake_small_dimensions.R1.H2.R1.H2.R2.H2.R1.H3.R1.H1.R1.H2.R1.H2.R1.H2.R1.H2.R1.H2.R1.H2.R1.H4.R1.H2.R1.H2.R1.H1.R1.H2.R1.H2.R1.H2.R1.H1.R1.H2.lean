import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e6f52a6)) (leaf 0x1c634c61883)) (.fork (leaf 0x1c61cc33863) (leaf 0x20230440841))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1d239471865)) (.fork (leaf 0x13625c49883) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e635469893)) (.fork (leaf 0xee1d439863) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1e22c4578a9) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d61b43582b) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1da3ac7186b)) (.fork (leaf 0x14e29451883) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1d232462889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1ee39c63867)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b235c63897)) (.fork (leaf 0x1ea1d432855) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xba15429845) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe21bc3584f) (leaf 0x11e80c))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1181ed)) (.fork (leaf 0x1722c454889) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19626c45883) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 58 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x18bf102ae)) (leaf 0x1ce324638c3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1b235462895)) (.fork (leaf 0x1e61cc29833) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfa1b43584d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x18622c41803) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x85)) (.fork (leaf 0x1f62f45d83b) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1d633c658c3)) (.fork (leaf 0xf21a433829) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1e23a473869)) (.fork (leaf 0x17e27c4b81f) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021e43a859) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16e29c4b837) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1bc2782f) (leaf 0x120810))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1de39c5786f)) (.fork (leaf 0x17e2bc5588f) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x10218428821) (leaf 0x420740c815)) (.fork (leaf 0x17e2dc5789f) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 62 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 95 [91, 87, 79] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1857032aa)) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ca1d434865) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ea3b472865)) (.fork (leaf 0x16a25449815) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e636c698c3)) (.fork (leaf 0xee1cc29833) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1101b1) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1ba3344684d)) (.fork (leaf 0x1d61ec3584b) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1f636c6985b)) (.fork (leaf 0x1021fc3785f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1f22e45a899) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19e3346588b)) (.fork (leaf 0xf21a433865) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3343685d09c1362484501a) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xfe1dc33837) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1a233c66851)) (.fork (leaf 0x1de1bc35867) (leaf 0x11f80e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1d62bc5588b) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x2023846f8a1)) (.fork (leaf 0x15e2444788b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x10115f) (leaf 0x15222414809)) (.fork (leaf 0x1822fc5d89f) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 60 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 77 [78, 73, 69, 93, 109, 13] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 0 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x2bd)) (leaf 0x1ce35c678c7)) (.fork (leaf 0xee1a433847) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1d239c53867)) (.fork (leaf 0x1722644b889) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21d439865) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1e62dc59893) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1be33c6588f)) (.fork (leaf 0xfa1b43282d) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16e2bc53827) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19226444809) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x6b056)) (.fork (leaf 0x1762cc5583b) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da374668cb)) (.fork (leaf 0xf21a432829) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x102145) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1822844f899) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1ec3985b) (leaf 0x129822))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021c43786d) (leaf 0x121892))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1d639c718a3)) (.fork (leaf 0x1a224446889) (leaf 0x131832))) (.fork (.fork (leaf 0xd619431823) (leaf 0x620bc1682b)) (.fork (leaf 0x2023045e8a1) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(start h 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 96 [94, 80, 128] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x181efc2a8)) (leaf 0x1ca324628c3)) (.fork (leaf 0xda19431845) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ca38c52865)) (.fork (leaf 0x1a62cc49883) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1b635c69853)) (.fork (leaf 0x1e61ec3a873) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1e638c698b3)) (.fork (leaf 0x1e22c457891) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1da3346288d)) (.fork (leaf 0x1d61bc3582b) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1c629c51883) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f637c6d85b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x10f1fb)) (.fork (leaf 0x1822e45a8a9) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1b627c4d88b) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1be35c69897)) (.fork (leaf 0xfe1dc39837) (leaf 0x12781e))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1a233c668c9)) (.fork (leaf 0xe21bc2782f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1762bc558a3) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1be35c4f85f)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x14620c11803)) (.fork (leaf 0x3783f0600bd1742b04e03c) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 59 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 94 [93, 96, 86, 78, 126, 30] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x2b5)) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1d239c718a7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1762dc598a3) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1be3446784f)) (.fork (leaf 0xe21b43284d) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16e2bc538a3) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ba36c6685d)) (.fork (leaf 0x13224444809) (leaf 0x12d82a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x4f01e)) (.fork (leaf 0x17e2ec5583b) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d633c6584b)) (.fork (leaf 0xe21a432849) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1d239c64869)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfa1ec3985b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c234466891)) (.fork (leaf 0x10716f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x2023c4778b1)) (.fork (leaf 0x15e29c4782f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1e6394718c3)) (.fork (leaf 0x16224447889) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xce19431843) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2dc4f83f) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(start h 2 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 95 [91, 79, 31] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1887092ac)) (leaf 0x1aa33462845)) (.fork (leaf 0x1ca1d432845) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16e2644b893) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ba35469855)) (.fork (leaf 0x1e61ec39833) (leaf 0x124818))) (.fork (.fork (leaf 0xe214427811) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21b435865) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1d638c5586b)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1f636c4d85b)) (.fork (leaf 0x2022043c861) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x2023fc7d8df)) (.fork (leaf 0x17a2ec5589b) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1d636c668cb)) (.fork (leaf 0xe21a433849) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1d239c728c9)) (.fork (leaf 0x11519b) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x108177) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1722dc53837) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1c234467891)) (.fork (leaf 0xfe1bc3382f) (leaf 0xc758723e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1622bc558a7) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1d639c728e3)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x10c15f) (leaf 0xda1341680d)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(inc h 61 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b232463889)) (.fork (leaf 0xee1bc33863) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1b22644a889) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xea1cc32855) (leaf 0x12689c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1de33c4784f)) (.fork (leaf 0x1da1b42682d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1d22a453889) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13623c45883) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x2102202402803004)) (.fork (leaf 0x1f62ec5589b) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1a23346288d)) (.fork (leaf 0xde1b43584b) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1c22844f891) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1b235464859)) (.fork (leaf 0xf61cc2d83b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x1f63cc758db)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021c436869) (leaf 0xced96242))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x340580a012223846010) (leaf 0x105e04406))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x19631461883) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 97 [98, 101, 65] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1548f8)) (leaf 0x19a324628c3)) (.fork (leaf 0xe61ac31823) (leaf 0xda19426845))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ea39471865)) (.fork (leaf 0x16626c49883) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xee1d439833) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1f63cc69873)) (.fork (leaf 0x1822c457891) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1da3446684d)) (.fork (leaf 0x1d61ec3786b) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f63b47586b)) (.fork (leaf 0x1c629451883) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x104a07) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x10d1fb)) (.fork (leaf 0x1f22e45b899) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1d234464889)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ce31c53867)) (.fork (leaf 0x1b627c4d893) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1be35c698c7)) (.fork (leaf 0xf21dc39837) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17a2d452895) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21bc3384f) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1d22e454889) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be35c6785f)) (.fork (leaf 0x19a2444688b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x11620c05803)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 59 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(bitC h 60 1 0 (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x18ff1862e)) (leaf 0x1ce33c648c7)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ea3646a895)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16a2cc51833) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a233c6384f)) (.fork (leaf 0xda1ac2682d) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xd613425843) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x18624c41803) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x87)) (.fork (leaf 0x17e2ec5589b) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d21a433849) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b235c6a899)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e2344668c9)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1de33c5786f)) (.fork (leaf 0x17e2bc5382f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1d6394718a3)) (.fork (leaf 0x12223c46889) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2dc5783f) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 63 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 95 [91, 87, 31] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x15687c)) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ca1a432845) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea39462865)) (.fork (leaf 0x1aa2d44a815) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xf61cc31833) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xe214427849) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16e2d4598a3) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d61ac2582b) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1d638c658ab)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1f636c6585b)) (.fork (leaf 0x1021fc2f83f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x2023f46e8bd)) (.fork (leaf 0x17e2f45d89b) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b6334658c3)) (.fork (leaf 0xd219c32829) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3343685d09e13826c4901a) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1722dc53897) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1e2344678c9)) (.fork (leaf 0xde1ac2782f) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1d62ec558a3) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x202384688a1)) (.fork (leaf 0x15e27c4888f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x10915f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 77 [78, 79, 73, 93, 109, 13] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x63e)) (leaf 0x19231c62889)) (.fork (leaf 0x1ce1dc34867) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1422644a889) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1d439865) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1e62ec59893) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x19e31c4784f)) (.fork (leaf 0x1da1b43284d) (leaf 0x11d88a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1622a453889) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x11e23445883) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x73066)) (.fork (leaf 0x1762cc4d83b) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d21a432849) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1d239464869)) (.fork (leaf 0x14227c4c821) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1b235c4c859)) (.fork (leaf 0xf61cc3585b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ae35469893)) (.fork (leaf 0x1021c437851) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1f63d479873)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1e639c718c3)) (.fork (leaf 0x1a228448889) (leaf 0x105603262))) (.fork (.fork (leaf 0xe619431823) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3045f0bc1702c050040) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(finish h)⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 96 [95, 94, 92, 88, 80, 32] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1558fa)) (leaf 0x1ca334628c3)) (.fork (leaf 0xea1a432845) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1da3a472865)) (.fork (leaf 0x16a2644a893) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61d439853) (leaf 0x123896))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1e634c59873)) (.fork (leaf 0x1e22c457831) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1da3746688d)) (.fork (leaf 0x1d61ac3184b) (leaf 0x11a804))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f63bc7586b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1b634c6589b)) (.fork (leaf 0x1021fc3b85f) (leaf 0x12b826))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1161fb)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b62ec4d893) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ae34c63897)) (.fork (leaf 0x1ee1dc39867) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1e2344678cd)) (.fork (leaf 0xde1ac3384f) (leaf 0xc4581300))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1e23bc678af)) (.fork (leaf 0x1762bc5588b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x116a2b)) (.fork (leaf 0x11718d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x12222408809)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(conC h 10 (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2b9)) (leaf 0x1ce35c638c3)) (.fork (leaf 0xde1a433847) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee3a473867)) (.fork (leaf 0x13225c4a889) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a233c4784f)) (.fork (leaf 0xe21b42682d) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19224444809) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x6604c)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d21c434865) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1e23a4728c9)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1c23646b859)) (.fork (leaf 0xfa1ec3585b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a233448851)) (.fork (leaf 0x10a16f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x2023c4748b1)) (.fork (leaf 0x17e2bc4782f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e63ac738e3)) (.fork (leaf 0x14224446889) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xde19c17827)) (.fork (leaf 0x118a2f) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(start h 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(conC h 11 (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x15787e)) (leaf 0x1ca35462845)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x20238440861))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16e27c4c897) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1e61cc31853) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1762d4598a3) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xda1ac3284d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f63ac5586b)) (.fork (leaf 0x15e2a4538a3) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1c23746d8d5)) (.fork (leaf 0x12622c41803) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x2023fc60881)) (.fork (leaf 0x1f62f45d89b) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d63346588b)) (.fork (leaf 0x1d21c434867) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1d239c72869)) (.fork (leaf 0x1be2844f89b) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021e43b869) (leaf 0x128820))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ee39c6b877)) (.fork (leaf 0x17e2dc53897) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e234467891)) (.fork (leaf 0x1de1bc3384f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1de39c678af)) (.fork (leaf 0x15e2ac5388f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ce394718c3)) (.fork (leaf 0x19e27c4788b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1fe2fc5d8af) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 95 [93, 87, 127] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1a232462889)) (.fork (leaf 0x1ce1dc37867) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x10813f) (leaf 0x1ce38c53867)) (.fork (leaf 0x1b22844c889) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be3646b897)) (.fork (leaf 0xf21d432855) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x10716d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x1da3946686d)) (.fork (leaf 0x1722a452889) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19623c45883) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x2402803004003004)) (.fork (leaf 0x1f62ec5583b) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da374688cd)) (.fork (leaf 0x1d61b435863) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1de3b47586b)) (.fork (leaf 0x1822844f821) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be3746d85b)) (.fork (leaf 0xf61ac2d83b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b635469893)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x122814))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1e63ac71863)) (.fork (leaf 0x13625449883) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xf61cc1d833)) (.fork (leaf 0x1a631c61883) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 97 [99, 105, 65] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x154878)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe61ac31843) (leaf 0xba15426845))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1da39471865)) (.fork (leaf 0x1a625c49883) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b635c698c3)) (.fork (leaf 0xee1d439853) (leaf 0xd159b244))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1622bc54831) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1da3446688d)) (.fork (leaf 0x1d61bc35863) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x101147) (leaf 0x1f63b4758ab)) (.fork (leaf 0x16629451883) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f63746d85b)) (.fork (leaf 0x102a03) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x3f43f87e0fb1e43685d07a)) (.fork (leaf 0x1722dc54839) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b234464889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ee39c53867)) (.fork (leaf 0x17627c4d893) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee3646b897)) (.fork (leaf 0xf21dc39867) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ea2e45a895) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21bc3582f) (leaf 0x11e88c))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1d22c454889) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1be35c6789f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822f45d8b5) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 59 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(low h 125 [126, 127, 121, 109, 93, 61] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x18c7112ae)) (leaf 0x1ae33c648c7)) (.fork (leaf 0x390360680ca18822024) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16e27c4b893) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1b235462855)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de344678c7)) (.fork (leaf 0xfa1b43582d) (leaf 0xb956b236))) (.fork (.fork (leaf 0xb613425843) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x14624c41803) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x7)) (.fork (leaf 0x17e2ec5989b) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d636c678cb)) (.fork (leaf 0x1d21e434867) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021e434859) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023e4748d9)) (.fork (leaf 0x1ee2dc53837) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c2344668c9)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x120890))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1fe3bc678af)) (.fork (leaf 0x15e2ac4782f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1d6394718c3)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xba1540e815)) (.fork (leaf 0x1fe2fc5b8af) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 62 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 95 [91, 87, 127] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x185703604)) (leaf 0x1ca334648c5)) (.fork (leaf 0xd219422825) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1da394628a5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61dc39833) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1da3344684d)) (.fork (leaf 0x1d61ec3582b) (leaf 0xb5563234))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1021fc3783f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x2023f4768bd)) (.fork (leaf 0x1722d44c839) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x19e3346584b)) (.fork (leaf 0xd219c32849) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3343685d09e13826c4501a) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1ee1dc33837) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1c2344678c9)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11f88e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1de3ac738af)) (.fork (leaf 0x1d62bc5582b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x2023846e8a1)) (.fork (leaf 0x19e2444788b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x10815f) (leaf 0x19222424809)) (.fork (leaf 0x1822fc5b8af) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 60 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 77 [78, 79, 69, 93, 109, 13] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 95 [96, 91, 87] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2bf)) (leaf 0x1ae33c63847)) (.fork (leaf 0xee1a433827) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1de39c718a7)) (.fork (leaf 0x1b22644b889) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21d439855) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1e62ec598a3) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1de33c6388f)) (.fork (leaf 0xda1942682d) (leaf 0x11d80a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x15229c52889) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1922a444809) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x72064)) (.fork (leaf 0x1f62ec5989b) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ba3346584d)) (.fork (leaf 0x1d21e434865) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1c22844f899) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1f23646b859)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1298a2))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1822e45b8b5) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021c437869) (leaf 0xcd593242))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1ee3d479873)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1d639c71863)) (.fork (leaf 0x16228448889) (leaf 0x1318b2))) (.fork (.fork (leaf 0xe619431843) (leaf 0x7a0ec1682b)) (.fork (leaf 0x202304588a1) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(start h 7 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 96 [88, 80, 128] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x15587a)) (leaf 0x1aa334628c3)) (.fork (leaf 0xca18c22825) (leaf 0x19e31c27847))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1da3a4728a5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1e635c698c3)) (.fork (leaf 0xea1cc29833) (leaf 0x123816))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1e638c69873)) (.fork (leaf 0x1622bc48831) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1da3346284d)) (.fork (leaf 0x1d61ec35863) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1c62cc51883) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021fc3b86f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x110a1f)) (.fork (leaf 0x1822e45a899) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x19e334658c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee35c698c7)) (.fork (leaf 0xee1cc33837) (leaf 0x12789e))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1c2344678cd)) (.fork (leaf 0xfe1bc35867) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1e23bc738af)) (.fork (leaf 0x1d62bc558a3) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1fe37c6789f)) (.fork (leaf 0x10e18d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x18620c21803)) (.fork (leaf 0x10e1bd) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 60 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [35, 39, 99, 103] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(bitC h 29 1 0 (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x2b7)) (leaf 0x1ce33c638c3)) (.fork (leaf 0xee1bc34867) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1762dc59893) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1de3446788f)) (.fork (leaf 0xe21b43282d) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c23746a8cd)) (.fork (leaf 0x15224444809) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x5a034)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d636c658c3)) (.fork (leaf 0xe21a432829) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1d239c54869)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1c23646b899)) (.fork (leaf 0xfa1ec3983b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1fa3ec758db)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e234466891)) (.fork (leaf 0x108a0f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x2023c4768b1)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e6394718a3)) (.fork (leaf 0x1a224447889) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xce19431823) (leaf 0xda19416825)) (.fork (leaf 0x1fe2fc5789f) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(start h 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 95 [87, 79, 127] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x188f0a2ac)) (leaf 0x1ca33462845)) (.fork (leaf 0x1ca1d432825) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ae2644b893) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1aa34c62895)) (.fork (leaf 0xe618c29833) (leaf 0x124898))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16e2d459833) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21b43582d) (leaf 0x11b806))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f63ac6586b)) (.fork (leaf 0x10e1a5) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x2022043c841) (leaf 0x12c828))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17a2ec5583b) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1b63346588b)) (.fork (leaf 0xe21a433829) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1d239c728a9)) (.fork (leaf 0x14227c4d897) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1021e43b875) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16e2cc53837) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1c234467851)) (.fork (leaf 0xde19c2782f) (leaf 0xc758730c))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1de3ac678af)) (.fork (leaf 0x1622bc5388f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1e639c728e3)) (.fork (leaf 0x15e27c4788b) (leaf 0x130830))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2ec5789f) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 61 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 95 [93, 87, 79] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d232463889)) (.fork (leaf 0x1ce1bc33863) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x10413f) (leaf 0x1ce38c63867)) (.fork (leaf 0x1722844c889) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ea1d439865) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1ea3945a875)) (.fork (leaf 0x17a2e45a895) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1622a452889) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x15623c45883) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x610a212422843084)) (.fork (leaf 0x1762ac4d83b) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a23346284d)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f63bc768eb)) (.fork (leaf 0x14227c48821) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1b23544c859)) (.fork (leaf 0x1f61ec3985b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1722dc5a839) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021c434851) (leaf 0xcf597242))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1ea3cc69873)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x12e25449883) (leaf 0x106605262))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xee1cc1b833)) (.fork (leaf 0x1a631461883) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 97 [98, 105, 65] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1816fb2a8)) (leaf 0x1aa324628c3)) (.fork (leaf 0xd219431845) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1a626c49883) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61dc3a873) (leaf 0xd259d338))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1f63cc59873)) (.fork (leaf 0x1822c457831) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1a23344684d)) (.fork (leaf 0x1d61bc3584b) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1da3ac5586b)) (.fork (leaf 0x15629c51883) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1be36c6989b)) (.fork (leaf 0x1021f43685d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x10ea1b)) (.fork (leaf 0x1722dc4c839) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d236464889)) (.fork (leaf 0x398370680ce18823026) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x17627c4d88b) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xfe1dc39867) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xea15429815) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21bc3382f) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1e23bc758af)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x12f82e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x12620c09803)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 59 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x2b3)) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1d239c718c7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba3544a855)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12581a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1e62d459893) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be3446788f)) (.fork (leaf 0x1da1b43584d) (leaf 0xba56d236))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x18628c41803) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x4e01c)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d21a433829) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23a473869)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1ec3986b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1a233464851)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xca58d240))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x2023c4778d1)) (.fork (leaf 0x1de2bc5388f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1d639471863)) (.fork (leaf 0x14224447889) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x13e25c0f817)) (.fork (leaf 0x1fe2fc5b89f) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(start h 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 95 [91, 79, 127] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1568fc)) (leaf 0x1ca354668c5)) (.fork (leaf 0xea19422825) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13e2644b893) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba35469895)) (.fork (leaf 0x1e61ec39853) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e2d459893) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xb6565234))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ca2d452825) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1b632c4d85b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17e2f45d83b) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d21a433865) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f23a4738e5)) (.fork (leaf 0x10d19b) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x106a0b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1bc3384f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1d62ec5588b) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19e27c4888f) (leaf 0x1005f925e))) (.fork (.fork (leaf 0x10aa13) (leaf 0xba1340e80d)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1a232463889)) (.fork (leaf 0x1ce1a433827) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1722644a889) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b235c698c7)) (.fork (leaf 0xfa1d439855) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16a2cc52895) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1be33c4784f)) (.fork (leaf 0xfa1b42682d) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1722a453889) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13623445883) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x79072)) (.fork (leaf 0x1f62ec5983b) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1da344668c5)) (.fork (leaf 0x1d21a432829) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1d239454869)) (.fork (leaf 0x1822844f891) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf61cc3583b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1722dc5a899) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ae35469853)) (.fork (leaf 0x1021c437831) (leaf 0xce595242))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1e639c718a3)) (.fork (leaf 0x1a22c448889) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1622bc1882f)) (.fork (leaf 0x18e31461883) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 97 [98, 99, 65] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x184f022aa)) (leaf 0x1ca354628c3)) (.fork (leaf 0xea1a432825) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1d239462865)) (.fork (leaf 0x1aa2d44a893) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1e635c69853)) (.fork (leaf 0x1e61d439833) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1da3746684d)) (.fork (leaf 0x1d61ac3182b) (leaf 0xb4561234))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1de3ac5586b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021fc3b83f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1722d454839) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d633c668cb)) (.fork (leaf 0xe21a433865) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be35c63897)) (.fork (leaf 0x1ee1dc39837) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1a233c66891)) (.fork (leaf 0xde1ac3382f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1d62ec578ab) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x2023846f8d9)) (.fork (leaf 0x13e2444788b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1322240c809)) (.fork (leaf 0x1822fc5d8af) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 60 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x2bb)) (leaf 0x1ae31c61847)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1d239c638a7)) (.fork (leaf 0x1422644b889) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1e62dc598a3) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1b43284d) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ba3546685d)) (.fork (leaf 0x15226444809) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x6a054)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x19a32c6284d)) (.fork (leaf 0xf21a432849) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1b235c64859)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x10c16f) (leaf 0x121812))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x2023c4688b1)) (.fork (leaf 0x1de2bc4782f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1d639c718c3)) (.fork (leaf 0x16224446889) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xd619431843) (leaf 0xee19c1b827)) (.fork (leaf 0x2023045e8b1) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(start h 5 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 96 [94, 88, 128] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1578fe)) (leaf 0x1ae324638c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ba3646a895)) (.fork (leaf 0x1e61cc31833) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1762d459893) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xda1ac3282d) (leaf 0xb8569236))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1d632c5586b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1c23746d8cd)) (.fork (leaf 0x14622c41803) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x5)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b633c658c3)) (.fork (leaf 0xf21a433849) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13e26c4781f) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021e43a869) (leaf 0x1288a0))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ee39c5b877)) (.fork (leaf 0x17e2dc4b837) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e234467851)) (.fork (leaf 0x1de1bc3382f) (leaf 0xc8589310))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1de39c6786f)) (.fork (leaf 0x15e2ac5382f) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1ce394718a3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xde13c1780f)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b232462889)) (.fork (leaf 0x1ce1bc33847) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1de39c53867)) (.fork (leaf 0x1b22e44c889) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xfa1d432855) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1722d452895) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe21bc35867) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1d22a452889) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1be36c6789f)) (.fork (leaf 0x15626c45883) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x640a813024043084)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ba3446688d)) (.fork (leaf 0x1d61b43584b) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1c22844f821) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1f61ec3585b) (leaf 0x12a824))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1822e45b899) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e6354698c3)) (.fork (leaf 0xf61dc3a873) (leaf 0x122894))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1f63dc79873)) (.fork (leaf 0x1822c4578a9) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1d2394718a5)) (.fork (leaf 0x1a625449883) (leaf 0x107607262))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1722dc1c837)) (.fork (leaf 0x1a632c61883) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 97 [101, 105, 65] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd6e5538c7f15490d667d784571f610d5e4628c3111850d56801823520090d4e438887d117d0d465a8834f8d5e1d9219fc90d067d0d365b88b9a86972ec4482831f16a606343b5813903d90d265a68bc2868f04840f64345824a048c3b743438d5207a21a0c1c104010cfe48581e8867b1dbc6298766866b045c09f81ec8667232c4668bc28663046c0f64127824e07a2197c82911750cb645e8c6311750cae40b8b2314310b7616e8bae865318ac5d843279096202c44b432583da0c3c41188c2864718545d743219766107c213804b08a607aa0c6c951031a255a18fcb530ec90c76099844086371aac3784319976220b44a8420984122ff4102431792b231844ab43158f120c3a188c8bf18be230a187c8cf119207b2186c54b0a450bf64b082fc86170eb41ca82ff866e0ce40f242dd85ba24bc17ec96503d90bde35589f70d190bc637d8c430de90bb62a5854d0ed50bae30a8ba701860b9e07480eb03d50b9659e8b270a550b8e47888f503d10b7e1e68bb112c2256a16ecbaf1256065449742db86160c440f542d3a04a40d2132c2651d1d0b461328e8c859f099474542cd84ca3a22121c2431b4d0b2e1218da48593090c6d142c584863682160c2431b3d09161228d98857f09146cb42bd848a3652152c2451b250a661228d908497092c6be4297849635ea14ac24b1af10a4e1258d768523092c6ba426984d2348a147c2691a410a361348d1e851709a468e425184a2341212fc25f19e90a2612f8cf284c30984673424d84c23392123ccd7048e09346644287848e3312142cba10d310a065d085c884db2e8c1404089973e022202bcba300ad09ae33b86791785099674180011d09096e3b987750eee1de40f688e911d62f0a12bc98307660e62127c9f913f607a2125cd7103ee35ca122cd8d0d62363a0abcda902ae36aa121cd9b04263672005cd270016099c1348d59048634546918d330016356c69c8d42848735246858be71a19002e135826d04d234941338d1704ca342412f8cfb04b60914125824f04ae090c00590332062322a005c00b1931090e1218ca684af095c658424f849e32fa125c24b199d09161228cde84b7096c676426d9a4e34da135cd391a8d091e1238cb303de32d2123c247196d09a668c81f91a35099e12882651a0d0946133826904a209341238cd919b6334c6638cc9198632dc0548cb484d30984674426784be33da132c26504c2096c675426584be33e2130cce10006338a12fccef03e633c212dc24504a23372122c24b048a3332125c24f049632f2127c257049e32ba12bc25704b640c48178c8884b7002c64b425784863292128c245049a332a122c24b048a32ea125c24f049632b2127c24f04a240bc8168c8684a3002c64a424f8486328a126c245048e32e2122c24b048a32aa125c24b049a40b48158c84849b002c649424b84863282123c2451952091c1259029204e3202125c00b191d091e1218c9c848b0914123902b2052320a123c00b1921091664f82439746326a005cb9f191900260048c2b001509060048c29001508d60048c27001508ce0048c25001508560048c1d0015001e0048c01001500160028bd3000d084e0028bd1000d07e60028bcf000d000e0028bcd000d00060008bcb000507de0008bc9000507ce0008bc7000507be0008bc5000507b65d28ba1177d07ae5d18b9f177907a65d08ba5177507965cf8ba31771078e5cc800a83c32e4400541db971e002a0eccaef00150756576800a83a72ba400541d195ce002a0e7c9d5001506b64e8800a833f211400341979086001a0cac83f000d063e41d8006831b20e4003418b906e001a0c2c835000d060e400800282db1ffc00141698ffa000a0b3c7f3001505963f8800a82c31b14003415d8d86001a0a1c6c1000d050635f8006827f1af4003413d8d76001a09dc6b9000d04e635b8006826f1ad400341358d66001a096c68b0005049e3428002824b1a0c00141238d02000a090c63f000d046e31e8006822f18ec00341138c72001a088c635000d043e3198006821b18c4003410b8c5e001a084c62d000d041e304800281eb181c00140f38bfa000a072c5fb0005038e2fb800681c317d400340df8be6001a06ec5f1000d03662f78006819b17b400340c78bd6001a062c5e9000d02ce2f380068163179400340af8b7e000a056c5b9000502ae2db8002815316d400140a7800e16cc00240a5800e16c400240a3800e16bc00240a1800e16b4002409f800e16ac002409d800e16a4002409b8006169c00040978006169400040918006168c000408d8006168400040878006167c00040858006167400040838012166c005408180121664005407f8b2a002203cc593001101de2c7800880eb161c00440738abe0022037c55b001101b627b800880d713c4004406987be0022033c29100090196145800480c70a140024061849e000202fc24b00010176123800880a70914004404b827e0012024c13d0009011e09d800480830434000403b8156001201cc077000100ae035800480530184002402780be0012012c05d0009008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x55c6d7424d851612842568289049a0a1c26445c18d2e2eaa2a7c9c517610f564b1895f07aa0bf2201c54b0a9e100c5da43eb82aa13d21f4cbaf164614e21b1c36312fa0e6208ac1f707d6046408a407b83e6026403d4253800209741f482528b7f26e44e2839a869b07dc0ad812f02290026004834c839707040e542398fd208e217bc1f705ed16f638181b11abe357433a851701f62e9a2ddc20317ea081a296cbab0ea230cc3a74527976e14b45fe8526831b06345d8452b8a562eda291c523176d16e62968bb6888311045da45b78e9a2eaa2dac74b175516ce3a88baa8b63001c3fa45af8002200a119c23315e116b65248bb4846b08d45b245ab800a21222d4ca47176916265278bb4848309042c440bf817e2e9a2d3c1f90c8116964988bae8b4725645d845a192a62ec22cfc95b176116764968bae8b3700041294599925e2eba2cbc0030bf1107e20f8bb28b2b07dc08a459384261b1a2c8c1f300f5030e0618ba6817702ec5d340bd817a2e9a060c0c1174d00b60f7802c884f109c5d9442388462eca210c4211765110e2218bb48897112c5da444988922ed2223c44717690516109814489fb08cc27e4071800601c22c7c1f70d19092600382488b1b28745d9458b943e2eca2c3ca21176515ce1208b968ae3255c5d8456f92a22ec22b6cb13176d15ae58b8bb68acf00245cd45658e922eaa2b1ca171765158658c8bb68abf2c545db455d96222eda292c525176d0c5e18b8bb088bf07cc30544598012165a142cbb3023e04d40918284852b116422f8bc0851b07dc39286a90d19098614a828d1ace35a46af8d5d1a722e9c0788d491a9e34f46938260851b0a3469c8d3d1a4e098215bc22904150ac615882b703c9156e1d989a1072d0cae1958bb287e30fc40f2455983de21442ef85c28aaf2e9c07780bc8aab2b4c2a8caa918ca2a82264c4c919a90eee1dd8ff88a9b0eec7fb428d851a3552256c4ad1a0112862508d0e85570a9c1558adb154115065d78817135e24aa29fcbab0c2614f65d587770e9914de7e98fd50a6e13745da453b89ae13145e04539975e0ecc40b89328a6f3f4c56a8fd486273bd41898ef68a6738b43bd8e2e8a533d244b38f4a8a331f6c2ea86fa8a2f1c2c0dc81ed000a07aa28ace690fd2399a289ce3b1c5a2ffc717450d9dea234477b450981762e9a268cadf09a22ed2283c613135e124e187849303d914162bc820a8a070e64607839289ff258c4af8bc289f723cc47b830d861a2eda27cc629063d13de26a814d092d0a0605586510502195c5c385ca89eb084410144f38422080c278c1c9038e07921e4c3c7079213be314866289db1abc37844e795a60c6a271c0cd01c22252270c6d50dae07a2222c4451769134e0f785c2860b1b4436581e884cf0c1417a839284a3213c55a889e84972eac3a88c3f0e99091635387750ed1090e47e88f903d1002e26984e10486091412f8d8b0496002c69382511a5e34e46a0400b9a72099c6a18d57001635ba270c1571b69134e6db8dc4852f055c6d9425f852e134c1468d5704be099c6a244d39ada0a346a98d491ad6357c5f48d5c851b097c69c8d4084c3091c695425f848e09446984247851a134c270825f04c2132412344e1895a340a269c4a11a21132666885e319a5130e73a80071ced12e675780051d6112de75e88531d7d12d67ba83631eed12be7e48ab91f950eee1dd8ff508163fca1ddc3bb176d0a3e80a8241202d09a680e8009203d099e1288d3504d212841338d1484a30a3c25784ad04a112be2508d12895b33f45d58cff064512a65d88ea110663a8a253c6af0faa1db2250cd0b0652343224eceef1e063c1477a8ef71dd2305477044939022227a248c9ad13562f0a245c40b15e614b2244c7770eea0c3a242c19f03d911f65548c69154511ee3a78baa88db3ebc2368fb088f3213c23bcab5154d11d618d81e888e72eac593874a88e33ebc22e8fb088df2eac09c81350e9511a637a843101c607b221bc10f0236199221ac42f0f160cca219c929175d06ee0dd8bc088631bc409b86f4885f1e343c8830e88531f8435486f0884b2a8c6248aaa881714ec2058bb2883b14a45db44198fb6198a20bc155094a05ea207c9e313ca07a2205cb3b175510262be8396880f1f1c5d3803d0179100e418895a87f7218443381e887f3114c22a81ea87c7126c2518bc087c32ebc40b89a111f62c8c1ee43df8cce042c33143dd92562eba1edca1917650f667d78a5d1f610f563828bc287a72ad442b8aa287a32ecc22a811d08450f3e5d98455023a10921e6c22d077f052410443bd88962fb422243bb9fe63fd45948bae805f00bc5d343b992aa2ec21dbc9f113de07a21dacde11bed0ebe4df899a875718743b543a9901624c21d3c81103d90e964ad8c3712a90e864998bae873f20c456e832c8723256c61c895886932d0c1a4438f88e62f021c5ca4b18be293a1c4c6ab148d0e1e08481110cd10e167ee82331fbd0e0e08481110cdd0e065fc82028683089c1a0437783da0dd6408893286e32ec44de831686df0f9c5d9436d9626315458c436b9e323cba10acf7f042a3e021b4cadb15590d967ff836486cf270c5d8435586aa40221b2c355200d0d8e4e48bb086c329345da41278306049a1afc669185a19aa0e5c1cb17561dd43b7435d8e3a1a321a7cb5b069d) (ReplayFast.packedGroup 6 0x1bcc2f04733889e131c224472583822ebc39286e706ee0bf461985a5102207b4397c7770c421daa388c9c30e211cb600081e88e4f2ec417e81ed1046167a392cb611872122c34d837685bf153c5d8869d0dce18840f6882305bd1c4631485e10cc51bb65d38c1107322eac15a8bb7055e13c41598bb1070e18ac5db84f10d761bb4292868d0a4617543878711045208441034711975e2d8427886290eca1aa4388861509ea08440a7820703ca03542c84711975e1af438883dc8e470f6c0a08586840308045f982068e23202c0f4470f8b8a134a380c5d5019a037c07086f511322b1c56c86ff956e09aa376c5250d1a148c5b083770dce08a410882068dcf1a8c3ba876c8cef058409d876c870f0e1c10885ba870f18ac5d8852316c21aec1c385d50dda271c4db8c370cda033406f867701c20bc437a8899176a2b1c55b830d0dce2f0a376c5d50c52198a1c3c5250d1a18ac5d78bb10a462d841bb8387186e0dd418686df17690e1e292868d175e2ec42918b610db20c345da83870aa91bae3368c370ccd1b9e3bc876a8dc70c345da46e1956a205c06ec89701ba227a36fc6b90aa90dde5d782dd05fa184c1bb4375975e1d943b586a30eee07b417e83748db32ec4314869c8d8f0bf40f688110b491b0e36182dc8d172ecc55a89d90d151b160c6876b0eea07b2361c46f03951b0624f84f68d7f2ebc40b8b3907b91af6312845e8983130424b46bb8da613d21c3cc7d175e1ae41c385d50dea037c33346b9975631f421886a50bb61be41db813d0286183c2da46b7975e0f1c2a78bb7176207045d58629079219a4059869d16c2122c1c386a303950e1e5d782fd070d1ad65da84db17620ef4224827f0d62168c0e582fc8d3b2ec42b8869d0ed50e9e107822104110e1e16e83a1070e0e9a359c20f043e081a34ec77505f91a6e35181ca8d332ebc0f682fd0c26169234bc6af0c522d6c3b2468d967a2eba345cbb307e2162a2a0cbaf16721502344c1e90caa134a343c76d0ed61a8c30e830e8d0b1a5453b85628d071a9c3b6468195ae159a33fc9f9049e1384269467d838218ba33ccba7006e040405e466182f62fac0c0465989a2133445d4657820a040c5e046558d9a1b240f4465382a207921c5c38b1769194645d88bf031611a2200c9fd176e10044f98bb48c831b3c56d8aa08c7f2ebc3078b390c7b2ebc40b86108b172ecc2c3858b10261a540f6463b8d2a16d231cc9dd13be07a231bc61d0eee1dbc622876a87e3296452d81ec87df0fbc1f846358062052c0164633838a070c0f2463187fe0ff40f2417782ee2fc40bc41a78346069c0f5462f844e08440a4820a877b0ef45da41638066058c016462d8c86117a315c9af175d186e15c82bb03c918664f489eb03d1060e41485ae82d3060c0b485a88c232ebc4d083dc8c173b4477242bd9da23baa145c28b057916167198e468b0738cc72645179c12387228ace091c450b061608df682af055c6e844eb9b763742274c1571b95130e6dd8dca85830a641608de28533055c14c8dcc82af0a440ab8dbc897b1c0c0d8851686bb1b244ef81f70d561a4c1ae44b5970e1f2a1ebcb870d35016e1eb805a895b13ac27442d389d612f202cc4eb00b108ee2c2823a84e3160c1384247848e1452143c2471a9e0a1c2568d648523091c14882d31aa10eee25a83ba870b0e142614609896a130a303cfad1f7518167d58fba8c073eb47dc46019f563ee22ffcf911f3d17f67c88f9c8bf73d9c16845f99e8e3d6a2fbcf451eb517d67a38f588be73d147ac45f19e323cc22f7cf1b1e5d17b67788f068bd73bcc78345e99de63c222f3c2cd1db9099672982648bcb395413245cd9c5638fa2e5ce291c7d17267158e408b8f37fc70a45c39c02385a144c2891bdd15361448dec801737b40058dd68a2b353c14842478a2a091c69645159a5234fa134d00d04d10b2e8058268857f402c808425f84be375214bc25f1ba50a2612f800b1bb109861448dbe84bf145414b82cb057e098412f8d888a2b0a246e144c985123702134d00f04d10d56800835487773fc41dd44c39fde0eea25ccfed0a9912de7f5854c870b3f1c1c244b59f8a0e12254cfc3095112be7e084a889433efc25042d19ee60b42167cf71059d08567b78215096a3de210ac2151f050b3674f82cc85933a7416442c59d360b1215ece97057909967328264854b398c15242939cc20a4a145ce5d05150b066e4829982ae36e2148cd63050d055e256815705820a646c18d610521055e0ab8dac895b3534169cd291a750936661824c851f3304126426985a609a4147901a84d309a481142d385a612b41479018895b09a48104385870a3f6c2578fd0870b0e147f244a989523f642578fce89530e147f144a189423f5c2578fcc89430e147f042d185a212d47be42d1842a3e1a167c2cf096a3dea167c2151f090b3616682cf09523ab2167c4b91d750b3625b8ec885930b2416684a91d550b3625c8eb8859312dc76342c5858a0b242548ea8859312e475b42c5896e3b1215ec2bd058a12a475342c589723ad215ec4b71d85099613282bd0a2a39ca15ec4c31d010a9616882a50a2a39c2152c4c31cfd0a4e16782930a2a39ba149c4c31cf90a2e166828b0a2a39b2145c4c31cf50a2614482c904c2361c15e428982ae36c2143c287058a0a941498d84850f))) (q (ReplayFast.packedGroup 6 0x2f2362cbaf164e2eaa27ccb530c5213e409c876a8d07157c63f856c896b2ec403481c117562d4c3738adb096a153c1cc862b0e4912d65d886c50c421bfa227c6af15a613b41ebc0c50df10f363b9875c8687204444f819707410a163ba868284a3205c12841e38c1e07a2080c323017503ee6af8d5d01f604040f541e18b1e07a20edc14108f505960f4868f0b1d01be207847880d32ec4034816503c214941e68387075a2ebc315806f0a9e0e4c15a82af0dc22eac34681db042216ea0edc6bb115213d40a781e503e6076c05880c50ba2226444e8a7b10161d6c37c41db83b629ec06e889910160d0a0edc2111756078c37a86f101b21c24382889903b62e0c5c283d7096a0a143e4847b136e1d72037cbb102ca07841e68387075a18ac5d783b10746148c292806f16c2113c314475d8ef22f0a3adc6a903d11d6679587559e823d523a6c0e3018e1bea03ec07d0b211d2e7aa8f628e83360408f8d7e8d6b028404e80c708d10f360b28bb10d6a31741e646b582ca233c37941e182ca01a45d88bb70d7207841c384030c560e4c5d7854f078e18a423786e311321d041e3854f17622edc314846f0dc6227440c84030d6a15bc13d873909e11d062ea866501be1d020f0c1651762233c0f086f28e832a0c53d86f48e73014431a427b84f6166a371c0cd0162199235cc3ad072a0aa415184f083c331741e6416597561b8c0f085230a4a2ec45b08165070e18ac5d7868d06ee1b9c1868bb50d4a149434686bb15a61be40ae86b90b111b8e0f082110b7507860b283870c562ec45db8725175505965d889c303c205945d58bb10dc6188435d8adb0ca2178216fcbb11046167c0cb88c484af0b7c10bc2fd0ae107860b282110b7505965db8bab00d22ec40b2854f04ae1c920b2cbb717622eac1408069175e2edc0e08bab17620bf416f86c50b462d84411848b03da14fc10b8bb105fa2edc0e08bab0d8a168c5b08b591046122c0f687770a7e184c0f085a7170605945c284b50f911bfe18781ed1046231216fcbb1187218843934069976e01a41d68399072a0e1c2a782a9054613c416f809d01421bfc5db82a9054613c410885ba8dff1bcc35d8adb0bb211a2034c06917550b7e5d88bb705520a8c27882df0d762b6c5d586e30c4219442f042df976e13c410885ba80d32ec44e186ff070e2ebc1d883a30c560b7c291852500de2ec45b08069089e18a45d8473395a613b21a1c0d90b8a0d0c37d444f8dc22ecc5d8856f0ae2258c39986bb0e02080403b822904461d945e086b10d5e2ed413f853b089e111a380c5d50e021992399c2110b751bfe0348bb10dfe31741e646ff919e1bca376cf991f4e3ed21e6c8cf0e950b7e5d88629175e2edc03482df070e18ac2018393078e0f3216fcbb1119e0b7c62e874a8dbf0f1c1c946d990622b4446246c38c1212bc1aa84b7057e0d9416543cd8a9e11bc5d886b50ae2258c2ea83cd15b2159a35bc44f17811ad62378b4916b217541e6446f818e038433243cd8cca033444c8ab10dfd0dd6179830307250c9e10883cc85bf233c379428183821b9c61c869a845f20a440689e30b5d04d63bb81ec815f044433240ad8d621102034c13506ea1b7c09a8375175e0b7c5d88bb7038208440a483a7041208bc4e186d90c522d6c5b08bb50b72122c03481490392071c5d7861b099e0e5424b862b093e0ddc5d981cb102e1a5455a86b480d301a462b873903961ac434f846f01e6247c2d18829106607a422080ad015e137c1a98aa480d32ebc5d883770d86072c30a86b10d3e0a041938ab5176614d429886b717820e8c0348398864f03cc44c8327112e07a449080af0b46228c55246df842216ea034c069017d1ade3998bb4850303cc01f82808d6b04ec2b1437597621ad42a7837507311ad65d88bb70d6a1b8c27a86210da62b6c32885e08d6b2ebc5d8872518ae07045d78bb10db218a45b0869b09161ce222ec62b072904d65db845d026a153c1c982b5055e13c410885ba88bb0e1c1ba8bb0826b2ebc1c383b1074618ac5d88bb7042219f40a48203074e082411786d90c522d6c5b08bb50b721ad4245807306ee2f040e5845d089e04d45d98817156a158a201c2b5055e13c21bacbb70c561c941f584f50da618ac292868d06ee2ebc2918b610dbe2ed4186862906e90e1e1cc8c1107290b7e16f8387119e2ec42018c5d0e95100e46786f2870f100c16f86ed072a1d341f5838688070b7c5d884030dda233c3a08c5d0e95100e1c983950a9e18ac35b88cf08051d467068e208e9f1bcc62e874a8e9b0e4c2a783c7119e1bca3a5c5d915b623023a0c8cf0de51cd644c8c5711351bce2ec8adb117d1a76307845e8807176456d88be85bf2ec45db8baf0e6a18ac1b1839905be148c5b0869d176e1cd4315839905be148c1b18baf1762100c17e867d0de51a7634e86210e4e1bcc3ba85bb0eda085c3a047498bc20e7a371cbb10a462d842b786c510621b8a198cbb10c5215c40c683310cd11b1636287478eee1daa3a2c30f03da204c12847438c2624d23a0c1350a590b7e3158363175e315c0e08baf17620b7c3884739975e1ce45d842df85be2d8461c848b0d361ce617e859d0b46184c41181ec8e6b2ec439a8bb10e4a2eda39ac5250d1a0ddc37982110b751bce5d8852316c21b9c1868bb50d4a2b7441885ad02ba) (q (ReplayFast.packedGroup 6 0x35fc08f8d808fe72ecc2e08d808fe32b6c7ea47ef849a2e9a35bc6b7175d09a680982688d8f1b1c5d747ed8c8a188c22f47eb82be08443c787628fcb054c3c447d182aa1f2e26684968f932e9c108803101751f1e2668440832b054c3964045808a00bc0164185832a06142d144df89be133c55247bb918210c418747b983d20c143dc46858d0a2eca3dcc6490bb6134a3d5cd5f01e235720c7c18f0b111ea65d98813113e067c2b1428d83d21a4c1828bab03d2103c14640f381e602ac0f447a78c8a19240f44343975e0d0a3c7c72d0062061c3304789809e1cb23c1cb7913c22c6a3aecb5316c216e23a3c1970316167a13ec59b097209f456d88ba8e832edc48286828e5b00c40164725818a037c3324709815602a433146698cd202cc331458b976607b42c58813033e227a341cbb716a61a0a380c61d0e8d19ce4728ab1113d18ee56d85e1060a194230ac4cf092d15b65d587750c75154e5d587750d2a11ea29bc83114a514be55c889889bb2b6c2f088ba827f159409f85b6897309e42cd4035806a00b20c7c18f0b51108e298852e87d319cc3388bc287ab08440aa8204851f057437d41dd93b615b208bc54b0a5d025604a807c8223043408b8664821f15bc16f859f021e07b2034c3f908450026108800880173ea430386c31f6a3edc1ac8fa11f4900261f4800b070e0e6403480090b76081c35d81dd04520a3a084c11102121992147cadb0bc21bc4358854f0ca210dc0fc88bb17620a3c41988310c3e2ed42b8855307aa11120eecadb0a9e07721eac03707f107765d883d516a604840ee44b59f4a3eca239ce2d0f0638ba1d5c30f09120eaa143cd39050d0fa6108800b072a2ecc03489e10012080c369849515b611e2147c54f0bc2194430f828e87ab10c42f0428f8cca19d405e424d851e00fc12642f7861e1cd216eced51dd106ae6ed81ab1bb909fe0f581a7006e19820eec65105be17640f6416582861bfa090c1211761050e467874e80172ebc034800b164e2eaa057cbb105fa0e9418b88270c3e07b2005c2111756002c0578009040e08ac101806917620fa416e86bb0d662ebc1d883a305ee2b4c5da84b908a21374250844b0d6204c409581dd04f209dc13f84b50e021c945d7861502ca07bc2ed81e50df616440a1813d08e50bde00580af00120b7435d8baf176201a429b89ed169e2c6c5b88b6705ee10c437a87250e120f5441883a48e03000c0f5815300fa0792239c32308e518560f9815303c90596127816487d30eb43158baf17661e2437082fd07d1170e352858902ba1be21d2c3a517610bde5a78baf0baa176c39286a50df205740a1813d14a611cc17b882d03c514de103822b075a18ac16e86bb0d662ebc1d883a3176a12e429b8bb50972081c115820305ba1aec3598baf07620e8c2ea85db0e4a1e242288153029e128435881dd0df2050c09e84730c2a183c2c8824f03ca163c396453788621bc439286b10dc212842288bb289731d742a5868289432ed42228c0908910b761138762815f2ebc03480af164e2eaa057c00b0c5600241088bb10b76081c11486bb15b6270c2f088bf0ca210c4467861f015e0b721ddc5e11762270c328837592ca187c2b8426f9f2e3e92005cbaf00d2002c5938baa801701a41d68baf0c561e3c3d380090f521aec3d58f0d17623ccc3808adb0015091e5d78819173e09ba005c6bb07ae2ed41d68baf0d76084472b8df30c561b845d987411b6e38641c982010a521eac7fe8f950a6e3e8c1ac83ad1d962ebc35b8e430f5a371c14b8de91bfa09846e78de51bf6384c00585c31c4a172413285e70d6a3bdc1598fbd0d8a3c741d883a31a4e3e247ae8bab1c0614cc7068e3b1c42393c71b82a51c960b241498ed9058a17ac76a836b1dde17cc78185fb1e2e17f479586011e823d547b182cf1f1e3e647d38fb5095e0eec1aa82bf05960d9425c84a11f663e947cb8f8d042a3d7c7a88f3d1e4e3c5477f82bd05160dd417785d90b0a1bc437a85170d62036406f83b5088e09346af84c3037e352412343d789da1abc1eb47ad9bb61c2c6ee47019762153c1e386290ae2258c38047ab96a62ec23d4c2110b751e9e0348bab0f4e1b9c5a98bb08f4f1c945d847a39c0a38323ccc6a30df2050c3b7479796022bfc550478f8f1e01a45d78b2717551e4e351876d02861be23c8c0310cc11e3e3c788cf0e9e2ec23c7c78f17561c945d8478f80d22eac3738b53176112d64fc84b48f0f38b43c38e2e82731dac09c87648f1b0e8408983dc8f132ecc4f08785902e2ad439144b5901616ba0dfc22304621142004c069176206fc5d784b500122eac59381c116a61a0a004cbab17622d4c1c383ad0c562ebc593868308060e4c2a783c70c5211bc2b8876b0dc61dcc44c8ab7156213fc5b8800914f22c6a25ac1bf175e2ec403484b503822eac5938b530d0512d65d78bb1096a2c9c5d54781856a0abc0f244b5870e2eac39284f8837f12d4467874f176106f60de81bf03c91dfe45f8c5d11811df62eb88be8ec708440a482048ec3376c3818ddc8ebf2ed47d183590c023e9c7da86c28ebb2d3c2a98bb484af095c5d846c59ed618ac7b646b79d22206474941218c4215c4090876a896b12d40348bb116a61b14341445188a21ada3adc59f021e15ba392c62b06ed0cae5d989e1156a1a541954705807e) (ReplayFast.packedGroup 6 0x1e8e4f288bc8a2738ec28985330f45044e0898921123e065a233c84508ce07aa46acbb116b6189c2d047998f3230e43c9486590ca23524b7c7d5004207a44b6c6a90edd25ae5d8882312c20e424b3c5e10fb610c24adcf931f2d1c4638887e0924b2494490856292b321942ef88ba92af2ed42d48c770b591c9e08f841e8b3f028405286c686eb0dd43934047808e112a18bcbb105fa167c310831692ab189433149118bb624423e3c7c71769254e266847c8e9f1ad43a7431d976a136c18e4561976e27845bc856092a31de43b446b79cb2087472b425f8d6e097c4a68dce84bf097c6f4494d9bb637745fb8dc6927b2eac59285649273158c63b83da805319d433d81ec804b00a40128180926f0e74499c3b107462f0213ac2750b3524c6419827911750c765da854b0639216e42d870e925f190c32381e8835306a40d28bc08b432ec42b78c6d0b4124b64ca8853072924ae2a7839292533cac7da8f411f4e249e7aa88e110bd248e6db84eb1bca379c0d58dc70985247610883818702081209fc13f03d9246e18286f09233178448849158fd2089c3b5483390662ec2489cbb50d5e2b4c2d4490f921e2ec22cfcbb105fa07b4413859e92231f84276456191f62c8c2b045cd965e08d22e4c5cd0b9238b47178e2517fe3862485cbb3164a0f6a484c9a111f6266a459cb39175515865db855d18a61582410c6430c8e093a2ffc0e1018e19aa2fec8b3176d0b4616885fe858b0b442fe429385260b1235bc25f1bd517fe41085fe859b20847cd42c985921adc1668ede91b70b2476d48d985923b62167cf65059d229e5b08bb0843b08745d3488d881e236a41fc01511b1025e04b888c8b87170c5da428183aa0a02260c8ef0c1e130235dc8f3107d1ae65fe86b8845f215c117467d8d9e1aea316c5790cf90ab638f860f0c59058e156816288e3013445344639f5e3ec42388462901b20345d7440b8af6102c57a841c81130c8c04444eb899213aa47cc7e90fae08223c3c7170f0d23b6436886b03d123ae40b8ab5112d23a62a789b907310a361468baa8abf2c9c2af48e78e4215721c8c391176107765db88f3169e0772470cf63059d237e2f086f091bb10044f6852480a3014401648db83d20c1435487151179236631884b88d071a0c5db48d78faa194246ac5df0ca11a0e4798b270e321a0a469cbb111e62d4c2b848b591e622d245ec6930b1d22e60c781ec8c771374414863a8ae72cdc2b948b7904e113c0f648b5849e20fa459c5250b220fca456c7e90409045e0e08116907f2c9c38c883e87e70fcc1fa81e48f0f183c3c348ab878e0e72454c40f084917ee2fd85fc914f052c39647f587b22ed214cc2990fea0ed40d58dc691472ec42948bae90573d4410ac82b1ebe0852010c72b0e5207a200fc021003e03ec5d3474b9e821d2c167488d881e203c2d748899dea305477b4887937e220e2f088be8d1b1dac620876888ab1a345d5412b976a115409584a081ff053c0a981e4818303045d340f988a203e407f83f890fb38642998e211c6d0a465d38d39052121ee25786ed90421bb2224c44100ca1122438cac715b213fa18fc6270e620c7a434c903120e07a23c3c9070c4e117a173c0ed01de0a5417345139c7a144c70c8e2088e700b40f2446d88e61e1c0f6446388c62f021c7cfaf1f6211b41c74347842205ea0dbc1390ed60d1c1dc41b3836606dc5e0485f90423e6242ac7c5157615ca428c131094121265da84cf0881211e5da84cf089121162328a5d1769210e327864d03d121063588594907f2d4c58d483d8fae1d9241cc4a5107120ee3908b27163520e601e817887532ebc4d083a8906f20b42d7482f905a20bc225483594da16aa2e0c0370179047e08f85c117651fee77f850c832f227c06e81968fe7205c55a889f0dc2065e0cb81ec8983191435e403b817600ec05e44998afa0f520dcc499098106c66ed8ddd036206e40f5404982f201240bd47f18cce30d433547ef8d621abc22247ab8bc2199a361c0ed01de2f02303c15302f10a4614382910f563522160cacd119a1dfa005c2c10fe2002a160cbb30fe23ea430387fb0d8509363f98dc7174e093469c8db705811d7e3f8875e8d8b1fc436145fb8d8a17ea10ac6c5042913263f984c885171adc14542c58d6e0b12164c6b70591179e35b85e684c31fcc13041578fde1fcc0ab425f8fe6097a274c7ef0fe613a23fac7f30fde0b0214cc7f30fde0a62148c7f30fde0a42143c7f30fde0a1a2e3c2890b8d18263f88608870b1fc41c244a98fe212a2257c7f1095d17fe3fa85fe8bfb1fd42fe42cf8d8a0b3a168c6c51ed20b42415c7f51f1920863fa8f8e903320645d7481d974e03ac01b80c2903704c42ca448189022ae41ad415b82b6057c0f2481597561c4c3bb824a902708440aa8178818303045ea80be901b167462b859883bb2c8c0ee48098bc22b7445d432386462eaa403c2a305520792401c621077120060a784f48fff2d44357876c8ffb2dec32046fb8fb61bea3fdcfb51f6e0f647d18fa48ff326e44cd437586ea2ec2189c3131dd23b2c76a426986aa12dc1b282688fef1d9c62687648e37212c42881e883ab1c6c5d541d383a607542c4454d909e2a9a233ca5d08ce2ed214bcab515550a263f9854d051206ac6e34289852e0a223facf8908023e2a3f9cd7f0fe6)))) (q (q (ReplayFast.packedGroup 6 0xb561d682d495df07940de881a95973d445654aed976612cc1d6803d053a0f4416d82d495d7201c01a4adf88020f9c3188bb300622ad440b8b3915bd2aa64df84dc908b1f84422486d8ebe10822dec3b50b7a3772435cd5f1aba2aa407d442790da21ac44644219766109c5f58420836706cc0f5453588aa0f7210dc4b10a6a086a120c22d0415086e1d8821b048128c65d98b3914612ba640888c91139239e5db8b7b11cd16f66db85bc92f32ad44bc4ae78cc22b7c59c8bb295c700140144adf8cc2060408f83da95ab03fc1014acd976e07042bc8986859b0b347d3420d841a082a565c2cf10bd2b26108802e8b2f1c942cb47fb943a1fea563cee9155d04166af81051ab9276e2078a9c8bdf23642f748458d522112381c7030cc100be01e89da804b00bc012802c958706746e340fd81fa03e23f2c2b50fc916f61da82990b7a376a560cf551e4e238479e82d11056002a55fce4f054908ee11d8238957b379450c4abb954a31e455044bd897a3772559c88d0fdb183c3f64aaf9dfe28721a3c03d068d2aa61098028852738dc1494a9f807e00f444b47ed8e2e1fb2149cee91c960a4c76a4a9d954e312c5554a7f956a276453f8c4b154d29de4278a76953307cc4c645938d4e296c34a87750b252a5e3ed88de952b0ed428b4475860a11d2547c51705152a2e77f8a1d1e4d2a1e6ed8ddd036207e45144a8396462c6a540ce4b052529fe4ec829694f70c8c1ee48b98b8622e253cc9d908f129de4ec8a7715a2312c14b4a7795a211e253ac40114d711e45d945ab85fa1bfc0f6830f18ba20442d541639702192c4df8a60809b01340b14a69925e07a4533c5dd09a528862db85b5043a2882525c817156a292a532c47105fd1a2e3458bb2885f1a3c3508976862b10bc18a468b96721a2a42dc5d110b5298e22a841f0a4a046417f4a61934221644cd4a5d966e2cc45e14a59872a0e5c17f83010e59044e1d68ab51672150429c860f131a044a52bc1e9055b18941564a559766294e40b8ab516720f6a528c6c7149f30cc1bb483b93da2dec5a7883a949b2ed44ad4a3194622eca525c695144529264058836948f2ed45ad88b71225291638a871703d10dc604e8bb105fa187c1b84a4392ca2032473cbb7164e239a2d6cbb5104e16b22c7c6a90b1d0dd65d889c306e916b653485ac874b209c1d24a3f902e10ca401cbb112ca200a51ecb810faa1f0251cc719175528de35a86f28f471b2c35487a2946713c42914a318dc21a2a505c831141528be10f820a8307203c4f18182945b203c0c14a2b938e159a514c7030e1607b206fc0b301be1bd2513c3c3072d28965938baa808700bc02145a9976a16a40f44a21823e05fa4e9ca0b176927463bb87750d8d256e4ad8bb0925726e449549cd88aa0b94215842692b720c44ad4531976e14c42a185b892b72ec44e184b78c522d6c2d04365896e0d923afc5310a6a2f0220fc4551672107a2f7c9d113a617ba005c9d3059a002c3af895a853327346938298849b349c4e6824c943f274c3af46c593a61b122f8c9d10be10dae4e8836a82af349c0ab44e99a4e13a2143cd27050d0ed64e683b48b8f27342e34289939a0a246ff8e1686ab274c1aa436593a60d9250ec9d11e29286e4e68dfc943327346fd4a1793a23c5a50ac6cf156a2dec4f0884f06d1284e54f8a9b0f8116a61db86ad0b511c9e187877e8497092c39348b183ee0bfa457c427085616e221ac5d9115e22c417e8390862b10d418a83328087010c0164a11976e16e45fd8524941f2d742d04a0d878e0e4a09ac7750269165608c859494172d6c48947278b6e14b422a8726940f047c2b24a03938613724fec2ff0a4909a64e9838504d118be20089ed0c2a2ed2096c1bd0c5d0496092812d07b525c62ea870b12e127de349890a93eb17841ef865093e727b42aa49eb8bc22b6c37a49e98b9e1c3a2c1c5170b060a4a4f3c6b10de1277e01e811913b712cc0bc49d7956a278455146ed87be1bb24eac401076e1102444c8891dc1274e7fd88a71ff927465d78f0b176223dc78649cf8d62229c52184a083b705840ed44e389c60384632889c866b159419a85b6939b37c40ea8df293970eb41ca49b3875a26ca4cec0870bbe26724c3cbb7130e148a4e4c02b03d527161d6899e9367140c1ca83870a9e214c1ab465390be3e9a2c2c6cf0aa905660ac8652851716141454825904a23024d8c229040126961148155042215dc105439b8736304c1cc49a3878e0e5a4cfc3c7073526761fd877e93230cec1c942919a4e0a42463c5e11386231a4c7c8d91dd9263642b885d03d1262e5d98ab50b0d261e60f841c930319e40f5471f8e3a1c7c0f4497f975e10cc637859c92fb2ebc4d083a092870bf449d89430cd125ee5548c6b154d25e656989d9154d0d36318834c92ef1b542c7436186c231842c444e78baa139c17881e90c4a1c921e0c3c107460e5a0a8c15902a20bfa34bc7e10d2d181e018860692eb0a4c71b8e4a8a7b0fe43f7413f8a7a04fa35bc119083d04c6098811485271adc149428b8d6e0a2a152c6b70549179635b85e484cb1adc1324973975e2c9c1ee49718d9e1f6c37a492195b60c14556491f809a00b245ec13d0df91bb64df86508bdf3b54777849d0bd23c5c2f78f2b0be63d042fd8f550c02238437686c4908b026c04885e11235) (q (ReplayFast.packedGroup 6 0x2d14080897b126a15b442d840e80f3227c3f981010a72044c4b182810fa60cca036cf5d0522130c50c8e0d10fa2a0446d884f01963b2c76a8eef0bd201b429082ff1e3a3ccc7f487e51dc2050c2868537156501b65d5884f167207240ea821100da1b4c10287e90502002431887e50062050c59f82fd019e14e41cc406d956a2a9c20080090fc101666a4828709d601645d58b3903aa084440b8ab5133226244c18995153e2cfc0368323052e1b845c1837680db18a45d58b39102e24d42b6896105fa00a42ff87f10162228202ccf5d109e016476588d900da136c0d581490ec606247708abd11f22b7c2868e0d001217ac43e852115023c74799895b011d01b602c8bab038e07240e081d50422138c3f08b8300da0cdc17f811301fe00c405d803b017a0814044807900ba08ec045406d9672084455a8ae5001210041fe83e70c6203fc58b8031040a2b7c08f8b3f00f201740368179047208f416984ad097613941d8838681a32e9c1088ab503062b945878bb10af213d410085bb0da62b543f48bab1c06138c0cc8db704c2097c1448e110b9214cc1008ac31b9e08442dd87e915aa13d43698e43156a14a45728fbd1226213c70c897906b62a9c7128401052238ec29184c3157e3ccc5b08a190592383443e8a8111b6034459c8817156a26644c4898316d62dd43c38a9f081e2cfc0788517075a04043084517912e227c054874704b611a44b28b7281a33d74068803d0a06033c59f40d19d963b54777849d0bd217c42f9800b01de0a2c28b83b51bb603420ccc629033218a44cc898912f61e1c5be86628333213c1ad8aa70802148c1868b6107761fdc1c386a30225023e7f48b4680b32eac0e381c9042200f41d68297100e0c2c59f803b0112054c396808f040a29640cc802700b2015a5c1cbab0fc20a02065cbab038e0724108803d0d720eb44038b3f066e0bfc1cb80ff019600b242dc85b05f92df62ed840e80173fa45168f411eaa2384168800b042a3d4479e8f271e392dce30986210b4d03460b580d1167d10ee21e843b0a452dc661185248fe72eac59c89350ada25943f94b698052178c3324b6793c62692120c21102920902203c0f1080d2d9614384c28a6f27643578b5b106214dc40183f096c7270c10884f5040216ec36987e9109e28dc2f08a030862194441182fd0212044430f85a716bb00a405e4b579dda2d367818a1a95ab0cdc19c8ad496970bfc1864b479daa2aca560c7a70e212ace7768f030be217cc560418395ca060c42786cf157529965328394852f00f41d680ba830715e45d88ae5174e08445a384f5040a2eac3f4818315ca08445a382050fd22eac27a81c70806138c1408b4b10b22aec14b86d113c62aca5a5c11314b1060e4278b390502060c0a1860f05fa20325a3c6d3109e2aea2ebc029026a175c3324b45875a084401e86d30cfa08140e380c9019e201c239833707391a464f287290d221a7c4bb4b43859e0b420c1c4e307f62aec0c1830495833ba450d8aaf1e822b025a0c21500152a3e5d58e030a662a3a59fc0c3017a0c8c2a04b3d976a2d6c418895696770124175486d90da2eca599c77f01621cd2597c8430ff108d641983bc80e312241998b31169208d201bc03700e12cb65ac8a2a8d03376c0da8ddc81df0af42868aae81d72d6434040e981d203b407580ee92fb26844be8a29986616922d1c9650b4512f625e8dda923703fc104465f8fc2197c32287a70d52246a3c1cb530f05285e6ed8a291bb9179619b84b8869b07b417e85a68027071c009834c885f27c438e842e85931794164426584ca0b222f3c5e50bcd0d5613285e6857f0d5415f45f1942e17c2516ca171e59286e50b8f2a84bf097c50d42a59ca20a9250ccde7143123b64d0854f135e0e623dcc8ed0f7126964788a2c933b07044d2483f810a26722cfc0a70b3d025e04680968fdb004441f47a387ca053424f86148ad323f43f6421b8ad2086a271c7150f45033606684e280af178c02b426d906609b2595c3b7160d2ca64e185e1118e259c1ef830e856f070415b47f993421fe2588c4e1131a2a92395c72b0c4e1f541a746ad84220ada2e8c6ad0d410b862e8870e85b30b64170839295c7357c6ae8ae301f520f65da8b5b16211a86314883c86c32ed43508361028225da139c2730b352c8e0e181c5100d2c862e9877e963f1f5c334469d8c4e1a720a5c14b028e07924e2c29d075a271460d89a2963b26dc1e640c196b61f5406047c18e261f02399c6cf16b61f5435787330fee177c31383b69417282c5da4b1b9e663cf2494ca1712512c660e082290a092c5e5d98ab5102e0f6a44ac89d18ca225258ac45508412c4e4de8a609623170c5234875912621d41ad4b0f976a256a527ca4f0b3d2c262bc81c708060bfc1c94b07931a29240f44b0181fe13ca1b8c0a306e12bfe11481c1040126c62ed86f0922715e40e089b0903b2ed45ad882d13de244a0b7cb5b0c521f84060c6af0fed01a619180c101d22ecc080881d02de05c40344759942e1d6447049db93b62aea0bec17f17aa05f2491c923143128767808a1c93b72ad436a86d7131a276a57cc1010ada00a257bcba7007a084405e4af590be287a579c323018121b6228886c856f03fc15b40ef81de2bca4efc211029e277a579cbb307ce1d7c1904a3d8d9e28f2578c5331c6d) (ReplayFast.packedGroup 6 0x213c0a182fd15ca270c50186290a6e208c0fc86130eee1ca42d38455101200a419083790b810ee6108805b05021c647f48ad51e6610ec7a0824b924e287a047c84f0af201645d88b0f0496023c33c83030ab62ecc1f38bab060e0ba426284d71096086c57283c1072e21b41d68036836b15c462e83b8806f020c3ea86cf13860ab44f586290bc20f441ba896b036a1bc417e83770eae07b44e78c330b4e07e41fc8657006d023e5d88ae500b22ecc58783e7011d10d619988c487a31f5435a85d508521bd406c889d101624bc344424b97622b9402c8bb3161e0f9c17987d50d9e1d3c5d5884b0af21d6417e8bab0e260f445d9837708aa30cc40484210d8e2744125837908a607e431085a7043a2602047c7d517561c4c3678a03108a10d441486130eee1cbc1258b590f8a023a3accbb117562b9436782ad140621142f088290efe21fc53446799702192c58945158082133c52644d189e209021eac2b90905058e2ef896e808329345d88041099a26e44268163175613442bc8515174e01645d587770c262ec431089650b4e07e40b1804107aa15e410881551766127c1f6837b09ea19e428583208a2b14dc3ac8ba687ab058c02080590af22ec45268bb3093e2eac5d383eb07aa1fa414085148eb30fac1ea87e90501058e02081628a2b2ecc1f684d1099a2024426851481970c3c065404180822932234cb2714c5054622a8b27142101065d384cb097e01645d983ed0af2086c407885b101e2ec4266805917660fb424f8bab09a215e441681510672213c41b8455166e2cc44e6841f0842010430d82ff0d9e1cb402185e307f21dfc0fc88c90eb211a241bc0591766127c266884f099612fc40780e917622eac2688837133a212a42dc49907d6088c0e381c910da186c1d18a2690971f54389805a906f1ca4187877f0bb20bf41bb880d0c562bca416c0590af22ecc40784d107da127c5d584cd101226745d887d50e26213c02d85158e520c3c28a480f976213345d584d10af217844e1880f176213342f084d113860cb441487ce901f08fc24c81550fd213d4427862903aa1a6c3bf85370cca0eac30984370ce22d645a4880d166e0cca3e7c5e113861f3c3888429125d202622a8b27115d016602c8027099e2932401c0b11139120e27884f4804f01642418ba7004e29323a4c9c30e911fce59c87288fe320c44e188088fbb12943c64239854a0b22013cbb11166009c3948baa804f016426680270af2134411c47cf8fb61b2432a892f12a91e3601e82d4847308fc5d88bab04711d663ee87cf066508e642789c30bc210d41568239065910d63ed89c30bc21942013ca4d174e015c02c857917562ce426684cb09a22ec421a83390e52009c3ea871300b60c3c3ac88530c3614dc3bf81f7136a27042ef85d906ee16ac17e81ed135a29b4538880d079a2f0c30787c303d214b44ff89a48eb32ce45d887290faa1c4c02d830f109e1d62013c3370672054424c84f50422071c278861b00621cb44018026886b13342688435093205543f484f503aa213c00447598a6e1dfc2a785d90ab60dda3a3c72f0a6d10d65d88b390e521f545d8871300b62ce4187843510a6145221ac7d517621c4c02d8393072a153c2a085370c1e10d2394c6131485145629b877f11da14520cbc78d032e0e8221ac7d51762212c38d86550e521aa4378879908691cae3848a66875f192c1d742cf9ea20b3a02bc05900ae133c52646ed8fb626fc37642cb8fb626c211fc155123908f646d8eec838b3c0c3ac405780ae2ec203dc1c500f5032e2ec88c080af015c5d380590af2032c5d5863f109a2ad45c0822f12422794597423990521952065c1551239015e02c84d11756015c11c8bab00ae1c4c3ea8b39102e016426884cd01962ec211ccbb1176a1c4c3ea82cb00b61cac11e40cb909a26844dc874700b71a8c3ba80ca80af2eac5d3805909a215e402b815509ea12643f48b39102e134426687f11761015e40b87f312f9009e59f805d004e08e402b805b047d200e018802d01922cfa3f9c21102aa2ed4357820307aa07543f48bb116b60d3c4a089568fe321344d089b905021d1e29b874392ca1d0a29bc30f0a6e1bfa2ffc96105020c3c0f685378bb21dfa0f0c65503c1145e61c876e8a2b17641bb450983de0bfa071c0e30ded139634983da897713c4108820a895b145457843178aa615b410e83230a110b4e2b682fc85972ed40608b5b0d5e253c4ab42bf901e20da11ecbb516b61f54357831712ae0f5c416865484770afc1654199904e255a0c4cb4d1e81060e7aa8f5111c22d02068c0df03d9032e3b78c390dcd023e3ea8629077624bc2f089c313d62d243bf866f02ce0cca045ced510fa2a02044cd5f0052357202cc18300b2312c55a8ae517621e843db87bf17562ce434e884f153a278c4f2840f0aa62e9c1088b3902260b8417e880d020200fc34485da80f318a44e1870914d101b662e880280b3390c0c18bb10a522b945878fbd0af236dc130825f05122e9c10880d103aa07040e48bab1c0638642998e111c4a172c71d8abf059201645d585331b6e098412f8e031c22070470c8e251c760a242e58e43157e0b240e385291f7a0c9c6e38dcf00da2eac2718b39039207541088817156a26644c1899516d62dd454f8b3f00f22ad440b8a9f17561e1c59c8211075a))) (q (ReplayFast.packedGroup 6 0x23cc5d8406980d215e45d3808b007a00940348211075a02f4077c3ad007a0cec57280ef11de2ec2077c6b9070e140c10080cf16c62ec2047c3e714d5022e034857900d22b94012808b080230841f38bb308f21b4436582e31761022e6db82611b8e373c14884c31432386412f8e131c4a144c14485c91c862afc1648ecb11b214342f58069174e00940778bb11e6605c45d38ecb11e6022c19d884f15ca1334243849907d624ac3f48bab085a0a044a58b611872122c0b286590c261ddc2ef85b5068a0b8a045cfbd0a523d742868e4315ca3b847768f030be2022c7de88f111ea0c1453c8ee111e63fa4294850d1d96390c5d58e031c1a21f45408ed515663c72045cf1d1756380c50d8e0d0116023a077c02511de2ec2034c025176e23cc5d84057887a287c42f88e10a1a06247aa40418fd2080201bc2f306062642013ce0d10f90096526802501de2edc5d380371755009602b80ef176e009c5d984b31d9615e40348bb100823ef401285291c862eac2998e191b6e098412f8e031c22389471d8abf11b20a242e583551e3a371c6e7829109862864706887d15023b5424e8eef143617a41b5808f974e2edc78e8f5d0a1a05c47f48ee11dd22abc793808f0e9105c628782f306e903be0778171174e00dc5d5417195ca2ec402080ef00d2015c2bc8ab9004a2e9c119821115ca0d0c290884f02e20d6a119c23309e90d0e38c8baa84671b4c427848082e3002436988ac81df2ec43418baa81c720a4501408f9f2a2ecc2fa8f4304950206314857080d3009c1b7405780ae023c5d3405797621a0c5d54053931a11da020c0410d062eaa012c4c500ae2ecc27985791f7a2b945d885291b6e09846e38dcf1c32097c14489a110b22e9c047846905222fac55c84b31c86130c76582111432384c71285c90a260d5455f88d9004a21645728b7908a61cc45d584c0804b3c745d58e031c1a21f45408ed5093a3bbc50d85e906d617d40298bab174e08445d983e708aa108421582e50a4e07240e3838d06f60cdc17f80ff0062009401d83f880a7162402b8bab0af23c745d984b31d96390c55c8ba710b226847ca85290e520d0c50b83b507a203bc793843f1eaa0b140718053038e2e9c191806906f61f2417f406995ca15840e48989133208445d983e70a6e1c4410982810fd208140b880ff00d20bac1bf827480a707540e48b7516d626245d3821100ae2ecc10d885913420f9c2bc8ae50466014c2bc8ae50a161584119405389ae143c201842109e203fc040803100a60dec07c80bc8b132a94369867d040a07543f4805b032e202c18284c081c708447998ad51e7a2b2c071456188060202119c59912c62eac39481430bfe14dc4e887d30b6a13fc1998141027a08ca2a6c9bb16b21f8c2b3450f855e1792279cbb10d062eaa02bc0570ac113165d88041176e28e45128740849717ec12544698082023c55c86cf0699114e555835b0da2093a21fcf331e8110b602d8746831f16240c7867703d90f4670c8a8e87732a7c080433d8cea169a183c61d0edd0ba66a485bc806f14545d8884b161e0cf426b86cf00b22ecc04784b3096201ac55c83e715ca15e417982e9060e0c0c427855b154a2e041e0886d006d0d3642c8b8115490cf65d58515011e2ae43678ae500b22ecc259884f154a2e047ae835b1fd22ec42a6850d1dc23c747658db704c2371c6e78e190a523ef47ca857904be0a2429987330b963ccc14884c31432384c7128e3b0bce17b41b585f30bf6287c42f88e11eaa3d0450d8f031dda2364152887d1c063832071cfe90876287a06fc6f30bb2038a047c08f042201645d98b0f17562ec42bc834d07720cf41088bb307ce2eac15a82af08060e341bf84f308d219f410387e901be1a8c02d8719130e229c3fb862881bf1fa44d0821117660f9c5d58ae506ee037c216433d867a2ecc1f385e504220ce41bd80ff09ea120c2858031008a00ec190433d8102081c3f483d10eea1a8c314833d0fee2d844c343d1961e131426b89a1042201645d983e717562b945d8857910120ddc04084f50cfa081c3f480df04222ecc10d83e70c5226f42ea842d087e19921dccbb1069a0f443f08bab17620ee221fc3a3044621b2040cbb307ce179426284d70436072427880ff032a014c180886d010224da216c629137a175433786650cbe01a4405861087a32eac16043b9814626e442c805b0e2e18ea1a6c05917662c3c1f3808f0af20d3417985e506e90d367ae80591766145458783e7175614cc70c8db704c2097c7018e111c4a38ec14485cb011e390c55f82c90422371c6e78bb10a523ef47ca85791dc214342f683d11e3a0dac2298761157a383443e8a8111b63bb47818a1b0bea17ec1dc87e9040208240e381c902a603fc18582ff0b363ccc765842d087e3b54210834d1565114e5d58bb10581014e10882050906014c3c84375860e0c0c0ca839306722c021a6c50f1fd10b06427814315ca270c50186290bc214dc411877f0582184c3bb872911960d3459b8b310ce22f0c5ac837487a33d741e88059176614545878bab0a6638646db826104be380c7088e251c760a242e5808f1c862afc1648ee10a1a17b46e38dcf0ec22af4706887d1502236c7768f030be22ec42948fbd1f2a15e478e8a1b0bea17ec1dc87e087a301645d98b0f07ce2eac5d882110af2) (q (ReplayFast.packedGroup 6 0x2d5a0b6cba715ca06740108ab9004a2a74526818f00b22ec45d984b301d23d740e28ee10a1a3b2c70c8db704c2097c1448bab0a66172c7018e111c4a38ec2f385ed1e6612c47ca800b09b21004294806b1f7a06ac077886d034a0864076822504921dec0b68fe91e3a0dac2f985fb12b6287c42f88e11eaa3d0450d8f031dda2364152887d1c1a2af414884ea838b3b840108bb3096614347658e191b6e098412f8289175614cc2e58e031c22389471d85e70bda3ccc7ca8bb10a5206747de8ae5004a002c0d58d490466256c1438fe909d63c7455e836b1c1a17cc43e85fb054a287c46c885f1dda07120b6c713153a2dec5a9835b13f227ec58886270d3a1e943b540e98d9e0d32010cba7058206745728025001603a41a284db176a29fc0b6885d00422ec45ad82e30ba101e627089e500f2103a1a2c025068a1c4c5d5434595ca00940ce82c101d2213c5d888f111ea13840378bab15ca1f5402d8a03107e0b664a583aa84ff2eac59c853f0aa60c3c59086fe80f31f5c03c40f581ea02ac207424b807e2a7c39a8917119e232409f81698f421e6c26f40e9849638646db826104be0a24005818f175614cc2e58ae5004a1c4c7ca8bb305820cec0ce8fbd035605a47f4827f1eba086c07782d909b6131c26c83e70a6221b477080e91c0606a478e8219044a14341248e110ef6389471d829109d62af4706887d054a0b242f6836b17623ccc29485f30bf60d145d88b5b094d0d1650f885f11c23d547a08a1b1e063bb446c8ecb068700f41d680bc85b309fc0c782c10676092c572802500162eac16c83c707260ad415784d085b32ec45da833b109e1c4c0b887d505ab2d6c3978285061e1dfc36c80a90ba6153c0f68503073220444d7889c84ff0b044778bb08497002c0d58db71a920a1c2758abd1c32098412f8e131c4a144c14485c9031e2eac16a8e031c1a21f415282c909b63b845d98f95058206747de8ae5004a05a42868fe90bda3c741b582d91eba09fc76588d91dda3c0c50d8bb11e66256c2948f410be6092a13fc27f00150b6616088ef17610b564ad8bb482d3240447f84e102d10b060058a4d09b62eac5d8802510960b0213fc14903220d1a119cb53109e1c4c3eb8629138613e441087010cd21bfa0d6cb7b1169067600584cf176a256a0c7cbab0d062ec20c1cb0b160a2a820b8cbb511e223d45ad88310b5105a65858b050aa1058e00d816282cb0aec1ea41638032007413f41259e0617c2083cf3d030500960128bab011f15e43418bb0804b002c0ce8763174d002e00580250af22edc4798bb08017023c00587131755002e012800b011e07540208107176a2b843578bab0e321c545db833b024a041c182881d17610496276816300822ed45d586af13b22ec45ad81251079058e5d9898716be05a42ef81e8824b18843fb410d902e225a034cbb513da01a202bcbb50d5e0f5c3b280570ed9023e0058bb517621a5a034cbb516a21abc1a887ff07ae015e086818e80a7109c55d400b80a615e400580570e262eaa02bc057004a014c00587d515ca01a43678bb10f3223bc266833b175604940478bb309662e9c14e803d05b20b52092c3c70a0501a600587d515ca00945d58bb111e223d432a884f00d1023e31488f511e231b436787d515ca205c271888d109e276c49785db16ee2db4170866d0cc606b44a289470e5e1dac0f683cd11ca20d202bc057004a014c19d82f306062ec4477839280d31e64034894b1872251c29b832d0eee058a034c42d0e5e25144a487bb0eca177c35482e280af00940058ae5024a002c02b87131755015e0128ae500163b2c02b80690d9e14347708db704c2097c1448dc71b9e0a442618a191c26172470c8e250a26179c2f6884f1f7a3fa43ea8bab1c06383443e82a511b23bb478185f117623ccc29488f511de1e642f98f5d02ca2eac42786cf15762ce403787a1011e20fa0b2cbb31f2a17ec78e8a1b1e823d54470885f143e2d6c1a78949085904965d888f10f9d023e29f830e81171004047406980ae0094029800b17622e9c5d5884f0e26212c19d88ef01de08446368155099612fc61087d515ca2eac0348125102e2b9459c80690392071c30d8395125626bc0458536824b07240e38bb30c3614c424f821b12562f044048165085a001c29f894b16b22d243e2843481df0e8c1e183988117184c2194069899612fc57281710416150c4538223085a24cc4744057804a23cc5d84053804a2edc4798bb0806f0e8c228400b811615e4012808b00162e9c108803d075a03bc05e400b804a01a40458b0d0676041c57285790466002c21c80530da21b2c1718bb08017009404581250af200dc092806903aa00940458b0d0af22ec4286833b0a4623c42948f3304663ef421d8f5d1d963fa40838e4315ca36dc1308e1904be0a247708057109e050c770850d060a14a47de8ecb1c8636dc1308dc71b9e386412f828900de20fc464846d0b960d542f68291098628647098e251c762afc46c8eed1e0617c42f9800b155e3ba476a8a81175621f47018e0c80af2ecc7ca8bab1c063c742998e110b9638941aa8e3b0bda2afc1b588d90be63bb42fd8056846715e40ea815509ea2e9a092c02511de2ec2029c1d5130e10742918bb308aa100440b8ab5024a014a0c4c98714ea148a0b8cc210aee148a045c025176e) (ReplayFast.packedGroup 6 0xdfa38ac1d503821a5a379c13505fa2dcc0f646df8c26169a362c9ef0ab90046019801081272ec43148b5b01251ade2f089c30fc218a433246b58382009e5d58e03004d1a7635487d5026a145a344c15312390db64f0836c8cf32ec441185a0836b06d45d842058fd21f54102467797620bf441188ef093916560e385948cdb1cbc187466b894a0a7c3e5405796b6015a2c1ce190a66160a334c8a70cbd0db6592836c8cbf1e4c32cc72f0dfd0fbe15d82b907de186a32acac515ae0f321f7c12f07dd193615d84708c7f0a9c4e5461788aa2bec2dc43ef83ca0fbc2ca460d919e1df2086c9a1021902ee2ce8323017517fe5da854b07ce04aa1b4c86306d117e607f84f489633c9c7a185f90bf6180425886c48be31fa43148662873f18a4384426d8bbe0e7a0b6c05f02da09b2036cbb10c4225945a988f300da234a2ebcb530bad17964308b66883b2edc5b8841c8baf23cc4f08a82806b178c01a43a5937e0e9222fc60d0c2e117a2e9c14d0c29022605280a30111174618783108b8307a42ed86888b7b097c6db8260887f0eb421f411382262eba03cc9e300f1121e0438486868b0a741a24225844a2eba028c2e3160d004600880508197027c06545a998362b522ccc8ef1625163e48287828b132ce4525442d885a2ed2231c2b308c5058609d816086eb23bc1ba434386862e9a045c3f7011503a614f80e8852f0a5c5d34571854e1f722b5c729175d15863f98bae8abb23c452443ff91e620ea0e1c3ff0386206a1b6cbb70ad631cc2ae429b86da2eda129c29b04a5145e28b876c8abf0ad439c450f8fce2cb21fec3fd0a1d0ab647a82ac8027003c009436387660d8a00cc01d003206c2298c3df02221e743d985b68a4f221476544ff97663e5457a44f9807e02ea279c97d175d13be15782b5037a0abc3c080ff026113b64f084ac8917075422a8afd0a490d3e1a7848a89bf07541a78b030a45135e5da844b17de111a11fc57d047d10661f686c08713176c323841881fb0e245da40f9862a22fa07bc7750bad01fe07c80fd01ee0fe202ec07f00ba03e21ebc3e50afa0acc1eb44c795b61c9a262c5df15b60cb2260c8ef0cf112de5d88b5b0c42168225ac77f01521cd2078c66301e219ba129c27904a512c67da8fa710be238458d8f56895b2ad42124047808e11021c4c9f115a60e22254cbb50a962142240c9d90901129e1a78b530a450dfe56e88c684eb2ed41bf81ea84ab095413a4321976607ac1318320893b2ec44dc8390863326e41974093937a0c62032c065108d01f6049807c89331adc5d944878d5607821d2c84d1211096e1d288e304b51206569897a88ef08040e4846a877f08441df415b8e2a163a028c15b00a111b67068e270a2511ae108891a88d326e44318831117505fe55c817e88c7214c4eb4269895209a222cc11f043a00fc0bc44539f6a12bc134444d8fae13e221fc9af032d078e34981e2887b04045034269870a09a41b28025047510ee4778bb0887310041f38b16886b2ebc47e863e87670ecc5d3442d87ee2122040cbb1137a0202215c66100922722213cbb11062283a210c4a50fa10f5e24f87d087ab1ac4419844087a3263404b81e882b305642528496842f2ec409c8216874b0f34472825a86ff0fe413b844a86eb21343fc435185c62caa0c6c18d02690d3e5b08bb0869b1f5c3e0434786d617ca1a2c3ad05fe22aa11bc23708b10cc6334833082c3058428b867686131f3427f42bf93ba0afa16acb2706ed0b1e25b8bb085832ec417e83a503d90a0e3358c3b0cc904ce5da8133108d09fe41985a0848f2edc390855e82db05b4123427191de1d0a125c64d0f0d08ce5da8fa306b212d2112c37705fa28a20e2c40d089506761718a56832311ac27e418f8a8604a4230844c83031d9c628876882e30acc36f416d84e20a0a0b4c4050615049e2f180550cc503a625284f6811f1f5c2774083878e0e4a038c055078e2344184406b91e62ec202cce031c1a12b45d540258af62dec5db40219c6e0a92003c007011e2eaa003c007109d002e5ad85d0800f002c00384db161d001e0ce8021004a2ec40c7800b00b2001c5d98f9315ca2ae454e89d911ea103c47880791f7a2eac4778ba716721c4c5da833b157201ac572881700e2020c1d883990a9e05a413f40839dc22eac2998e191b6e098412f8e031c22389471d82890b9606ac14884eb157a383443e82a5059214342f68ecb11b23bb478185f1174e23bc19d80ef0e262ed426c8fa31eba23cc7f48c6d0a523ccc12585f30bf603a404184630c021b1478e892881d32e9c3618bc10432030c05e8323076610ca038c2c3058e0e52003cba7176201644798ae5033a008455c8025153a10040c7833b001612cc074853109b22eac38984b111ea23c42708aa516da2ddc4778c6d00d6049c5028a01141201e436180ef178206a40038219044a0924038877b04a2245c2da412795ca002c012802100d62ec402c818f067623bc2588bab033a2ae407484d911e62a7420085310e262fac47a88f109c22a947ae81c50d8603bc43681a904320894124877b029205a43df81810a5a00fc2ac812681d32eac38988f511e2138455288ef176a05c43d782d480b32e9c5728025031e06740108ab900b22ecc0b680e91eba2a740e283370016052410884d10062064433041a591b2))))) (q (q (q (ReplayFast.packedGroup 6 0x196c323865d00de0cb44418bb311920c3c244821b10d61a8c3b886fd0ede04f40eb801d114e20cc51a89d5176a0ef426c8294803b07844148bb0803700646a48287124604dc6db80830aea00646a482871246007400d8137174e160c6db80bf176218a435a87db03aa357c6ae867b00c2008c0028ae3026a1a8c425877117f6075c5ad80650859018600f8bb103d621ac08d82131abe3574081867b020a1e9435a87db002e075426a855f09ee1b0427882ff176600041c984e30a9e0f14497808f07c61bbc374806104f2063a08dc5e115b6270c3cd40bf9a720a62041cdc7098634e4174401d8032352414389230d6a192c3888bb0803700646a48287124636dc09b8ba70036007407d8d390531019e701846c80c32ed45ad81990e8100660e08019176a075434b8bb080a72b7448c401980320a4449181fb0d69013e14884c280330a4449186b5026e36dc09f8dc709860ed45d587d515b6160c0ea801912461ad409b8db7027e371c26183b515b6160c02784030d6a1eb45d581630c961f546ed8ddd0e1a07545c08a3d174e07f40e087c50f1213c45d886290a1e014c28882ed0fda04d439d873d079a20644b4897e80a72e043258a3d0f8a1b3c3ea83370a1e1a5c31482791bb6377438687ad0fda206402986db0e4e04d439d873d079a25a44bf40538f5a1bc435887ef0f8e019c0d881f9069616e42068bb3175e15a4029404f8bc20754431884503e22ec418c80be80330e0c367804f10a6018442986cf0faa376c6ee870703aa07bc15a85e10eae00645d98abb00de2db45bb86430c46107c44184dd11ae19bc4648489066620cc08d8a8705da10a43f7406189e2000403082af108a1d5c00c892f17662aec5b68b77083e17843ea8ddb1bba1c1c44188d711921224199861d150e0bb433787ef023610a2027c6b517560d24278857903de1eb43b08ddb1762020c19d8baf009e07bc1e3827c809f0e5c1d982d9009e00b41bb822502ea05cc1d74083976207bc041827c885311945d88b490b99107e4e18bb08033006420f89c31761107e3ea86cf0eae178444184dd11ae122441981f90c3a0bb429e43af9032107a16cc2ad0bc2211416c434983aa0cdc5d88bfd072a0ecc3d6876107260f1c1a4827c87072eac35a87a507062ec42ba8337072a0ecc3d6876103aa0e4c1d783c706910ebe19b857507260f1c13e43838f4a15d45d58ddb0d6a13c40f78bb104fa1f2c027817500590d261c9854f0c8e18a43ea85db0cde1b340428087065a1c6c2ac88230efe0c9443c81350706046c34c843305da185a197c2ad05b30fec197427d8bc20d9c196882904fa06745d7427d8d9210a205fcba70c9628f45c08863137e17843ea8629017e03c43dc803f017a2ebc4d488ef075d058e4de8bb0802f003c00b84f0827f09f409f82b5055e13c209fc9230bc2160c56d86b5038209f436788530faa07540b18025038e1e843df8bab027e2eac3df885303aa07bc16c89c317610b6616c8bb0827f0bfc09f89c3176104fe441860d11921224343834f027e11ec1c1830f0d4622f20b1c9230d6a09f45d381c115b6160c36788530faa071c0e481f10c36190455d8bb302c60d244e18bb086932eac2f081d5065a220c4198a3b09121a1c45383bd07f207e4187828117610b6644187d509121a1c2f0832d0c5220a4425894b12de117c29b427d92462e9c35a81c10faa2b6c2c181d508e213c421d85e104fa192c4df884d12620cb444188cb119a1b3c5c08a3d175607f424487c30f8a1a1c453834914820ef419b859b0b7210345d98abb10921ac43938bb084fb1ecc2c18adb124607045d3847109e210ec19b87bb0766213c19b85e10d6a1f542a7832d110609f43068bb10f36206431481d50d362eac16c86988f772ff41c947b3974e11c4278801717fa299221dcba708e21e1c49186b5174e11c4278884d066e2e042bc88ab13522ebc21d83ae8f4b0ae415d84f08f3b1ddc28b479b9762208c45d884e8f33213c29b4791909e1bfa3c3c3c716111e0e22584471762079e45381e68b07160c35a82911245160e3c18bb507ee0f9c5d98401109e160a3c1c71517611ad672186b515011db65548adb0316221a35ecdcf1579161e0458a0a8b072ad456d8a9c87431ad4152438b8b0e2eca09bcbab1c0601640e0858281772ebc1d089af0175039609b815d071502fe48386bd064603944de821d017e26a4426899a817f2e9c07880be822f0f9c08b421f843e08ac5e0444592722eca01bc3b1006d04ce09984d7088a1ac43b6477d817a00ec215476d95ca237a197c9c3065e06721cfcbaf11de0e82046c08d0fc21ee44de839e8e4f1f8431487268ed31f8431487f68ecf389471d476594de29cc5e1475b90b212b23accee10a1a2b1a3abcadb11bd1a8640c800683cf1ac40f386a08e8f031c462474183da04d4310877082731f5c314813885971a94165458d96962eda2c3c587187e163239ccb550fbe2b3c515436d86da2eda376c5e10dd91b0e48686bc8cd7229c5a9852a86230fdc33542e785ce116c23086c281a3259c068423591860c4411a466787be199c07081ec88a73e9c301845283a322ec0e888c288cf0fe4233898a8e6710dc08484328e63047c01747298bc210da393c76f09be1d9a38bc8a7169e261a312c8f3175d0dfe4e188310eb615bc18786250e36) (q (ReplayFast.packedGroup 6 0x662035c2470bc209645d88a15109e2b6c3678b7b176601ac3bf425981a6352414384c904be248c70981e11c86099455f8e0308d902de10880b6807300e456d8247109e034c2f089e1176631fc6a482870992097c491825903c20b2455f8e430d9e01ac3bf8bb080d70eb42598211007a149c4688aa502aa15c4131877c807327845d989ed176a10040698d49050e132412f83ad007a0844259892303c209641648abf1c860d0c14b803b06462bb440c826304ba2ebc2158b2703fe03fc03580390c220e1a12ccd49050e132412f89231c26380c23640d381a60a44491417395b611e2069c0d31c8636dc130825f03c2384c1328abf1c0611b2069c211075a0a5c1a1832301a62ebc2f0817304b21b3c5bd8adb109e15445528875104219fc445888f120225ca12cc2a70811091e12385e71b6e098412f8e031c2211b41488922848f36dc130825f051217247018e1083fb00cc0af82a9123d07d614384c883e338642998766830b2ebc0c289610b4907861448e130b91076e7098e250a25075e1cb83c91761073670c82890b9617242998e051c21071640c8432837b23cc5d84115825e04520d8c211052d068e7ca85f50bf61d2c27f41a18566268a085c965021606d2062c31b0d561be406288b8828b0eb41538396821f0514087419997662ad4485419390ee1cca0acc51502b1063e4978b1e82ef2ce451f4175976e23cc5a9829a82e7192c5bf83a482c718a44de856e82bb28cc5db41458e8e22ea0a0c84d0a6d04fe309877712ca169a09ec1c50b3504ee38987d70c6d04de39181968263233c59940b18162125415d82b90afe08745d58bb10f42080c278868281632eac0588713027a2edc24a82bb057215fc2418ba6816304c409e8bb717562ce424a82bb057215fc2db80b1026e120c5d3413796ee2db418a4131827a2edc5d58b39152615fc3098131026e2ddc5b680b1062a0c3c23d81410b1104de5d3849505760ae4241413197562e9c09e8bb7092a0aec15c857f0e6e120c5d582b3054e2a145468a9b16ee2db45d88b670e3e04c425a40b1974e04f45db8bab092a0aec15c857f09061c4c5d580b10c26183c54d8a850afe04f45db8a93151a04ec2c48137176102c65d382bb0afe04f42468a9301622edc5d58b39023e2c5c2b2841b023207544fe413d97560a9c40b847f092a0aec15c8a85153615fc5bd813d16f612542bf8ba717562ce427a81d50a7e154c187413d8e6a227c4d78ba7042200fc08084f50906204c0ea8bb7023e24f2058cbab16720a9c23f8a85153602c438c8813007e14fc2a982f681632eac59c8817092a0aec15c8a93150a2a3454d857f176e120c5bb8b6d027a2eac15982a7150a2a3454d86950162184c1878bb116ce12d40f140b1854e15fc54d8a8d150a125415c82bb176e120c15980b117561a5440a830e81631cd409f80b10efe2ec209fc2b3054e2ec45d586930d2a2ce440b84b505fa0b8c2ce413d944604c409e8bab0e2604ea09ec7130ac904c65d58315026104ee5d586130c1e2edc59c81db176204de1538817113e1cd415982bb16ce1dfc25a80b103d21e440fb82ff11d904c65d58b390e2611ea094caaf143a22243054127875a22aa034cbb515a601a208ec2a70aea125a08dc1bd02620792082cbb711e6091a081c33b11e6149207dc85f08a502fe0a6862f093e27845d940b9875a0a744d140b782aa0e02041c8630ed901d60ae813b0ded01be1d9838680c318cc186405f8a2e1f64184404b9762055402587e9041608445d3404b909e012c02f864a8097012c3d18bb707da127c36787d102aa125c5728baf00ea2edc1f68155093e125c25f84cb00961e8c3678ae50fa21d3c032806f0a56152c453879300c101d62f088df1386280c328882907be0444497879f024614b2037c75f078610241d18ba680cb088c1064061975e0bf45db83ed083a19ac47b8257036a153c310840903da0ecc40882251755017e5c08baf06e9012e3898baa808f07dc4c640238b8a226200ec6cf15a62ab200dc9f7176500664188add12b1005e2f485eb11123bb200acbab003235241438923026e2e9c6db8d3905d2130c6e3801b0abe006c00b84f1002a1e045d880191a920a1c49184f100460cdc00c8d49050e248c09b8ba71b6e160c69c82991aba02dc00d801d1766018402f8bb1003235241438923026e2e9c6db85830d6a34e414c8d5d016e084400d8d5f05d2130c6e381d50e2a2ed418e84db10961e0c571804b08b6118402381770a8e01d432b40239b6e04dc35a8ba71a720a6417484c31b8e006c01180650c5201bc2bc838680df1f6c4de81fb03ea1a6c38a812715c62ed40d1812909b60682032c33709e101863f6827b176a2ec44ec89d2803b00646a48287124604dc35a8ba70422006c6db85831a720ba42618dc70532007c0ea801d04e61fb407d886b034e2ed45d8811d0cc21abc569869716b6064c0e685ad0289008e00d80191a920a1c6db8923026e160c35a8017174e34e417484c31b8e0a646ae8d5f0c96190c323865d0abe13c417f8001055e22345d98023016e02e45d7801d0fda09ec1638bb480472ff41c3401d803e09640d381fb0cc1006e00d80191a920a1c49181371b6e160c35a8ba71a720ba42618dc7053200743888bb0803b213c56d85e11abe3574081810501121b3c3ed81d50c86) (ReplayFast.packedGroup 6 0x4b6096830a85b717940ce4287855a0d420fec1fd050d0b6678f84b084872ecc59c88fd0486103c27242d587ea1262059c0b306690ac60e481c705610b0e3e28572857f1004369848f15410af65d88f330a523cf47aa8f51168509ce1398f9684732d34189823881f73d042fa8f550bf6238407d42ab91de0dda152c5470a862f02150c2d5175d0a6e56884688533263447542958daa2a8a02ac5e300a90a4676b82bc821f043c5d841b1976a110c6118446835f06c45d34191835e064202bc5e100ae1eaa08ec4a502390a266db804e847f371c11f4287969a08e413ec8891dd109ee00881e4830315dc1f6849682cb1dac372818080470c3c0118492809f059455e8a19129a013a0f9c54f0b7e306c1cb418b976218a412f4145879e0c82096cbb1175e0aa417f827b176a152c591812d03160eb4205814504fa04b40c587af03e509f65d587130a7e101c01741f396460aa417f8807175e0a7413d8bb50a9604b40c58b7b130e2ecc2f283ad17020e642a78c4b175607cc429862d15b619442ef888c828b0a7415482ff04f62ed42a58b23025a062c1d68b810732153c205880703e6214c31687db0bc2051431d418b825a1b3c13d8bb50a962c8c15482ff031604b440381f3054e214c56d86410bc20d6c410867f1125062e2918401055504b659182a30af219f414e8adb05520bfc1d68bb111d2201c0f98853025a244c10087e914061784441863b031610c430f866500522e9c108834284f70a745d888530fe1043e4dc810e84e708544518f5084db06ac55e42639762187c2d1405580aa1bc212fcbb11386168212cc8171342227a126c9b9120e25720a0c9b90281091e71080208483192c376409b81362af450c894d16c908fe0fa8dcf143236dc5b2415783ea055a11ccf05143508b67828a2c83ff3c0c516401791b6005a0fec8db1ddd07ae46c801683c316f470841958b7a384a0c2c5bd051105ee12f8e1082f3097c709417784be0a220b6c2991c1d059614884ea82c70a44264409b850e13aa048c08701360244569847482b30dfc5d840c5818a2ed20a3c14d07dd05160848530827f06145d8411b81fe046a01ac2a90069049e38e869c822b24bc2e0410b9826059207cc10b1761032e0bb8bae80d7058c5d84063853a049a030cb3510a901661fa859480a3029c33b404b845a17c2008c2a10021012604e80ca8073051c08a402f8c4204fa015cb770e71009e031816c804b215c362401f91e20afa00ec01f0f6e1ef43d78025003a2edc123803d0422009c01c83ad009600ac5da8ad3176200bc19d833706722ebc07f81010092271414e8397055a153c028885710de21cc42e8a91131a167c27383610d310146156821112f21b145d9805103de277c1854051876e067439886ab12ed01265da8748805f00943df87af0f7a2b4c5d883ad04221edc49686b913960e641c3814312f20a8c2a7826d17661b6403587170a4e197c54e82b703e60eda015cadb003a007c013803900962edc1d687b70f7a1ebc012802b02a6053c0fd82ff125a0e641c3854f146e022c0c4858d114e0512015c84f007a084401c83ad175e040400e801f004e012c5db8b7716da1edc3d087bd0f5e1efc012802b053a0e1c19b83391762075c2f185db032a11cc02881f713be223c0ce8bb313c62a72015c03d04220eb45d78101176e022c01780bd007600ac161839700b100ae024817b02f200ac08f856508aa2ce4190402f976e022c01e8211075a040401782a3055213c45d8814300a2018429188e90cd100be01e8211075a04041ca83970676153c35f8bb313be00bc17f811f006a03e42d941458cbe2ec2035cb290f561784411805787be0342028c33b05fe1afc4ef8bb280972edc1d68211007a1edc3d087bd0f5e1efc012815514262a34549863f028a0a9c19d833706722ec45d7810100a20c441fb814300b21afc5d9815900962064140822480a300f410883ad176e18fc5d78101176205142a7833b02aa2ed402b899d055a2ebc2ae8417107225c408f848700a217042ed82cb11220f7c36340598a9e220444140399702007e00f80278522132412f89231c26078400e8bb70c5a07c40138238803f0a44264825f1b8e248c70981e1003a091c701846d0472009c02c801f176e267401c864b00d5007e6a4824d003e022425e83b51b6e130a0edcbb112c2207c1c841cd83fa15e412084d1066e1ae2069c2e506ed01ae5d88375175d00e65db8579109e070436789c51762190456d840115762a941088bb30a4e2c644ef803902a620c42c68bb4807315e41d683571366153c19c8807072d00760698d49050e132412f801d1c32073449181db0592009c152401d848e00e40358b79003a07ac3678258803b01ac01c83ad16f22ebc4d0885911f600f4108810103fe0f844458bb3084a0f5c11f801d1769097656d888683ff04044b941eb90b20da42f089bf15b6149c45f406b80d600e40698d49050e132412f892303c2384c13182110e4207fc108803d02aa129420b88390092047c0f541ff8d9e2dec14b832304e60a741d689df04f607fc0a983870616097213dc4b3042200f456486610092047c0f54273976613b455a83d310de217400d892f03d21b0c5d842639c86099455f8e0308d9097648788e7175d07ae01e829d075a0d0c01d802b05b607ac3c682631032))) (q (ReplayFast.packedGroup 6 0x4c26082af10a6205c55a8b3907660df41bc86e1113e02fc04b8775026a10fc17e819f11e210cc39d873f144627940fe805e812f1b8431487d7066a1c4c40b8ab516720c5428b876b05da03b41eb858b08020572009c013007e2a7c4d68853156a1cd45d886290fae13041568713176a136c18a85e1070e23dc19c82ff0c6207dc09780971066110445382ed04b6271c5bb8ad90acd025e04b83a507a1004e0058bb1175e130415688530e26205c0588b39062a04145d88baf09821c4c058855f062a16041c382ff176a2ec418a8baf167208443d0843d0025041610883090202191c4f48579070e23dc16980ba81db0f9c4e784110eb903a6074864b04221f5c5d88629137a0d0c07885e081d32ec418a857901620a745d88315175e1f5c2f089c5075a157c1cb83870616075c2a788f703ee24bc03c81db0e2600f459c821115f22bda058c00b0162213c1da408f8bca0c8412589e5011d03962fa8fe9020e3c72058cbb1062a18b43ea87130bc2002c6258baf16722ec4425884f098e05cc0a1832d0e5e1584207894712961312047c86317022ad414a83d308f901e6314828280bf24bc1a6404d9d9609f200fc60d0dfd002e5d883150c5a2ec400585750629002e058871317622ebc030804d05660f0c02f82ad00f2002c5d88713175e2ce402683c3102e017c3eb82b30162018403c8ab507ae0ab42af84c10bc2023c5298693017e26345d885e109821f5c3148b39011e294c34981370c8e24bc17185af087e207c1cb81ed0a9e0384332400b976a178409d800b131a1f5c00f8a31125e268431581d6817f25943098561019623dc037408f8fae278c4f2892f0792075c4c8811280f32ec405f85e1011d017e5d7804d07860acc5d880b100c20f1c03c8baf009a05345d880b100c20c441fb82b30c2a2ae41e3881707862ce4389884f00be06844c8843f0a7215043ea869502c2249203ccbb516b6059403c855b109e28c203cc55f01d210141a2404d975e256c5d880b1175e018402689c3055a1f5c3148b390e262ed440b811d156a213c2f0866501c203943eb871317621a540b080791445039619283e10ce20c1c4538b5916921ac42168833118607441998491058501865db8b53020901365d78bb100c220c4427804d12ca184c2b080cb11ee0d8c25b404d97622ebc03085e101da02c440b80e5009a2ad45688b3d02621a9c1d740e5967223bc4d0874316b6092c1ba83cf0c9e164c31c80e481db20c44ec811d109e2ad456888bb02622304076856112ca184c47b8363019503b61f88589061d01865d88baf167202c43898bb5099e0fdc0a68817023a213c55a85e100be01843e280ed119e12240b880a303f2158431089650c260cb447888f7019618ac43f839508fe13842da8a210d26069c17184d30f2a05d20b8cbb517621c4c5d78b39102e2ad42f080610f8a03b446587c30c9a0c3c34a81710ac61e8c15c84d082eb145c17686b1089105c60b087d90ec903b610e814d176a0474427877f0e6a227c01f862b1356155c08080bd02e203b45da884f0c9a133c11b83f70936128c17382a5046a211c1b1812f05fd05c622c86550b6901865d78b390e2614fc4278bb10bc205c202fcb390e262ec447789a1049601841ba834b04b2065c32788cd0912017c34f822e82e3212c263416990a621341ca40b18162256c5d740bf8abe0acc0b480e8809b2ec4418871303ba17841d682a7009a0c2c0f981f711aa2b441fd88ba81732d6c142866c816315fc5d880b105662ebc59c80bf0afe2e045da80b101722ebc40b83c317620ab42af8b390fae18a4159811d150a2a6c5498a530e461a4c2f081370c8e24bc17183d10ac210fc40f839703da153c0708282817f2edc05f8174826f047c1e4839300260bfa05cc57f176202e40b881a10c562ebc59c88f7102e0c541898ab515362a4c09b40e181c20f7a1f0c62913861c041d5832507bf1b8c39a40b1976202c418a43d78d2a05842b140b187ae2ed45c0857f17622ad44278a8d15262ebc59c8817016204c43d187230bc20bf43bf830f0ac2184c19d845d01950f5e5da8bb1023a0c521e9c6d7045d0f3e4dc884d0ba108be434822f03d10f2e5a48950811f26f4325808e87872ec4189831485ab0b545d942d9838e00e2123ce190a66091a116c50d1dc2263c0928fa317660d647ca8fe91daa1d6411682d90a523ccc0d141a59d963b8428681a484fb3b543ac4243976610d45d788171672268455a840f048604da030cb6f00c108b60ff827d045903ee00b838306d603ea1dac6cf15b62aea1d7c30f104a07b21c1cee1047a0e0a1d2c92f09a50e7e76b8ee90ff50e460148342865b2ebc17e832c87072d342864315976e1c8418a4381837a2d4c10b40c7818e200a030c9a700c10dfe0bc806707410db640f81ed057b05842c441fd96da2ddc12d41079e6607f47938f41057a041a1b4c1390cb10c1e3bb830686c30ba43aa411d899e0fdc08e435b8f161b7a1a5c9a1073d059638986210eee05921a4c7c30f9a1dcc2d8433596f6278435d432d8c1e23d4406432190860dd208ec14d02390c7615d863486370b9431082ec825304a4793426d9b9e09b2142cb5b05090c565bd836c86270acc2ba841885432ebc47982a086132ad42078aa285ef2c942c742378a8e0f2c11b4239847a08e2174ced503f9) (q (ReplayFast.packedGroup 6 0x15ec0a484f502922ebc005857b109e075407b81bd0a42147c004821111f103de00581c9038e0754770802d0a1a3b2c72185331c0615ec0a483411c3203ec1aa85ed175e205c55a8b39176214a47ae8bb5109e3ccc19382111a9223e40fa817b03e22afc4c781250be603dc47b8c6d1e3a057c7de83f70c3601c45468395017e04c44d785070195057e5d88529002a00ca07bcbb1175e00b42868ee11d96002c72185331c0615ec0a483411c3203ec1aa85ed064e35240fa817b03e22afc4c78125042223e41df81c703aa18a440b8b391eba213c4e1896b01ca002417f803101762cfc07b8915127e13720a6cadb05021e62072cee1005a3b2c0058e430682380c1938d4903ea05ec0f88abf131e2ec42948bb507ee3ef400a804d1daa0574072406189ba178456d828112960eac3bf40339dc20134030402d975e256c005802d029215e427a402d801600b45d78bb10ad201443148bb502c6270c0ea81c703920524108803d077e23e40258033176619841f384b3030e0eb4403863508e61df417f825480672ce42f281e90d2600f41d68343020200ca016c579005900ce07b85b4805b002c0a484f50016071c0e486b9100e0bfc0af8033005a066c3b140619f462ed479980610eaa23841688f271e7a05320b6c18d1229012e4e186490bba012a0a5c0f31e4e052a0b2c6310011058e005832682c30eb4403839c82bb07fc2864157824a14320a6c14d10563e4c166835902b9052e11d8f3d029505367998fa31e7a04bc47086530c0a055c0a6415d8c02053a0abcfa31f6e3e9413940eb8fb203aa005cbaf00162ec42604145976612cc0a2414b859e052a0a6c0f30299004e0d58012829f03cc7da814d847612bc074414b90f603a20a3c60502720d647d041379f2e04da09dcee10bda143209cc85f0c0504de42f8fa8825f3d0c7ab411d9e8217da083c1770b9504160c285ca81f7171c2e540f582ee1722079cfe90c1103b67f4838481d33fa41b240e1876616044c18398817f0f5c5d9408f817e2eba006c00d15d502360478bb0810f1c6417b4085810a021c046409b8956064202cc14f00b10146050805080230034008406184720e0a027c04f02d9002e0058bb716f62ec40308bae812f29741f4835a811f270c213400b8c5a002a03fc78b14b9017e0388fbc80731cec39e84328017002c4ad8bae803b2b6c463400b8af23ccc0058bb3176a017c2af801d00be157c5da800b176601fc288803905fd01fe5da854700162ecc10d854300be0e1c1d181a917621c4c45386290fae0bb43bd81e709b62ebc12f8833036201fc22882190442092200ec01d05b20bfa00ecf1d175e2ec4037808f0a6638640b181770b96002c5d98bb507ce0c4c7de801d1d960d647d18bb1175e14a47ae8f951fd2148c701817b03e2179c04b408f8e261134047409782c636dc00a804f06fe17ba047c2ad16f606b435d82a10c8e173c2e2885d0cfd017e799801d1d962ec45d78f5d0016023c4278bb113861f5c38988a715b6017a047c08f109e270c31487d70e260ab40d683810dae191c04b408f9e3a026c0478fbd0a1a3b84294816301c236dc027409b9e3a3fa42868ee11d962ecc5da835907ce3e8c2998e190a523e546db826102ee172c2918e03002a05ec76a81f10eb2179c79385ed1e7a0dac7a885f3042a17ec7cb86010466013c1bf81a51e823d54470885f1f4e3ed413440978bba1c3a00ec01d0abe0a740058bb3176a15e416c830a803b15e45d78bb1055a1f5c31489c3039a03a40d68db71a92026c7998bb5075a00744e186290fae1c4c45382ed0cf203dc57b401d9b6e09840058bb31c0605ec0f88e0d048e2ed408e8fbd003a0eb41ac8fa317622ebc2948f5d1f2a3fa404b8f1d06720cdc07d814b04220b6400a820b05fe201c3c740e98dae191c433872a81c33fa42998e1902ee172c0bc81f10bce17b41b581a3169a263c1238e031c1902c613183d5060d025e5d98395130e0aa415184f0811f0ce45d98bb507ce127c2e984cf00e2051c097850b0a22110401382d480e3127c30d85d280bf18341b4401382ae2af2005c00b14ee2ec418a862d0025011e391858a80272ec418a8579008e2ec431480e9175e130415680130e26205c55a8bb50162136c2af8b39062a178402f807110ba263420781f70d2625dc17f8b1714461ac4076839308ae153c13f81b080e3130405f83b30c521f5c1568713102e2ad459c831511d61b8444f807118da23c44c884330a9e0f2438480f301ea078c3488485144501c631487d7102e2ad421f8139102e2ad429c843f127624fc348870907a1011e5d883150af201c40748bb1175e130415680130162157c18a85e1072a011c31487d709820ab43898ab5062a0e5c1ca80bf03ae153c47b82ff0c8e01e40fb819d081e03841b683d0808f011c17f40719762002c18a805f183615ec0588013175e023c4cf405f81620f1c0098713175e03a440b8ab50abe2ce45da8bb1062a156c02f8071175e2ec40058b81011d01c61c9899100e20bfc1ee8a9f03ee183c4c64071878e156c40b8ab509b6157c59c839313220bfc1ee81f70c1e2634089889f0426154c038821d04ee0baa02fc3c70ab6205c55a88ab072e23dc42c8a9f062e065a009cbaf1762004c36a86d705b5004e5d8831501d2214c5d78579102e2ad4058855f176a) (ReplayFast.packedGroup 6 0xd8a0d4cbaf0c2625942194169861e0554108857d07360e54474816905720aec29b84bb14fa033c3828734834f00fc17e80ba83372ebc3bb831b0ad5065e3888ac10bc2265c18c40578fb6015a0cac18500de0a820afc619003607a2087c905021d00b61f4802c826f0c8c0af413590ca05c206fc5e115b61f8451b8651026a1874394833c818f2b6c3a78c4101bd024e78e8abf070602c40494011937a23bc2b487e115a60b1c0088371060a031c0f4819b026e22da0c2c1a7175d00665da8b5b103a006414d8a0b10620edc52285d90c4e0654126404b80962eba06ec0dd044904ae0958274829715dc0a582b107d5013e6db804e823b08140cb40a3956a216459c80a280eb2ebc42c824314aa158c36880a9151201d2053c9d90239028e4d08817008d027e05380a3013e1f840c241a793420aaa0d1cb391342205c13840619c862afc701806082af0fe40ab412f8c0204ba0abc5a502ae20320d0c7ad149e285a0cdc56912220eda0cbc2810405065612282fc824b3b8411e812480cf019c7ca4191851206520bbc1770329031e56980c682f323841668178803326e400c4125824a1432026c8e11e7a0b444158601059a0132094c2910251056e2ef8a4481633b84058414797663e5400941378d1e056a009c137028e03cc11d80e902ea004c1ac8fa104dd04be174812e831b2ce41b782e483172b6c4b341878fd21f6c100417985a205e20c2c13503da1a8c3b8414f8bf6053a0bdc98f169a1d54162860101e608ec07481750ca623841678f5d1e7a2e045458e43052505e6302804c829f1804097c75501e6238411d865302ea03a2049cf3d025e2384329809301e608ec0748013029e09ba0bbc23f03ea09b2009cfb7002503b67da80ec82eb3ed400940f39f7a03ca092c1250be5057e27c8ba681cb03945d841218e26048207dc57702bd010607d8bb6801f1f54020400d801e00320b9cb7515b215320b8cbb113720b7c08781ed10522914098416d91de26420b2c1c5000d057e1fb815e81d72ddc07541639bb6377434081ba82bf0a7c21040eb938203aa0aec84f119a2b143bf415790322c520a7c8a310550536568884f003d052e24f83e50fa105264f08148809f013c710414996f21d6a09ecab10e69011e06e804681a72ebc1f3854b09f6034a098c6210eee1a32090cb5b0d5e1f543a0411d94b61622083c21f041a2f02033c0671f2503ee2ba83ed142103de1db855481eb0bf40da40e58b862ed406282e30581031e1828910817f178c23a405786ce015a058c39f1e4d024e09c860507b23e8a038c0a5013a2ec45a9833f0c42048462e81b680cf0d643fa406183c207c2005c00b175e1a0c5d8401f9386007a02fc7a70b3101367de814e809723bc112402d84d607b2009cfbd095d002e316800b02de2ec2008cbb11206024a005c5790022002c10885ba8023002c1088327005a00445d789a1176223bc5da80130392052442c862903aa26f426d855f0ec623e4241863104f20ff440c804b02da229c22086b103960892025c46f0dc6031c0668596806709e409e4011838e2ed400981c904f600445d9833704a500460168bb5038e0724009827b002205240ea8baf16722ec44778629137a0ff41a283ad1032084401e88f9017604041ee856d130a250c198402d801615e401682110b7500b65d88013001615e45da84db0382100c0a483a7005a2ecc1f38033067626441c383c505f600dc1de8447114e1ac43b44033976a00b45d983e7001615e40098149109e100c0e381d50fd6084417f88f9001100b62bc8bb500260524016884f0382100c0e481c703aa2ebc26d8bb1156a2ce440b808f00660cec4c8826700de0bec370889704a21d1401f88a50d2a0844239818b087223e41fe88a7017e10542254033801615e4009884f0392071c0ea82110abe23e417f8164805b100c0e3857900220c2a009cbb10e9200cc5d8801311de2eba009c00b0292017c770802d0a1a3b2c0058e43006603dc1df82271c320c9c6a481f50a66041c1aa85ed1762012c3f48d391f462ed479981d517fa071c0e4801302f2019c1d086b5131e01340ab815d023a2ebc29489a10ad222d43aa80fb17663e541ac83e7058a1804098405f8af213d2019c00b02922ec42bc876309ea18b43f48061005a14347708ecb0016390c1938d4903ea380c0bd80f506aa17b431685331c321d9c55f8579029213d40e481c70ec61fa40d58bb5175e017c5d889c3001618b4016884f0af2052427a87630fd200540268ee11d96390c2998e19064e35240fa8e0302f61d9c55f898f02ba3ccc28680f506aa17b4092811d175e25ac29486290392071c0ea8f5d042203dc5da8ab50bae2ce440b80e500120bfc78e803100662cfc7de8071063a02fc5b4405f9766017c058406183aa213c4e1806080bf0f9c02f4131976a0d647d180711f7a3c740a540fb909e2ce455a88170dc2103c3a182bd092503de07b800b064e2ec44cc87108027270c00980890fc2053207bc00b0af6052427a8ee1005a1434765800b1c8614cc701857b02920d0470c80fb06aa17b45da80f717660f9c5d78f5d1762071c0e481ab064e08441df80711a9223e47de81f502f607c455f80b111e6005411640b183aa2ed45d983e71eba213c5d889c300121484288822d0d6a1af45618adb050202c43cc40f78016)))) (q (q (ReplayFast.packedGroup 6 0x2e428240158d9e2b6c0e08b1904161fa42f08a971386280c3f882ad0c7627d40848829176a04443da879f125e152c091818d0ea5004e5d8884f000e1b3c0e28adb02aa054c0fd8713002a004c0c488a70262007a013cadb01c61f3a00ccbb116a6060c12b401580162b6c42780070d9e1f543a781c5002606242a58bb5029a0294090401395b61ff44fc81aa801b2ec4427800b000e1b3c0e28adb042209044dc8b81175e23bc0068bb1175e23bc0038b811372213c00586cf15b607ec15f80c7094e095a006cb19018e014417e8127093a20a44218374800f071477082111c86061c70c8533020a01a400986d30cfa06b400a8209040a01840e381c904ca04ec00c851b0a220bfc5d88f33175e3c7408e8529070604943aa80070422004c36981c5176204744278042800f2ecc7ca82c5000e00c400586d304220e341bd80670e5a032405e40079eba23840038bb1001a18a2003cecb0a1a213c16e8a8b1e7a20ac0a3861b093e06043968607000e178c2098027098e1fbc3ce400d842208141d68807006a00341cb8093009d010e5d78b390286179419683048033213c72181870a66386408281c500261b4c030826502760844102867d002a06b436586d100d23b845d88f33023a2ebc78e852905c60e0c092875500322ebc10880130da607145d8811d109e179459c8053060900665d98f95058a00640e2800b002619f40e481c704221b4c10481610d72019c067834280333b2c28682dd15163cf416780431762050c5d78adb003205c40c283e7069d010e7ae800910560fb40a34013838a2b6c108801306720cdc5d880ff023a213c00f81c500263ccc5d78bb10a52002c0c38339066e03fc0308f1d067611ac24185f9038e146c108811d00b6020c0d287550fd2010c7ae88e11c8614cc70c810504ca04ec1a38f95058a213c5d98069014a184c0b78bb51f460d64300865301da08ec07481750c361cb42f1807080872ebc427800b02860bf45d9803115b608444d0804d00320e341bd8141008604040fc8156810700c43f48baf038a002c10883ad100e00d40808093109e01c656d86f5175e2ec43a7877f05fa1bcc0f681d9039e20340b380f916b2297202dc1ef175e2ec42f28b39051a213c029c1430659013e2a780d70cca0e42026cadb108a1784041825d137e10c43288667086e04243d389930751012e5d789a10502012a009c1c515b62ec4038884f1762002c0a1850d00b63d747998069030e14cc70c81051c8607147708baf1e3a14a43f0804d03aa071c0e482810d72002470182fd1d9623d447881e106aa1d9c2f68abf068e06943aa88e105a2042c5d98f95021e004c4158f3d15160b7414486b4809b1f845d88baf0a523c7402d8f5d1e66213c03481870a6638640828e43038a2b6c10883eb040e0624292807708aa014c034852508aa084410384f507d61f845d88baf109e002c02d8f5d1e662b6c2718abb102e013402782e30bbe065c0d480e101b5013e5d78bb10bca1f8402d884f00161584004815b032d01360c38e190a66002c6e38d3903221d9c56d8a791f462ebc40b84550a5201a40828e430422352435b85e11386065c39980890cea0ecc274804f017a25d40b58e031bb60132029cbb31f2a086c70181e10ece2afc164813b068e17ec02980ef04460e3c06f805b0a06036a06fc1a50eaa238409c80f3047603a40ba86530e923e8a029cbb1175e14a47998f1d1c86061c70c8533001607843b38abf020a0b2409d83470a1a01a456d8ee1042235242f08053138608fc0cb879b176a3e8c0c987510c260d6455280df1d9605ea087cbaf15b6055430d849f030224ac1ca879907661cbc309834f02c9042e5d78adb102e2ce4446883f0bbe232418786f50de61cbc0d4816716b22d244d683328173140c067834280b72ec402d88ef175d016e5d881c515b601c43f0800b030e2ec442789b9018e071456d805b0fc2002c0c38bb1109e26e406381c515b6075424584df09ea20040a9810b09be2ec44dc8adb0002291443280b8821707945d781850ad6268435188650fee2914194880b14f6164202dc05b021605041a7856a82172ec402d89b9026204d2038c4010b0d01a6034818704221b4c102871900e101a60058adb038a08440da884f02161e5c0c387190fc21b9c034818317621d3c39781ed1046043c004808a821707140aa810b030e084410281b50e322b6c5d8811d16a624ac3978798836b14842d44187838a070405b86890cfa200442781cb038a0704427800b15fe061c33e80b715b6060c3cb81b483972ec417f8adb0fe22ed42a58188836b17845d889c30ca2187c21b81b480e31b2c368884f176201c40a1833f00b607b426388230dba0c7c182824f100a16ba0e2cbaf0d062ec206fc0df0685064e2f0888306a6064c3284197909e2b6c21884c681a7070406940ad95b60c0c17d80ad152d02c61078a2e812701441d689cb072e0cec2a7896a80cf2b6c4228196809b3c7455f82c902760d1c1c1875511c20b4454a828b012602c4033804c8377070418641b78ad6007a05cc131091615aa04fcb530e3218a404f4049975e1c4c56e86af16b620c40608517017204c402487730ef20d5c3a085ab136a27044a48a5f14ba12441bb41ad83aa1ec427a41ab975e06f4593856b061e14dc3bf85d90bbe0a8419681e91162) (q (ReplayFast.packedGroup 6 0x4c00a81bb080210e43c286930225005e42584e3001a0b8c42e8022802b2ecc40b8ab513c20cac00d81128023212c060844f0c422942007cbb1175e000426040098faa00067218013000a08440058bb11e6600245d78529002a086c00e8e190a66041400781c70392100c70181e103e22afc164800106760cdc17f85110a363c7407f84770fca00c4396811d040a35242f1816f047e2ed47d186b502960d6400b834700222ec4314837b134226f40808665027e2d72008cf5d00220eb40068ecb1f2a0ba40a74011976a0e5c17c83010896017405e4001803a002c009800f1c0607840f885331c3204147218abf05920014201801517622ebc29480091e6600840058bb1175e00440098005001e100c00f8bb1175e0074031801503921f941f984f1000226844778bb509722064279895f02e621640ea87e10c5226f4140804b01ba17540668ab1156e19bc1e6896d0f4d00867ae86b9141a3c740108ecb1a923e540f5816f047e0d1c5da8fa30d6a17ec0a58359025d007e5d88baf11de001400a8013001e00740058e0303c207c42998e19020a390c55f82c90a52002479982111a9205bc3f08629137a08fc5da8fa3050200b435a814b07ce0d642dc80171e3a11541a381850ad61754332867b06863b2c1b0801e801f007400a8baf00123ccc5d88e430026001410883eb1002081c2d4898700ee3c74017800b17622ebc0088013042216a40048bb5083a2ebc00e8015130e003c0168859176223bc33e88a7040e03543b4856900d6020435886a30d5220cc17e800300662ed44d0807d0b220fe419181b10d4214d2019c5f9000207a43d382e0805f3d741c38033141a1e040b7807d044600141d18077114e004c10d8bb507ce150c0df853b054a00bc22386b10ed100ce0058dc70a66386408283ad1d960d541d18013043614a46a4816f047e05dc5da8fa303e20d642a18abf1c06058c0f58751068e25d4174875502f220ac79e812905162a546db8b64805f12ac13b82d709fa026c0d9401f8a66002c11f875112ea3b2c4d088ef1e3a14a46e3801f03423e54162860101e608ec07481750ca60b3c79e812905162a546db8b64805b26845d888ef114e021431487690ad226f404086a30d520bf40f485d508de1b8c4058665112a009e33d8342803b004c00a8bb1175e0024108800b038219f410385a9130e1fa42a58bb510621d5c4e1884f084e0074352861f061d00565d78bb1002600141088bb3167200540e381c90806205c013833b066e0bfc07f87e500621cb408e8205167e02ec2f1801f001a18a44b083970052153c332402797622ecc55a8baf102e004c002801508062ce400580210fca0f1c427806311561e1c2ad816d048623ac21f80ab0d2a01d41ba40218026001420184e30fc218a4140801f00de0e1c35c8393001a153c47a82e30e120a6200fcab5102e2ce410888ef13422164308800d0771005600a8baf1762002400982110b522ecc59c801302de18a45da801f0d2a1dd435184390e4d007e002867d001e007c1c383ad1766023c0378ab5102e138c59c8013001a23d4636898d08661b8402381ed08021ea429187370e7e0bb200fcbb3156a205c59c8211001623bc4d088590c7a2a7c1918101035e10fc08682430d2a1a8c054828f0ac500565d78bb3167200245d88013000a08440e08689016e19f440085a9102e2ad400a806f070e04b40478019176a25e4053844510ba1a4c171811280332ecc55a8817167206ec20084390c62011c3498a98802b2ecc55a8b3911de068c240863d176a0c8c0dd82970802028a004cbb1013e004c10881b51762002c0048bb1000a18940098211036a002c0e08689016e081c35987e904562ebc59381950006175400f8015070e00645a7809102b1007e0028bb3156a278440b81490036044c1c340098e322d4c0988baf003e2ecc01080090802147c1f3867d001e291a004c7190c4a004c10881b5109e00243f0402196f21aec4fc89fb00bd007e0028625010e0e1c00640198746086c0e08bb50a960f9c01b84230a7604ac225809504f2046a00ac1c10cfa18945bc89bd14c227cc3248645176a093c2a5811707ce1544572812b012a13bc019811a80272ec43418bae801b138c089400793f21b3c41082e1033900160038bb1001a212c42781c5000a2ec400380eb00161f545d7833b0d9e2b6c2f083bb036e270c00f879b02ba2d2459b802d005d00360e28005066e0ce407f8baf1762002c00386cf15b6084400a88670bc22a5c354832e800b002c00386cf15b6259c7998bb1109e002c00386cf038a2b6c7708211001a3d745d78f1d0a52004c00a8e190a661c4c3ea81050e9e00d4765850d00922ed47d1804317663e541ac80190016001c3678bb1001a08440e2884f175e004c00a87130faa2b6c3a7803500862ecc0248bb501160bf401380ef000a2ebc5d8806d05420ecc0b44005800a071c0e4810e800b07140058adb000e1b3c108884f175e00543ea8049176a022c3a782fd004e1c4c2828065094e10742918231026211542a1879903da0f8c1b1800515d2204401f8b3b086500660108baf17620a841b180188043380c0f087670bce17b41a385fb0c0203cc11d80e902ea194c4708755034a0084144875080872ebc2f28b39065a042a01ac00b109e001c5d88211038a003400980270d72) (ReplayFast.packedGroup 6 0x2ebc17e8217101a229c22a818d09e2011401d8144801f004c0018baf00022ec4260801110960cec0028bb31672003400780fb138a001a007c2110026000c19d8bb100160004008884b175e2ecc59c8ab5102e158400682ad001e0e2c271898d002a0f6c08f8337067203fc00486cf008e26b400b803f0062226c27882ff0c6221043a6401781422ebc40b8ab516722cfc05d8ae7005225c4385834910e100565d782fd03da203405d819f026e00f439a40118026000c19b833901fe2ebc5d8833b0012002c00086cf000a08440e0820b055a004456980250032005400d82ff002e07045d7833905fe0fcc02c81df05c9005e0fb801705960d4200bc00b000200240098003175e00441088bb100320bf401282ad06760ddc40683b3064604dc3e482ff03ee005a00dc2b515a607bc05f872c802b2ebc5d985610d150046108801300060cdc19c80ff0382082c11580b1175e2ec4004800b00021b3c0028bb50a96130400a821b07ce13bc08d83c100621cb422885e309421ac437886fb15ca135c17c855b00221c0c0694015976a004c0018baf0382152c0c6800117620ab40028bb3156a205c00a87850d0a100420784a90a1100565d9801300062ebc19b8211067200045d884c1176a07042a5818d055a03fc19d8005001e295408f869303861e0401080050026000c5d7833704220ce40008bb109822ed407f8a55023e070c3c083c10046004c0018bb117662ebc40b8ab5176a07042a5818d00020cdc1088339055a03fc19d86cf000a2dec00a851d13c2066423189530036047c57781ef006201140af83d10076119c41740238382082c11580b100121b3c2a78023176a152c26683f7092e14ac1f18073095204cc17f82f90e59008e0098003175e2ecc40b8bb50382152c0c6800117620cdc1088339056e0ab407f833b0012295408f86930386263417f84ad03de00c439687bf07a202ec2f189410cc50086089839680231c2c330400f975e205c36789e513c6103c4c6892f022a27a40d340078026000c5d78817156a00045d882ad06760024108803d020202ec35f82fd10e6001c3df86471151001e2ea80270dd5000e5d8800302de2ebc00880030002002c56986cf000e10bc16582e2800f004c5d7800300020ffc0038acd000a003c1c3854b001600240e08717002223d4636802108020fd41f685850f7e008c598802b0b0a2db400c8ad30d9e153c1e3803303da0314413898d165100ae1c988530f0200ac114807b013202d417a80e680572b4c54e8ab10b0a2db400c86cf005e2cc4015861f00660fa44db807f0dbd008e00080030026001c0108005001e0e1c56983f500121b3c01683930f02008c114807b013202d407386af00a9008e007800b00262ebc0018001000e0084016839310a62b4c1f684010b0a1efc00480190d9e008c017403380562b4c367861f07120d7c14383e90d56074c37c402f83da209c594402d8002002c0018013000e00841f68005001e10042c287bf15a62ebc1ff8acd0a02002400c854b03821c5c0088c6d00de1b3c2a783c7005a002c002800300021b3c1e38ad3014a015a016c1ed01ca20440f7838908660ca419185fc8043004c002800f070e07040108393055e00b411486ad00f6026405a82f501cd00b6000800300162b4c00780210726214c5d783ff000e004c566854b001200640e08717004a1b3c01181ed104e03f44978b2880472ebc001800107fe001c566861f011900865d7800300020ffc00381510016004c5668545000a003c1c383b1074615242a580090032070438b801111ea009456986cf0a9e0f1c608802102aa06e40834021804207b441380fd125e26345944021804a2b4c36780a50c26187c1c480f70e3e11d43df87a101660d7a008c003000a003c0378baf0012002c00086cf0022001c0018baf000a003c012800100162b4c03780090d9e004c0e08019004210bc165819c804300ac38b8baf07fe0ddc17e80af0582115459b8b310a9e30dc4db804111ba0e4c4298a9d1562025a00cc0250d9e0ab42ea82f10122036400bc98d0229001e0018005001e0e1c1d6806f175e00045d989d906ba2ce40538ab5102e023c08982e310ba011a001cbb1176a005c0098baf000623d463688f107ce002400580010032212c002800f070e0eb4389806f0d9e084431480070c521b3c2a783c707120b8c3548756800f0e4c42984030206129c22a81310ed21a3435482e3022a24bc2ed803f0b8a07b44088673086600e4191834d01862db45bb8b1d01e1000e002800f00de002c000801910962ed4009801707ce001c0048baf0e2600741c984030a4a11541bb80030142261c0cd81e700b21e0400f807d07f20bbc1798446803f1b3c56d80d10d6d0076367854f078e18a44f580ad0e4a229c07a4007800a003c00c800110962ebc0378b7b0d760a844fc89fb003a0e4c4298006803b153c1e38629031d006600580010d9e062c002800f176a004c00b83e70382152c2ff806f0012002c00086cf01a6000c2ea8019072613bc04a83f904ea128457289e6803300140058013002e2ed400083e70a961b3c0564017976200140078387075a2ebc5d98ab5176a01bc000808f002e2ecc002800f070e0eb40478baf167201bc00981c1003a06f44788c6d09f60064065843903de078a00ecbaf17662ce4002800f070e))) (q (ReplayFast.packedGroup 3 0xcec0048005001a0ecc1b98377044a30cc40586c713a2066c4b781ef161100365da80070012000400887130026000c5d8800b1096003c1f38005175e130419c833b001a005400e8bb0802b0e5c2018781031a079c02c400d8026000c5d880010022212c5d782fd0c520ab4389833b001208444068377064604dc4d687c905fe07dc02c898d0d62145c3b483cb0ee62d64248825b0279001e009800f07ce000c5d7800117621304008884b066e0ce407f833b0012001410883ad007a0a744e28101072e0054009800317620004008884b067600345d78b39000a03ec00340158a9e00542ea802700f100565d886290e26) (q (ReplayFast.packedGroup 2 0x2ec4004800b0d9e001410882ad001e001c00b87e5078e0bfc0fb805902322634358800d002a14643a6855b0e160364297817c802f00240008bb10016003404e80a1003d005636788530f02016408c86b10a321d3438580d902fe1cd2006cbb50026003c1f38003175e00045d884c1002218a415687131096) (ReplayFast.packedGroup 1 0x5d58ba7176200042bc8683175d00065d8801102de2ed4000801300060cdc19c80ff175e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8000000a000008090009000000000000000085000000810200004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000000a000008090009000000000000000085000000810200004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8000000a000008090009000000000000000085000000810200004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 45, 52, 59, 84, 86, 91, 156, 159, 172, 175, 183, 205, 207, 235] 0x8000000a000008090009000000000000000085000000810200004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
