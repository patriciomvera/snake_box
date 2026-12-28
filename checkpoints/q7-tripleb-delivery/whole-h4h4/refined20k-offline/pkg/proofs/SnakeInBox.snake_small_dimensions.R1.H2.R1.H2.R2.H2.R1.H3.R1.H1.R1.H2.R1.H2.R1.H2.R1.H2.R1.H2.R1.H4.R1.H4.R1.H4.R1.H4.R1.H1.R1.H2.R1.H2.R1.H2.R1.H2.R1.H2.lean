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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20b4629882e86d71d6c625875886d3232c19343678a8630642a24365931631a44c4435d91720cda1abc9c114a6287a1a8c9c903210d364a38ad4867f0c14168433794661cc43ad43338a7e151c043856903250c461c78310866306fc43087b90f690cbe5a78b32865b1f3c416432b82c60c92194c1bf0f721fac3da432784220b42192c47508e2064a191c7e1061d0c865a48af917090c7e0048b1516c22e2a18ecba516862d6c18c431b931a31944c8431996722e9218bcba518b62cea18ac99d132e06ca189cb6717490c461c3818e861f1f3c3da4307906e314441842fb825604b40c942f9981a2202177c41b0832063a175c3e707da064a173c1bd173a021404481930062014409342e5a086414a107c20f1d390b8e1078e9a858b083c74c42c3841e3a5a15dc20f1d29078e0f18db08573078c6d742b383c636b2158c1e31b550abe0f18da883cf079c6d142ab83ce3682152c1e71b3d0a8e0f38d9c8543079c6cd41e983d2361214dc1e91b050a660f48d80852f07a46bf429583d235f2149c00b1ae90a4610f8d1e851f087c68e428d843e346a145c21f1a310a2609a8cfc8417082c676426f841633aa106c20d19bd08a61068cdc83d7333c11481eb198109b61148cbc84cb2e5c4894263942e31bc50d426196ce2494551425b973a02c4278811c849727045298a14847f20dc621883484771cf44564239883e063a117c1211739089e7588eb3124d083e74880011d2500b65ce811d005a048a025cb9f0776012c1e1420996122ab2101c41308e20d4c23441ef99ea33dc04c41e99af206fc6bd41e79b2e1f546cc41e59b0e2fd46c441a79b66069c6da41e39b4a07146d341199aca358c5f68d38822b353408a8d4e8017002c6af8d4d1a9e04ec00581fd043e357c08c8d0f1a3e34c4005821f026a357c08c8d611a8a351c69c8d2d1a3a08bc686413b9a462fa469241199a9e35346828bdd1a0d002e11c8119043e34840fe8d13041e340c1058cf3027607940f381e903de078c0059051209e320a005c00b1921078e0f18c9e83df080c65441e983de32da0f3c1e9198d07960f28cd6827708246724119843e07f409a820b041a34d469b8d231a4a347c6878d111a0a341c67f8ced19be04640f581e7197e330465d8caf027632b208ccccf1992332c08c82268473087c0fe81351a92352c69c822d1a62347c688822f99fa33d45ea8cf6845b34e46918be51a4908a61148cab037632b2114c1e7195d089e3ba8b9c843f34540e18d1683fb04d41078d00826b087c11381fd03d6079c6688cd3199632fc6608cbb195e04d46564227841a338210fc20b19dd083e107820d0412338a107c20b19e1083666c800319b5082e67381bd19d108260f281fd19a907960f481e5198907a60f781e9196907be10181ef194d080e1018209209e413464042098016323a101c1e3193907f60f281eb198507960f481e5196507a60f781e9194907be0f781fd209a412c63f41fd801632320f7c1e3193507ae0f281e7196107960f481e5194507a60f481eb2096412463e41eb8016322a0f4c1e31931079e0f28ca103ce07a4823904518f107a60058c8683cf078c64a41e583ca079c824904718f5079e0058c8883cb325c0f1cb991925002e5ca8c848013002461d800a83c3002461c800a83bf002461b800a83bb002461a800a83b30024617800a800f0024609800a800b00145e08006838b00145df8006838700145de8006800700145dd8006800300045dc8002837f00045db8002837b00045da8002837700045d9800283672e6c5cb8bac83272e645ca8baa83232e5c5cd8ba8831f2e545cc8ba6831b2e0c005418b964a002a0c4cb230015061e53b800a830b24ec0034183926a001a0c0c931000d05fe497800682fb23c4001417b91d6002a0bcc7dd000d05be3ed800682af1f5c00341538f66000a0a8c7b10005053e38a8006829b1c44003414b8e1e001a0a4c6e50005051e3718002828b1b6c00341438d2e000a09dc691000504d634780028267001c3458004825f001c34480048237001c3438004822f001c34280048223001c3418004821f000c3408000821b000c33f80008207000c33e800081ff000c33d800081fb000c33c800081f7000c33b800081f318c400440f78c06002207ac5fd001103ce280800881e30de400240dd86ee001206bc3750009031e1b88004818b0dbc00240c386da0012060c36b000902fe1b48004817b0ccc00040bb8662000205cc32f000102de1968000816b0ca400040a3864e000204fc323000102761908000813706440024091831e0012045c18d0009021e0c58004810706240024081830e001203fc185000901f60c1800480f70604002407982fe001203bc14f000101d60a5800080e7031c002407181860012037c0c1000901b605f800480d702f4002406981720012033c0b500090196041800080c701fc000405980f60012028c0790009013603b8004809701d4002404180e60012019c071000900c60378004805f01b4002402d80d60012015c069000900a60188000804f00b40004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x78432b431f94b20c7a2dbc001066916d60df81548b5f06f404243bb87762e7a01ac1bb00690ee61dc8b9e86f700141bd45ad837e1ed22ccc3c3173d0f061e08b9e877b0ef45cf459792ea2e7a2cac1e11709164e59c8ba48b232cc45d2458f96762e922c6cb37174916265998ba4823f047c5ce411d823a2e722c3c787173916160de86ea8b071e2c5ce45598f022e7214cc78917390a363c28b9c841b002433040d38532034c6b681191ac635946b78797173a353c6a98d3d041a348c0748d248277348c3a08d2481a715641468d4f1a9a04ec1468d4d0ab2034c1068d3f1a4e0a2c27d81ef04de08a428e826d19722f1c65d413b9a7234f409d820c81a7348c0698d248b0308442bfc2ff05a515de516873104c50e561ca839d031d15c65d28b6910ca12c2072c0e501c2063a2b6ca1518d6286a2b3cb9d0616016c08e45659bca210c6f345638a26063a2b0c0090c7e1982091c1231739157e585855d95b231b4568451d8a3a3332146c28d1aad0ece1d990168ab70ecc80a4559851a35620f7c1ef19f113ee27d8d088aaf2e7c021805907790e361c4838d16262b422aac977173d154e075821b0a75153e56f8ae5073515367f98b0d1fe9152e0b2809b049d14ee0de841b09e514e671b88951c7114de3628b05105903165cf83bb018a0ef229ac851040e06cc00281928a6339dc1818e748a5b39147238e371c7238ac6078e228a573c1c4cf8f08877f0efc5cf4529973e0f0c5e283be8a4f0c94292c4110976111a291cb4916862ec2290cb53069214fa149cb1308fe2b42147c3490c2a14fa144c1a505b20b3a117c5dd0336169a116c7eb0fe2064210fc2df059107f63e9882c83d3069416441e78ffe20040c841e583761a720f1c7fb0fea064209acb9d045e2f6c093411588e611bc5d74113943231cc50a400b83ca14840f181e7041636540f4828f0512002c09a81fd043e35d46b18d771a4608b40898d251aca1d1c67b411399fa344408a8d251a4635946b18d051a0e044c3b38b9c822b347c6868d1d1a66351408a8d5a85130a24696829302323502147c29302320a3c6a28d5d001635da290c1a71b7d07966e88dcf0a4207946e045218416364415582b90537069c6de420b853614841468d5d04160a3c6a345219ae60a346ab8d4d1a9e35c46b28bef1ac50a361058d431a8208b4106c1eb1a51082e0f582891a5d07ae14685210a46082c106851d03d5148e0f78cfa8a4313ec685451d99921b24665451b9d06001c74245199d7e001476045099d9a259476745078a0e2e747c784f71f19141e7c68a671f1d14167f484531fd5140e81981e120690a4681d800920790a3e1448d33052213ec0fe8d0e85130a3c28181ef0511140e27d8d0c8a030d440c8895714290cce285833289ff2e941cc84fd86a22cc227dcd050166341a27ccf011e2a3c5c7838f091df630a477844f3811e0212277c413067a111a276cba516722cec4e4839889d706cc0e1819289bf0d6c1ca833489bb2b646388ad289b72ba456b44d98e421a8434e44d7937a1bcc37544d58faa02cc445827089971c7c390819089932c4c19684c912421312264c47f131113161968190828b20c40ab81450365055e41681571061130e5cf85cb0095103e5cf8043081e0ef222fc62508be130622e84b98152064a22fc17108bd12de10381c889632e945988c75167108e620e8238893f2b4c62c8ada89372e7439e88db0f01125e5d28b671661030623080c108cd12560d285b90399124e5ce8785029a12463c881b2891f084c10a818e891b2e7c1e1804b0a8e14fc06e80870325122e05f8192891316ac2da8bae890f2f5c127448585020584128448382ee09c2240c215010911fe4ac895f032111f62d985110a7d11ee2b4856b032511e606a80d9031d05365ce8785029a1e0223bc2c905a63044456445f850209e222ec27104ee01f422dc283032511663d187a51761115e55a8ab1155e2acc0d9879d0f3e2ec222acfcd156e3f3a229c5c715e22e7a227ca4d14b22ec2225c7a90f562ec2224c6f30eb50d464e58350887325340c8443787aa2ab2218c9c9086110d680c8627203510c64a68a16885b1c9451044298e56272c50b43df91b60f7a212c615087d108e1b98b3087f729741fd44219bd63802143ce37050e38e2206c7930f2a0f52204ca5b144104960928b9c880b249458c836487372d7c1cd43db94660f6a1ffcaa718ca2aaa1fec7e90f761ed21fdc8e7171507767fe81dd1ffd0f7651983dc87f3302c16443f79eb211dc7ad436991720bf41b443f5824e2e72090cb9d17b204821f9cf2b1e810fc63f38b13128e2b520eccf9903b23e6a1f2cb1315b90f6680e83d887c72e74182812087c3248455443df91721c8c3f783ad11590f764a2837087b71cc44a28a1883bf077c81343d983be40921ebcab1155e2ec2198c7e10f9e0cc21eacb6116b62ec21e9c2cb18120b1a1e7c71f0dd50f2e42d87b4878f110c60c8444876b20f44208bb08767404430b901287632e7c4ba8c6912e5077e81081df20450e9e1d38b9c875f190c519894506e10eb6436886b03210eae4a88a1886e7271c1b943a9973e266c5798976874f1e04625878287372d945d8439990d2219c0c8439191721c8c3ad43798e561d6a1bbc94506ad0dd63f38adc86e727140c843718e4a0dbe52d8a1886db)) (q (ReplayFast.packedGroup 6 0x20ec3e4882e8307060c55146a78122064a343c2fd0d0d183e41d81b28b830e2c1c28694845317040f5c60f0b7504660f5811904510f1e0498475078d07e66f281f91bcd00fe0c98621007e1992352c7c9155605e441a469d973a02c408e469b9c1e385a34cc92708d5002658780088d2f24042de46958442088c0c7421b8432086c0c74693931a318c4c743f195de0fc2348ce9f069e3a82347c6c517391a362d681908d1706443db85ac8d133d447b3468783620b1a342c2ff17391a0e36284048d031bc42c2467f858e2ffc166467d8d561e443b0422f8b6608ba33dc5cd0b4d087e3fe821e8cf322e43334677973a039c33ac2ff023919ce3c786f50ebd19c645a8657115919be5138a3707ad19b60c8865f03c919ae5708ada8cd322d4333c7e3115919960e68bf303a5198e1a38471088d198635181e482db0a040b6863a8cbf1fdc3f981908cbb06840c7465b816602c42ac40d189d20344259465985fa0b4a0a2c989131a06040a246578fda1fa40c846558a1e14340c746538ff22c4c568465183660c5448d89928c9f240c2de464d8c4e1642325cab3156a06ca324c3490a7e151c04385268c8f07d402185c68c8b2f5c222463b84f22f7c13d46178c2e162231bc7ef15d22b722b1c5110ac50aae0b385c506920a3c618853c84cb2e7c1a58afb04ca0aac57f4635867a16da319c16303a118c65cf803d0c3518be1a085b68c5b07c40fa83248c5705cc2da46298b8a059c0e48bfd039518860f881f50325187e07384e90965186e5cf83490b8a0eea309c7ef15de13722f5c2fd05be065c16945e9808607d40e741b5807606d401a45e7873e0e840c7453592c62852190c4d1146a2e7a0f0ca3103c2231419045319f623f02161cfa71f0a0b0a28ecf5f1ee1146e79a8f488a333c347914227844e3bda284cee11ded141628d85088a0738f472844fb9c26389a27bce131c590a861508e00857737146ee40d581aa375a157cdc51bad0a8e13785311e1d09be11385191df1089e113826f05460aec7534227844e3b8a137c2af04de17ac73442af855e17a472942af855e179c71f42af855e147471442af855e141470a42af8542140c70142a1834e0abc6f641a781aa0a846ec40d5852a069c6e34085837a0354046822301090ff642481ff0a690f2e3f981bf0f9e1ef41e543cf938e1bc40de88630e0a0f3a1d9c1bf10d60ff2155ca6d122907ae0f582aa845307ac6a9822909f635aa14ac1eb052a13dc6aa41dd83ba0eca2f6c5ed076518467e58fda8c1b3f247ec46099f5a3ef2303cf571ed518167aa8f6a8c073cb47a046019e063c622ffcf051e3117f67828f1a8bf70acc776420f9cba083a2fcce351c9117de7198e488beb38d472545f39c16387a2f8ce0d1c41002e0058df88573002c6fb42ab9aa60a520f5c2ab03d634aa155cd271a7d0a468158290853740ac81740d381a63782136c0d31bbd002e069800b1bc5082e1368dc881a717c414d82b90556034c1058d928be309b46e645ef84da372a148d02d0521077e80f81de876740341d9455ba012156a0eecfe703b917b67f281dc89173f8c24545079fc2122a171cf8b05c50b167c482c483b33e1c0ec85071f2507660ec8f9e8a633bd428cc2271dbd0ace75682b285633aac15842a59d520a92284cea50545089e15d85090a323a8c1138eb48a33146476145098a123b42107ce71041d0a5e7368296851739ac145451b9cce09ba15dc5eb0576146c73285311cf1146e28d8e868bd7393c2f4ce3b0bcf389428ece110a0b37fc281cde9055f3754150c1a71b850a566b48228834f13ec0d382af0542362c6b38294834f069c6db44fb9aa213de6938d3a83df32ec0f742e5997207ba148c2e50522140c81c429185224102172c2e509ee140c81b44f7852240fa0eec1dd1ff614147f841dd83ba4012245c48b1ff214147f7448b83ba400a171c2e30a0e3e5a171c1d91f450b1616285071f290b160ec8fa085870b0c2838f90858707647ce42b385660b0c1138ebc8587146476542b38a123b62158c2b10566089c75d42b38a323b22158c5091dad0a9615282b1044e3ae2158c5191d8d0a962848ed485470a8c15282271d6d0a9628c8ec485471424769420f841e0a8c2988e808547146c747429785c60a5c2988e7e852f146c746428b858a0a2c2988e7c8517146c745426f858609bc2988e7a84df146c744426d84da0acc0698d8f054909b60d38dba845308a415882a3052e3632114c1a71b7107be14584fb03de09bc114826d0a3912063de88610b590f0e53384f717390cd60008b9f0786012c2458334865702e404f80bb088e0cac29f41ad837a02ac2404155837e06b40b981548bcb0b640b3824e8bc700044ab892111f117865a68b530692151a26fc00109bd14860df850f02ba055226bcb4d0a41121e0de84d6890b0a040b08487090913660dd84d8896f010c25b4459837a02bc0424457837a1202224caaf1562116422b4175837e06ac0ba8154801300245c543fb8e5211221b0c00907f508261af83610411177e16d83268ba72e945a68b32861f06fc1874323837e0c8a279c0df037a02b420a821b09e5049e5ce804d005e049a2e8c46b17b611922e5ca17189e287a2e3c1cd17e2073a2dfc8e700122c7c5328b8a8243048409240c983860322003c00711dd16f600088f88b77) (ReplayFast.packedGroup 6 0x258c41e434b821e11fc2f7834b0b791eae1ca818f0ac6205a38dc7230e351e96076878c8ecf18643d5469792861a5a10fc7f9043d115e20a80af011e115a0dac38f03691436286835f0c5d1b4e4aa86d28653043c194419980b6066228ac3870a2a1d9a327c6bf0fc1137e4e4864e899b15f43d244598a22104c1a084de883f088c075841f08b108a6266822885770b9415d488f945a1c9450d488b8faa1f4c17f827a9113258c4b08190910f2d9c2c74125973a04945f3811e8b1b2d3c2c640f581ea2eba442c85f0b11220e32f88ac910316dc0c7487f8e62235c43286788b933de416241579616055a02fc05f006916ee2e485ba90af1b0c0a2471381da063a369c6bf0e25060e0c181b28d971acc48f86ca8653040c07e885706510fd606f80e3031d0a865ce8123179604920ccc0cd03321b4a0d3c1a7054210840fc8dd2849b28b450d4069973a048c5e683f480cf019c034824c8e932c2431b41d99ec61d247ba81d8827304e43cb8b9c90f301bc039824c80d701ac038824c90ef007c00b82ff08b920fe3af8c3d0ec1183e41f860e8dcb256c52d8a148a9b256c412451d9e0e30a478442c38a3a0b0a283c54d1faa077c28386e490e71e7421cc953087121c652d86c5131921be5ce8a5b0ab121a63ff8ad090a7296c5168a20909f251c2298ada9097074c5e481d08e671ccc69281191a9e353437b80cf1a720a52421cb9d05fe048a420c19f0346063a41ecb0b1077078c568483781ae064a415c24900da093a413ca5b17391e36399878c86af092c626835683eb07d40ea4825943e313450a445b8502116a410c7c9163220bc62b883288f306e4006838f007611e240ec03b0775206e21881909033192c555481786b6104c317481585fe0a1430e80b104ed1bae4da86ea88f3063c23c803490271b0c3f2c7e510231a840f2480f8786296c016480b94661ab43ae4809936a28b450b4807864228cc2fd47e18fca1362241c62509051f7e06f80ac8fbb0b7c0e6479f8f3e2852102cb9f077e30541de4201840208145d740ad815a16ba065c0cb019a063a3d2c57b03262b143d247ab969e1eaa3edc32114351f663a38fb68faf10c450b895307591f061a181928f7f305422147bd868e1eba3dac11d17c2047a2e8c9270ba11ece2338c1b08c91ec61aa81928f5f111c5e984408f5b0d1c0c9469992461a623d5c4cf012e110a3d4caad18a22a9a3d2c00303651e8e5cf834909191e7e4ae850084f309e45ec82748f3b1cc43c6ca33142d193e4a6864e8a6b285429a878c8f37080410281148f332c2c35c479192c61e364b083ac8d73254435c478b95de2b723c4c02b02691e1e58c826086bb1ab41ae478582d2073a3c1c0b1023d15ae0b1856b0a911e062218447011e0cf40c747458e8a0d42095c12b005a03040c945099de23c44789852b1dba142233dcb690b2104ae5ce812b014e048a2d4c5a90cf51b5e20880db09ca1b5a0ffcde51bce07fc3bfc20703251df6278877b81621182322c413067a191427744918f1e12423bccb9f069216c41dd4081839602040e64777928a1dd65198a188ee72e7c1a185988ed31b14146476788260d7c31a476581e2064a3acc8db0cd11d5e4ad85f28eab16c4147475382ce1d4601e874f8346072a37dcba516d22cc22fdcb9f0772308c1e0443d8bf610f2373c0970df618542fdcc2b087d17ce52d873d142917c60e281b286970d2c5cf45ef869e0ae42de42c39f4a1b9c16141d98dce0762172c2e50bdd14163488504854b1a4415242b18d220ac2137c6910bf5082e172820a81a70b9406941ef85ca1a440f7826e844f07bc1728691044d0a8e0f782e50d220a8c79140d583de0b9406a42a185ca07bc15041a785ca07bc0d3429585ca07bc14a411985ca07bc08c400b801617ca2f6c00b0be115362a685ec83bb15340ee448b8a9a122a283c54d0a0d18267d28608858b1b9c16242e38dce3dfc17147499f4a3ea23a3cfa51f551ca6394872d03211d0e52385948e7705dc2da471f85fe177a38ec7371396285238dc8b70e1101060e5804103a106be0d581af031d1c661a484bb082210fa38bc0eb01da158a38ac2cf17d60b42389c7210ff61982388c1b70372063a149c7fd05251c3e1438e448e1b2b7c5728bb08e170b7c0d281ca8e13236c3fc88ac8d2f248434b4707937626f40c847018d8a2c644c446ff8606238413b46fb812e185421e46f9974a21945b585908def35943cb8d6287d70bfc06782cc87d30fa41f58bae8ddf294c51046eb9452285a112c85f044a0bf416846e58ab60f6437246e983ce2b4215cc94312920642136cae715b5002e17282b9001607e46e9400b84da002a172cd8702d236220f7c6e903de1ac417246e9973e0b9402481ee8dcf3e0c2688f808dcb40c414845d5834a17542d346e38aca3702370c0390b66059c0e5405380a600dc01a463383e218ca36fc73b0d7e079236ec8fb0db7245c2de418383062aaa36cc05b173a296a36bc4bf09651b5639b873b03210ca60c887d106511b4e01c80348da31e44355867d0d9f31143ae46cd8f261e545d846bb973a06cc35d84928d972c4c36281e30289161e5ce878f0dfe161a363c8c30d5a0daa004cb6500111ae657783748d6b06c418283d28d672c4c36289888d1706440f187c50d15134652484d1173d1abe01e80348d53))) (q (q (ReplayFast.packedGroup 6 0x16cc0b3890f0ac61512193c71309ca1ee2149c7ff0b590a365548c67155501460198051077d00c6018802b077d0a2e1a486e684fb1d843af883f00920bb40e5403980721d3a137c6c304150876312877a84171cbc3304203816209ea0fcc74114661e3451080e7104d06361458e411ca9062e02181cd009a00bc08f41778e820c8424e8262813b104c0c7407782ee20ec4e58b1315a21ff4329849f124601dc5ce86d504fa062c108849f02ee20ec4e58077173a296c4918b1315a2194c4958b9f0daa288413e80ed095612945f583210d8a1ff44718453013a0b6430b82cf028e07e20c5c9cb173a296c510818d0d8a2c4c16c826505960c0c25484a310de0a3432d81470c9a16442308927132a062c20641f9860621ba04ecb9d037a0b6416785bb06060c041d3865b028e1c0c326827b08ce030448984750f36116c0c7819302d609d203bcb1311c6370410580d302ee20ec4e58ad10ff61ff43298e4d093e114c21a88eb1e8a3f741a587410e66039c13181f91ede0c845198e09145a2e7c76e85ed1e620fdc03b8863073208747078e231bf60b641438e1b1c5e38142fb870f1c2e083c72c8e2b04de0a5c72087e11caa0a2c7728f0109f217f479486031e7a18147a88f670b920a9404e861505b2039c50a83c301620bfc0b38a8b15021794020845b04060fd4241858f0c4e09ec1938270813b12147d7834902ce18543ec892d008214f47df80671f8a15ec80386111f9e141a03bc0e7142a0f0c07180b105fe06f42298b130c9a09ec03b80b101ce28541e1864d04f602745a68588813b0b6410886170b12164453e809d124e02c417f84d515520d7c1fa888d090502762c28099049210f40ad809d07e901de30b8293016e1a5449380e30caa02dc44f807707e90d2e32982ff16262b443fe8264864f249c3ea8aa885272e7c1a4853f02c605741fa8413016a01bc19a407780ee09c213ec6d50dc909ee13d846082ef043c086865305260d2c5ce893502ee0bfc51984310e82099213dcc2b08c5099616c832682ef127c3298b1311c60434087829306962e7449a81768313214c2c8417785fe114c4e4800101fe043c16c821105a21d0446683f50496098c1e1815b145a28dc02081d1016206240bb862504fa022c22d8325127106260ad8b9f08a6272458989370bc624840c487d500ee2aa453f828e831309c413d862708b6163c556800515120624132493986b2118a3cdc0430f36171a49bc921113d24d61a58b9d0ca60434087829305b224ce17f893184221c52497c15d0a7d01be21f806f088d1a46424882e8a4305dc290428b8d220a2a282c6910a090a5e3488296841f1a4410741ef8d2207ba113c691044d0a8e34882a2925b18540b3853d186214fa44fcb69113d214e62d858e87df2cfc366434b94b627241a5832107dd0d2e52d849f1392214c490834a90a7296c4e488248b7b1c9442943ef8e4a28821a5c6c508a604345898995069616f44b383ee92571c945198a2087df2e7c3628b130d6626541bf83ef0b3124a611084829247040c41d491f882624761a985b6922f2c4c0f18adc86e30c844ad8370922b2c2456d48398ac616c42d3407b88ce11941e18927132501e603d807903a11f1617e82c682df1f142d6816f1071051652d81449227249c1ad870090872e74058884290772c4c41d47b989761044259465985b2196235ec351037e1eaa328c31b0d7a19423c2c7b90f092446208841704c50cbe5d289b5065d243e0b382d90436023c124490d974a27042c8490b808a1c2a34dc723116e22b229cc10f02061b14465452d9c8a14b429c869a9213185412449078d7e1cb242bc95d10ad24164ae86c3131114c67e88fd308aa3ebc298407d85fe09dc03e827092030a041274087810e151a47fc7050ab123f61768303059d23ee038827690ef029443b48f9850a09fc5d7427985b222420b8c28102e209e247bcae116062b7247ac86110c60642479c82b0a96064a3e8c7d10b5923c6342867e91df105c2c845f98bf22e92348ce6305da3982069c69101a623b46ed40d381a637ca476cde51bce30146e948eb9e3e3c7420b472d8e5a1982474c2d901ce06942c04153868e14f20a4c14902a60642472c6190b25145e10985170e7521e660382468e7325445858ae715b907ce39a8739032101ae0fb81f3175d019e0c9845b012a01ac43c80670191238e56d8c5515a1237e5ce84e9005923665cf84bb0692012a0fccdc1057637bc6f881f91ba60aba418c0db05be0b2a1fcc30305fe1a3c41842cb87f20b2a469c2d904360b22466c74106a22852465c1e3105919661088658918b1c8c45648bb96260dd2453c417078630b441248a19616183c3f3883885d7093c415808b05d5227e3e98b0b1545224e0f286611125136607f84d8913b11fc409489b849e2f5c1284899864a22522fcc9b50bf1136611684d8912b11145eb8446912701245cf489185922f9c16745f996960b8a2fac5f90bea38dc71c8e2f181e388a3a3c417082215b2304ca29136a28820a7c75d029e1d6a171cba50b1231742c7417582be05d2152c2e30c110a2e14582a48d23034c6fa46098e8e1822159c7471f710ac6158869105663bba40bc2b11dd51f861588ee8858b3dec162471381d61c4a393c0e90e4e2e723a0c0e90e822e7239fc0e90e7e2e722f7c0ff01f6) (ReplayFast.packedGroup 6 0x9b64a3826c8a5714ac76e49d58b66274616c89d093a726d45d2457b924e2aa21c9c3930af527460b381d08e1716cc0b3870a937b2e7c1c189bc90df235c3fc82a28d1f1a3c43742918b66059c30a854883bf077c14842a3916e0a8a4a0c85f17491a0e5308682927f2494530870091ff236c3f9865f03e623fa49ac6c30e59102639e8408858b3d8c162490f85fa24c23a7cb9d11b6296c3a74831834a20c2346c8171dfd145e32f868c8343068428b41fd8cbe064436188d703f9211e16c884691972d9c49a4237846e072a440c7130cb11e6e5ce879b10dd211e1fa857e908b21144238bb08e433c5449e40ab815616ba2b3c0f10ab70d54231450f83322202150c0b10541101e0728566880323e4203840088f303fc07d88ca8027004c006890e8527216c14942b192921c842ad41758a1e08640ba429b8022003c23c420f841e0ac20efc1df053524f649e8f3c81a7034c4a0491f9be224fa193c37f064d07e64a281f887331cbc1cc407b8f6601ea3d2c1bb06a21e92345c8f50d15241e4da87708f8f2c243e3489d81fa22722fbc5f7173d16ee2dd8b9e91d31fdc483450d8c8623a226cc0fb09b10fe617e83f88417254c10543398672247a0a4c4130a19026e039809a8287050c0a441ad811e06b232cc1970cb1032604a80c8921322f445983d682732e7409c89088243256c568405182b6212a018c03100a20482200c40108b5273e52b8a1a92630b6449848c78e561cbc0c8454d94a61532413c7cf0901160e5ce84910b06124a210c42109ed10b64a88a570859073e0e88bc3039d1d0e16f819f104d161e3fc85868d672bac46387428c23296c359454192a209b20cac54717e615020a0c1950c2104fe09f8140932f265c5ce40ad811a02b23dac7b51739273642082c89387010c1dc49bf9566246c55647b581620c2c3da49bd807a0efa4dcc95b15a10ace1598fc4936f01243ad49b385ae0b4a4d8c2ff04b526be0f189ad92421c024a1c92704f5133656384cc8a3b213400345099286147428449ab973a26a617f8264934f086c1694137826e2eba4d1c411022a11aa14bce59052d20de4ad807680b3016441b42959bde24fa11cc2390529267e1f38772911b086c446499d9e22250a4cbc30b04b5100620088f88e3f033c38f437b87ce0dea139cc0704e526564938aa2932708442f24991882212e619284b8898b078c26243b78b8a0edc0e541ff85b2065c42541519bca379c0ff81c302a11d4e16c875292fb00f40e544b988d6119c1aa84b892f72e7c02183ed077d1a96058807c8c172e9447a832e828305045d745b78162159a1e0c3c1173d15f64ad8076850b084430582850bc915ee1ad85b6878316645e483c083071a940c141b58af615f40c940cd80b603340da497983e6064436081e48f8f1fbc3c542938f6e1f1c149497785f601a2365cb9d0d961b1453088fe92eb036c06787410dca2e724b9c95115b925be5ad858e86db1f541b6496782be16d24acc8891011253e17f80e7058d21461d687088f17251c3c5411b90a2046a4a6c91b1342262a44ec0fb11390bd617a82d5059d0a363e48ac70519161e46b88ac8237046c2c34849817e21224a5c0c108b91566573894715b9046e08d81330ab1161e2c386ba91d7046c35d4851822e04bc2ac484981ae118a410c5b504aa093a29cc8491041054642488510365051e5ce814702a214e228bc15b0a2d1f2e17688b910a5160e62485828ab3192c55683ff12361f2c0d94147973a29843628559028e1b2e23f86ca911b056c2da477192b616f2365c6c514c20534365476f8cba22343af404f907e1d8435881ca806f00dc027443585ae0bcc1674227844e10d2330c025039519460ae870a82af1dbc248877102ad09be4a887fb04dd181618a86508ab71b0433045318d86224a28ccfbf1f8614c21ecc7d507fd03d62ad83d881e70eec1df80f301e9069e4d68a57111d03a630280e9034d10d6475851887e723ac1f9422781d2181411340d581d20352210c6050841002e302800a83bf10d40ef43d9886a0f624a1c8eb1e4d25063028e06927f1814702493d91d63ca249dc5990096037422d49398ff22b9c4a383e4926f079c56e4935924a2ab2027c04f0069232e46d86bf1195248e3e48ab50519244e3988a169213029408f488d89a20eea442c15d0b6905ae0b585b485471cc445641ef8c0a23ac07481ef0a321c3c151485382c2212c045824e9077296c4ad8a18904f01143ec481d974a2d3444247d982ba17140e54445882e26d42224769973a296c3b4409b81e2026c0c9479b8e0617b23bdcb9f12a2127a3a7c14d02890ee65cf85c5077116365d289b50b191cce0b389088e1f3bc428e46e78cbe236c456465d8ebe30fc3b1461182ba18aa302cdfb042e37f2301ce231c5e1c3a2a1c54717ee150a2fbc04307da08122f6c95712ba06422e4c049077516ee267881c8a0f1fe42af450583521972281c04104a3121412844f98a061412042c0af082a021226ac2e1045101fe03f809b0c75128e1a48598893b1cbc4ae881284a3116c0c9809504a1120e48d898e874f11a45ef846a87330e044b28661173d0a2e17f80e70cfd0616267828a82ab038c2b1413b82be055208cc11901d3348c692813b01d22e720bfc17f030a1ea214ac18f015e118208cc29502321bdc6a7434b8c2a)) (q (ReplayFast.packedGroup 6 0xbfc4bb43e592b60f9245dc4530b622b4a35bc6b703c9225e58488ca8fb712ec3ed488796122b42139c27304e121be07f80fb0dd32c24374484796ce12b462d85908e3f2cfc18c40c9815203221f5c3eb18021c7a196c73114b21dda078c6c516320cb2063c0c701e214f231ec63d041920165cf838911b11f2e4938925074d1f165cf83890dc11bf63b1865d0ddb01245cf4631973e0e3c31844e78c9a0d445d2420d89ce083224bc16303e2073a1b9cba506e6125a2c2c6ed0dfa161235fc01d002e105c19287b28b0f21942c3468583221afc33645c9973e0e042e4411d8d921b14342811c8ecb111c19084bb12250b2617688b7059103f607e89fe8e0312143b242138702084a156cc0b05591ace4a388ba8a2f03f428b41398f2e04e234bc211108d0d7e0f3835e81af035c5cf405f8022017a341c8b70f951a0647f8b9c8a670854299467590be1c6a335c0fb12a903065b380c0883b1c8c20e46058fee24d22f3c85510dd16de59d8ba485e31fcc4f641eb85e207aa09dc513027515664dd86968a8b2d24359453b973e12ec31844db812a180a256c8871749108e07f810f174a2d9c21144638c4a118a253c7e709b512861a184711129126e4e5868088c32c04335404f8ebe0bb402743a18b6e2e72150c2a1173905e6584855882872c2449b406b8c4618740354027895e2594013839f07420e245cf8695174a050c0bc86c514b6126c20281bf0a76179a202c8e9140108e619283a682f312bc5ce84ad004e0e841cf869502f20b642bf4179834a009a0a1cba5004e0e245cf839707420e7c25084ad094e12bc4b284050cea1b1452d8701124e24842a2830304721a543438b190d8a296c38089210a8a0c0c17f84610c4e18940bc8a1102862cc20bcc14d0c0a1f24417817907fd118652d8145065a1b540a64239847211840df86d50cb519d601384ad07420e7c34a828b1739151634a867e880b294c3418405173a1b2405886748a6702bc29d438b8a8a14cc0e84027974a009c1c58b9e8b832014419438b8b820dfc1c2838b095a12bc4b28653071a15f43fa87fd13fa0b1c3e28b9d06061c943654027804e2e94216857c800f225c0034a0591ea1a04378876d8eda1972500c3511255009e50084a1173a02c433b8027095a12bc4b2855f0ff61fd43fe89fd00022e940f18a3306a21cac5108a530af928063fc855e91bf2e7405888de91e7059c16c821111e513fe5d28b6909fd23260b385c5051d20fe2d8804a87632bd45a283b090431e3c41f42ad853a0ab441043ef968a0fba1d8c8c90b290a661a4842482972e743c7814b05310d3e1a783b08c1318541a0860893ff1f3c28b8a85155520c63218830934312f425a806a829f25b418a8969029d054e0da8153032521e60b3861510f21cca123c283048d262e285819308f60d1c148491992320d944c589a10b311d9616c85f700cd1a9e42f8b4d0b2514ce02086a681af0d0c3b980d7112910be34a857e885710ac21785468a5f14cc0b1852f0f5e01bc3b243938a16190c1cb8392848f0254123495592aa079c39649fd85fe1a54163497984360a22471c5b90409044e39e8a5b0225110e04a847508851a861e184e50ad901660378059088d170e20b89b51129140639185c30d4214022e1c5c30bda27244bc44a3973e16c4251462b9612256c471448584220b6424241ab842206ac0af862a93f70f0c2748a1893f301f40c949f795ce127a4e1cb9f07da270a368ca330da127d61908a330b3127ce493892508c927c65d2885916d20c62098cb9d0262138c09146b996161ae24f7cb19154527b6435830e91772bbc45d44678786294c23349eb8132025c1ae45c38bda17ca205c32104c5100e4da83470b8510064a8879c85030a0414184010806102c0c9488f936a223a3e0c321064a180c22380950f8127962718bae8f7f1d5c3ff880106a110fe0c883510bc501ce4da857680db01b403941998b6624ba065cb9f087e0eec04c89b6815b032c0cc80ad031d1946037848c8a2f1f3c28b460982ce11f2269c9450c1107ae26981ea835f16cc328405f835e017a301c7bf088101ce03987bf13ad14b670b86031c6214b23bac9510ee9278e3ea87d304e1029e00e8017014e0c9423349e194a6256c492898893af01cc0368440939f1c944e7435f88fe25e210ec35f0439217642e8584893702cc058849a891f158c247490d974a0d442c44881811e16ba33dcba510ca19ea370cb9f09761de2060c627016203022eecba51382125a216ca33138210b22eacba516ce24322e1c41708e21eba244c46707862622174c2e90dc108f62e2823d173d07ae2e181ea847b251c22985b3122908ae11e822b11210fae16d821107d50e4e2d985d48147028c5d289b50aed028e05185130a22190c44040a381460e4c09d86431101107646d8678810f021c29f4393883a0e4a1c8c0990721084e1f484890b31028e5d280a312ca0e5c1c08b9f136a1e72051c213014617745ce80610a260fd44cb4771974a217c19745dd974a26d43b84213974a084c4da857684cf2d3c2c44139973a04e44eb425f84be099c12742138bba16cc4ef413b842604ea247c18f091e04ea462c8b91189277e0d886430b4d27765718adc8e93256c3a449db89ca12ca49bc94715ce24da4ecc1e70ab9275e09e81928033006400b801b007d) (q (ReplayFast.packedGroup 6 0x44408b88ea86f7124409c40a981521afa126c9b504990d7e192834306f50cd657389728583193c1ef416b915e05aa15ec35b0c690ad6313859281172e7452b88db127e1a3c362895d12ae1c1434080f10321020e041808b03a10a9e4238ba4827322dc09c429988a616e456c42538976267c38041ff804200740b0862103fd08ee57288bd146e2d142ca420992b6194a0b2cba510d61752031c3e707da019a025c06300962e9442f86150025012e025816501da158c0318ba510da21ac444811282f7059c020416580c62e94436886b00961cfc444817b0b3e158c0dd80250f4a0d4450b816482f7018c5d2886d10d62224089416586421de20a4c16512010486584812082870d440fc40c189ca264205dc62711c9018e3fc8063173a038c02580df0ac601964ad888680c7256c20e8063173e18540328112805302ec014818e80c70af4153814300960b04153806313d6059c2838c330181050e38d8732818319842b140b98b8a050a032c04b18660b0415e82a712ee27440b3806500c60104129824901161dc4050c3250c0501be45b89cb0de221743b6856c8097012c4b280c1173a039c39f8ba5049602840378b9f01be0b0415380b9009603045ce8ba501be01bc5cf862b0622012c0378b9f0c56308c4b2873f0142217c0df834910260d4430b881d02be14fa05cc1490b8a217c4b281bf0fb2057426b85891396272405c835082930c4403b41138ff22c2c56840b98cbe14c2050c0c1173a039c06f806f173e012c4b282c1057a0d2430a8ba5029202e43158c23062206fc4b3815f0faa0a3c2a48ab70e7e2c6440988cd078615ec05040b982920a9c39f82bd0582012c0378b9f01822e74073896502262e9430a834910a61714464873302ce17942a48041012a072c55b809b03260e942e180c3112a285405c83c307ea259c3ea80a184960ffc31380a082931cfc025806f173e03045ce80e712ca2e9406f81490622092c03b4149857a0b0439d411390122e92060cba500de2e7c02589650e7e12bc52d81130be6286420b8321018205241888063053105263df8886828718cc316832500861992060ca5b009625942578ba50be6272403782c1054e1c745cf80c1037e1c7432b8500818306fc3ec804906bd027e362874e80df012c257804b12ca1e345d289cb139201bc43589ba80df0af40378143082e0b0439f82a7018228cc04f40c18c2a08f43bb81670e66179441589eb13a2010404581930cc60f0c20b8433084e152406183a6813f012c4b2860502860b0439f82bd00962e9413e8b9d019e08f458480df12ca28645268a59078627244e58417054e0d444ec81bf07ea0c4404f8291063a030445b89c91396202c33881e10d5a0ea40bd8bb08183275447f81670c1202440208b4d032603042c941398dea197208fc139023d050e02589650e7e1bac5d2406f80962594519873f00b231dc50c406d86a21e72025c615009501664a8878c80972e942468b9d01ce037c071823b05820af4153895b06ae050c5cf83490b8a148402585210292050c5cf848d173a039c5d285c505822c24153823b0692256c1ab80df01c60af415a873f09a205dc50c842913f624444e481e7110e2b7402c8ba50b8a18bc493889f124e0d245ce80b10316029c1048aa315021f542a3863b00da06d202cc3f508fa06fc49787d90faa0d445408893130a2aa2025c3c1009601bc1a4892f02ba2214425854900f2016406e8417103a23ca037c18f082618bc277806f08a20c9422683351282029c0b184d70b2514860a18b9f091a2e745d285c504760d2406f80e30e7e1d2429f81690a422e7c1a485c50e92057c29f4521831e104c3288177113a0bc41a84149891a2e7416082bd029214841fa4143891a2e745d281f91392272c0f3895b0286221c30483f5037e26ea19ac3350a9605942a4448d891a2e9212fc96702be097a246c7f9091a0f744a382c1057a1664389888702f218222ccc141110a1f5446d88d085632004158448d92b608ec5cf834905820af4153848d0976171446c83bb00921a0c2cc886b06be1854000871302b2149a2ccc2a7057a0b0411d8b9f091a1cfc2cc4683854e0af4160823b091a2e7c39f886d0b331664384448d8e7e1d5c5cf834906e21714025841710761efc5848add0cea185422187c1091a2ba4429461b973e133c022861a8b330d2430a88b90d0617140b380410a4d14a62cc84d10a511d7637e876e8a532e7c1df80490a521d7248eca191436272c44448ff8c2a059c04a89d704a514961a4852486df1044331427d928a0dba027c27d009e2e7a19dc33b123907d602181f491a31b1447f423b974a08ec5ce80e700e508ee5d289b5145a256c204416b91a208ea0acc15902d507964b181e48e77057c39d49f9816602c44f6cb9d11b61cf434749bb83220ae430245f7973e16e41c085f6934f249c1b1889e92fb18641a4843c92ef16e42b1816712f91abe46d830304b506a60d4838f0d5d03665ce873d14b6053202fc105020210f201dc0d90076017a4aac9c1108d182e4b089630c1524ae1ac847108c916be52d894512550286058827a8113022405085ae926f015409a45618712277a27ac4f50ac124d616c89a69227173c2ed8bae814f189c5b480c1014e27e223ec18f0ac622121a0c34108f923fe589882c86cb249c1b248cb973a) (ReplayFast.packedGroup 6 0x1c4430a87311466198435e83ad06a2107437387cf13aa0ba4176873f0d0200743c783fc822f16c438882110ea6264c23e8255126902563fc85b10e621ae434288b9083a16ec4368535111225643b785cb058206145718aed09a212342e4843d013202543b1833302ae10340bf86da81df012c32c40af81421f041c84081815e1054440401780062e944e08b6708b21cc4108804b0df217540b2886d08ae21cc3888b9f161616c41a48017053e02041908889142d02061c1848d08b6117c31d87d5154627a429a4017973e1854108858102922e740318a570fb6128a001c39709ca190c5d285b303c2045c0d283930006012c208862d0f721cc435b8b9f09a212f425a82d901020b640018643174a012c3988459034a217c45b80ef072e13945d280030096104432181170cd618b445b885f05b21adc26887b9173e1cc40d285b30376014c20f86d10ce6236c34d820109ce1bc425c80170eb5080645b885f11b61a6c373835109ce10e436e85f1097103be34a87f908ed0206142848510f208444e886150a1a0804033809908661a045ce800500360d5400f867d16161e3c0d9828d12460aba00bc2950101000e32181a500060b6416540038c86045c0d28211129e2e7421a8831174a0e4c0f085b309ca0e5c07680ef01d6158c58585a908b210443d5847d037e05640ae87d5055a000c3ea829d04d209ac02084b9064a0832001c71505da0b8408a80030c4e18745518baf124e19ac1ef40038602000c00b88d914661b4c339832716ce0f3c551869903210c9e4d18927155213343258366860312e45b38aa313ce0622156c15d0c2a0ab4144420d96ce265423641e18c86188c18085d9041905f65cf83e7068a0efa08bc11708b2190c28983270d722e7a08bc643072e116408b8615042213940be804b0e26057c156828882fb1ee43cc8b9e822f18b42088459174a190c27283971186045c28585130e260c9c2598b9f09a21ab41b585630376107c39286c710161bc45cf86ad03c20cc458583510872064436e84910f920d845798abb0b2e05f455441178cee1ac422c864309ca0e5c3dc832709760d2407680eb036e08840ac88390d721234251866b064a0f2408b46b195de2e7a33bc95b16160dd21b0c7c9081a2aac1b08ac10d99107e2728b9d0162017433b436b882213940578223083e02641b5875b173a1ac450886ed814e0622163c30311b60b1a029c1b900a51ac65ce84f105fe0fd4016412d973a04b449b42af8b66059c29e861909590a5635886ec8233046414a891f11da0aba3c4c5c50b8d006e272801b06aa08e2363c4bf09a21b1a2c9ca4f144a2882291c52307aa164a3c1cb9d06161e0a39bc197121d1cd65cf86ad14661552107c3c309d215b204fcb9d0e7a027a005c00b041d12064308480814f2d9c05340fd821e03f22ddc7310b751bae78b893c8a8f205c78044f78fc2151a069c0d31c3503a607484f689f703a427d42bb81d2386208cc11905750b9608c82e48427084c5cf469b90b61a6a342c7e90dd502ae00680aa89df043c277406f8e6a01ba0f9c1f30d09145e08785168dbf1f8c46788b1115918b61cb86de803f2704316401d803a007a0b0c73702c1034620880d08153270405446a78d4e2e9227acb4f12f90e0e4cf8b9e86130c2427a403b870600ea335c955174906b643387d081c303840d6418983122e9201bc0e3071e06e401b435f86aa0d7a07fc0ff0cd518164a48604813f027c5ce47878eee0f0c15046ef928a1bba1d5ca2507551b061a885ae8c23254451983510b9517d65898870841f17d410745ff85be1842107c5ff041d148642f88b70a41140620e87e314b61bac436850089b3257c36084d8895f22d442a8731095d0af620982bc8edf222456e476d8fe6236c07841ad883606b23b0cb9f068a21241df47578f9e1e1a23dc47b036a225a1d9c7cf07650bee24b82fa88e311c43de41fd963207f223ec50508f9034625f80d08e9f2e7403089968e7f20d441986c90d5d1cee17f80b104ed1c7620884a08e3728140c8450991561f5a141c50913390326141847501911c2601987888e071f4c4f7469b8fe61a6a347cb9d0e6e1c0c347470585b21252212c08f08491ade02589da8d3f1a7c35b46eb90d6236c46246df8c861b5a367c6cf0ec11afe5808ae115b902ae34a80aa8d07134425d883a8d0316cc0b382490132013a333c95b1229198e0cb833e8cc3254c47446578ff6258c36f462d882e11c41d34107820e1f72308c1a5059515964ad86108303256c0c044e19ba6159427045ff8a5a0a5a2bbc64313a615da2fec2d913990bde17b89b28b0b0b642c044fd94b61c72194ca330851093e5b48859065213f20b0c9cb0b09020e0b08083049d16ee31b87910cf1007e00b801f00cd136e19284db0325167e3fc8b0b15b910de4e486e687af0f5c21b45998fea25ca2cac7f90e71151e2fe85ff0e1e3bfa290ca330e6210c4214888289df296c49085ed13110abe08c82ae83031844589818110e113866ed829481a3009c06844af91ae199a255cb9f071e16ea240c1bf090216b40c78169068111ae5a682b486bf008400d835e88cb11ac23283c30cb50bce1798301175d10264a28408891b20fc5cf4451962626e2213c8d511ce2ec21f6cb0b15550f7e270846f074d08e62088238822f139425583a68223))))) (q (q (q (ReplayFast.packedGroup 6 0x256c15f8643009628540e485910802203c1a680a68527272c2f68334832b0c242d98ba510be1dc40ca895b06620cd20cac58904c628cc5cf835d048a135a05ac96502822e7405882fd14661ddc4fd880f07420c941d380b5031e02240ca83470186150a0e6c617142a10044078b9f069a0c941a4876482af02e418080bb088e055c263829500d60732085cb0912b60a343c38a3306c60cb42a286bf02720ab422582930d9e1aac09e40dd8126042c0c980dd100d0cd6398885f139627241a8867110521fb44084333942e10a44e4865e829f03fc45b89cb14160d440f3831b0526053c56e430d8b6215820cac1930c420cca099c30d0c79033658487f90669023619084bf04f901561a48b9d019a04cc26785b10b12185c04e8767011a158c29f8195033214bc188850f00aa11343da4363851a1cb21b0c3110c350d7630c8719081613d21a6c417082a104c488861709a20072099c41700e2185c2898198825f1c8c0978132868b13941bf87b886671c243324327973a02c42748406827b0c5424181b2826b2e7402a813d026900b6778868d00590c264ad8112860327cc24442e992ca251c30d42e18636263c1e1894285a71e9c36742cd882e1622160ca270e190a0e7738efb0505089e295822682d7217c0b542b7949e0eaa134c26906a100b6390852b00590abe5cf8045099e0d2430d8c2107710ab61a88a16826b2e74182804b026905ce34a817308f90a8e5d287950f26148a14fc42101b104ce099837a853b2e74185869c853702c4053428d905222dc3988ba510be208c456426b8786296c34e426990b61ffc151425f81c2123a12dca3b13321552106c29502ad08163f789dc84070e1431a420181320782016cee50059078602286fc83a706740cd8886805b151c01641c9878613a441241ab871212ec30f418d961221a20bec965104900765cf83490c62007209cc7a1027104962338776806725ec07789c2805f28cc1a88408805700bc0158033173a02c409240af91c62e7a026c9c1015d00be0be804d005e2e74058812482ff1ff42d08ad082fb074c0e485b316261ff42e28453069a2e7a0bdc4530b66127a06cc287031902965ce80a501b105961a483c482bb16dc54187a882af111c3d784410132134445b875a820b16cc24b410196122782077c9650642126450b40d991f601a2057ca330ddd028e5b48702813b133c27a4071882a0272033c2d118020b3202fc623061101762d9804080af066c2dc8646809304642708dc080770d8c31284f1040500d60af828e805b1c84375870f1df5005e16c817a801b2e74058802c8007005c15f82b70096003403e805d00062e7c2d8801718020aa415f800d173a13c405882b70096096c02b80350076144c03486c90e6201c40df86c9174a1f640ae804909ae16244e589c906a2197c0f2405d81021eaa029cb9f0b62128c1028321136d000e0018035002e300415482bf001a2e7427880b1056e012c12d805700761dc42898159064a06fc03486c9174a0174001801718020aa415f800d173a13c405882b70096096c02b80350076144c0ac81bf0d922e943f1805311960d5402f801f0c2d017e00b8c01057e144c0ac804b001a2e740588003174a0adc12d86c9037e0aa42788057006a00ec3f1805311960d1c201881d033101762d9873102ba072c02e8b9d0162232c02f810502020d1c222861680bf2e7405888cb068e017a02ec8b714660a54218875b0de210e43364053841603ba01dc51302b2185412f806706aa175413d4035801a005c15b804b04b61b243a7807d08b20afc60088a31152115c0c7856312ce1f54585882c801b0034025803508ae158a01ac00d002e0afc025803501021eaa01ac01718020afc0a088850faa236c3fc8b0b105a1b1200ec18f0ac60662006c017075e005c5d2800d00060e7415f801d0096014c15486150292019c01d8a5b111e300401a82950e7a2e7c2d88753070602bc190891080770e74011803b002e0eba01dcb9f0b6205f2006c017057e0074025839d00a60aa430a814900ce0014001873d174a300420182e900ba003439e80a3007611c452d8747173d017646d87e302ae1b2402e83070c1e03620abc29b173e15b452d401d974a217c39e88b711b61fe445640178096005c00e82211816088c5d287ab0cea01f65ce805d04b501c65d2885f0bba02c427884af066201c44b187e480e3139c39d807d04f601c43d8411782d200e200ec04b002e045c0ab851303561fe40db8b0b12ce1f540df8ba510be0b6400e8731173a11e4486887d08ed055e04087aa822f005c5d280030096045c00b8ba510be012c39886690eb21abc02e8b9c822f06e417485b3003a02543a98b9d06062e7c037869b08721482077c73106ba28cc378881a812b069416c82d2803b06942c2401780061cc45d282110096020400b896507020e545cf81bf146610c419487f9032219841cc8b9d0d9226c200bc15708b2012c1088081161618545d280ef002e00745cf81170d0a0d444b1864e802f005c22c804b04220204388861500061cc45d2816501de000c5d28211009611640408711058e2c2c30a8349012a045a0b2cb9f14661a84284841d0c9a16cc16c8167090a264c1698041064a019c12b855a82af1164025821101021c445ce82d90b0100764e489cb0cbe116402582110102) (ReplayFast.packedGroup 6 0x3ac1a486150b620e242b1828f1626057c38982ef01de296c1b2865081f700c43938b9f01f600c405e80f081f7251c026807681e318542d981670c12069416c8013002e072c01285630696086c29f854b10561eb205ecb9f013502de5ce814b1041026e24e8b1315de02362cc814280632e9404680310c2a0aac2be809b084603ec4af883c81371d5c1b94031811a00c446480878b6218543a980130ac500c604d808d016e0844321849d0b620d2430a859d0b461acc4ad828f010e05a419184e706a220942c883c314b62da40188b9d10ee02c40c981c70ec102de32180c6813704b404d87f90241026e0968b13011a0d2430a88c902ce171416c853d0c56027410889930596091c00080bd016e19fc12c87fd06060bfc1fc8b9d096e1b1407884cb08f6026c232415388361092096c08d0b622324304809d025a2324289860902a6185430484bb01021c644f5801c82a714040d28697173904b604087530ac5034613a86ff06d900d61c783110ac600d2063c9c10a9902365d2808d173e16cc0b38609018e02ac302864307b60f744a28a330e620f0c5ce82ad01020b640df850510f2063c4f581cb00460bfc34e40c7811a18245cf809d0c0a03445cf808d0c12031a068c3dd128a28cc3988b9d055a02040df85050d2d031e04e86050a1a2e743b6802e81570ebc60089aa813b185410880130bf902265198911011102365d2805584222e7c4a38b130c2a059c24282d9132620ac02a87f915a101565cf83f105b2059c4a38b130c2a157c11e80550ffa099402082ff04b2095c22d8153173a031c44b83dd0d8a1044096405582ce157442787fd125a0104068404985ca012201fcba51392174a00cc2df032e2e9400c89b5007e0cba00ccba505be065c00c809308ea023400c8ba500aa033c3a080ab1739015602a82fd032e177a046cb9f099e0d2404e83c7088a0b3401fc9750449006600c8185173d00665d2823d16120b7c0cb8195019e1d044ba8b9d011a272c4e481650032125c01f8325068e170a0cac05505fa065c2ef417983c6157a0b5c26f0d81055e7da815682cb08b43c54161974a270415341578a32122a0a7c95b110d05062e789de826b2ba457784530ca101565d2885f0bba0152099cef10c0214ac27b4103a00e077207ad00701e903f608180fc82631a4c170412d8f660c02007c00f111904961278ba48233188c099401180220c9a086c25b173d0086395849a8037008400d410b91b61a6a083c10d09dd0416081851681df10641014081842a0202074c0ef01d103fe431816081e70df415e40ef82320aea06ec50b0bae0c32068c34708b503362e28164816b1aac16940ad973e0d24255405580aa012c32c40558612167402a4089928a28cc50c8125101e0c9202dc05b0351015605a8055015a033404440b5815a1dc406883090c862e9402a881d082e1a9c15f82fd009602d2068c185173d02b6056804b0cb102b60568ba500aa1a9c40e8b6116b627244e5828d01a21cc44ad8b0903ce20ec56e816b0581034602580ad05fa2e9415f80550d4e207420b80b5173e01cc5ce80b106122e9440e84170c720aa43988b0b12b61d240ab40b587b60f741e18b9d001a0a6a056c73108220c2402a8ba5169a217c0018643004e02b402a8ba5051a20740bc80ff114a09a2056cb9f0dc212ec0d5829512b6207418c8a0b0476128c5ce828d140e2d8418d89a505461b3a02ac73100a902ae52d84d3011a1d1c1e3408980960c242f582230bd60884077406b936a16f202ac0550096196202ac05506120ebc4648b9e80bf176c02f405586122e74044805501a22e9403982fd009604b442f80dd01562e94184885f0006022417e804b025a2e7402a80d100e6037420b895b010a02c409881b1020a16cc2f581eb051a0c945848221060203bc03581070f0d015618485770c86022417e804b025a2e9442f805501ba0cc41494055861215dc15f82a90c8602240428b9d009606c408285b30282015420b80ef0f0e02d417d8339015901561848ba510be01542008b9e81bb1624131861714662e7c2d8834906ba178404380dc81df0d845cf408981122e940778331052502ae5d28331052502265d280ef082e0c240ca895b051a217c3b888b7173a02c400185b3161204d42e785db01122e74146819501de0c240a7804b174a27244e5885f0006042a044cb9f0692135407984d50692176c2e781b1000616cc584841712b62e74058804b070e0e3c34a814105ee0c4408a80ab01120c0404c861d0a86244c0e684e30c420a843c4813f03c103ce0ab82d7022a0c0430e80bb041a03ca0abc349061216cc001885f0362055a085c1e7063a042a0a7c30900062c245d289c9082e256c0d5814f173d04d618485b3174a03bc4e489cb082e065445b8b9d0162000c17e885f009606c402f85a703ce009c18e810b173e0d2426a838f070e1a540a082f7062202ac04480990a8607340f6819305ce04d438488070ebd07b62f3807e839b15d4061856f13ca007a077c19512b62e7417e804b03920e84006829d03da2e9442f83090ee216cc30b895b01620bf402581b10b4e19ec01380ef065619340e686950d4906561848643032a0c2432185b30c720aa41468ba510be1dc45ce80b100060bf402581b112b62c2418e832d082e272c4e481e702162e7c1a48156865b)) (q (ReplayFast.packedGroup 6 0x242405383fe80a3256c4e489cb0cbe105c24282d90b7208443988a1909a212840288b190d8612742988857060e12540e1877e80a30d441d987cf02ce08fc25b82508003020c17f821113f22c64398826309a201b41e1800114b2228c467864d0cde278c2bd827a80031cc44fc82ff0106098c268806d18de296c1e18a27146e069416c84f304222c6418f808b014621b443588a9075a10fc000892102ba189c5ad89e3105a08fc1f0811d076a19bc1fa884d00a1028e2dc86170c9a19e44f1827704f6062c493845b15520d0c05f8909089210f410085fa81372e7436288db0eda041c3b487970192023404d848501460b642dc838909761c740c980430aae1252051c0a30e9a1d2c3fc81e510a1028e52d86d5143628644ae835081371cc424e83ad0cf1023652d89450809022e0d282d90b720bfc1088b190e621fdc361849d0a6220b40c581cb1116116c0ad8311018901b62dc82110096285404a896512ba255c31c863f075a193413b82810ee60ef4021845c805727e43988a33128a01b41d98485005500de58c873114a627043ab8261011602c43ea821105fe09c4041864d10da1e7a016c00b006e256c016403792b62c4c3fc809e805b002417f82110092002c016804900161cc4041824a805b145427989f90c4a24a40b8818f006e130419283591256118c20b81c88013002c01180a3001621fc43288d700921cc4011802d12b6008c005809b144e0022016cb9d13da1da434786c5005a02cc3ca879301ca02ac4ae89570f361b9c32f87cd117a14dc04640ab94b61cc450c85f30e9a10da051c0a312422da458c88650cf60c644e580fd03f902361f7839b09d9002643288d70e621fe42c388b3011a2964004409b8092008c005808310ca235c3988333143222b452c8a4d116602365898add0a9e1c7c38640838822190c0d540498016008c49c8b9e8057084416c89110c0a27ec28682ad07ba1f3c0b3802b014e0c943e589ee805b2d942df4029834a0b6430a85b301060382005cba5005202ac06c802301562e743928a5b017a030c24282871c4611547df80290b723cc469c82e51c1e034c0248e4d001614b414b813307e60fdc70b86f71a9a374c06a80b7005a181c16c8ef112b6032c0c085650bea1a0c0578dc1124e3d1427d868909f20a0c79c8f4d058a0a94306809b034a190c01382cb011a1294207823881373dbc37281d9082e0acc2508fd502a2040c04d81df0a3603d4161815681b302bc41b40c396322e744708b69023502f6011802901562e740658515034202f439286e5082e036430a8012817b08443218713018502be05e80ae81cb10442a980d98b72069416c8615069225dc00b82910ad615a426d40ab81b2008c01480ab106e190c31f86390b72069416c80cb0b3a168c10882ff00ce1c9c30a834902ce264c00b829104a209fc14089f5039a098a070c1a505b2059c00b882b131502ae05580c681b3035c41b81a505b2084444840bd973a1c9406380bd0c861142057cb9d0e4a2c4c06380bd08a20a641c681a5015d02ae32180aa81af084414580c6819b2a442f14081836e1c44389808081972c4c4ad8ae906e9030e29985fc817b1ff43fa893106061b2a05bc0d9053e1b8c07440af96262e7436282d90976298416589310e4e0c0c3658147037e1fd40b787130b060cf448c40ab962609b416c84bb0422038449987fd0346067c42084dd071a1714177833d01ae0eec26181c104a1026e778822703dd02365898ae704de023202cc35100b100a65cf802300522c4c2a040298c2a2e7c0b382d9002616cc0d2802900ba08444c9827f009a09441ee8347173a0bfc44880670c7218fc07181f90ac607342a44029973e251451982d900462bdc356849d0752043439a8879013200a432183af01560d5c0fc83b1173a1c9c20b83510eb61ddc4fd81bf118229644c0897f07ea08741eb40298422069416c8b1305960a24448872706062e74014875b0d8a200c0a2404d8c8606942d9861500260b640b38211132624c4165825504a203b41a3856308fa152420c839f018618ba018c78f0cb900a65ce86c50e4a296c05b4023974a00c4014804d1192082404382090c12185458c886d10d617b439883490fc6127404f83ad06a2008c131887309a201da036c60500d901de21e808f0039008e00085b111721cc41a4861509760e2407080770f8a201420884e90c92032c28985631406039401189ad05fe1a7203bc61513d61c62026c031005221ac4368b9f0c0a0ae43298731005e28cc5ce850d055900a630a804d00522c4c155895b0afa2b44080881f04c100a602683490062085c30a85b1005218e431f8c0102ce0b6400985e5119214f42cd8563007a075407b88f90502131c0664029809a00c410b861516260b6400981a511920a2403b8891010e144c2b1802906061c9c0778b9d004a1b141ee8a5b015e253402ac6a90925013604d804d00a9026e5cf809b009a02aa04dc09b017a03c204dc031042e01de16c81e8806300c45d2404d973e1c9c4a2804d00ee026c07840318062048407d8b130fce256c568412181e217742be40fb806203ec077849d16261f9c4ad8add02421f9c4ad8b1315ba0d2430a80df01c6158c3aa816902be0c8c188807106a205dc09a4121973a1b1452d88cd06461f3c2e040ef81ce2e7436284bb01da) (ReplayFast.packedGroup 6 0xd4451081890b2629745ad83d5081a22fc46a80310e361b740d98845000d039632180e481cf09bc0b5810f0d1503961cb86870e2e08ba070c8c30f860be206cc7f5104d029e27886a5097100ce5ce84f101620bfc5d28b4d11ea06442358319037e1df4053835b0065035e01888fd02990356393872511e1034e5d28b4d13e100c637a8030815f1c9c392874e8137254439c832903c501be42f88b7146610c403786e681171bc41bc406d8f76026a017c009174900ae2ed8118801300ac483806d005e004400483490c2a18ac0ff80af0a4d01b6017801101160e2403640bd85fa08440b6404d85fa0132017c02f0056241a03bc3f50d6900be01587250022002430a80bd00220d2430a802f0056022c288837100ed02f6315866700ca20ec3728453033a105c0ff81670bd21f02017c011119100ae05e802f041200ac00840a1811e0282017cb9d00220024017862a818318540c780710676136a05ec0090e6e2e740048011005e031c2be40b7836a15e42b981368157057c10c85b481371fac0d6408b801200440458907128e074c16c861507ba149435c80b8804b0d2401240998c2a02fc08a85248117004400480ab016e03045ce8099147e251c2e281670ab20634437891503a61ba439483ad0e0e25c45758ae10de6121c1fd804f0166026c2b8808b0962189c5b0830b09d2112c13981d70f0502664a385c502ce185425d8613122a074c2f48971017a1c640f8809901360cda060c0b70a1a2e7205bc011015625141948a330e6210c45ce8009005e1ba2055c009173a004405b89b5042202aa05bc19705b217140b38349005e18ac3a983b7017219142e1821b015500be30a88c900261824289856307ea016a008cba5173e004405b894701820ac40c6802e8183002439b80c0816f2e94008890701a603045cf87c70b6600240cd80b681a7002439b80c0818b272c2d7401180222e7c4a380090182044c39b40b7816e0a14242801713a219044d080bc802318240048b9d018204ec008825e81832e7c1ee8ba504220302055c1f9015503065cf8a3306ee08f42be82d90e66026430a8167105617945cf8a33173a002418281970026251406081670c2a0d0404c8b9f14661ab44f580ab0e4e038c1fa875b0ac60664406834e8183005c4e8863301e2064c0fb8663012a0d1c39883db0c7e18e429f853d13f6013c2b180f9027e1b641f1408785aa021a05fc2dd045102f6208861508860dbc0c940b780961962057c04305b218a2055c2d90cc5007e1aa801e80db14ec055400980122e92031c0e300f900260048001173e018c1bf85c500d9018e000800904222e7c1a486150b8a0b644648013090a018c4de8563018e15f2055c349097623240a9856281470e0c108870081370bb445c81d080b31ff43fc89a880132e9400086150012157c28387e70ff61ff43fa80590c2212144c9893104b2026c216801701810166004855f05b2141c3fa87fd0ff62e7449980591351002630a800918021ae42ce858b02ce0b6429f8347048e0e2a012c4bb02a500260048ba4801713cc3d540098012000400586b900020024051800b015e02ac10885a116162e7c1a483810e4a1b1424e86e50d06241c4ad84fd082e27243bc8425098a1af401282c6815f0004004800b0d7223245cf40ab973a0bfc00080090016116400184f30e220f4c07183f50ac6057c3aa86b9173d002e001800a8147000400480ab0d72000400480a30a22144c3898345173d02ae001800a8147000400483970c2a059c2d981a505b201b429f8247068e1ae41c5409d84220bfc144408b968225ba043c2dd07d100265d2800880670fd40064009810e0b641088009138212b430c81490bca026c0008033010e084400489c1095a18640b382d90492026c5858001087614fc04581a7085a009c036408b973a22444ad817e8067022c52b8725085a2e7c0b383490a7a1f6c019893b0a4e05f204dc5c508a61dea045cb9d01ad021e00485ef022625841d685dc80db08445cf861504a500262be8ba480032e940048b9d120e0002004c06d00121fe40a7406d80020024286807280ab1dac02a404d8c8606e407683d2801300044838b9d00020134004802d00ca1ff44d4404d80120004483804d17390146063857c809b019410887fd04f1002600081a5009a002401689a91739013602689070001013616c81a5173a08444484049973a0bfc07388de806f1f24348402d8e4e2fac1268c6f101100ae04388c8804701340b3805c801703c4304809c8013190c52d888e80032e94005800116261fe44dc40018016012458c873101360024108800b00460124016803713f21cc417f84f3010600ac2dc82d9034a121400084171392272c32f805111b6228c03683c318de022c0dd849d0a62062c0e583251296056c1d380bb031e0d4c26d408b86a206fc1d9816703161d441928251031e0d4c1d3406d92b627244e5865f082e12140d282d90b7208444fc873114321344250806d00962c6439886c3093a14c434f8905092a246c29c812709d501b61a883b302ce140a028c9c91396197c20b8485034a0b642dc808300560bfc10889f90e620c7c02883c314b631bc526806d034a0b642dc84f305fe08444fc8b190e621b0c24e8531011620b40c581cb182a222c1928233046a1102036c351075a0ecc3e788ad0316))) (q (q (ReplayFast.packedGroup 6 0x3ac41c401d802a190c00e401f802a001c27983110b6206c416c803302ce158c0fa80c0803b00540d8821105ea0bf41e9800700560134075801c8027185400a813b000e16c417e8211017a06c45d280570ea60b64132828902ce0c9403e802d0082180c047801e8023004401780cb0022000400381ff002a015c00984f3006601cc09d85630169004e0088001174a0b64108800703fe005402b83250b722e743928a5b00b2190c126861502761d4c314801300e21e041d2801f8ac6030200ec563009e0262008c015034a007c01a801f00222e94198849d06a20074065801e803b0bfc058821109e6001c00a80830c2a0d242d88ba502ce2324304853d0a260fd403f82650312217c39886270112007201acba5066212741a88ba510b21bea018c2ff016208442798007002a18541a485b1011a00d4024843d02ee02a40184049802a001c120824505a205543aa4035974a00545a7802d0b1200c4313831680232e94198849d1186001c1a480150b622c645ce86c50e4a296c0838191037a03fc01080110de2084401a813b0622014c3ae894d0ed61aec3e488a0806b2e94198849d16322e74362810703221bc40088021037a296c4618007002a16c404d8035173a1c940038349002a16c4029875d129a015200fc007002a16c400b89d50ea60d245d2806709e6158c464829101a6016c55b80911352025410880b1013a012419280150ac62c64003895b0b4603044b387d507da2aa43138927003e1742033cb9d02ce001c00a85b1002e27543a986150692018c0528b9d16321b140838007002a16c416c816703960a5403340b586220302054c62703110296464853d0a26158c04880a180e20282033cba5169a036432b8066813712745d2833101a62d3458c86c5020e064447a80210de20c6405980e10c4e034202dc0d30162005400385b904222e945a6885f0e620f2c40e803f056a0d444e5865f00b62574298408d87a608ac16780df01c6090c2b1853e80e72e940468073012b00540d2809d005a26a2046c50d0029022e26c812480d7001c3928015034a17dc1a4806b0d0611bc23983250426058c0fd82d7109501f6209841502e601c2037c11d026101ae003801507021a0c37284a3082e0f341e883a6803b005413186170642007200dc01b174a23d4264831d084d01a65d28b4d01b2019e5d288f51219018e5d28b4f136a01ac2c4895d12ae23d2021c043040e171a02dc2ff034a0b6411b827680b30bf4144804b0cb1013e0038015071216ac0a04041839601041d183a51131006e3fa847f135d00561048ba5002a1cdc0638ba5106d005600d8015005e256c5d28b671382163c545849e80370054585802f12b6129c16c82110002001c2e281670ea62e9430a8013113617bc568849f0ffa1fd4545801706a2163c128862700360d7c412851f078603cc2b3818f04ba2212006c2ff001900560b0857d1749003e00a819f001d0086431802080930bfc058851512520fd2004cba5136a17e41718b4f001100ce071805a8063084413b823100cd008e2e28753032e191c16c862903fe05d405c83490c2a01c444a8013074a1954060401191861ab4519808a801b018c5ce400784222e7c0038507173e008c0088ba5000e1cc4018806f173a012c51982ff006625141ed8605055a0f0c13580b110861b2400680b516320bc43db813c8067000c0034031800e2e9401180110c86012c5cf8031173a0bfc04a403182160232011cb9f0b2a001a006c12f0272048a003c023001a06945cf8a33000e00bc5d2803113521c9c218809a8063001c0178b9d00461c945d28b9f146610c404d4023800e003416c81a5173e1e64011400d973e001c017895113ed001e0b08007173a2e7c4a28a33174a003401880490652285c218803301c6037c5d2826f03c60d443e7861509010126321828a80770cc41a84033973a069417f82648063001c5ce82ff001a06943938264803f229c13d400d8afa2e92003cb9f07ba00341458643000d00365cf8ba50e4a00340628a5b128a001c58c86c5034a0ebc43880d701ce0c52006cb9f00620124027805900662e9422c8a330862069405884f105fe25441948a1703c6007c00680df01c60fd42b186bd02b21a8c10586cf0d92047a006c5b309e20bfc33f80670d3a0b5c364820b001900ce02c85b30092013c17f87270e5e1cac06a806705ae003601d863f0c7202c417f806900fa13c40068ba51616167401984f1174a21640698b690fa61bec4d388ef15561af423480b708561f7a019c0a50c4e062420b89c906a2078c01988f50f9e0c3c5558169016e0d9a052c4f10d4a02943d8827a80b32e940188b9f1466254419480a9173e01244a887271616016456840a9886205e2027c031173e001c0d285b3009d01260188b9f173a01240d285b3009f28cc5d28725086225442a286d3056e1dd4194861111ea29740f1831d061e23dc3668bb102d21b3c45f88d5009e0a5443d851d0f0901265cf8007173900c65d28b9f09ca00c414580b10c8612a42f7855f000e1fd402483510dd900c65cf8b9d000e03941c98ba50c8606942d98b0b08b216bc369854512a21c943688a331392272c1a888f503c606fc3e7830f11ee1c4c16482c7006220d40c18627081a02a436783fd052a1e12003c7250da228cc5d285ef0abe25442a287f508c2) (ReplayFast.packedGroup 5 0x1db413e84fd10e2041c4b581f2801b00345ce8ba507d615f2006cba5173e00644a8801100262e7c4a88ba50d7205ec042800d05be06fc3fa88610f9e16b408b87aa801b2e7c5d286b9010a003430840138aca17d43628a5b09fa24844cd8999122e2bac4b68657003500465d2855f0bde1fd4308400d8376003432b400f973e2b9c39c87f50ff62e940348b4d06a2137c01f89030b1e2a5c43a8a92801b011c0d787aa80172e944da826680130bfc0588270800b00540088003174a00140068b69002600340048005001600345d28b6901a6007c0074013805e21642c680350045003600584f3000a0c14008806109e200540d88459000e0d242d883810026084409d805f015e02c4247881500ee0fd400683af067e0da409480870f2e14a2005c005173a002c01780630046022c005802f000a00440038b9d00c600541c080bd003a0f7400b84170e4a18540038349002a1a0c41d848d0f81005e5ce8005001600bc031801d0e4a1b92005cb9d00221c94002801508b2002c069801f002a06c430a8007069216c41c087530056275416c816704360f7417586830781002e00280cb00250016008801508b22e9400284f30e22002c24e80170196002a00bc02f006a00ec018400b8022005422c800509e61c44003808316320d242d88ba50ea6005c005821b0ac606fc05588c905221f5455b855115522aac4908983130e189c5b488c7142a105c0534005800e004400a8381174a2e7452d8725000a1274014802f06620d440128643075e1e7c3ed88630042128c05983cd07a2139c13d40258022001424e8ba5005200bc198835100662e7439286e5000e02fc108801508b218541c08345004a149438c808101da20e4237847304820b3c2e682f28053032c002c0330c2a001c1a480150b621d4c0d2816713aa005c0528011002a116400385b10ea6086c5ce872514b62e9400280c301a600a2002cb9d0022005422c80070b621d4c0d28005060624c44bc83dd0c7e18e40354005800e00542d881a5002e00b40024033973a241c5d2402d8c4e189458c89bf173a296c39286c5029a0444016400585b200540d280070b722e740088a5b0e4a08443628b190ed2196c3cb803301921244002819308b601e413a403385b200540d280070b7207143e48037105e1c144258043007a056c19280710f6500b640c87c90925008e30a8007002a16c40d8805703fe1d4c16c88c90a2602844bb401f974a2da4584895b00da2ba456e87f109fe0d4406684ec801f13cc30a8007069200542d881ff0ea6008c0b3801f0ac615240078ab707b100ae00a8643000e0e242d881b113aa1d4c4bc88d303b6)) (q (ReplayFast.packedGroup 4 0x27045d2400180120002005c02f001305840024003800600245d286430afa000c0048ba50c860a9c4e289c705d220f2004c00b0012000a005c2110006036c4ad821f05be003400580191626000c06d821f12b6027a006c57f034a221a005c00301b6087c4ad85ff110d002601386d68007004400480030a0e0aba001c00900060042004c0110ff2019400b8011174a217c005801900221fe45d28065001a2c2c4ad88bb001e027c42f8013003200443fc8ba507ca2bb4585895b040a00341a486b90c6e019445d800f013e217c18e80090e8a0d4433486df0d8623742278bb1123a061c4c64009815a02142b184cf019e193430b843d0a7e024c00487a30212168c2d28387085d002626785b10ef202b41c383110d2a01d400440138ff201940428731008a133c06783e50e860c443bc826f0025005e0068011095e0114385400f80222e940068331001e0bc2008cba500a200441f58b9c80232e9400889b50c1628b42e54011830a0032007c169121500360b08019001a2e7c0078ba50a0e000c0088b9d034a08f439882df05fe27e458c894510be012c04286b90ff2167c1378013037e04143e7816900ba00e40e78563090201c41b380bb01220c94095807b12d227ea009c9f9163225142738351055a083c4b4806e80232c644a2873d0d8a) (q (ReplayFast.packedGroup 2 0x140084001800a003c0008005001a002400b8321139d000600580050626249458c8001155a2a1c009858e800300540008005000e03740084009800e00541c086150b62002200bc007002a0e0430a85b109760022009c00d0009002600980a28007000c004401380060022008c0c71749003e2168ba4801b) (ReplayFast.packedGroup 0 0x10006025c10882db0e6500060008b9d000a00540038082800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008840800800000008000200000000004002000a0000008a0200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008840800800000008000200000000004002000a0000008a0200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008840800800000008000200000000004002000a0000008a0200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 55, 59, 85, 87, 101, 114, 157, 175, 207, 219, 226, 231, 235, 250] 0x40008840800800000008000200000000004002000a0000008a0200000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
