import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x10e615266))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xf61cc2d853)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1da3345686d)) (.fork (leaf 0x2ec1f83c0770e41982b036) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xb615429813) (leaf 0xdb5af24a)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e639c718c3)) (.fork (leaf 0x108a0f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xbd5732e4)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023fc778df)) (.fork (leaf 0x13e23c4580f) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x12d8aa)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x118e2a452))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ba36c668cb)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x2022043c861) (leaf 0x14c691520))) (.fork (.fork (leaf 0x2b03603c0600b21582a048) (leaf 0xe7dc8250)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ce38c638a7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x121812)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1035ff260)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 27] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 12 3 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 3 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 36, 60, 108] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b235464859)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1be36c4f89b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x146685508))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x12781e)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xf61dc39853) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xda14426845) (leaf 0xc4d82302)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x7506a)) (.fork (leaf 0x16a2644a893) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x12f82e)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xe21b42682d) (leaf 0x1398c2))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xb4561234)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x11e23445883) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xeedd63aa)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e23a473869)) (.fork (leaf 0xfa1d42a835) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x123896)) (leaf 0x10d1b3))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1622bc1882f)) (.fork (leaf 0x1b22e44c889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x10960b414)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 10 1 (by decide))⟩,(bitC h 24 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 25 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1c23646b899)) (.fork (leaf 0xf21a433829) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x2023f44087d)) (.fork (leaf 0x1c22844f891) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1021e42c839) (leaf 0x144681286))) (.fork (.fork (leaf 0x101153) (leaf 0x12689c)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca38c62865)) (.fork (leaf 0xf61dc3a873) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc157b2f4)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x7)) (.fork (leaf 0x12e25449883) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xfadee25c)) (leaf 0x19a32c6284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfa1b435865) (leaf 0x138840))) (.fork (.fork (leaf 0x103145) (leaf 0x1ee3cc738e3)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x18624c41803) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xeb5cf252)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfa1d439835) (leaf 0x140850))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x122894)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x15a29416825)) (.fork (leaf 0x1422644b889) (leaf 0x1508f0))) (.fork (.fork (leaf 0xd219422825) (leaf 0x105e04406)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(pinD h 13 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 4 7 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 21 3 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 16 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 24 4 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ba36c6585b)) (.fork (leaf 0xf61b43582b) (leaf 0x1368bc))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x17a2ec5a8b3)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1021fc3d877) (leaf 0x14968b288))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe45c124e)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1e61ec39853) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xc8589310)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x11620c05803)) (.fork (leaf 0x10f195) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1005f93f0)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xe21bc3382f) (leaf 0x124e42274))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb8569236)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee35c5b877)) (.fork (leaf 0x19a2444688b) (leaf 0x1498e2))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12c828)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1d239464869)) (.fork (leaf 0xf21dc33837) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe214427811) (leaf 0x124898)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xea1942a845)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x1338b6)) (leaf 0x1ee3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 22 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 2 3 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xd219c32849) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xee1cc33863)) (.fork (leaf 0x1822844f899) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x114a27)) (.fork (leaf 0x1021e43b859) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xdc5b1360)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1021c436851) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xbf57723a)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2023c470881)) (.fork (leaf 0x16224447889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xf8dea25a)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1be36c6b8d3)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x12622c41803) (leaf 0x14d693524))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xe95cb252)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xf21d439865) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xce595242)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xba1540e815)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x131832)) (leaf 0x1ba3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 12 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 4 3 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1be3746d8cb)) (.fork (leaf 0xde1b43582b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1622bc568ab)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e634c59873)) (.fork (leaf 0x1021f43d875) (leaf 0x148689288))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe2dbe37a)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1d239c718c7)) (.fork (leaf 0xee1cc29833) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xc6d8623e)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x2402803004003004)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xff5f725e)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xe21bc35867) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb6565234)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x19623c45883) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xf0dda256)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d239c54869)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc214427849) (leaf 0xd5da4246)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x1722dc1c837)) (.fork (leaf 0x1b627c4d88b) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x10a60d418)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 14 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 1 6 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 10 6 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 25 6 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1f23646b859)) (.fork (leaf 0x1d21c434865) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x10813f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x16629451883) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ea3cc71873)) (.fork (leaf 0xfa1ec3585b) (leaf 0x145683504))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xdfdb824c)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ea3b472865)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xc357f23c)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x5b036)) (.fork (leaf 0x1a625c49883) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xfbdf03de)) (leaf 0x1ba3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x10e1dd)) (.fork (leaf 0xfa1b43584d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb255d2b8)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f23dc798d7)) (.fork (leaf 0x19224444809) (leaf 0x1478de))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xed5d3254)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1d239c728c9)) (.fork (leaf 0xea1cc2a835) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xd1d9c336)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x620bc1682b)) (.fork (leaf 0x1722644a889) (leaf 0x151872))) (.fork (.fork (leaf 0xda19422825) (leaf 0x10760740c)) (leaf 0x1ba35462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 5 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 0 5 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 24 7 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1be36c4d85b)) (.fork (leaf 0xf61ac3182b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ba354668c5)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14585a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xe65c5250)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1de39c718c7)) (.fork (leaf 0x1e61cc29833) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xca58d240)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x12222408809)) (.fork (leaf 0x1ae2644b893) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1025fd260)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ce39471863)) (.fork (leaf 0xfe1bc3584f) (leaf 0x126645274))) (.fork (.fork (leaf 0xd214424809) (leaf 0xba56d236)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x10ea1b)) (.fork (leaf 0x13e2444788b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf4de2258)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ee1dc39837) (leaf 0x142854))) (.fork (.fork (leaf 0xc214426811) (leaf 0xd95ab248)) (leaf 0x1ea2d44a835))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0xbe16c2784b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x10d613266)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 2 7 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 11 6 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 26 5 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21a433865) (leaf 0x134838))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xda1ac32863)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1021e43b875) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xe615429813) (leaf 0xdbdb035e)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3c43c8750e61c630851062)) (.fork (leaf 0x1021c437831) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xb613425843) (leaf 0x11d80a)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x12223c46889) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xf7de825a)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x1378be))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ba36c6a8d3)) (leaf 0x34c3985b0a814e28843026))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x20220438841) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x108159) (leaf 0x129822)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ce38c53867)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13766727e))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xcd593242)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xde13c1780f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14f86e))) (.fork (.fork (leaf 0xd219431845) (leaf 0x103e00260)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 12 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 113 [115, 117, 121, 97, 81, 49] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 20 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 83 [84, 81, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 3 (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f23646a859)) (.fork (leaf 0x104169) (leaf 0x114621440))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e638c69873)) (.fork (leaf 0x104a07) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe25bd24e)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xee1cc31853) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x11f88e)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x2102202402803004)) (.fork (leaf 0x1aa2d44a893) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xfedf625e)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1be36c6b85f)) (.fork (leaf 0xfa1b42682d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x104147) (leaf 0xb5563234)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19623445883) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x12b8a6)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1f23a473869)) (.fork (leaf 0x1ea1d432855) (leaf 0x13be704de))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xd4da2246)) (leaf 0x17a2d459895))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xea1cc1a833)) (.fork (leaf 0x1b627c4d893) (leaf 0x152874))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x109e0c416)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 14 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 10 4 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 25 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b235c64859)) (.fork (leaf 0x1d21a433849) (leaf 0x11161b434))) (.fork (.fork (leaf 0x27c2f82003f0740d81701e) (leaf 0x1da3345688d)) (.fork (leaf 0x1c22844f821) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee3d479873)) (.fork (leaf 0xfa1ec3986b) (leaf 0x144e82502))) (.fork (.fork (leaf 0xb215429845) (leaf 0xdf5b724c)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1da3a472865)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x11e88c)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x4f01e)) (.fork (leaf 0x1a625449883) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xfb5ef3dc)) (leaf 0x1da3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xda1ac3282d) (leaf 0x11de34270))) (.fork (.fork (leaf 0x109145) (leaf 0xb155b2b4)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3545a875)) (.fork (leaf 0x13224444809) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x12a8a4)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e23a4738e5)) (.fork (leaf 0xea1cc32835) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xd159b244)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x7e0dc17827)) (.fork (leaf 0x1b22644b889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x106e06262)) (leaf 0x1ea3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 15, 95] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(prev h 0 3 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 24 6 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1be36c6985b)) (.fork (leaf 0xf61bc3584b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x17e2ec5b8b3)) (leaf 0x1ce2bc548a7))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1021fc3b85f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1288a0)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ee3a473867)) (.fork (leaf 0x1e61cc31853) (leaf 0x13466127c))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x120890)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x14620c11803)) (.fork (leaf 0x115195) (leaf 0x168eca592))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1308b0)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ce394718c3)) (.fork (leaf 0xde1ac3382f) (leaf 0x125643484))) (.fork (.fork (leaf 0xd212422809) (leaf 0xb956b236)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023e47a8e9)) (.fork (leaf 0x19a2344580d) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xf3de0258)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e23b4728ad)) (.fork (leaf 0xfe1dc39837) (leaf 0x13f677282))) (.fork (.fork (leaf 0xc214426849) (leaf 0xd85a9248)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xa213c2684b)) (.fork (leaf 0x17e2844f897) (leaf 0x154878))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x10ce12266)) (leaf 0x1be35c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 2 5 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 11 4 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 26 4 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d21a433865) (leaf 0x110619430))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023c440871)) (.fork (leaf 0x14227c4c821) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023c4768b1)) (.fork (leaf 0x1021e434859) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xdd5b324a)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d2394718a5)) (.fork (leaf 0x1021c434831) (leaf 0x13c848))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc05792f0)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x5)) (.fork (leaf 0x16224446889) (leaf 0x14b866))) (.fork (.fork (leaf 0x10815f) (leaf 0x12e82c)) (leaf 0x1131cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1c23746d8cd)) (.fork (leaf 0xe21b43584d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1d239c728e3)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x18622c41803) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xea5cd252)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xf21d439835) (leaf 0x13866927e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xcf597242)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xba16c0e81b)) (.fork (leaf 0x110197) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x105603262)) (leaf 0x1ba3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(inc h 12 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 4 5 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(pinD h 21 0 (by decide))⟩,(bitC h 36 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 24 3 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1be3746d85b)) (.fork (leaf 0xda1ac3182b) (leaf 0x115623444))) (.fork (.fork (leaf 0xc611421803) (leaf 0x17e2ec578ab)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1021f43a83d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe3dc024e)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1e61ec39863) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xc758730c)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xd619431823) (leaf 0xffdf825e)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x116a2b)) (.fork (leaf 0xe21bc3582f) (leaf 0x13a844))) (.fork (.fork (leaf 0xb212423809) (leaf 0x11b806)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xf1ddc256)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1e23a472869)) (.fork (leaf 0xf21dc39867) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd65a5348)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xba15426845)) (.fork (leaf 0x1b627c4d81b) (leaf 0x153876))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x10ae0e41a)) (leaf 0x1ee3646b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 14 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 10 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 25 7 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1c23646a899)) (.fork (leaf 0x1d21a432849) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3cc59873)) (.fork (leaf 0xfe1ec3585b) (leaf 0x145e84506))) (.fork (.fork (leaf 0xb215422815) (leaf 0xe05b9370)) (leaf 0x17e2f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1e61d439863) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xc3d802fe)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x72064)) (.fork (leaf 0x1a62cc49883) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xfcdf225c)) (leaf 0x1ba3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c237c6d89f)) (.fork (leaf 0xda1ac2682d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb355f2bc)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x19226444809) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xee5d5254)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1d239c72869)) (.fork (leaf 0xf21d42a835) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xd2d9e33a)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xde1ac1782b)) (.fork (leaf 0x1722844c889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x108e0a264)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 5 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 25 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x118629450))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3946a8c5)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x2022043f841) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xe6dc638a)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ee39c718a7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xcb58f240)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x15222414809)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x102dfe260)) (leaf 0x1b635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e6394718a3)) (.fork (leaf 0x1de1bc3584f) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xbc5712e0)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15e27c4888f) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xf5de4258)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1da394668ad)) (.fork (leaf 0x1ee1dc33837) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xb615429843) (leaf 0x12581a)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15587a))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x10de14266)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 3 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 26 6 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10e615428))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x20238440861)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1e23bc738af)) (.fork (leaf 0x108177) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xe615429843) (leaf 0xdbdb024a)) (leaf 0x1ee2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021c437851) (leaf 0x128649276))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xbdd742e6)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023fc778bf)) (.fork (leaf 0x15e27c4780f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf75e725a)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x13783e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1b235c6a8d3)) (leaf 0x1ce2bc53827))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x20220438861) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x104159) (leaf 0xe7dc838e)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ce38c63867)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x121892)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xba1340e80d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1035ff3fc)) (leaf 0x1e635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 12 4 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 3 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f23646a899)) (.fork (leaf 0x102169) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1da394568a5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x102a03) (leaf 0x144858))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12789e)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1e61ec3b873) (leaf 0x13065927a))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x11f80e)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x79072)) (.fork (leaf 0x1aa2644a893) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xfe5f525e)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1be36c6b89f)) (.fork (leaf 0xda1942682d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xb4d62234)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x13623445883) (leaf 0x148860))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x12b826)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f23a4738c9)) (.fork (leaf 0xea1942a835) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xd45a1246)) (leaf 0x1161b3))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x720dc1a833)) (.fork (leaf 0x17627c4d893) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x109e0c264)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 10 3 (by decide))⟩,(bitC h 24 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 25 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1c23646b859)) (.fork (leaf 0x1d21e434867) (leaf 0x11161b268))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x2023fc4087f)) (.fork (leaf 0x14227c48821) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x144e82286))) (.fork (.fork (leaf 0x103153) (leaf 0xdedb624c)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1da3a4728c5)) (.fork (leaf 0xee1d439853) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11e80c)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x87)) (.fork (leaf 0x16625449883) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xfb5ef25c)) (leaf 0x1ba3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xda1ac3284d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x107145) (leaf 0xb0d5a2b2)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x18628c41803) (leaf 0x15069928c))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x12a824)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xea1cc32855) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xd0d9a244)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xea1941a825)) (.fork (leaf 0x1722644b889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x106605262)) (leaf 0x1ea3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(prev h 0 2 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 24 5 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1be36c698cb)) (.fork (leaf 0xde1ac3182b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ea3cc5a8b3)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1021fc3d85f) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x128820)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1e61ec39833) (leaf 0x133e604be))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x120810)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x12620c09803)) (.fork (leaf 0x114195) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe619431823) (leaf 0x130830)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e639c728e3)) (.fork (leaf 0xde1ac3384f) (leaf 0x125643274))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb8d6a236)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023e47b8e9)) (.fork (leaf 0x19a2b44688b) (leaf 0x159eac292))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x12c8a8)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d239454869)) (.fork (leaf 0xfe1dc39867) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd7da8248)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xde19c27847)) (.fork (leaf 0x14227c4d897) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x10c611266)) (leaf 0x1ee37c6b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 2 4 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 11 3 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 26 3 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f23646b8d5)) (.fork (leaf 0xd219c32829) (leaf 0x110619268))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xf61cc35863)) (.fork (leaf 0x1c22844f899) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023c4778e9)) (.fork (leaf 0x1021e43a869) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xdcdb2362)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d2394718c5)) (.fork (leaf 0x1021c434851) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xbfd782ee)) (leaf 0x1de2c45788f))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x20238460881)) (.fork (leaf 0x14224446889) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x2bc3783f0600be1682b01e) (leaf 0xf95eb25a)) (leaf 0x3943a8670cc1963084504a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1c23746d8d5)) (.fork (leaf 0xe21b435865) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ee3cc6b8d3)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x14622c41803) (leaf 0x14685c))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xe9dcc252)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xf21d439855) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xced96242)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xea1541a815)) (.fork (leaf 0x10d197) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1318b2)) (leaf 0x1ea3746c8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 12 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 4 4 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 63, 15, 111] (by decide)),(inc h 20 7 (by decide))⟩,(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1be3746d89b)) (.fork (leaf 0xf61b435863) (leaf 0x11562326a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x17a2ec568ab)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1021f43d86d) (leaf 0x148689510))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe35bf24e)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1e61dc39853) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xda17426845) (leaf 0xc758723e)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x640a813024043084)) (.fork (leaf 0x1aa2644a815) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xd619431843) (leaf 0xff5f73ec)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1be35c4f85f)) (.fork (leaf 0xe21bc3584f) (leaf 0x12363f272))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb6d66234)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1962ac45883) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xf15db256)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e23a4728a9)) (.fork (leaf 0x108175) (leaf 0x13d673282))) (.fork (.fork (leaf 0xe214427849) (leaf 0xd5da4346)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x20230440841)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x10ae0e264)) (leaf 0x1be3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 14 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [76, 106, 10] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 1 7 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 18 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 10 6 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b235c4c859)) (.fork (leaf 0x1d21e434865) (leaf 0x13583a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1be35c4f897)) (.fork (leaf 0x1c62cc51883) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3cc69873)) (.fork (leaf 0xfe1ec3986b) (leaf 0x145e84286))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xe05b924c)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ea39452865)) (.fork (leaf 0xea1cc31853) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xc357f2fc)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x6a054)) (.fork (leaf 0x16626c49883) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xfc5f13e0)) (leaf 0x1da3746684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfa1b43582d) (leaf 0x11f637270))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb2d5e2ba)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23dc738d7)) (.fork (leaf 0x15226444809) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xeddd4254)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ea1d439835) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xd259d338)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xda1ac1682b)) (.fork (leaf 0x1b22644a889) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x1328b4)) (leaf 0x1ea3746a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 5 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 0 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b634c6585b)) (.fork (leaf 0xf61ac2582b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1da394668c5)) (leaf 0x1ce2bc538a3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x2022043f861) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xe65c5388)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de39c71867)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xcad8e240)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1322240c809)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x1025fd3f8)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e6394718c3)) (.fork (leaf 0xde1ac2782f) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd216424809) (leaf 0xbbd702de)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x110a1f)) (.fork (leaf 0x15e2444788b) (leaf 0x14a864))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xf55e3258)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xfe1dc33837) (leaf 0x1428d4))) (.fork (.fork (leaf 0xe214426811) (leaf 0xd9dac248)) (leaf 0x1ee2e45b8b3))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0xde1ac2784b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x10d613424)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 3 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 11 7 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 26 5 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21a433865) (leaf 0x1348b8))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xde1ac33863)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1de39c5786f)) (.fork (leaf 0x1021e43b869) (leaf 0x14267d284))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xdc5b124a)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1131e3)) (.fork (leaf 0x1021c436869) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd613425843) (leaf 0x11d88a)) (leaf 0x1622bc5588f))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023fc70881)) (.fork (leaf 0x14224447889) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xf85e925a)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ea3cc6a8d3)) (leaf 0x1101a7))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x20220430841) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1298a2)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1de39c63867)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xcdd94242)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ae27c4b817) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xea19431845) (leaf 0x103e003fe)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 12 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(bitC h 48 1 3 (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(bitC h 18 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1b23544c859)) (.fork (leaf 0xf61bc3686b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1de39c578a7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e638c59873)) (.fork (leaf 0x10817b) (leaf 0x147e88288))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe2dbe24e)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1e61dc39863) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xc658523e)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x610a212422843084)) (.fork (leaf 0x1aa25449815) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xce19431843) (leaf 0xfedf63ea)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1da1b42682d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x107147) (leaf 0xb5d64234)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x13623c45883) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xf05d9256)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1d239c64869)) (.fork (leaf 0x1ea1d432835) (leaf 0x141852))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd55a3246)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xee1cc1b833)) (.fork (leaf 0x17627c4d88b) (leaf 0x1528f4))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x10a60d264)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 14 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 10 5 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 25 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f23646b899)) (.fork (leaf 0x1d21a433829) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x10413f) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x15629451883) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3cc718b3)) (.fork (leaf 0xfa1ec3985b) (leaf 0x145683286))) (.fork (.fork (leaf 0xb215429815) (leaf 0xdf5b736c)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d2394628a5)) (.fork (leaf 0xf61d439853) (leaf 0x12d653278))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc2d7e23c)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x5602c)) (.fork (leaf 0x16625c49883) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xfbdf025c)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x1da1b435865) (leaf 0x11e635270))) (.fork (.fork (leaf 0x10c145) (leaf 0xb1d5c2b6)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23dc798e7)) (.fork (leaf 0x15224444809) (leaf 0x14785e))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xecdd2254)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ea1d439865) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xd1d9c244)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xee19c1b827)) (.fork (leaf 0x1422644a889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x107607262)) (leaf 0x1ba35462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 5 3 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(prev h 0 4 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 17 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 24 7 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1be36c6585b)) (.fork (leaf 0xf61bc3582b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ee3cc5b8b3)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1021fc2f83f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe5dc4250)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d239c63867)) (.fork (leaf 0x1e61cc31833) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xc9d8c240)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x18620c21803)) (.fork (leaf 0x13e2644b893) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x101dfc260)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ce394718a3)) (.fork (leaf 0x1de1bc35867) (leaf 0x125e44274))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb9d6c236)) (leaf 0x1da2f45688d))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023e46c8b9)) (.fork (leaf 0x19a2b44888d) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xf45e1258)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1e23b4668ad)) (.fork (leaf 0xee1cc33837) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xe214426849) (leaf 0xd8daa248)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xda1ac2684b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x10ce12422)) (leaf 0x1ee35c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 2 6 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 11 5 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 26 4 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d21c434867) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023e440879)) (.fork (leaf 0x1822844f891) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023c4748b1)) (.fork (leaf 0x1021e434839) (leaf 0x143856))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xdd5b3364)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ca38c628a5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xc0d7a2f2)) (leaf 0x1de2bc5588f))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x85)) (.fork (leaf 0x16228448889) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x10aa13) (leaf 0x12e8ac)) (leaf 0x1a23346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xe21b43582d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x102145) (leaf 0x1ea3cc728e3)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x14624c41803) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xeadce252)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfa1d439855) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x122814)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x7a0d416825)) (.fork (leaf 0x13225c4a889) (leaf 0x150870))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x105e04262)) (leaf 0x1ba3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(prev h 12 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 4 6 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 21 1 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 16 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 24 4 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ba36c6589b)) (.fork (leaf 0xf61b43584b) (leaf 0x13683c))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1722dc5a8b3)) (leaf 0x1ca2b452825))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe3dc037e)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1de3a473867)) (.fork (leaf 0xf61cc29833) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xc7d8830e)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x10e195) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xffdf83ee)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x2023846c8a1)) (.fork (leaf 0xe21bc3384f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb7d68236)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1ee39c6b877)) (.fork (leaf 0x15a2444688b) (leaf 0x149862))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xf25dd256)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1f23a472869)) (.fork (leaf 0xf21dc39837) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xc214427811) (leaf 0x124818)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xda19426845)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1538f6))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x133836)) (leaf 0x1b235c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 22 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 2 2 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1c23646a859)) (.fork (leaf 0x1d21a432829) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee3cc718b3)) (.fork (leaf 0xf61cc3585b) (leaf 0x146685286))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xe0dba24c)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1e61d439853) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xba14426845) (leaf 0xc4581300)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x73066)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14c868))) (.fork (.fork (leaf 0x10218428821) (leaf 0xfcdf23e2)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1da1b43584d) (leaf 0x139842))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x11a804)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1922a444809) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xee5d53a8)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e23a4738c9)) (.fork (leaf 0xfa1d432835) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x123816)) (leaf 0x3643c85b0b416628849032))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1622b41882d)) (.fork (leaf 0x1b22844c889) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x10960b264)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 5 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 25 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ee39c6b8c7)) (leaf 0x1ce2dc578a7))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x2022043e861) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xe75c738c)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ee39c71867)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xcbd9031e)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x19222424809)) (.fork (leaf 0x16e27c4b893) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x102dfe3fa)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e639471863)) (.fork (leaf 0xde19c2782f) (leaf 0x13b846))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xbcd722e2)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x15e27c4788b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12d82a)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1da3945686d)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x12589a)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xea1cc2a853)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10de14426)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 3 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 26 6 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x265c33e8a290cf510d64d18193086910e613382ac86030c044cd443589aa130a217c7430e4910ae16c89f305a9109e18b851281f703ec317899c884b12fc4d14409933a0f8c1f580a308120aa21f2c28d07c9107e3fc82590ffd107608b83f68837266408581d688331adc35e83ee88271dbc3fc4411900228fc3ff440f876a101e27b84ba880b216c43089ae880713e44b8899887df20241f743f390a2212c4d743f1860e0c2413e430186021f8c1f7c80d05590f96143827c87b31a7c513869887af26644d184bb00b607321eac7a30f4e0a5a180c99b0fbe099c3f142fd86020bf413e43cf860a0c0c13e43cd85be0b9415443cb9c2e389a19ac33518d50f2619a8c68878f0cd463343c5866a31921d6c33518c505560aa8b7c875705545bd43a782aa2de21d0c15516ed0e7e0aa8b74865b0cb45b7439d865a2db21cdc32d16d50e661968b68872f0cb45b3433186622d421cac331169d0e4e1988b4c87230cc45a5437d86622d221bac34f15f10dc61a78af686db0d3c57a4369869e2bca1b3c14b15ad0d1e1a38ac686c70d1c562434986922ae21abc349156d0ce6554835706722a6a1afc357152d098e4c88262849b263412640fd931a03f2043c991010d012e4c8804a8497092c3b4899c86bb0a0c223435b88e611f44cf83598c6a1a721a8c6a10c4e1a0a1a6c60f0c2226ba1a2c99d0ec6236445143438ec623643c2433f98fe1dcc640433598be00046304331968a0b1c5a3432d96c62d9408cc6410c86266408c899e863b2d4c4e88b5482ab2dc417c8b728017002c5908b3080170d640aa834f15f60d04576834d15ba0d1c5668331065a0cd419f8343063a002c7128e2314b9002e0058a6a863b0c7453c434386862a0a19fc33f15210cd619a8aa0865b0cb45584331868a2afa0aac34f0682052c1a38349161a2c3c57f8af915d22bac5708ad9158e2ae41a8833906622a6454d8a9515120554543435195520d44552435996222c7a1abc357150a0acc543435786622a221a8c5f913290d3e57782dd15e10d060a5834d15b5052e1a7835106820ce41988aab155a2a9454c8a9b152a2a240a58a8686a30d2455d434f868e2b221a6c34d06920d1455e434d868e2b2a1a4cab300062ad21a3cac1058a2b0a1a2c32d06822aba196c335065a2a7a19ac33f066a2a3a19fc343067e2a021a1c343068a388c7108a5a868b002c5344343863a29da1a0c32d06722a72196c335065a2a3219ac33f066a29fa19fc33f0682388470f8a588683002c533433f863a29d219cc32d06622a2a196c335065a29f219ac3350672387c70e8a568673002c5324335863a29ca198c32d14f60cc419a8e1b1c32294a19ac00b14c10cc618e8a6e865b0cb41988e1d1c362952198c00b14c50cb6538831d932229b2005c98d14bd00260048a1300150c6e0048a1100150c5e0048a0f00150c360048a0d00150bee0048a030015001e00489eb0015001600289bf000d0be600289bd000d0b7600289bb000d000e00289b9000d000600089b700050b1e00089b500050b1600089b300050ace00089b100050ab64c9898f13550aa64c8898d13510a5e4c78993134d09f64c68991134909ee005898b001109e60058989001109de0058987001109d64c0800a84e725dc005427192ea002a137c90d001509b6437800a84d71e0c00342698f02001a133c77d000d09663bc800684af1ddc00342458eea001a11fc755000508e63a9800284671d3c00142318cb2001a117c657000d08b632a80068457194c00342298ca2001a113c64f000d088e32680068443192c003421f8c92001a10ec61b0005086e30c8002842f185c00142138bbe001a0f3c5dd000d07962ed8006839f175c00341c98baa001a0ddc5d3000d06a62e88006834b173c00341818b32000a0bec597000505ee2ca800282f3164c00141758b1e001a0b8c58d000d05a62c5800682cf162400341618b0e001a0afc585000d056e2b5800282b315a400141578aca000a0aac5630005052e2b08002828f001c2af80048287001c2ae8004827b001c2ad80048257001c2ac80048253001c2ab8004824f001c2aa8004824b000c2a980008247000c2a780008243000c2a68000823f000c2a58000823b000c2a48000823700242a3800a821b00242a2800a821300242a1800a820b002429e800a8207002429d800a820314dc00440f387260022076c27b000903ae13c800481cf09d400240df84e6001206ec2710009036e137800481b309b400240d784d6001206ac2690009032e1178000818708b400040b184560002057c227000102b610f8008815704ac00240a5824e0012051c1250009026e0918004813304840024097823e001204ac11d0009024e08d800481230374000408f81ae0002046c09b0009022e04c800480df025c002406d812a0012035c093000901a6048800480cf023c0024063811a0012030c08b0009017e037800080bb01b4000405b80d6000202cc0690001015e030800480ab0174002405380b2001201cc057000900b60168000805700ac000402980520002013c027000100960028025000d008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1abc0c18b35166618340648580887b10f44d044c39082288442344bf9346130c50084be813b0b7404e460f8986268a25dc4bb1345131626289a287ef0fdc4cf46058e1a2662301c7091331180638589988bff1c1c4cc45fd8d0a265a192c325133517ee00087568bf30c3448845f7914226722fac8cb133d17ce469899e8bc323344cf45df800a1e122eec8c9133d14be468899e86370c6c29745db8fc2266a043c4b3010d08d600082348bb31f8c4cd45d785f621c21f1c3e31339175616380e086470c8c4cd4327864e266a194c3291335174e17c865a8ba30b14038402f856600ba1f5c3eb13390f9e1f3899c87d30fa44ce43f987f2267a200c401133d0ffe1ff899e87fb0ff44cf412d85f204b20a9c153132d01960018064829f053c4cb443f887e2682221c4431341110622089a0844b0b1c30e41d183a226620e9c1d31331001e003822483ab07544cc4447888e26822e7c8a313391736452899c8b971a044cb45c98cf6265a2e3c683132d16de33e89968b6b229c4ce45b3863625f2004c009130916c644e899c897b12f44d145af8c0226522cfc2c50b3d16b630289948b5717ec4ca45a98c0626521c9c5fd13290db62ff899486930e4c1b68b3d162226545908b27162a0d2457e85ed15fd0db6590836c8b4f30c41018c2e8b47348c2838d248b3b1c8c516872682a305444cb4227932e136c11386c107dd166e41f8a41108916665d986a917690d663508358843f0f6410f86a50559165e02b82a88ac31584553436d86da2caa2abc5571bd516562ab8de88aa7154c569454f8a9e2b8a2c9c1dd03b60aa412182f5058116460d989d3036d163e66882e719a516366028717180d162e691880f1a49162643189948b0f0ae406e82ba8b0b1d0c2be869e8b031ad40c382ad000a0aa22bdcc450e8e310a2bccc13182a30146038bf913d22fc22bac705133115c6429884f05060ae22b7c7430e4115b62f587208ad7045c1ff45698582270c15e4445822a1cfc4cc443d888a27dc21e43f387e621122b3c99d048e138c1f145659016201c4d74407880e268a060c0c1138602f22b1c47b0262112224ac5c50bf50fee24a89a286e318fc34a436781f214421a7c99701f207fc0a84341866e203c4cd43318b060b5a196c99d0752114c1f1431d87f6267a07dc2b30ad903e607c80fb132d05563d787ab052d052e66882f319a5029e4218a45107d002e18e856302aa0cb41a38b6106620dc41b3800b02960d041a78b4116862c442b28afd1666029c567456595ae2bac2b28aff166a2b842f989948acb2be45738af716162c6c5908b2c86cf0d9c5838b1116310dc6588837116362cbc0058b428ac704dc5c5431d973e2e742b18b8d063a2e3a2b1c34716ba0e741d58395826e2e221a3c3950ac60db4597834706e22c722b1cb3f06da2c84595436d868e2c4458c434986722c0a1a3c33906ce2c2219cc36d0ac615941a383490ac20ce22b2c55315a9158e2a78ae48ac3265455285831545157e628800718a515766468005191d156e64d8299193915666ac88651aad119e2338559133a36ec47f8dbc88cf265c6dd84671b7915666dd84571b79155e6f382f71bc91556703831b1c110dd670780091c210dc61b38b0b06ea153c1a08ae886cf0dc42aa855306cd15562a78ae68aa72b3c0418ad0826f2dfc09b8b7f0cce2e0209bc997170204dc4d0433f990231fc19f8261133d15460ee807b036507360e689988a9f2b7c2598ae08a9b1d943f3454b8c6a1a6a2a4c99d114628f445245478fba266a0c4c1891359087e34a821f0d31075e0eb899886bb2684239835c898313044d14545932a17ac2a1c7430bf5136e33f89968843267400288f108410bde26d89a285eb07640ed81df05520bd417b89ac8323063c0c8827c84071ce410189968a83113422c89ac8a7f268422e8133087d14f64e581b48a77076c07881b689bb13740ef81b285ef113417b82c08a730f0c1e0827c8a6f0b6c435899485330a644d041a9932a17fc0d485fa812b267c04a80ab07f914d61e682ba8a671f7c4cd4531913e2672296c1db03a914ae0e681d3012a14a60ee82a88a4f1ce41bf8521810202e228ec2070e45144e6cf88dd1b4114460d889c70369115e22b89a08a1f268422289fb087d143667c87cf19f5142e35f86bd135d14263c382968a0f206c40a82ac8a0b087414b450397722f3a280cc0503c2301a27fc76f09f7200c50d87fc89f3197c39544f193420ed423984c889d71f9c4cd417b8b8205ec20844e982f2086c14b44e7875210d2272c9a1076a11d426444e19006287440044d78c4618721adc47b06b5132621e89a08973373c1868dd0896f367c6d088e711d20ab225ac863082112ce2e38994896333d468544ad9ac60bec6b2449f9be2127a255c9ff0985129e387899889470ea425e4317862e37ea24fc3171bf10cae195899a893b235c46a89ae89330e942384495898a279425d448f919e267a246c601142e180a113c9970cfe089c33e448b88e60b5a244c6290559121e23d82d6890b13640c984c089071b1c30e447789b21302238c9a309ee10d2044c96d01110cae19489f1065510e60f2843888d31a8c35389ae881b367c2068da088cb205c4d743179bea0c5c6fb40898c7e1c1200cc0190111118631c829684c7098c227c773133d112e10982ac8877) (ReplayFast.packedGroup 6 0x2ccc3dfc0c9019e0aa23dcc225052d1ed633389968f67346c698407380e617423d7cc6d049231ba3d6c473088d04be024812e84bf097c11a47a587de1ffa0b8c5b702e2171a3cdcd850f2b365c6d3478d86820aa23c5c6dd0ab20c5c32a8395093e0eaa3c2cbe317f11c3638689a0889726542e287ff083e112c2d747838ae60a5a115c531045616d22d6c5ad14360db23c0c9a108aa143a3bfc4d909791df62e0859e8ef7266431f85c512da15d23bcc73109f1092e04f80a104f90926125824913351dde22e803f05711dd60e889d503a51dae14b875701f5034e23e844081a3034c06889ac8ed319b4390476393460bdc0c984c08eb71c8451587268eb3265c22e80f70eb204d40a84759932e117407b823d0ea605423abc66b0cd20a5a3aac66d087d1d4e099827c8ea3199433182968e9f15cc07d474d80661482383c09f0e0d1cd615d89ef057d1cb60dd81e70b5d135e33184d68e3f266c3b3864e8e3b21d443b82968e2f04c44cb87310cce1caa38ac4530e19064613e819101c11c3e46c88db05591b9614480a10dc91c3621f89dd088d14860ff8520841f083410789ac825f00cc050812f005d1c2e4d184d903321302242c48513451c263a08998833706740cd827c8e0f07fc03a80b88e0b1d1c390420b84161c9a1dfc3bf077a09f237ec08106491bce123846305711b9601a813b005d1b8e2f1859e85370a6c14e827c8703214c1c0899a8ca3214c427845d007e0aea327c99b109e14ca326c65f0e621ca2325c66b0be21c82324c45313420e8c1ae464788a60a0c22146459afe36421e2cd731a9e0f12320cd291a7518be67f8d188c4b33fc689462199ae33b230ec33f1981186e6568cc08abf32b4663455b8abe156a2c0cc0b183d15866058c248aaf2f7c5fa455597be2fea1cfc39f179d04de09b8baa8a4b2e4c5d543ad826e2e921cdcb9317490da61b486511a790da61b4864f1a550da61b4864d1a290da61b4864b1a010da61b4864919dd0da61b4864719b10da619f864519850cfe19f836907360eb463a433f867e32ba1b4c52506d2190461b45258a4618bc61045238972188460644b9890618745fb44838906186c5f04483873e15845e8439f872e0e7c5dd4397826e0e5c5d3413786fa04dc5ca438b8c2a0e2a240c6af03061602211c66910ee0b1c31d862509050e3e4bc885884ab0e3c12a4051871e0142129c48104a5013e240804e84cb1494132435f8a46108a127c523049d0636291818c81ff148c07f433986722c9c1af855516750df619c837d09722ca2233c4670aad194e32985568caf119c32b46dd8ca6195a36dcd9d1b591b666cd8dac8daf36746d546d39b3636aa366cd791b151b2e6bc8d888d7f351c1e446bd9a4234da35ccd1f1a6d1ade6908d348d63347c69a469b99ea343234bccf71a191a3e67b8d0a8d0b33346714683999e338a340cccf19c919fe1dd8cb88abb157465d433598560cd233ecc2d0669190e61686428cf7300c60b46779802305a338cc03183119765eb8bea8017002c5e3465b80162f1219cc65b06722c1232dcb01162d0dd66ff8374875737f41ba439d9bfe380a1cacdfd1c050d1e1a38bae86c70d1c5d6400b868e002c5d8434986c62e5a1a3c65b072a0eac1ce8349068e2d7a32dc363173519661b18b9886eb38041ba43179be60c5a2abcde30aad195e6f085568b2b377c2ca46559bba1652233cdb908cd194e6db84668aa736d42a945599b66154a2a7cdb10a9d0f266aa83c8878f354c1e344ad9aa212b42ac8d5c895b12b46b446519a4e193e688864d99fa192e675864999aa191e65f8645867e32aa1ddcc7b0775157663e83ba874f31e41d343a198ee0e822adcc7307350cfe1d6855b0aba31c419f8c828abb1574648455b8ab6327a19acc3f0669190e6208334873330f41cc457b98760e621c8cc390721157e61a8368875b19041d6855f186615ec623455f8abe3152320cc1d0c5f3024310cbf30c3b2f7430dcbcd0ac32edc1cfcba3072f04dc5c8437d96720d7a09bc555026e0e7c1cb8b57166e0df209bc1371705155659284b996022c4a1abca9506ad0f2e549835686eb0f2c1ba85551c190dd61ba8e1487970f2c25c85551c1512e61ba8e1288cf12e46e684671b8512e625c8dd68aa7154c6e584671b81154e25c8dd48a9f153c6e484671b7d153e25c8dd287930f242ac8d60879312b46b643c7878e15646af43c7895a35aa1e2c3c50ab2356a1e2c4ad1acd0eee1dd83c5067e322a1e2c55d19310eee2ad8ca6874f0e9c1dd833f19110eee2ae8c96874f156c65243a187420e9c19f8c86874f157464a43a18ab6328a1cdc39b07420cfc64243a18aba324a1cdc55b19410cd619a839b0af6313a1cdc55f18b90e661e483990af631321ccc55f18b50e461e383910af6312a1c8c55f18b10da61e283690af631221b4c55f18ad0d8e1b183a706922d6c1cd4363826e2e1a1afc35f07420e641c88b5886bf04dc5c2435786d2153c2a9836306ae0d7c2b043af8776267c1d78879133918666e2847d1b8d185e6a68d4b0c2e352c1c08d4c8c2f214c4cd461590d6265217ac1dd05e914ae295899881c30b1c09c811101c1152e350854a80e30b1403a80708a7b1d0c2b6453b83b603c429e853a89af0b1c26b452d9332042c296435186a2265a1a1c0050685103e20789a28c23))) (q (ReplayFast.packedGroup 6 0x15e45fc8c27181e15ec61183a7072232d41d08cb1199623ac65e8a011a721ef42cd84af06060c144878299121a12846ed858f195222045ed8bc906922bfc1be85250fea2f4c5f18bf9181e308c1c883a1196233146878ce9112e2f545f38bfd0af2309c2bd83a7196a197433b83350cfe332c34084b10d62185c36683811bda336c6788d031a2e34b469f84ad111a361c41a80ef048e216c13e8d811afa0f7401a82b8906b26746bd8d811b321b6c36e8317106a127c32a887b0ab1243625784971236245c48689971332241c32f89189237125c2578023003614a428845b3929e16ca48cc2030e4a28d439149178bd6265248ac40d096e267a489cd2d1a1e345a320c6410789244632f873f0e51243e3de883e921b01ec257849703fe06ba485c9a108ba242a0e9c7250e461d1c51a81d28a131e24284490b8cda110a484c99f0816043c18e4907835e01b40da490193322fbc2c688f797f2303a479c67f184e1a142bd84b1074e1ac465a861719921b2c66f86d319e61b7468383171a3620d4698849f1a8619541e385590f37222c3cd46bf9b2e1afa475c88b078e350c6988d1b1a0e219c679452983b614a2263c03f03fe02da1ffc09d03ba26621fbc2ff09b2131a06dc3f701b60ffa3a6c37301421d32474c99d0c5214c2473c6a10c661a72472c9a309ee064c25f48e39332208c110844a811302244cc48e18f6e1eec14b48df8f76170c2cf427f860608ec13f823491bb00d415c4579982a15e45f78bf8891b12344ca47f78fee1764156444f840e10ba130c261089d234e15e89ed0575015e229853480ab015402b80b691a3222c6c248cf932e04cc45348cd8e6623e42d948cb93da0ca2464c47b0c8d105620a88dd133d23062f885ef052d22e604080830c9d22ce07c85b091631d042ba48a9915226722f9c99f0be6289c2f048a7932e117445348ad9056000c1544773933e0b5416c847d0ee61772454c5f7144616d2453c03f02a114d614185348bf71dbc2fd47718ede1dc2452c0e9114707fc0d748a186fe1dda44fc0ef07c51dc63b883f682a70dfc0a9489d8cce110a44dc207035d1ce639c803b016d226632f842e8efb1cfc325464d8e7e19322f6c5ed132917962f2877c830f02e403580ba83072ecc5da8183030e0aa244bc659068e2f0c5e0882f0a49054e1238453057102660a8809902a5026e0d7809b0365225612082c0912723fc14184408947268c26984a28acf267422985668e17268c44983c30e1614e2449c9a309b2183c2628197079d1c2e1e7870a91232c8419c48378e8e1cfc0ea478b89b20c9235fcda70ab21952217c5eb085d0f2e1e5878a8ca70f2c32946178c2e1afa1e2c8370c2e0f122a7c3cb0a9d12b630b84ac8cb3186432c455b8f5e156a19fc6190f5e0d5c19f8cc687431ebc1d045238c320d5c2918c24874f1ebc1d3467f8f5e19fa1b1c61906c50d2630c8348826f0d5c30c8136868f18641a3461d86ae18643d7861c897318641ab84b8875b0d5c30c83ac911f0d5c30c8523183d0e7e30c8357073d0e5e30c8357072d0df630c835706f90ce630c83570671120e30c835709062fea32ec00b0cb91b761e586dc88cf0f2c23346578796195a2a9c3cb0aa515661e585588d9b20dc36646cb906e1b2a1e3c617078d0f2630b8d490791223641b8d74911720dc6bb4889822a1752443c11703a922162808c1289b7265c2fe8a2309b5220e4d0847b02761322440cc0503ea301a145c2e500760afa142c285051609f243fc5bd0ff921f607c862d036d21ee6d38da90a26363c6c948799b3e20ac6d0487386ae18641cb85990a0521c615d886f85c20b8c4d645338102020c29940bf8176271c05f486d93421174098844290d701ec0ee81b68a4300fc1bf85208727138c1c948678b1e337a432c58f19b5216e1e58d990c021b6c32b855910b30c5c32a849f106920ce2ff8a2f0ae9196e46e8417133d002e30c865b10b22e844238833001521661b1800a908f05dc5c64837934235bc1d78d708c332d4c07c8b54879718644d0435786ae01041e548359c0a0dd2419c349068d16fe2f285bf0b3d20c60318061017917a62f4857f0e9d20be2cc8b8e905b11cc1fb404581ee0542018c045006200ba415c8f311e20ab207dc5e90afe03ea414c37306d5209e2f285e9052d20964b884c4806700cc01748238b5e05842d540438062010c017444988ea112222bc457133908d612e8234806f00dc017460b81da0cf415446098c1618244d7482188aa10fa40fc6a10c661a7a313c5c50e210bb617682a886a3265c350862706a228542fe4073810a01ca40ec6a1055918066d38da9081a36346c94393810218020e7c1cf034a0e4a40bcd931b451fde6028719180d1fd62cc8bbc86732c4419c47f399b61fbe6588cc48d772ecc35d8bb48fdb367c4798da080a702f402980b882ef2ecc0bb8bb48fcf0fbc27d84110eda1f9a3f5c3ef09f51f9e2dd82ac863b267c18e89f307fd1f9640685bb0ffd1f8e6c08d928e371c6c15647e180f607ac2c8416786e218fc0b347df97661ad45da47dd97b62f8a253c9990c661a7411684a68faf26643198605045a1a72300c0f7035d1766602871b180d07260e481a50bb1088630082210ae9079627581e50a651f1e12f87f88f8b0a54147827c8f872ecc3578bb482cf059c34e47c1966a) (q (ReplayFast.packedGroup 6 0x110a02ec4ad17d218645fe83350fba23ca02cc05900ba0732347ccb11996219c3408cf30d1e341c3588d1b0aba34c4369881d0f360f2a433cccb10cd1f7660985790b1a1f7220ac4150cb60aa21d7c3af134124be22f84530a911f5e3e98a4d125d129e4cc84a7143a1f5a360cbb30d822ed2489c501181d1d564d0865f12261d52498c45f08a616c20d0c65b034108be0b8822f0b8d069640681a510011346268831a8fa71f4c3e885b0925f1f4c3e885308bbb267c2ee8a4d0be924b6361864c92571d2c31f871082973344669814b05d924a64d087ad13b613c2493c69f0d3a160c23e82d0924b17f4491ca150b8d24863978737135d247e1c0884f0eed055e0ab84da923b1a8c3538404915b001415641a1882a22b2035c06b034102d64cf882d08e6025c20040b3816602d415c45bd87de19ec2de8410865b267419684531237028c1f549178b8216aa416c82d133d244e22e8996921b0f3424341df83be07644d642258c7a089223fc99f08fe1072256cc31040e30ba1a3c4ad068e241c5d44347868e2f02483cbb3176a27845d048ed8b62232652685308c1b183430982ac815b06bc05681b09113063c1dc8888835b278c0d6488d8b8a208a1b7c36b06f20dbc4d6488b8e7e19b4390441d933e13dc20e487193460f3c3bf47ad876a1eb241fc99d0bee28ec2e644e789ce268a2f1c5e30bce0a5a408c7f914861fea3d7c2a90a5201fc030c06b0116018404e4177971e14944cb8bbd177e05dc5d0839a8ee7142c26d44659022119238ac9970d4218a42e346cd836a241c05283cc8b07160c4ca46cb810206ba33dc3ef055a1db44014671980a07c460346198cf619c46028c0717fa2fc44f48bee84e314c413885ce8c2f150443843c58c2e0f121e4c3c907890e861e486ca87230e441d0436386c62f02256c34717850f1644586cc8777222c6c34369895a34a46a04357878a1ebc1ab861906d10e9e1d387af077632ea37ec3a7196d1b8e1d38cb4895b12b444643c79a8a0f1a27ec97109fa2662362c42b0ee51a5e0948696877f00541df466191922682271c99b09c61bf22f4c6610bd1169636485a50dc5191e32389a08ad726841448714877b267c27b856a85230a4441f427f877a09fa2f2c7bb0bc9192632489a0849b092412645258cb214922d3c6c50b4d20ce419899891d713dc4cc48df934614e425e489781ee265a43dc3b5133d216e4d083e508a610fa41fc3b7046920766a183c68feb0f5414b823910051a5e34b899c8eeb1e9c2e08410877f0efc11a46978e1e18ac2fb43b187620ecc13e45a78b4a237a2aec6170d9501a650087bd00d2162442243998a26267a19ec397073e140c0bb8ba080d312bc24b890d00d2265c4e7806b070201ec26341d388ba21bc4694067867a162c4cd406180c2019c0d941a180f603020a6cd2d00df223469f84ac80d324345008497095e265403489cf029a1ef4035807b016e0e04431884480d312bc24b84a10cbe01bc50084af092e12843de865f1bb606845c6899503a632f42d38c1b17b62f2457f8b210672225c5ea8be70cb214943fa8bd317c62ffc2bc8c270af6220432e867b066a0e9c2ae899511d61ef46748ded1a7224643a08721162201ec43980690366155469181dd181e2fbc6118557072216041d0855b196e32cc6648cc50d02219c67986970eea218c41f41d397e2169c60d8bdb17922bfc5908339112e2f545f386590a4a1fd45e98be317fe15e4613857b1102197433d8335074e15746f68d2310c621140e98cf91a1e36bc1cc406f80de01a23bacd7b0f7a33a440e8d7b0f7a33a43c48774903b0df43c387759b5e32a42c7861b19b618846788d051a12347435b8d310c2e350c36583c71116361441a888d095a244c69f464386fa1c821ccccbd1af62bfc47588810b4e2f6c6748d390b3632a42c78cb516221a146648873096215543588c0f0c2e308c3658391074232c41cc442791da36820d0ca010f7a06842c4884485331dd44cc408b80de02340d9406b80d6022c0d942038d4a20720d0c9a10cbe145428d8a0100f624343de84af0942125c03481a1084e0a64101842f13290a6650087bd0b36114c4878299092e12bc250807b0c86145428d8381121a03bc0d981f303d6030401a805f04fa08f443782c083431624487859b053201ec32189a108a60e040d0442790c626521bec6d10d9e0a5a0d0c735057202dc1e881a103f6109c43741d39b5e169c588837c80d3023403481d28c87022c03181d38366080c0e9422f845e0ab21cccd7b197a219c2c78cc519e6336c6838cf11a36340c6988d171a8634b41e38d3f111612b46c2888d10690df650087bd0b3632a45ed84af17922bfc475837d112e2f545f38bfd069214943fa8bd317c615e4613888117f2303c6118399074e32d432e86770c8619fc1c883a11962332c340833d10f633ec18c8d0f06060c1448782990702243467484a11bda34e46ed8b2110e6155c2c0855b0abe338467986970d62185c42d43ff896617141ff485b995232f42c7861b19b618846788d051a12347468b8d311a5a350c69f83c7095a222c44686cd1b0e20d442d80ef1b0209f46be803507ba0ae219ecd23067a3492475c02300421f0243dcd0f14021ef42cd8ca906922bfc4408bdb19d212bc5e48d3906fa225c29287f517aa2f4c5f38be317fa) (ReplayFast.packedGroup 6 0xe9a33fc67d0cfd0e7619a867e862f0c5c1ce4395862e0e5234dc9870d3526f64c38d089317261c683436386c6262a1a3c347131515ee614857a93132efc4c4405d8016017205ec207017926d64de89968faf26d44d147ad8fae267236fc7ad13411a5e09e8696877f00441df463d832a1b7a247c48f133d135e36788770c7a135a07ec0f901f925f64f4897c92f302344bc4945928a25f22e1c9990da2170c39f8088945f15f41b64a2d833201d40d74a05966a2ccc50287c0916326642e288b08c63267c46d8631091d28a626a84bc944f34c46878d1a944b100c408488f8e82208a0fcc9ad03f214ea2adc88f0ab527c66988d1713e1288e2b28410938b157469889c4944314a40ea49a78806269a3a2c9690e8927a64f48944943b343c68b4a0d87de1c3c50682ac943303e40d74523855a001429443918a460e421d8c4d5076212f250acd7b1a0a347469883a113820f1c6968d0f1a2d1ebe29d84d90f5d27066c6899f133a35ec28989c08f2b1b4c3ca4a138a0615524d5c13d135528462bf8694893f368c2ac849e941f17042464a0d8eda1d942ef4833933225b42e2874b0c7e20ca0bbc1771311263666e898c93d3281c60746118a0618445da4595966a2ccc4f487c0893f119c2a783170b2a0e7424f8374940f16345f84611971e18444cb45818b02156a502c0050c19244e48989988adb1d042b64a038776365a2c0c9e10b0127fe6548cbd0b1e26c24feccc513d927e64be8501181d1846281833d0c222eca4fbcc270af510566cf84151b4109ae07b826a93e72ef44c4489585be22524f8c81d1a5a23440378834890312045da49ed99b626324f5c07b079927a617c860c869b0d34387405580aa0aa24f3c081065d27961cd8502939f065c0cc827c8d7f346c18b8d31073a20741ba88d10d7e127a0d8c1b1139e06ca4f1c50317c92786281855692c3165424f44ad92c212b24eeccb31989276666d898d1a052196432898c93ab25d400287f692fb2f944be49d387222f94611897d97de24045fc897c93a3345c0a649cd97f224d465849cb98460e424e4c50317ca2fe24e2c81d0da623446cb8da71387156442c404b8b06012a100c20109a11fce3f9898c88c7267426a80f708c60ec41f149c18da623443cac795079526fe6cf81791b4126f635086290b9526ee2dd8410805f00d40174385840a0e14268489f933a135444f49b983f6001a4dbc2970b4b17042d249838e8615bc51887248c3b18742c784ac86f3260c4ce431b86f20c6a4dac4ef1367133430749b18c3612b24d5c12707de16ec25a49a986ee0ae2251c9a305fe128a3a2c74500110f9e1f3899c934f12cc408421f86b20ab42be821e837b06f40d949a58eda13ea43fc80d10fd26465d089908fe732f4654858f0fe5264e103872a93230eb4281882f0679219665e8cb3198a219235ac8690011041e0ec81d681c7041c07145b5933a1d942da46af8d5e1ad4156488981d222224c7c57f052d25d660281f1180d1a6643188488bab03a42ea416182c205d434c477f93460bfc3bf497382ce0ab24a3c5c512da204232ac655093d221623c886e90e7081c391468f92e625d4347405d92e625d402e433d910a251c19e435792e6251c4428356906b25d441a4621910a251c43943cb92ea0f2a256c9730c410cfe4428947095a0cfa291c947110a148a34dc9730d3512c64b984b0826f251c09b461d928e221430e44b9928e221425c43ad928e0eb2447c947110a223a1cfc947110a0e7a1cbc947072d0ce64a383388a0722142814483910a251c241465d910a1972005c88500162f5c5f6431792ea0c5a24fc975093d26364b98cf0931722145ea4989910a2f4a4c3c97319e513164d184c513ce12f24c2c99f0c6a236c247498381ee13541f1498186ee1dda42cc9750cae21624bfc50117dd05e620a82dd105505564cd899d0ece087414b815502f21c7a10ec21b043a14c24becc1117b6155a2b0c561072125ee073832292f303b405582a8927f1d9c49f40e381c617524bbc57f0d3d0ade23182b692eb25d44cf8ded12de37ba4bacded09fa37ba4b9cce70f7a33a20facbff0af107c60fa81f1055122165e4819517951b564cc8bf117fa22121f5c9a309a60bfc25e41958daa06544cc43e787d6274c1f349339a5a24ca01ec03d05ca234a4b8c7470e49259e01e853492cb23446cb48dd86fe23724b1c6e712b116d64ce88d90b690b0e1bf82c28ea704d43a949618c36257e2c0855a80af0aa401d805692bb267412384d307d50b0e01d82c284d3267446c88a884af095c13485f292b32f6c2808be311ed09ae26a81b484b3096413585f292af07fc43547fb8ffa29243fd495588be11022b5c9a10752147c2b5494b88f60a0c168494981de0382448c891128f2bf42f68afe928b2f945fc89128987213c0aa84c292871b8c66444a389a60ea425189e70989250636386c9052d07ae1e681eb10dd151e4cd8547148a176a49fc99b109e13aa2f4c7890bd11fc622e84408fd30fbc3f487f11045123e2478a3f0a5d24f609c813b07e124ee09a813307e124e631485488ef726643a5877a926f268c1da88e4926b0e446078c22926701bc6c04391895a0e421abc4ad06ad156e256855a8af712b42bd467d895a19f219ac4ad06691876256861c899f133c18d48f38cd214f23cdc9a1076a)))) (q (q (ReplayFast.packedGroup 6 0xe04654806502c60164012802301aa243202cc16f00360074172803b00ae0aec22f809d1a1e267400189990326058c67c850117e2224432c8347001619dc0318b8d14e62fa436a867f0b1e376c12489ab0e1e044425a84b3025a016204ec99f08fe13dc08b840f015e0f5c04e416f9332064c032816319f2218c2f5859b195214045f888910cb20d1c005867700c62e345398be90daa19fc2c78d391bb614a40b7847b13de111a0b7cd0f0216267402c899e82db098416b41658ff213ec40783fe82c70c7c18c84bc813b0934187824f0621019643185eb0b3621141c0899903260064124847b0a36145404e80030036007400f82e50076015c15d899d08be1134032899f077a11fc0968261096620044068162813b26640c9847b02ca006404e802500460354486409d90c617ac2cd8845003234e404e4165933e0ef450f810a82c720ac088406585ca267401d801d0036000c4cc8193049226ac3878111096a0194201816509f501962598999053207340ef80cd02c601920b2c261121904b64cc84f7022e0732088c99d0f960fbc31485b081cf081c26d409d9332064c294810b1b1a32a42808bf11622224432c8347001619dc60d839d0b1e11ec4368b8d14e62fa436a89f70dc61a0c6d7858b1a1e0e046ed8cbd1992337c34d86b10222266429485150a36064c26a8949047a198409d827d00ea29c427784a10806039c243873504c213ec3fc880f0966106c04e8070822326746bd85130aba1b4c36e83170caa15646d38d9711a220746988d1b131626f4286828f096a32c425989cb083625143e08b210c41027615480a90139039e151886f03f602dc0dc80c501cd042e4cc84f7110d039e07a82a88033197c00c40c1997a3322043c19503261c243ad40198b0617ac00c899910c60fa2023cbe311ee272a00cc0470b0617ac23d8193010e11ec00c816d0991021e4cf83bd09ee045c073886307d22882031c45d0ac501666c68d7b0b16144c60d8a74809311641c240198326140459083390cb20d1c00585831a7217ac6ed8c1b0a16144c00c84f70922343c6c6858b10c60fa420188450b362fc465486770b1e0e7402482410486037467c8d7b0ca22e345398be90daa29d2024c8510bd6160c43183e91356011c124852900920be4085841b0cf612cc25a85ab0b521dcc39e874902d20f4c1f085650a2204b447a873102e6089a024c0470a5217ac2c1886307d209241548059008e14a42f5858310c60fa402483db07c208f40c8808502c901663b984b302de075a00cc50b0a2a146c0c98049008e160c2f5824910c62114425885107021474296801905ee0f7c24b8063046e021c26685eb108a21442c1816f00ea17ac0e681d500b212cc0d184b50b5616a4060873d0e92164c068408784fa0644088819f03a9006621280b106320064212805b02de073200cc27d061e044418981cd03aa00640ee808694eb27dc371868309621ac42ae86d31af6162c6c685131b5e1b7418b86550ab2369c6cb88d1103a34c468d898b19be32f46644a738a4a16644f9477390a2212c43185eb096a16ac3e5873d0e92159424e88f5116616c4316851082cb05940eb4593861a1592031c5eb0a520aa4295807b00c612cc26384b50b5616a4405873d0e92159424e88f50b6218a443e83ef040e05a43b9451d8bd61d042b687010b55142e28a851b0326012402385830bd6267426a89491356218c422859b109621441c089ef047a090c2c9827d00ea0fa4538840302ca075c2598085096a16ac20f85a900ae202c3a482f901ea02ac33d860d03721cc40b4850b098e147437385fc82cb11ec0b2844294e3109402d852a87d31d0424a40ab933a03d428880ab07d129be13087f894db23fc2234a6783b6299a535c6670991217623d888314d213221f9c85d07e508be4ce813d028e18a411785b094d304e413e4a6781ea1442372c0490dc929961d48446943f039c29447238e46287c3944a63981e15ea0cfc19f034e1092525c6e3149529764488a5c94c300fc1bb80ba8117022c154447d88fa268252fccdf0d3516364af858d130d297629289f2914f265c0ff88a693fb17644408480906b35ec4c58d1b0d72157441a47f78b8a1ffa147ccbd0b1e27f211ac28f046901160ff80448c231fdc001897489bf0a243aa431b89be0c6a1bac9951642184218bc31706e9296e6ed84c509aa27021fbc19307ed281e2b08a070721245e3a186690eae178c48b4a598ea610fa52bcd2d078d28463a18a1094ab1bf466444cf87e21312104c209099d0dc639f866b0afe0dc23dcc7570f7111de20184768a5f1c3c38e852e911304cc444487390e606ba0cec19d081d294e04c82a893030a244c043ab85ee12f21cac3950755240648089ca8d5b2cd43068b328d571aac35689ae94a31dfc5048476949f282425e4a4d86720e6a525ccc9148f337c4c54a459a1e1892521c3f1080d11de17f84769477136404081b2946f2cd40688b3294670fc41b549b389da26ca4fccd7b0c8927c65ed8be30aaa27e24f4cd1d1a61270e4b586b4830b2ecc0c28bb4893f364c24f498797b612e44af897f0ab507ae406880083d307ac0f4886e890312045d941a19b3e06846d046af97661abc5da48359a0627c233ec3bb106a365c2068da70db6270a315c62b0ba508d61838234874f19f41d34335866a) (q (ReplayFast.packedGroup 6 0x248420c8156837306e40f44019932a1d0400c43ff84c214da1f0c7a1129a202c49f43df89b2279a1edc2c50b821f1c42e41ad840e06b21ebc6a50b950f4e4ca8823096a1cf42b243d1924217f21c6c3fb134e01c21c5c96d10fd0e164ce870f055e15243b1862908060d361f789a505590c4e4cc837d11610c4612d82a8861f17144cc42b1877e06740de42af933a1c3c2e685b509110aae43785410581071e1b681a902e501862948061055107160df81c50369070e0e381c30a2108360ed820c85470a3c41a420d83ba015a083c20d020d0a863148930819b03341544253937a1afa127ccb110ce332c4c586811a361a6c35e89c4835b06b444d4237935a077c0fd81b2801300244d14231919224c20f1c1e310dd08be125837706d5089e4ce8a6d12a618b447642238bde169a0f9c8630bd6166a0f7c99f1b1e103440b41d78bd61b0c3a0871683ab0f544db41bd827629a20dcc1f303de0aa20d5c3b51365069e6d78558801300244ca41a38c460d14156419f8bfe180c51a89988323109c6cf4071833201c20b1c99d0c52236c2e741118b8a0fbc3b6896d100903762e2882312da26743f2844b0e1e18a42d882f7075613140ca88e281ab25b44ce84d70b8a1d0420985e300331714411896d133a1f9400c40c381aa037416b406180f6018200cc70f1272112a004c019075226741da899f07860024061824b075e147c14985eb04920ddc372853907e20b140cc80750ba20dac25986150f4212d44d581010e82135c4b683e91046104c3878297115205643e5884882030a4c28f837706d6267c0cc80750ba212cc3d084b5135618542f5847b133202143a1899d02de208c38783ef11520be43b183cd080605b440840198bd6218c00c85c50e8205bc3d080090a3e0442057c223046217fa00cc9990326002428f86e5003213544a484ce8033002437283771332064c28f82930bd602bc3a18018815f267c23f88e50cbe103c0578309127a0d940c88449034e06ac157810b013a25c202ec5c10ff1006623d824900120a4c4cc85eb197a26745f885010a3e018c5c68349068e002c33b80490b1e064c0b18cf918361f5c2c58d0f1bb636bc2648447127a199c158844d07f6103c3928ca909ea2c84398839d146e2c445ed86850c4206e45f384b10aae1b542bd89cb0d62257c3718cb113fe219c147898b142900263d080190e8e17ac124847b050601741d780c3076a0ea44cf899d1356218c004896d0b8a05bc25a881104c205b44a580dd05c204041c58823071a1c3c12981a3115100265f889990a02006459083390cb20d1c00586771836064c431858b1a1e01741d483b5133e282c6bd83af0506163c3a38d390bd6376c23d859b108a32a4425839d197a1a140de899d049233e4286819f0fb61dd451f876f11521d4446a88d711561c940048920837b12c4358855d02d5068e3ea824c82d719641a38daf00b227045c6881d14e634c45f486d51a3627dc5254111850611ec21e86670221017602e801908f605ac21e406582d610f202ec86300321d1c2f5875b00ca1b440d18283049211ec42280a70b8a05bc02e889d0ea2117c11c823f09c220443e588e90fd101965f889990a02006459083390cb20d1c0058677183617ac431859b19520e7405388450b16343c04387470eb6068c141858f1a72376c124847b1b5e21b45c68a7317d21b544fb86e30d0632f46648cdf0d3601946ed82070e6225644e58cb1051e20d467c831f063202040de842480cb1c943328663113a117c0ea89cb19620a3c41a8cf90a1a019418f831902fa109420187f483ab26744ac896312a6250411f853083730ce453985eb0eb625644b189450e62254c36486e90c421c942a38b351666199444e82130c261c74387892e83470a0c23d89ef088e218c141847b13de227412184d500321d1c2f587250b36211404382070e62068c4cc85c502de01720d1c3810aa2299c02b40198f420a0c00c8863076a267c2f580a703461d042e2896d0eb6104c1be815907d1068e00c8a0b08f6163c1d483b5075e218c2f5859b1952306c5888845010e34e46ed8daf00b22e344cc8501112219641a3800b17e219dc1ce8a7317d21b544fb86e30d06162c4cf89ab1a1e35ec4ce8249197a332466f869b0d6215744e0881d1a62346c4c589bd19f2143414787db048212d465888a90966272c590870f128a000c310852908361f020cfc31f06321f3c260840309f505ce46a88d7069905be2c185aa80b304c43f840198506197c00c85eb10c6016402e811188f6111c15789ef05420aac2e2845f099204c43a08249090e098405784e10ff22174201819900ea0fec307805f05ee027411787e8813b081c05c405d8e8234e42f58ddb08f61c9405388450b36306c2b68919010e1cc41c08ca917b622442c78cbd0cba19646d7886d068e2e345f38a730c322f8c1ce8bff0af21a144fb86e31992337c34d805d0ada1c0c38087f904720df40ac851c80bb2fbc5fc8d0f0b16171404e8daf197a163c6548c1b0a2a146c6ed84d5047a091c121866119f204ec09c827d00ea28b42c8809b07c20f4402b8d7d1b3e01a43f081f300ba10944378d8d1b1e0fd4243409d80ca20d41478cb11396303c603867111021bec537890c80cb33e4286831f06321ffc201842480b326640c98863003234e42f588450b36) (ReplayFast.packedGroup 6 0xd1c0058b8d14e62fa430c8c1b073a1b544fb86e30d06144c28a851b010e34e42c58d0f1af6030466f869b0d6215740ae81d70e3a376c1598179117e100c6c6829905ea03742b489cb08be093c67c87db09b21f6421288b301c20f3a0ebc58b003234e43d085eb10c60e146548891108a002448f8b8d00e6267405380d51b5e29cc60d8659068e2fa436a89f70dc6002c30c839d0b1e1a0c0608cdf1af6343c34d86b10aba05740b889cb19620a3c0b58cf9106a376a0bccc1b14e6162c68784fb118603746c689cb0da632c436e828f04a505766ed899d0a26306c5398d0f1af603744e58cb1051e26f468d8d31103a234436b86dd062e19542ac8da71b2e05746c6417194e603720b5c7db0fb222a20aec8b7116a13ea080c3851952224432c834700162e345398be90c32306c1ce86d513ee1b8c34185eb0f42218c42284b50a1a12c432f87a1096a17ac43188450a1a0e146548c1b11222e345398659068e2fa436a89f70dc634e42c58d0f01ba36bc4e58cb110ce0a3c41a8dda81bb2fc44cc898312b103562f588630f42135c2e2896d08260a5c0ac83e880e700641c28ca9112219641a3800b001217ac3d08863108a247c5c68a7317d2186460d839d07020a2c0438d390b16343c6bd899d08f6267c6c780730b4a17045ed8be317fe15e44fb86e300ca26645f8841d12b2098412d89cb100214a4286810b0e8e208c6ed89bf1b5e093a039c99f00320e1400485eb0f42218c42283810516029c043899d08f601cc00c83851952224432c8347001600242f587a110c6211448f8b8d14e62fa430c8c1b073a029c69c858b1a1e163c3a085c50eb6376c3618bdb197a36bc5f1868517fe15e44fb86e31992337c34d80d50ea208e427088110a1a1c0c37d883517de301c4e6828e81ab35ec00c8d390b16343c1c28ca9112219641a3800b001217ac3d08863108a247c5c68a7317d2186460d839d0b1e029c3a0875b197a1a143618bdb17c62ffc2bc89f70dc6332466f869b0d6215743678daf1bb617146c7884b133a1c9406a880b0a1a262c68d8d31103a23446cb86db0dba0c5c32a85591b4e0644490896b0fda101a06ac5c5100208e414b815907d101ce4cc841d077a13dc130825b0a52042c14c874709661d6c41185ab100205e40ac87c90f9622a411f850480cb1d040ae405b80320e1465488910cb20d1c00580090bd61e844318845123e2e345398be90c322674053805b00e61b5433f858f08f6306c4fb86e30d06132409c888313322fc406a84b50966021c69c858b1a1e35ec6ed887119f212c4358855d197a05ac032812c81ab0e1465488910cb20d1c0058a7317d2186433f85eb0f42218c422858f0f92143411389590af61b8c34184b11836272c65888671b5e34e42c58d0f1bb60a8a039c8630f42135c2e2896d096a104c3e6807310c617ac14b815907d101ce36885be80b711ec00c8385001217ac3d08863108a0e041458087133e016c00c87a110c617ac2e28d8f11220024422891f171a29cc1c28381051632a40438d390b16343c2c780730272376c65e8741112219641a3800b17d218642f58d7b133a04ec0eb887118362f6c67c839d17c61a145ff8579096236bc4fb86b10dc615746648cdf1316346c698881d11a2365c36d83cb1b4e208c4df407388f610f202dc999083a13dc207825b04ba14a414c805b10b900664ce847b0a3e1b9406e83af076a0f041e18539133e0fc412582c50f4217ac43180730cce1d44449875f00320402039c0dd076a267c1e083c30f421b941f88539049601c425984b5100e147c1178389070e26ac43185eb06ee01d44e783af0012035414589810092267403984b308f61d044b6894702de101c0b682f9079a24644184073933201cc107845f089a07a40ef88230e7a1d240b8862d10fa0d9c0fd84cd0555083e2b483cd05f20fbc3a1882282e3117c49781710e6e127206ec6e50a3e002406e82c50b82218c107801710b9083e1f8827d07f6097c51240dd8bd6021c10e886308f6147c535899d14da002406a8981171a0d241a38ca90092162c687858f1af61dfc67c8daf088e1324107844d127a306c1fd84bd1642133419c8a7317d203744cc8bf10daa13d44fb8a370dc610bc1a4834700160ce45398be90c320e7434184b10d6214043988b1117b6256431089cb0aae32c44af88670abe262c4f68d1b1a0634c468b83a11a5a0f1c52d40dd90c617ac3d0899d0e82171400c83e901ba12d438e81590f92212210ec8630bd6267c107c009046a11ec28f8a6b06ee1b7c264885d127a0ac404f807500e20e344cc84b304c21d040b7848b0e4a0a9c04e40d58dca26743b388fd0f42083c1d783b507820f0c29c899f04960fc443180d50201083e107851f0439083e3d0899f0a3e213c2f58863041e1e2442444079046112a1edc52905de077a1c2c7a103e508763d0884f133a23f43b3800908f617ac43188490992021c49e83ab0efe12ec32784eb08061eb41ed86230a11083e004823508f629ac3d0884f133a23f43b385eb10c62124264885d0f0e021c49e82c507560a5c10e856d080e26620aec6d10eb5041e4ce862911b61522042c9990326021414c84f509de26b410781fb020e03140ae800683d3064c4ce83af070a0abc387849b147a254c2a481630a460d9a0abc4110826202c4038565052e))) (q (ReplayFast.packedGroup 6 0x265202cc0591341018e141806284130e0c104419d833a268a296ca51134514ae4828744895724fc4cd43e1934612ac25d432f865e268214ac3e11335057630a815c825f0a5409745238f4e1692248c4911a45148653981768a3b007c00d81828a3300940108182839b1d1c3a081cc8a1b010405c403985b600e4168450b934213244ed84468a0b065417b84bc8a07080c1ec44e5920617e223fc47f1335100e0ca84030975138e0de84e4899f0be42d144a1929a253c4d743ff93220ffa24fc8230559014e02980a8892f267c20089d707f9124669280670f1912264ca857f0bce150a243c131132d120e4cd824709c511fe11d8324852308ec148446d88ba234a22cc58305a1115e3928a310e4111462f68520887b265c32f87148273268409c83c30879112e4d0845307521c32224c3cd00e601fe03f81b0884f23fc22b441d9342117c21f441b85ee131220cc9f30b3205da1ffcba1132e2e342cc89e487c71ffc1ff87fc87bf204c40c89ae87a7100c25d43d18eba17ea1e5c58b19f50efe15889ca877b22040c143b983f607b40d941af840e02040d7432d933a091c19643b790c6104a1c8c45d003600744b3438d864e14f2174c2e903bd085e07c821710e502360ff86ca80db01b40464351879a1942197c47b050621b2193c66d08850c6e3ab853c85eb18ec3dc42f383fe14a403080f10a2107a647d81e8816702cc4d140c780fa0dec06380b685b3266c4658326811b266c04688cb05b10bb65f186d517fe1f7216cc08d00da0c9a169c247065d0ac64488659175227cc5f2848312fa05fa151c3b9076e092a14cc55910b10a3e4cb865f06a109be364859e84d3268c26a83a50979097633684c884a711b4220424f8972281a11acbf10ab5006603a8018844f0b4c4fd82d8843b265c234865f043a2484491421d932e197c23483d0841f218c3fb4183830616644cb4045808a265a0f7cd8f0cfa267a0f4c8510b6506e60c98999032a24420bfc8910cb22ea44f9839b0a0627c45ed84b9072225fc2b04171832a1d6a0b5c995080613dc4cc85c5080d05960f789f91b49055e2bb84da821719c450240d584421e92003c283000d02ce27b8424800f001c4d140a994ce0182043c4510a32081418d401981ee228a003c019075211ec0038646810b03bc288400985e60bb2003c995000e24f43d881b900120064229856905be0b940988667010e0ea423d85eb10c6211442885710082021439886c30e4a1d1c39e8749088e12844cc81950dce14a429585b70bfa042c259826f1446267a042c5eb08a615a40ca83a909aa021402484d50bd6114c0ca83a91232055c28d8446810b266453383cd00d2111a003c9950372002400c84530ad2021c33380850d8617ac003856b0031001e39887250e921cf43a383a908f61e844318845088e21442b8851b0a2a01044cc82df05ca04c40ca83a909aa1b9c29484250b6e17f4085840309de09bc4cf886f0aca07ec0bf816b0152001a042c5eb08a615a416f82e505c203540ca83a909aa01240f48207138e2464059872513321d1c2948a67079a02143d08863037a097c0b881650966100c29541e98092135422981950752055c28d84bc837306e449e8385132906e60438019132a06e41c241d78f421a620dcc4d5032a0ea428f84bc82f3246c1f141718022097c408840302e210940c9899882e3100c4b68425133e0efc4e740d785aa035c168416b8822200c259825f00e206f2043c0190752021c3338660810f021c39887231329057613082d0810f021c4ca41578ad201cc288859101ea27aa043c72300321354004820702ba147c2f5856d010e26641c2815682bb00641d4847b08a6111a0abca6708a615a417282df00c10406431840681c326743b28268803300644d140dd89621ac206ac44d05c615a200cc0191329012628a80488183240c490407385be0b940dc4065939e21c202dc3df19f100664ce847b00321e842f58863108a214402d83af14160ed41e0899f1356019416285c10eea06f43e487cb112622a4157882311aa1d241e940658cbe00641c28ca9112219641a3800b001217ac3d08863108a247c5c68a7317d21864053805b075e0ed44cf80650daa19fc5058c1b13ee1b8c4ce85131b1a34e42c58d0f1af605c46d789cb00e614343478dda80e7267402d83b5133e144c6c68d7b003234e42c58d0f070a32a44488659068e002c00485eb0f42218c422891f171a29cc5f48619014e0ebc03286d50cfe163c60d89f70dc61a0c0b889cb1962219c34d86b10aba1b4c6d7828f02ba26f40b58d1b19f234c4681881d1a2e23446968d9700de369c6c0849e80cb214443187a1133a1d0426b85c512da251c25a84130f921f2c3a888a911aa22ac4e1815680b700644488659068e002c00485eb0f42218c422891f171a29cc5f48619070a32a469c858b1a1e163c60d839d00e6016c2d2877500ca14344cc8bf10daa376c4ac89f713961b8c658868310ce12c46d7828f1069016e32f858f003200242f587a110c6211448f8073133a029c1c280d51952224432c834700162e345398be90c32306c1ce86d513ee1b8c3418d390b16343c6d7805b0a1a12c406e89cb1962219c14788351bb5016e00c88630bd6029c3d088450012247c0398daf0b1e016c4ce838507020a2c06a8999020212cc65488910cb2) (q (ReplayFast.packedGroup 6 0x26823c3c6e50ba51e065f789e08ee71dcc4d0477593321cfc2ba477388ba29623b5cbf914c50ce619c89f31312241c526475d8cee2ea44c48691171e29323a2c997171a166452e468f8ac2278c2cc8b8e8cbb197434745f588e617d209bc677026d1bf6670898a8dc733844de469b99c21a6a31cc6fd0c711a0e37e8cca8cb31b8c31c46518dc6332a2bdcc110af5193660889ca85eb0bd45f345e385ea2fa2005c2f500150d1e1a38be68bab0d1c5f44555868e002a19ec33d0aa9155e19e85568ac30cf45f2452591221492290c8910cb10ce619c85248747117c23e8446854b0a0c1d142318462267214fc2a5134105e614f817886c71a0c4d142b18bc60d8a0bfc2b102fd086e092821a888b04cc2ea41138226111220cc65113450e764a888cc8737047c2b0432f865e268a11ec01104790176431805c86eb224432c8347183626541cd837500b2268a1cdc997171a14843ae86c30e8217ac3ad43759622224432c834717422ea420c874518361d7419a86c313ee19341ce8b8f07360dd23b1c8e103e50f463c387b707a11d763a2875c8d1f1864347475d866a1d744fb468f8d1e0cd23aecbe90da919de19c8658873b2fa45f281f482ef306c1ce875d00161d1433b861917ce2f6c3b181770e821b0c10a4177912205da3b1cb23067224b40bb475d868e224432c474f93322fc4280862c8e9317144b6892a8e8f090c2b4467797e2266400585010ced1d160058be90c3116de2db89968e7b26ac1a64487800e121a25cc6690add08d625c82348d3324944cb42a588ba1a620bcc3cd054a05e20afc4db02be0f622b2c65f0cda1e044cb43df8326299a195c7370e5e15941ef899b06e60bfc040832a8b1b020426c819711490ece1d9889e846b163411a401988fa16ca00ac015001a273c00c4723932a178c44744ff8f4613fa38cc2490ece260238bc9970482117452945fd8bfa268a384c5c510c61fe21d2c9950afe1d0c1f6405180a20512059c9a309aa0e940c980b28e031364197461b931a32f430d46f98102026a23fc47f133514764af851d0d822752241c99b06fe120a379c99b08fe273a231c99510c6125211ec99d002a08f423145cb912205da2dbc5b70b9517561e185d48dd7283c4ca44dd81021372374c99d11fa041a204c47b000e04e41e7899a874726741238453074605e420483cd05851b9e0ad815907b11b9638c81e113311b6e4d08283125117f61da85fc8d9732f42c786848d7f219468146b58e8625a448286b48d6703c42d2447f86fe11fa354c2eb05d1161e01f845d06ee0a242c346998ea61102348cba10b32198a347c2ed13ed109e213835c8d071e843de899b09b20cba212c51f10890cbe2608a0b084901664d0805914160cba1ffc3ff0aad1a062c182d48ce325544d044458232111434a44cf899e1242328c4d5074a183a31cc681197a332229ec6390625127e590833902ee19445c78683132a06542f5853d0d22127c338468397420e6c58883748cfb22441cd467b9342117422141cb89fa072a338c1931331199e48989ca8cc72ea44f946518326306c4e9459f8dd61be42cf428d9476268a0c3c28d11b902e64cd84eb10a602e205dc0bb0b0e061a327c8ed133913e63a184f88c87266c3d084ea8c5b2ff46094495932a1d2c24a43438a92266a02cc9a108f60a0c02c41c7838e26520b9c9950e1e05cc517425987de26ec15640fb8f1203ea12bc99f0eda096412b83428a7714ec22e8391112a0aa20e5c119039622c22fac99f08fa11ec2fa876d0eae25ca0f3c9950b8a1d040f34101932a1d042e281008c4f268414984f08c431714431841e893f218c1c141e78b2e218c0f3849e844326643a085c50441181631a8a1080bb1eec02e46038e82189a2fec9a309ee0f822fdca431345164e14b85090b250cce69183331a4917e61e6825b05ad0afe16f82be88ff266c04084d908fd17864218a49108116b638785e087db16b44ca40f581ea0fb203ec0c900fa02da2f7c37f007e1bca2f3c4fd0c1d050e0a1812b028e25b41a645d98f5214c22e8c74308d21a722e6c47d0a151726141875483df343c2c58d171a6234b440e806f079207ba2dfc50b0f6a132201ec45d050600f215fc241057d16de51585c8842b17ac3ad42118e7e190a082c211020a1d1c10a42118e8e084201bc135051a00da0ddc605037615d22dac9a1051216ce4d0845314c908c621382308ac3047428485608b5315f435283d889cb1e7c35984e48b4f12f43de83b68b4b064c28843b78b8a25b41db4597932a171443187410bd616ba0c3c1870b2e1cd22cdc5a300061242287c45f0a1d164e47083d08af30f0c1f8457188ba00fc2c3456d93420a4c49440b98bb6020c05c41d1896617140e8456b933e13dc1d2890880c7001c03189968ac701bc5228d2e8ac319943a7455b9346293c26045478e7e13e22a1c4fd12da139c4cc4541934201640038996872707fc1c943ff91220ffa19ec621067a265a298ca29134513f627e896f133d0e7e28085d913310d8e14b857f0ed50bd61b18bb3068e0d245c78b8d13be2ed20c5c9970d52062a09fc9970cce04fa155c99b06fe215a127c283055505fe127817e8437047c17a42178436085a158c39f05610efe1cf83be87630ec44d143e9922e26521e8c87507a106be39881ae835706ac4d1438387d2) (ReplayFast.packedGroup 6 0x60a11fcbe30ed506e6341827282f3163c52540bb93420ea441040ab92c236bc2a7406b9336091c269832480ab00fc22e857100aa0aea016c6a50b0900ae0158743132900ae4d1899d07d601ac4cc819309aa0a3c0158027005a19b405585eb132902ae3d08999133a114c22b872514ce081c05d838106ee2114431899480d701ac2f5899480d704d44cb866d0e7e00b4013802b134606e414783eb0c7e24b44ce84d508a60ea401482b3123208440b8806b0f5602ac05d838106ee21144208615047e05e416a86c5086e13f430743eb933a0a3c013802d02a6266a1e3c99917e214042c0432b8a3e128a147c66d004e04d40158997051e2654293842e851f06e4159899b0f420cac4cd89a3051e147c1c28994851f0a3c3a189948657266431f896d132a0edc189428f8cda0acc09a813b134626740dc899b0f4233e46be89950bd61ad44d58daf051d0a9626a80a8851f162c60d8997171a0d2434885d5054a27dc5d0800b0c320e9c36584b11a1e1ac41d4843509fa11c46c681930a0213543d08cbd1bb6166433e81d114aa0a6468d8d3107420f1c6968d171a0621944ca895f0b520d3420484b7051e240c3ca8bdb11a227841f5881d17e21cac69c832b041d0f1e6c683c711a21e5448a85a913290fae6878ddb0a0211c46c6879511a20f1c6968d171a0621944af89e117e20df42d38994854b1b54176892d17b50a662c78a46808f140402341d18b32278c22141b9934626741d48135132e00ac01381d113360a6428f83eb06e6020404e81b8853334e46d781d119f6306c09a8b8d0692265c09d86910baa16645d0867d13c607d44fb800b0c320e9c2218639096226744cd89a309a6376c6c7899f197a2954687858f133a10346be8a471a361af42ae86d30532369c6cb88d1103a34c403382a48887166460d8443125a24045f883bf97f207be280893483a304d45c68349132e04ec34885d50b322e8433e89e303ea002c30c8c1b13ee0e9c6ed89a3004e00b433684750a3e36bc0e883851329074628f8d39162226744cb8599171a32a40a9865919f212c44ce815319f232a433e8c1b197a07bc2c78943148e07443f9844312020fe42b58b23077d11d64ce8649133d0efe3e083be88872f6c0ad443189e613b44d64157932e23f438a820302ae0ab2204c359080b16a41a643f98bd6260a1fac0810f150f6e1b28d38871f32c4328421b8246047c38e821a86f3265c10182ad0aee16da186c99d10ea17da147c9970e620a3a17dccb30abd0bc622a837885df267c1fc8a0907f90bae4ca88630bd61d04446412f800e04bc4cb42d79b3e23bc6d042bd83be1a445c7419b86ee066a155c599052329344f0407f83ba01fa143cba10eb909ce37e8cbd198907de67c87db19f507be22981ee83e30b7c3a341ef85be090c15e41ed8e86197c10f41eb8a5e267a0efc52513e62624483867c80df196c03741d199f2266c6818d1d0d7a07ba0e6c4ef09ea21ba0cdc03b0e69056e50989350c9a0566280878080df01bc2cd8d2c827327cc4238338826327844238556825b267c2398496823b16ec0f541178eb6265a079c9a108ea04e2053c67b04fe1d4a02ec8c3117e2654053805d0e39029e45d88c5132a26844d181ed026211cc43a8877104e03cc1d78a1b022e1e24053890f133626842e287a51331045e4d18827143626841418117086204744d0879f02b20f6a08ec99b023a09fc159819b09ee1c043d3890f037a056c508411d8b8a266208bc9a10506268c28d85150566047441384b30cf6110c4cb844d0ea22844003899b04fe17144cc84f70336045c0e8812d039a1c1439284570c7a1cdc37081df06c60e3c17d82ab084907b645d89a1132a11cc4d188c5075e07b414181f683db22ec4ca89a108e603cc46283af03e207b20fbc0170026268427185bf142107c64d08283056626844d1850b0b7e265c5088409033a17144cc41ed9176268423982b3134623141d7827d050e16fc50889a1050e150413f899a826326841498131118622fc02e89948263265438e89a11346147c46288bb075e11cc26485bf026224f450841319342268c28f80f3075e17144cc84f707f503ce3c689a11346230c46288bf10ee22ec43a83af0f362664079899703da142c28f88c1033e07c42ba837d0da20acc0fb813102661d5c0b3869d0d2a08b40ac87fb0f521784283899b070213641e7832900f20a4413e41f781e6265c1d7878d03da19ea0f8c79b0e7e26620f6c283134103ce3cd89a11186231445f88bb0b12266c07981950ee903ce3d8887510ee23043d6879b13321e344d088c3118a22fc39f819f0ff609cc4d184d9133215d41be82b30cca05bc079825b07ea1c2c1b185150a361c9448c87f90e6e1cbc04081b30c2a10140f681f703e20b5418682ef135903ce4d182d10c2a1fe41b184f309da268c26c82d105ae185407987f90f7a156c28a8919010206cc0f689ad05d60bc40f845899332001c39f865f02ce239c3d4416f8b1205ba3d8c28313411eb63cd892d13311e9e18287a48f37230c45f87a7132a218c40842e985d20bc429446738cbe1c94339869c87b726843cd84870e860c9c34a42e985d20f6a3d4c3ef0ff51e9e3d387bd117e230c3fc886313291e9e4d0899b0f4a268a335c66b13051e9627b81930e011e8e33e89e08f3f147c053478d88e6))))) (q (q (q (ReplayFast.packedGroup 6 0x11741c888a104122674236851305c2265459085eb10c61ad41438a4d00ca146c505851f07f234e43368327197a11f423986851b1a01f40ca86c3025a11340c281d313ee0a040fe894303721fbc04c89d90a3a1244687856a80fb19b44ca866b0e86265c01f837f041601f438b86450e39060e68780d3089a27dc4a18273148e1574369855f072a153c3008965103a1ecc307806703061fba069c96d099501964cd837f050616844d185f1132e26542928b21050e2e845c78a4d00ca0f0c1d789290d6a218c2f5803f08da0b8415b899d0a26228411d8d7b04120e4422e858f19f60dd46548c1b07f219b4069844108f20b241178cbd1a721a1403e81950d8604b42268885030a27dc0fe8281013206e43f784910a82157419f407d8cda26543a18997007e0dfc2ce820b0e661c5c16e807d02e60fb4346848e80cb0a0c4cd88a104761dcc29f800d00c917c64ca865f07f116864cd89a30f4a267a19fc9a319f60ed46c6858f0da627642af85f1067d01be03789651b3e16e42d0461393ba163c4ec4405932a15f420283ec899726542f58100880b184c530431d8e8616a42a5873c8623197c3a18404825b132c4d1410f933e0c74096810f06211436041850c8557265c5c682aa82bf0ab4101815e8c8b01f437545778f4226aa272c2490461127624e84e4892f29340f742918522265a21bc667086e1f0c4e443d791c209bc2c942918aee0f5a098cb21171a29341488130886f2c8419c8497132904c6590899513c210dc098463d8c02069c1cc87e28b03368c1cc85808ad7345c2b5881d079205341dd8a030b410a3e3d9828e884f363402e8427055d18664b286008b13207430c428f8aba20741474399873235f2005c2f5001504e609c85e2851f25942ba858883df0a3c0f787810c99183e3d985f10b16183a31bc8610a5512565f78784866f12544ca4273896203740dc8d231a4a019c139828085f70bec19b454b8a96285c1ac406f92ca1b642af83170a9e18040d38da10fda01bc3f1461992ca186230dc2830cf5186636c85a18c02156c2d045898c02156c2c4433f903a0cfc1ca446f8c3a189216dc46f05c60b6a307ccfb13b1180e3f181a68aa7368c2a9451d9a1e14720acc28f02b10cfe4b286010a9d04de5ed813702b505fe0bf823519660cfa088c12b028e044209cc2870cee04e20d3cda9034d154e6d485528ab7369c2ad46019b4e069a2facd831b25174e65986828abf36bc2af45639b5e194a2b0ca5f0ac1147634d8560896312c42b044a794be1ac2233c69b0d6d07d64f181f48813186c682424393da341209bc13708110836121820c80af090c02b426792da099a224c46713450ffe239851c876f0edc4ca413182620ffa09bc1370d1d0dae3a9867a836b01cc22480f10369062635585d282cb363c6c18d931b5205941b5418597662ed40c28188892b15fc24a4137826e0af20ddc73b135d059e4cc896d037611f423d8167094e1c3c2fa44ad882a163c44084ac879705341e5856284cf1b0c38986370c0505d60ba83d8848b099c12284fa8bf726842fcc51f0ad9132e26584ef065d0e661cc8d7a89c70df427145638c5e158a2f8ca1d0ad517be372871a8aaf001c5c7451d88fa2612238cbdb171a2fbc2ab8999132e14744c344678a3e0ea4262439f8bf20aa219ec7c501ad056e5ed8b8d03be2f8c4cb833d072e24d44408bdb02b624d41cf84708583268c6be89a11b5e147c2338d391265090e229828304860b7c16045bf8b7612322d3c195032622c224cc499134515ee13083308adf2e842b744df9342147c26f415994c605642bd456f932e2e342cc87a2881315bc2d38409105e0cf22dcc5750db2144c6c74399881a0e622d3c1ef0adf2fbc5fc8999126a27f40ad42bd8a420af20e9c03f03a511362f186d485870b9416142539342113412943b790c62232088c8630f4204421b7c7b7076d0dae2a9836a821304241c3836e89a72094471436b8ab61622142c377050a0daa1b4c62506d1119e6be846713390b4e26982d28ab30bfc48744678ade18042ac854f08ce0c5a2d0c54f062d16262a78394826f0ce4423813688cf119c36c8575081a36322c2cd810add0da669683688b0319146d243bb87761b5a2bac8d10dad15be4688d988ad7347469945619a361ae22aac5550c31002e00586188abf376c36e455b9bb6195a2a7cddb0ca9019603289a28463114c118442f885e266a178c2f113390fd61fa899a85d31aa417442098a2a0822195c32b13450ece1d9899c867b153c19e4445832e11121cdc5f10735034e33680d28a9f077c2b0418383060a0209bc13713e5150625886b68a5f19ac3b14525934601644ca89970e62226228cc9950bd60e0a0c3c247030d138e3ab856e8947367c6d087ed082e2812104c45b0411078e0f183cc88e31aec3608470892f2fe42b0843713c511d660386e51809052e0128023029511c645681828887266c0cb83cf0de50e7642a839c84df16e42d0826e886f146450242b7807e0dfc12385ef13ea0ada217c84f0c850a464cb8b8d0d760a42204ca1303dd0cde30d8d0282732ea409c428197e20cdc4cc419b85020b940cd43eb93460ed428f85fa877f33ec523407793da1b8a035c99b06fe01dc035429994aa0a6219dcd23067634920dcccb103710cde4f183be851f278c5094273866e) (q (ReplayFast.packedGroup 6 0x8fa0e5c1cb07f902960528510855732a42c781770d090a3e19c8ba10b32125a08bc88b0e7e19ec08b4281868e0bb431683bd0cc508fe19c823e821711d4085415997b619dc1a3828705da2e844cb8b8d0b3229340ac4043853a04ec021426783be1e144e48bdb04ce19f2139c65f0cda229a137c99708ba00fc0a742678a4a2e8211dc495126908be3aa8210802b135400a422393360dcc1fa40ab8bea069c2c080aa84170ea429841d789aa1122032c96500c907364ce8d7b0fda07320e3c99703fe00fc3ac417b82f6071c4198994838f26844cf817b133224b44cb8473076a071c336861a838f0fe44ca417b934200dc4ca85eb02f61b1c364850903ae082c4ca81c7075215941fc41d7838e05ec36389950bd600dc4cd832b0a5d071e01b817b038e213c36386c90a1226542f581d6838f05ec36389950bd600dc0e3851f0a5d071e0bd8037132a1b1c4ce86c9133606542fe899f0b2617ac335417b806e05ec0e389950e8617ac3bc8997109e218c3d08283084a1da405d420b8a3e19ac26141c7806e05ec4ce884f132a1d0c2f58779132e148c43187a1084a0a0c494899f07a20c6a0bdc9950bd600dc4cd817b065619ac479876282f700dc4ce839d132a1d0c2f5886302f60ebc1da899f0d6a0f440e387bb04de17942e0859f02e61bdc41f417b806e266c4ca8863133a0e743a185eb0ef2265c22b866b11e61da439387630a3e17e417f850f133e106c295820b07a20f5c2f285c107d205cc0bd86ed0dde208c34686870c9e18ac21c41c7933a108c1ce89950bd61d0c3ab82970e5215fc37886f5038e20fa105c4230b2507d64ee81f48413184c68b41fd997a0a620c2c3a1030907d62c7807683cf163c25341d58f6620744b286010a9e0c5c2ad86d30aba163c2b040a788e60a0c053418397420aaa032c55b0fc601920b0c51f127602ea0a8c9950afa05841f640b18ab601962a98150808b26843b980b10eed00de4d180451342117401b86c30506060c50580651336088c4ca838d063611cc03ec36f133d019603281831342282c02287bd006e0a0c182830306d611cc03e899e8307019402287bd006e1b6c4cf807d92da265413384ca808b00dc4968996806f265410589a108ba00fc01b807d07f219b4022407d8cbe0fe44ca4037932a2684105845d007e0a0c2c7806506ea32a42928ba1183626746bd80371402282c69c87bd0bd6218c1fc84250cd619a432f832707022e3c23982bb133e36341738cbd0d0a01f4291822f03aa1c7467c82bd0ede0ffc2f1867d03e901f61ba858f13420a0c29280371416082c22e899500ca28041fc8327007e1ef443185eb084a0e0465e868508e6267c4ce85131b1a0ae432f8d391a1e32a45d08c1b133633ec18a8b211a460a1c06e844d13ee05d4588807c806f35ec4ce8d0f1342082c22e803f0506163c0328375195214945d08c1b0db6079c4cf8d8d0a26060c2c5822f197a33e434280dd057a11344fb8943148e1ecc1d086d30abe0c5c2a7860112ca207469c83db06ee0c2418383f1006e0aec166829e830701941058209171e1b6c4cf899d0f7a144c6c689a1050635ec01f858f06ea32a42928ba11836266c67d82ff060a0dfc1818d39057e1dcc14f85cb16420ebc0fe8cbd149a0ffc0c142098cbe0822117c319114105d60dc81748417265c3988899132905d63f787b313b2207468b817483a7295c6878d1682eb05340ba41858da6295c0c2406583a60194419899483cf26841e1853e83a7268c4d0899f08e60a0c0328999125a265c22e86c3076a0e344ca406f93d220741e4806f073215aa0bac3c914060eec0ba41cd8da606164b281758abe05d2055c56301560c5a032c065134105d630081518a9e0c5a032c06508a626540a88997007e0fe4336804482a317ac3a1865f08ad0196032858b0506163c0c2815119f20dd465485251742306c4ce8d7b0a26268c0e9899702ea282c28f8d39132a2c840f383f9050e113465e890b162227dc342847300fa250c6c687ef0372276423389e9039907d643187a10b16343c4d5894701ba07d4506855d13ee1f7c4a18281148e1fbc037417583a606140328151050626744cb8995197a306c2928ba119520dd42c789a312522c8414381fd171e293409c88630bd636342898d7b0f42162c67c8d0f1356082c06e81f5075e0f041e189f7047614944ca874308ba00fc4ce895305060ddc38c822f05761a5c17382c9141a11042be866d02ea0db211dc9431a72291c147420b8b9208220f3c9950bd60444361826703ce1d2203ec52517422e3c5908a4d050e306c03e41f5974207d422681110d5d08261fc899483fb32f434241d38cbe0fe44ca41cd8aba16220c2c9a1133e11cc14189a3076a26540c2899712160fe2037c7b3103a01bc68b858f13b10616398865f0e8617ac392415193420dfc032828303a600fc1c888a108da0c7c4ca89a3041205440ca8a31065e07340fe8899132a0c841bf83f90cda1c5c06280b682a3074c1bf8065050622840c282b7072226542f587430ef2267421189530492117401f866b0e4e082c3b4873302a21c5c07c82dd0d6a218c0ea81730619074e4cb865f0e6226543a185eb0e4906164d187a5133d019603289a080fb2fc421b40658b420a0c2c7899b06fe33ec1ba8ca90a4a2e8460d89a30be2265c5c782b7007e) (ReplayFast.packedGroup 6 0x343c2c589d08117026c045415184f20fca06fc0df065104d64ca85eb017504ce07c830c80ff0dfc0ff807e8243064c17282df0301041e22785508203043c15480ed12f503ee067873881cb265443185be81c7188c2e340c593360dfc141899d0752114c123895d058625e419140c180ba041a05dc999132a088408040b9933620242a64085831e0212055c4d905fe13f41fb8825133102662f58994812b1a9435085bc81131b640554055933633e42c58368808b267c23983b5016a039404a84930a2100ce4d1851f132a1d0c2f58033133a0304019899d05260582019c51f052600cc26a83a9024206540b084bc8067022417b817b006616344cd8719078603a40998099032a07fc4ca80bb00aa0a4c2e280c5011200cc1e184450026015404c817d0a3e265405d82930b8a16ec50d8999037e0fec1a5836501720112062c999036e038c4ab83510a65022601983c302f611140748099032a07fc4ca8055097e071418740338132065428f8033013e02841b288df132a015404c8033013e02841b2824b0b8a26642dd817d071a00043ab851f0a72100c0ca87430bd602ec14984d913360fac4cf85cd02a20d3431a860503d500ce02a809902fa065428f8995017616ec50d803301120ddc05c40898132065402a851f09660a4c04480fb07e201c446f408981320654019899500aa17144cc85bb02f6060401280230922068424080c5011103ee09a8030818b306c1c68b21050e2e8409c817b17b60bb44fb865d132a01542e289990a022fc43c289350c72343c04c817d1af607fc28f87430bd6266c67c80dd0ada267c6c68cbd05321ecc0c28d170c260f1c5268b8f080a17a438e81a2817307fc4ca87430bd60bdc26c84ab0e3e266c3e8850d0ada267c31b83d10eae03ec0aa871d09d223e40b985f68067265402a85c51332286c0bd81ff0a3e1d0c2f580bb052626042c3845d06ee00fc024840504920e4415d87af05c20b8c4cd818105ee133405c8a6107de0be415480c9018a0db44d68583071200cc51941818a5207fc3598060813305ec0ff851f132a1d0c2f580550ada267c09083af07820f0c12581810cda197c2e087570b761dec1e881931302161c22e8377007e10141248099069e0e4438785f705ee01820c0c9950e8617ac3904121932a1d0c2f584df0e4103061d485310aca065439040bb817626543a1883d0c9612e447040bb934605ec05d86cf133202243d0899a8177238402a8181032a265441d87bd02420acc15880410176268c28f837309b21c1c46f40bb8f42266a044c3bd1345015602a89a280ff01fc29d40558176022449d80c10a3e222c0ca839d0182022405d888b0da21b3c49d813303fe147c149899508c6218c2bf88e109c60404384800106de0be411c87530496267c4248071033a01d41da838110620e5402a40af8e7e18cc057819f045a08a434e83a30b6102ee2f589948113147c149808901762672044c0c1132a218c244808906fa0dbc2fc899e81130a4c060899510c617ac1c1858300661224175873f02f6147c05d856d133e0dbc044896d0e920ef4396899b0e1e1e842de84b50452086c14b82c50bca14e420e87d281830e345d0817b17b60bd43a7800b183627dc1d389990326147c10084fd06c626545908cbd0d9607b449d8213076a0ea44cf8d8d133a35ec23b84b50a26266c67c8809101a201c06041ed932a1d0c2f589990326080427e83630a3e0a4c1138293132a218c1c687430bd616ac2c1803302f626642808c1b17b62fc459082870f0a24d45d082f50e9e002c4fb83a70d9632f44118193040213f41b18d0f03fe147c17f83f10af2266c67c80e91112162c06e829910d6267c6c687b3086a12d44d585cd096e35ec404848103da2e3c52682090309089e10983af076a0ea44cf899d08ee12d4260899b0fd20bdc38c822b07fe19c2109c4fd07f500ce09a80a1006508064ca85eb10c6123413687bd05fe0e341aa834b0a3e0a4c43187430bd6208c4cd88630ffe1fe4130841f19f205ec10081ff0a8a2e845ed82f50e9e002c60d89f7074e26640c98583044e2c8465e86cb05a211e423982e904d6084a136c38d174205ec5ed82f50e9e002c60d89f7074e26640c9851f132a2c842f5874310c632f436588230b5e103c1de8cf91336075c3d087ff083e084e4cf8213096e09b46c68d7b01831abc4cc850118362fc41438785126a2e8417a874f13ee0a6431b8a551a1e162c40581e70f66061468b8613078e29345c780c111310ef60c981ff0a3e1dfc26c874d038214e2060c0c103d9080622d8200873b25b443d83d2872b268c4cc899510c61d042e28849109e266c29682ff09b20654269438d80b2268a010c01b0042008c03041c1934601d4184809f00e206cc0e0832e85170a0c145437b93360f3c23f40df81be0fd20afc9970e2a057a1bac8630afa171430340cd997a2952063c37b018e033405b433f932a1714391837d01a904964cc81250a790c9e3c182b08643201c42f841084130f1c104431f8b1e276218dc9951332171418c848908c10ae64ce810707fe224a0d1c6e9133a23f43d082b91356068a18cc995133217142448312862b11f41d1850b08790c363878203055a18d43c342cd89fa25b420c899e85930c241f887c500520b4215cc5e90b2508fe4cc850117e22f6c33b83470e9e))) (q (ReplayFast.packedGroup 6 0x23843ff407d9332147c03e8007071a265a03ec99b132a171443185450d26016c2d383190a5a01f202dc51f12da21ec055404f8e86008a026c04d132d008e2d48258800b00cc4cb80df000e084c06f8033132e147c32f8005133e0ed44ca8863004600144cf83b50426147c0c980db081e0a741aa84c90052035a011c9990a32160c149825b01ae0cc41aa80eb009e065413480ba800b00cc4cb80df000a008c4ca8025933225b42e1808901860dbc4c7402380b60d54012802300660f3414489970426037c00282d50b062654061c65f0e8615dc281405b8046007c10982890a3e16cc4ce84151af60094019817b03260f341bb8c1b17b62e341a48347132e1a4417689f70cba197c2cc8ba11a1e037c248814b000a103c6c6899516421d0c2bb8a4d051e32f43658203019a0f640c685830662035c061816d01b206fc1e381f513ba1ecc0c28d1700b62762109c47d08e6084c3a18994842700cc4cb80df000e267c32f8005022a2652105cd170309042e590899512be042c238420984e6197c44b41ed840e07fc2a38996829f0f34215858308c503c626c86f8814b265c0ff80f1014a053a0f4c12b132e0a440ab820710f901c61f8807104f900860c980208397162c51341c7837215020c6cd0f031901d603d8075067a0aa20e2c3f1076106fe30a8946811b136404640cf819e165a0c7ccf9031d01166bd85850c0201120ddc59917e2306c1338934821336344cf899d1af6144c08441758fde276468b814d078a280c0ba86d90732180c06541ab9a2e0f2a0d1c0770c1d063625385610b160efa0c5cd7d133a267c6c7840d0211057667d8d0f0961011e4cc8bf1008d04de431899481bf266c04084d905fe0dcc06f41158aee087a06dc99f07d6267c27b811501b502ce0c984d5093202cc533813682a3064c152413780d20aa2092c92103d206ec3924053840e014a074c99703fe03a446740b78f7e02da08dc20709f1044e4cb81c705e101b64cd84d900d201b2084c6d3021101c604f807082131864065401380260bfc26c851f032e237a082c6010195040e13b827b02a1005e08d810302110046008801706f50116022855a819701142af40c9867e2662060c74b06e902b61b589a0812311dc4d14089823e0492031c61b1341017e0c987d680a31974365404f8396100201cc039060e268a01cc1bf134633e44cd836107b6017c0688c1b1a1e02842c5899516421d0401c8143197a014401c804f0495014601b82ab17b603744d08539006607ac03185c9132e2e340ac828f05321ecc40e83c500a20df41b8857f08fa0f642da8203133a35ec1c585130aea231c6c681ec809f03441b08995197a17144cd832102862c8433b8741058e162c0508d0f183633e42f683db00be163c0278bdb068e15544d08539006607ac0318997171a0564368828f066a0a6434284b10f6620741e2805106fa0c9c1b883370f221b9c3c9847d04ea240c351820303ca16d4250899c80a31d0403185c90b5225b427f80c107dd013e36181eb134100e61b085ed00722682026cb8d051d012e5d083ad026d01162a783168073267c151828908e602444cf8b210cee265460d83db1b1e00e44cf82a308e60a2402840398066068c0df81eb171a001c67c86c306722e840ac8d0f17b6175432e8599149a17142c5828f007232f436582990df61c0c16680dd0f66301c5f7899d1af6157440e89e112ca257c36c861303da026c25181650c822c442374039933e0a8c2e4847301421d0414481a3134607ac05e800706160fc436180390d4a1a8402481ab07de13ec1f1826102ba0b9417182e105be01142c1804b05520fb402682dd00f603241af8203009e01ec2e4837705121c9410380b7054e0712027c11305de20b42108493086203bc056403987b6268c68781a30b1606fc67c8b210cee00cc5c683390baa306c0f586c317b6197400381590d96037465e828f05321ecc40e83c501420fc4185899f054617243a08d8f051200e4130825b0ffa20243088595009e15f406083ee809f162c67c8b210cee2e3419c85d50d862f6c32e81590d96037465e828f05321ecc40e83c50b322e843a0869f0dfe2c445f789870c3a184c317862500aa19045018088807301244cf84730c2a14dc168803905b6011449382e1079a160c02581190dfe0fb4026804f105a03240c6821909e610c40c5810500e626e2048c50b132d014605083530992024428582fd0496266c065800705a200e40258051027d034618589a2817b17144cf84730132068c144881104c202f41a98459070502f60d189a30b8a2044130830b083e00cc4cb80070fca080c4cf81ab08e60264024865f0e7e0ddc144820905f2207c3198331124e0b8c1e6838900f6123406880bd0e4908264d185c50616026439f8406840325b420941eb813207aa0f6c9650ab60c5c300854e83d700cc4cb873f0eb5030614486a111ce0d6c1d185b5039a26746c680c11b1d071623e8446837f0bfc4d141a393360bfc4d140bb9346265c00389950a3e218c2e28489097613f44ce83ab0e8202643d0819d133e103c0b580bb015e1d7c1be419d86de08420cdc20b1345063e4ec809a815300dc4d0866d03360a2422981f10152064c4d140a98152113c4ca41818b760c820bec9ab062105ce4ec8cbd0fdd058628b84d082ab16ec40683e28137) (q (ReplayFast.packedGroup 6 0x6e0098023133a05ec024837713361e8401681930066265c149800f000a147c00d83c3011e017c25f85a509fa13d40ee852903c62654001828b026e00ec2bb87e704920aec38782a0803700b449b80130046003c0c98293000a00c4009802302f601241bb800f1336121c016819300660a4c002851f09ea13bc01a802d09ea13f40098023133a05ec024899b0f42064c01989970526003c0028029005e006c314836705d214a40b680030fd6265200dc00f004e004c1bb8033132e00dc00d801d0516139429a4037933605ec0098049005e003c0148027014200b427784f509fa008c1bb87a1090e064c01989970526001428f803709fa26741bb899b0f4200cc4cb800f0cda147c2528355088e29b41188995048a1d0c2bb831102be0be403a809c806f005c4ca86170aee0c440fd82f900c100d61f8813f098a237c0a283c1013e070412a801703f609341274031897e0cbc1e0842d086615e41aa802713520934128826504c60b22017c00f09fa1e842438033132e19b423e89950aee152c1884023805a003c26a80a88027003c4cd8487005a05ec0c98033132e0a4c336851f00261354273808703ae13d41848355004609243b087670056071404283b305d210a44ca86810185008e0bd802d001e19b4019899b090e004c0eb835506960d94184851f09ce13d404384d50a86213c3d08193132e0a4c002842f1172079440482030046014c0ab40238056071404282e9132a1d0c061831106b61a02009c99b109e18dc3d08997133a1d9c47e8295095602e40f2864f100e055c31487370e5e248424e83ee801f003c4cf851f0c4d003e007899b00ca004c01989968027004c007899b0cbe0ea41e083c3075e147c15c803100260ebc007899b0752147c15c865f00460f0c1e0824b001a00bc17b80e1050a1e844ca8615009d00be016801307860f041258293075e003c4cd83a90a3e0ae40118193065e13f4006802f050a1e844ca82cb059e0554188403180e2265425987430b520fbc0664023805a064c00983c30782092c1d4899d075e003c4cd80050a3e0344184857909360a6c011802d000a149402182f300b5008e01180130af2003c4cd812f005a001400983c30782092c2bc8309053600c4294800f13360ea44ce8767093612940688193075e01f40bd82f30b4a0d9c4cb86e911fa193c1a2854904e2253c1bc88d505ba0aa40498837015e2652011c03706ee00d401889950a520bcc3a1886306ce265c32f82b90b52008c1f787650eda23642ef82e7125e0aea057c99700460604434821c80fb197c019899680272654149851f0992107421f800f002601f4019899680fb266c23e847b00fa266c32f874306b216a41f7899d10c618dc3d08577022a1f9c3b284fd12b612fc17b8643055e214442588bd0ba101f63a1851f0aca11542a185d9132e16a41ac89ab0699004e0c9802c801f00b428f82ff001e13f4242400f8a3e00b417f800f07821364262400f80fa003c009407d964201f45d08139132a1d0c1438293005a0cac17f851f1836092c019817b1052265c5c68bdb02b20e241c3865f149a064c3d2828f00a21dfc4cf83af0b5202bc3d082b902f902be01682ff02f61e946c6899f0a3e064c3bf812d01021364019899701320a4c4ca8863065632f41b98cfb04460a64124815d015e267428983af0b3205ec5ed8d7b1a1e306c22f81630b461ecc0c28d170c260f1c26b80d3066e2382057c0ab046e11ac22040ab840a058203ec51f005a0bfc2928193025a0a4c3bf83c30782092c00b848509ea020426c804904a608da032c03300b7001c4cb403980aa0192016cc1b00fa2e840028bef02f62f6c4cc802d12da267c2fd8b8d06920a044fb82f5132e1a4432e878501aa1bec60389350c72343c02d8cf909fa0ed423980af0962147c0ca82cd1af602ac2c587b30bce0bdc4ce82930dbe117c1fd803901a209746c7873f06ee163c04c80d719520ad43b380d911ce0c544da809d0f3a14ca06cc7670fd210ba06bccbd074233e45f7899918361fbc4ec8d1703a606144b28d9f1b421b6420b80cb06aa069c0a787e3003615bc256805481ab2664016896d0526267c1da851f08e6097439f80990e4102be67c81fc805b00b40198996805b2664057899f0c7e02ac03e851f0cbe26542e28833005a169c0cf80d51332267c31f865f005a035c27f876f10ea20342d640d7933218fc32f802d0b8a1cfc189857f103e0fbc06640d5933a0ea426a85d90336050c2f7851101de0fc4159831310c6104a066c7a1096902ee3d98613041502be06680bb052611cc28f83b504ba02ac03e89990e7e265405780d10286218c0118947118e152a066c033132d02ee05d8994819320e439240bb815e147c4cc80bb032a02f643180bc817722c408c8221133202bc06880890b8a11cc28f83b50156083c43183ef10221c8c3b884a9017902be04489990b8a02ac43180bb1332147c1da81950da214140cd80ab13321714149851f10c620440448473076a097403e848906360f5411980af099502ee24483d50269016e05589990e7e147c4ca85c510c612242a2857d00b602241ea80c901aa08040ca852d133d02ae4cc899b00b6266c4ca80890a3e26642e282ff10c615142be848906e6136404083290156265443189990c7e0dbc18c40ab933e14b40ca82210a0e) (ReplayFast.packedGroup 6 0x15402dc36303e501564ca8743032a0852027c9970b6e013c26d4053932e23f432f812b0522055c027c0f9035d010e0678738807300141c28994806f265c003804c804f26642e18026806b077c2ab82bc80670ed4084403183c228ea017c757042100b64ca88630bd607cc19b87b70f76138a015cd8f0b0a144c2dc8104804f009c007402993321cfc00289a10bd607cc2f4876302e20d8c27e8088804f135c2c94021881206aa00eca030db218f4065401b995205e200cc2870aae0ce200bc17b09aa065c077820d0a21003e0bd899d001e265c00a89a10752044a007c9a1000a05ec0078bdb002e266c0038ba105ea1d3c0148d8d0b1e32f42c58d0f19f234e460d82bd13ee011c028829901ba072c40e8175003a32a2007c0171336001c141899d004e25b4007884f00322652007c0171336001c013896d05062674007817b09aa006c1ef802100ae0e0400c89948037009c4b680171336001c3d089950c42009200cc7a10bd6218c00d8425003100a623980171336001c4ce83a90c92191c15e8029171a35f40028d39002e266c2c58d0f19f2306c0bd8bdb17420bd402880dd0aba0bb44fb858f197a19f40e88299039620741608d1713b21fbc4ca8385195100a64ce817b047a00543a94027802e266c4d080071a1e005c4cd858b000a34e46be8cf902f62f6c5d082f50a421a4460d865d05da27dc36580dd0aba062c40e87b30b1e291c00e8ca9197a250a00ec995000a005c1c2899a80371e8432f831c802f26744d083a9002e05ec040800f09aa114c2b3837f065a091c1f380ef05060b0c3d0801b133a00144d08453030e0e144ca401b879e0b4c076860b011605444e7899904be13844318994802f2674241801b095e005a00dc305060626744d083a9002e065c4e7802b10b5005e4ce817b0102003c2c889a109aa0312009c36f06f9003e0ff8997040e22644ca4005800a2682004cb1117de2f6c098810a800b00b428f8009133e0ed427b800501a20fea002c009133e00b427b83b50a3e064c1fd8995003a00244cf83b50a3e00b427b817b07ee33e44cd858b1a1e306c5ed800f07f624f45d082f51276265c5c683490d220bb44fb865d0b32139c4ce801700262c4433e81ef0c7203746bd8005025626542ca8b2103fa1ecc1d080030a52163c093829308e629b40c985011b1e19b45f8817f197a0c7c30e8d1703a601544b287e30db202c40b2841506ae01ec0f48ca8802f05ec5888009133e0ed428f802d09ee0fdc67c899b0b16343c60d8bdb001e0fec49e8ba105ea24ec4cb8b8d06921a4417689f70cba166433e81ef0c72037400282f90f82139c4ce87ed1af6363c590823503fa1ecc65e86131a2e0612009c51f052600b4004899f09ee05ec273899d126e0bdc1da83f713360fbc002800f0cda064c1fd893d0026005c4ca88630e862e8449d8b8d0cfa176c239801d004e213c00d4027932a21e44df81a5039e0b942bd401d817a1c0c0f5401b933e0ed428f802d09ee0fdc67c899b0b16343c60d8bdb001e0fec49e8ba105ea24ec4cb8b8d06921a4417689f70cba16640f7863901ba139c6bd8ca903721ecc1d08d8f0da60f1c17d89ff1a2e074c01c40178a3e0014016800f0cda00244cf83b509ee05ec0c983f709ce267449b82f70026266c1bb824914721d9414582ad05ba0aa405a8261132a218c08e401393360fbc1bb84eb060202e4124876701060ab414582dd039214a408782a9012e02d4051883704c206dc40082070191002600980f9005a05ec0c9800906e6003c28f877f085a02ac04082ff090a13d426c812d05260f0c1e0824b002e08dc0868995075e0cac4ce80910f4a00cc04c866d0036009c46f844f0381006e4ca8997013a185c47e869904ae10f405f82030c1a0392009c009005a064c4ca84d90066265c0d78898801300b40bd819317b600cc5c689970526003c3368c1b133633e42438ba100260bdc4ca87430b5215dc590828f149a00c401580290012266c2c58d0f19f2306c0bd8bdb00662e341a48347132e003c243869105da27dc590828f17422934016801305ee24dc4ca803103fa1ecc33687430b5215dc32e863901ba12dc6c6801b1af6061400e8d168013169401781dd03b6008c25f832f141a10cc1aa800905a900c60198997001e19b43a185a910c61e840168193006213f401787e7011e0be41f8813f03ae050407f80fc806312fc2bc832e805f05ec01685a50b16343c60d8bdb00662e341a48347132e1a4417689f70cba18e406e8577001e19b43a185a9096e218c49b8d8d0b321e8427e81c30fce0f1c0118cbd0ba607d46be80ba8047051c314830c803b00cc4cb800f0cda16640bd8bdb0132306c01883c70d7d006e016899b001e00ac149851f0752139c1ee802f088d004e019800f1336121c04c866d0a3e004c654858f0046006c00e849b006a265200ec013004626742898d7b1336162c67c8d0f02f62f6c0198b8d06920d1c60d8997001e121c348865d05da27dc654865901ba163c01681930a3e103c6c68b21003900d66bd899d171a0d244cb8691133605ec5ed8d0f18361d0c2d485770062011c21385131336162c67c817b17b62e341a483471836265c348865d05da27dc32c80dd03721ecc0c281731a2d00c643187430f42265c31f896d033a02544bb401d851e06e40b987b30415)))) (q (q (ReplayFast.packedGroup 6 0x18fc2d385c50e8636344d08473001e01741da85eb03a2197c01b8725089e00e44d08473050605ec003816f133602041bf8a3b01e201b4021839e80732e8433e8b8d00c619cc33c8675029222bc0468342806f25b431f85a713420a0c1da84f10db62e3433e8ba1000e04ec0798871133500a626c8028806b002c6548176804f33ec01380351341009e60d802702f633e426c89a100162f6c141803d06fe00fc2b8846d12ea048411d4027932e2e341a48027132e33ec00389a0804f2e84348867d03a1000e0138997171a00dc28081bb02f600dc0c98d231a4a206c40a8027132e080c32f858b1336020426c83410bd6003c01c80030182022c0b480e68073009c4cb800b0b16266c1bf808100ce268400785a3099e0be401d80cf0e7210f422f8534806f009c5c68c1b1a4a348c1a0881502f62f6c4cc8bef0c2224d40ef8784804f1d0c2c5800b133626842f580270b16266c0bd800b09b2349469183411342064c01b402793320edc01e84ce803705ec5ed8c1b13ee006c5c68349068e077c176401b82f62f6c02c8ba105ea00bc1764011800235ec00d8da11b3e003c47887ed0d5a05ec60d8b1100222c8402c804a8023306c0bd8b2102b500064d085eb0072218c0008425070205ec0058209089e0a0c3a180270a36114c0248011007e09ac03982ba802326841d48997171a1d140e8867d1742001c330899b0022120c18281bc8003306c0bd8bdb16420104000801508960132000cb211836268422983a90bd6218c0bd8bdb0e1a0a1c02680470ee60cdc000822e80830a0c4d040398f7a1e842414019800a1e8460d8863108a0e0459080188037002c0028d39197a006c2a0855d0da6001469c80cb0c02259440e8d0f0f6500de04081ff007a022a017c2bd00b21d12016c9a108e60ed4141827f015900a614181ff007e06d4236402782e2127a00cc9a100160a0c0bd8bdb006e00642b88047162204442ca80590095008e4d0800b050605ec26c807e801b04f4011400b932a00142f58863005a003c014899f0016265c013800d10aa00e44cd84d911fa197c3ce804f0c6e213423488d70f32290444c87630ab219bc43b84830b9d00b600589970bd22652013c00b132e00a44cf80390326009c1598442801b0014014899f001a003c1e8863b118217843c487631329003600689a109fa0d8c4ca800503e500360068029133e1db400589970cbe003c1e88039133600b4101802f0052267c00589970eda1a2c3448203132a218c2f581a8805f001401785e10f120104014899f0016265c002800f0072266c1e8865f005a00bc2f087970f1e1a8c35388fd0c6e21dc311848f0876235c39b8921123a11942eb8609132901063b18994805f17ac4ca402d801e265c47e800509b2013c3cb85e10bda2304020852701c50036002800d0f2e17842f58994801b00e44cd80050052267c0058997001e177400684d900a6020447e865f136a26540f987630f7a21dc16c85f30a0e1c3c2dd87fa801b003c005899711fa197c01c899b09b20e6c2b9868b009d002e01c899b08a2003c014899f07a2002c0ca81931332170c006400b80720044005400d8efa00ba005c17b0072266c2c680391336003413e802d000a003c014899f183605ec5ed805917420bd41e8800d04fa0b1415e82ed13ee00e44cd84d9079e01e416c8d0f00a206c42c78cbd08a218dc2898d8d19f634e408f863b10ee085c0178999008e076c52a8299001600e4035400b9af6002c0ea885511f2166c2f088db0f22173a016c37f00bd003602a89a1050601640bd80391336003405682bd08fa11ac01683931af500b602a8005001e00a44cf89a1183605ec5ed805917420bd402882b3005a145428d8cbd0072266c1e88cfb00b61d8c4ca405b983600140bd8bdb00b22e8417a82ed13ee1144007899f0a26363469c812310ee18c40178999008e295414c8d0f03aa0ccc19d81f90b35015601c899b1342003c014899f07a2363467d83af14160ea41e083c31af6015402d83e5053e11f44c28065010205ec228800f0a2613640d8821704361b3c4cc81db0b3600140bd8d0f17b634e465e805917420af460d82f505da014402389f700c1019600289a100b614e415987631329016e01c899b06fe306c00289a10072266c1e08029001e267c1e882c502f6282c02c83c300aa017c228807909b2085c10d86cf13320af40d881db17b62e8417a874f0c760c141928249075e32f416c8d0f0eae0ea46bd85131b1a33ec69c805b11f2173c46d89f70b360144023806194aa0a640ea405f8072266c0bd8079060a13641928241058a1144014899f001e164c26381ff01e21efc1d2405b80b2163c0bd84d90362114431b811f00161cfc1be822513262862005c00502f62f6c5d082f50016003c2898d3913321d3c0ed81e113ee0e9c34282bd008e295414c81d51a4a166c40c881311b6187c0c44055934211744cf800f032a064c0cc89990b861d4c1f2873f0c7e1d5c0b38440805b268401c899b09b212f4181830505061dca014c029000a265402d802d11d500a601c899b005211444d083b5032a064c0cc819713320f942398116805300e402a8029032a064c4cc873f08860acc4ca88630bd602242e2822111c2101a029c12700a500a64cb899500b613dc014405b800a016c4d04055800a265c4d084fd132a) (q (ReplayFast.packedGroup 5 0x20743f78d0f003e0004006858b001632a4002817b17b62c8433b83470aaa0a1c176867f0cb2071c69c81b9039620741e4800f0a2615d406586010b0a026c2c789d8803f363c2c781748033001469c800d0002002c65481b9039620742c58d0f1b1e163c0ba40138bd62652006c9950bd6265400f801b007a05ec4cd84d910c626840058013132a007c00d899b10c605ec00685c5066e0dbc31f896d06fa0c64495811b0061003600c800b0b1e265400f801b13360dfc654817719f6343c5908001134200140bd8d391332008c5c6823f037200d4017865f132a1d0c00f801b001e266c0bd8129001a28ec1038724805f00bc32f844f132900be51d80f1041a166c6bd87b30aba20740844013932e01fc4cc877b066e004a00cc995003e006c4cd800f02f600b44cc8023132e197c2278a3b003204a40064019932a00140058863133605ec040837f007a2684239801f003600b44cc85fd0f4a01a401189971132197c22780f1008216ec5888ca90002163c0bb8bdb164219dc1a3802f05da14045f8878514c600d469c80171af6157467d81b90b322e3460d8d0f140a166c1cb87b3078e207417d8d17029a0062020c9950e8612342d5858301f60e7a016c9950e86006c431817b0b8a0cdc1b7863f12da0df418c871103c207b4146401f807a26844cf83b508e6007c0ca8193022e266200fc995133605ec4d0899f0e8600f4040804909b2218c00f89990b8a118c19b8583005a13f427684f3011223840b587f90c6609842ff848b077221ba016ccfb0016163c0008ca9197a1fbc4ec800502f62f6c5908677068e26544cf802f05da266c4d083b51b1e0dfc0bb8d0f001e34e438083e1060a01a40168c1b132e27dc32f838f037200d422781a300de03c440e83c90b36015c0e6401f933605ec4d0899f076a00f4005837f0102012426c899509ee1e942fe802300d2146c4cb865f089e28ec07884dd03b2040400f803b018e185a01ec283134100e60bd84d514ce265443189a1001610941c0810700ad00de02c899680670ea401940358cb20e3c0c6402b933633e40dc81ca8053063c4cd4027814e268200dc19503261dea00cc9a1076a002c1bf84d9001e06841dd804508a6091c02b840b01e9005e00589a108a60dfc0c38017079d004601f817b03fe268400a8758800700ac0ba4001932a009c001801b001632a401a86590022363400089970db600044cb817b004e000c00d800b195200d432c80111b1e2f6c0178c1b008e25b431f85a7134217ac28d80290032266a014c9a102f6002c0248028800300040bd80270006006c0058ca9006a19640088d8f17b600bc60d804712da) (ReplayFast.packedGroup 4 0x15540058ca9050e0bb433f8c1b13ee1964000838f03ce34e4015881d079233e43f7800f0b1e00a40014009801632a40008025071e007c67c817b17b62c8433b83470aaa0a1c176867f0cb22e84009899510c6005c19b865f0042001469c8d0f0002002c65487ef0b1e068c40e800d0b16079c1e48013183605ec4d08283005a363c00e809b048627fc0118453056e054c0f8803b01660022011c65f000a34e46878001001632a43f7858f03462074006858b03ce0f2403b80130f4226540078d7b039a075426582d7032225ac0818124804306744cf4017964200140bd8bdb17e2009400f8cf91332064c01181830a020204006858b1a1e19dc1a38555001632a414382ed0cfe1964000838f03ce34e43f7858f034620741e484d900261e844ca88631342003c60d895f1362008400e8d8d1b1e01743d285fd002e109401781f701c100be32f88990e86113c4d581ad0b5204cc0d9402582f62f6c5908677068e0a1c1768c1b13ed007e002817b17b62c8433b83470aaa002c654828705da19fc009800d0f42162c68789950002268469c86590372071c0e5881d079200cc00f8d7b08a6006400d858f02ea363432f835d007226640888024803f0004006858b001632a4002817b17b62c8433b83470aaa0a1c176867f0cb2071c69c81b90396))) (q (ReplayFast.packedGroup 2 0x234c15f881d0792048401981091332009c2cb8199014a02da001c00d0b16343c0bd8bdb164219dc1a38555001632a414382ed0cfe306c4fb865900020e3c0f38009132e07fc4d080e908ba265467c80031af61354008801901ee005400d826f07ca1b342b44003801a162c687800502f62f6c5908677068e) (q (ReplayFast.packedGroup 1 0x32a414382ed0cfe00043f7800d0b16343c60d89f70cb20e3c0f3800300160dfc002817b010213644cb803f03fe268422e8d0f1a72163c14182b70346) (ReplayFast.packedGroup 0 0x268c65e8001001a26840038036800300240bd8bdb164219dc1a385550016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4040400088040000800800010000000000000000040a0000420000060000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4040400088040000800800010000000000000000040a0000420000060000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4040400088040000800800010000000000000000040a0000420000060000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 30, 53, 58, 77, 79, 86, 156, 175, 187, 206, 215, 219, 234, 242, 250] 0x4040400088040000800800010000000000000000040a0000420000060000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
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
    exact (j8.mp hpred)
