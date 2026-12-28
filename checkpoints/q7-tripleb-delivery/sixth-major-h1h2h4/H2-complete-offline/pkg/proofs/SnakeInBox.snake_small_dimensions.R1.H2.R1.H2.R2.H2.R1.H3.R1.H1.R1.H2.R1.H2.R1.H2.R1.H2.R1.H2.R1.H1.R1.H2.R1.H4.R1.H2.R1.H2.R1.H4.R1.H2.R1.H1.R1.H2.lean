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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x94457f8b3515c217cc4ca425195f22b9c57b8b0b16362c84596423984722c1c12842559622095458d8b2f024a2d0a262c1371715072e5cf8b9d098a2e340e58b8e898b08545ae829d055609d609b8b88842b09d426584c5165e085412a8b1c89972cfc264c4c516422caa262c21504a32c4458c421983f22c0a10ac1f904722c220fcc251098a132410a8219098607e2264c49b15a913162498ae48987265455285831545130662881bb18a512fe64681ab191d12f664d8299193912be6ac88651aad12a625784a9133a36ec25dc8ff1b7912be4cb8dbb08cf119c6de44a99b7612962148dbc86df0dbc6f389451bc90dbe4ce836e8943381c0e18e0884cb383c0e28e1084ab08e4585826509260804574423984aa128424d82388943124c573449b959e020c568413796fe04dc5bf8667170104de4cb8b81026e2682104cc8118fe0824130899e892f266431f873f0e19124e56f839915c10d264cc863f0e7e0d22248c23d047626744cd89410f6a24b2246c9451339122e3a185fa890f063c0c8817e890b0b040fb899d07d60f8c07f808f0311120e4a0899c88df272c0da446d83b603c40db4465832201c2230c99b0ece213c3d6894108a10a6614c89a0827b26542ff813d0bf5116e4cf808701320ff222bc2cd057511463ef899a8897227c4ce443983ba0622219c081017110be6cf88dd1b4110b60d889c7036910a622b89a0884b268422289fb087d0d0e3e3834287db1e1c0c2436f9bca379c1b7894913350f963a0872687bb267c1edc47308850f665dc8bce87af30140f08c0687a7197c39543bf93420ed41dec47307610ece3f3899a825717040958320876310f44d043a59b9e06fc6e8439f90c60c821ccc5c713290e3e67a8d0a871b358c0de8d64871737c41c5436186c237ea1c5c3611bf10e0e4cd832913e20caa1a9c14906a50dbe6f284e51bcd0d866fa81c11bed0d76239899e86af0f9c4f883e886a705bc0c543518e861c921a4c99912c61c121a1c7c5030903ee07d862f13390c4e1468312867f1fe40b587fe8643200451f87fe862b2204441818486270a1c0bf430b8f461e9c0c242cf86020bf40bf42cd85be0b940c442cb9c2e389a159c1fd18d50ac60fe8c68855b07f463341c7838e2df2155c1c716f50aa60e38b78854b071c5bb429f838e2dd20f1c1e316dd0a760f18b6c8537078c5b5428b83c62da213cc1e316cd07b60f68b5084eb07b45a7427383da2d32138c1ed169509ae0f68b4884cb088457c425584422bda128c22115e9092e1108af28473048c56b4215842a2b1a119c2151589086610c8ab88453086455b41f9955208a40fc8a9a846308a454b422784961da44ce421f8c1e18444d74211833616943d7859e841331fc3b98c8083fb317c0cf8c6083ef0ae402182c083db2d140ce8b4683c72d8c5b281198c82190c4cc8119133d072e5a989d116a9071e5b881a916e504960928b2116610496118812504422bec1008aed043e2b7410a8acd03da078c0fb81fd0412072c0e38e251c4629720e3c1c714d5072e0e58a788413082454141fd83fa2a420fbc1f71541078e0f18ab083db084455f412584420804091821504322c345878aff15f22ba45758ae115b22b1c55c822703f207b454c8a9b152a2a240928a86844f2aa41138aa484632c4458f422984522a140c68a86845307b454442278bf22652110caef034e2bc2100c123043e2b6a091c221044e08040fc81ed15562ab45528a9915362a545448123150d089e10c8aba84430854564421f843e08641088abc843f085456542199566068c55a42159582066c561421183c6080455741e383ee078c54f41f783fa07dc54741fd841207f45404209841208447118e2114b508460e38a688413072c53b420183c607e454e41e383ee078c54641f783fa07dc53f41fd83fa08047108e1f14b108060e38a6683fb072c53a41f983c607b454541e383ee078c53e41f783ee07e470f8e1d14ad07e60e38a6483ef072c53941ed83c629ec0f681f71c36386452941f7838e29820f6c1cb14dd078e0f181ed1c3a386c52a41ed838e298a0f1ca710397264453641c7931a297a0e2c0091426002a0e1c0091422002a0e0c009141e002a0dfc009141a002a0dec0091406002a0ddc00913d6002a0d5c005137e001a0d4c005137a001a0d3c0051376001a0d1c0051372001a0cfc001136e000a0cec001136a000a0cdc0011366000a0c6c0011362000a0c5c993131e26aa0c4c991131a26a20c2c98f1326269a0bfc98d132226920b7c77d000d05b63bd800682d71de400341638eaa000a0b0c659000d05663268006829b177c003414b8bba001a0a4c5db000d05162e98006827b1744003412b8b2a000a094c5910005049e2c38006824b158c00141238ac2000a090c0030a9a000208ec0030a960002089c0030a920002084c485001103fe13c800481bf09d400240dd84e60012054c271000902961358004814708a4000409b844e000204cc12b0009025e09480048127049c002408f824a0012045c123000902260908004810f0474002406381360012030c0990009017604b800480b7024c0024051811e0012027c08b00090136031800480970184002404380ba0012011c05b000900860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d) (q (ReplayFast.packedGroup 6 0x115a3c6c5eb13291e2e3b785948efb07fc0d7477b86fe1a2a3bcc73109b51da610381ae8ec3197c1a8469390e6258449b45ed8bda26522f2c5e50d251d5e05c805b01751d560a880890aad022e0d7808b03651d3e12082c08cb71d0c32d4735964207e21a8c5eb06a11cb62d385dc8b6f169c2db45c78b52171a14dc6b305351cae35982a48ba71acc2e942198b52086210ac5a9042917e62d482290bf11c5e2d4822904d507e62d4822903f112a616584a889270b2c24947158dd6177a389c5a705591c463758d748e1f1bac6bb470d822a159a011c1510046055a385c3d718251c263d987b503091c1e4b2892a87cb0f943a08a2b0e411c166d38da9085e363c6c947038a9a281c22046ff83fe02e237ec2e105c626b237dc08101061142372c03f06fe189a14ec2e719bd029e2d4829d0df62e8437986e5014d1bee11980a68de705dc5c646eb934235bc1dd8d708b532d4c07c8b54859716a44d042298452010416546e79c0a09d2372c21904291b8e4cb803308aa1b8607b81508d9b1b342c446df806600ba36cc50f024e132236bc25d0b091b360b6858a8d93025c0c441f9962207e20bbcbb302ee2ed207dc99f01f627cc2af46c781ee1582362cb3516661afe06480cf03111ace636824918dd1ab6239854882c305840ac859e8d5713b450d82728d2f268422a84248d27170427944e7933218fc2e2896d04011236273848c87a71cc41e94691813e02840bf4249844e09244cd468b88ba197601f82b88cb71cc432f872c8cb300e406780ba8cab11f422044e589a61392328c3bb0c85034e06980d11359193e33687208c9b1c8451587268c9719ac33481848c8719b42a64641826605fa31ec6650cc6061231dc8d911b6062a31bc3bb07460ed44ce8631928624b2317c4d909cb139449644cb8756132a313c1ff0865082e10587268c4b091c23182b88c4301d423244e5928a13944ce461f932e07fc07481508c3b178c279461790f621f40c2461190a60e044cd460790a6213c22e8605807e0aea2ffc66b0be21c822fec0c900fa02f22fdcbdf17e917e613c8bce8be72e4c5d544c397262e9213cc26b053e2eea135c13704f22e9a09bc26b026e2e52250c66b0e86179c39042318cd221dc0ce863b0c4a18720fcc1f9164e08c42618b3a84d707e413584a1165112a625485c28bc336746d645df9af236222eecd470561176e68f8d368bb3333467145d38b6a32e22e8cc2d0b65172e6018c168557300c60c40a7814e2f1a14ec0a7178907e614e81f916090a765808b1684eb37fc1324215842a2eba119c2151759029e10a80a7176108661198b96842b172c13a82ab053a086410a8b5e8b9708cc5cd45c784662e62132ce0104c90d866f983608b8737841b745bd9bba1312254cdb70951124e6d984928563355415842ad9aa60ab22dbcd510b6e12bc6ae45b7871a35a22dacc7b05510a9663c82a4853731dc14d45b3987e0a2a2d7cc3b04e1092e61c824a853f2e8c13cc137172109ae59c8230826f130c09b829f04f22d5c59b826a826f04dc5c144c3964a12865808b1284532a5411442cb952608a2132c2cb04ca1284706426584ca3852165c2cb0986128470544c384ca384a254c49b1b9a12a46e1449b874a375a249c2b31b9612a46e042b3874a3752158c2b1095e3582158c38d1ad90ab615684af1abd0ab61c68d6a85530aa4156820919150ab625f8c98855312f465342a5854a0aa41048c88855312fc64b42a5897a329214dc29b054a082464342a5897e325214dc4bd19450a2e159828b0442313a145c4c118b909c6158827104423132138c4c118b5092e156824b0442312a125c4c118b108ce11982a904322d6c14d4233826e2e1a118c231054a0a2c1388b58846304dc5c242298496124c24d8233045208c426143bb8776267c1d78879133916a66e2847d1b8d169e6a68d4b0b4e352c1c08d4c8b4f214c4cd45a38e86078a237c1db01e211bc23644838476266c113823d09061f82232c19b08c908464a1887b125905562f7821082a7265c0a989cf02a90d5e1ab899c813b069c04e459f8e1a26622cec709133116663858998864b0c944cd4595833e1d5a2c8c8a11339162e464899e8b1323444cf45878fc2266a2c2c19f046915ae1f1899c8acf067407043238646266a194c32913350cb6196899a8ac706a432d402f831a00ba2b0c3e913391006200899e8abf0ffc4cf43fd87fa267a2abc153132d153e0aa899682af055c4cb454d887e26822a5c4431341110622089a08a93111c4d0453d914a267229dc1c312f914de0e289848a2f22744ce450f8c022652279c19b0b3d13b63028994899317ec4ca42738bfe265210cc27309922cf4588899516422c9c58a821915fa17b457f44db8e4628b4393415182a2265a26bc291052e05fa267c83f14822112265c3ad02fd130e2618aa686df0dbc6f544c586de37a224dc49b15a5124e2498ae287f700f402682ba85cf33441738cd284ab301438b8c0684a3348c4078d2484730ae405482ba844331143a38c4284031c144cc41ed8e861c820f1c5eb0e41072e2e285fa838f265c07c81ff02a1049619b880f133503ee1fd899e81f303e407d89968247210c522883e814f072c26281c703c608545b081ed04aa08e40928123040208845a08b431622094457e8b33014e2b3a128cad715d6) (ReplayFast.packedGroup 6 0x12cc28a851b04720aec50c89b900f606245284a058a3e17ac2e5845d14160a643ca494988ba231e00c801b12911e562ce85a28ef7147c3e389948907120c28f8a0b132a17ac43189090b4612842e582990fde11cc4cf896106922674123899b140a1e52241c4830ef6231c4cd477b8a3e120c30884b10932231c19280770f2e135c3dc877b0c3a2652463c283118d120e3dc851f0f1a291a02ec05d09090556258849902aa120c524434992860d22524c99b11bf1694349c37f1335169604083248907055422dc23b13350d263dc869283e7192c2d14155833e1264259851f0a2a146c50587ad11be092404d80a3047608dc11e899d12820d2446f823d133a055443e819f136219ac0f9899482ab237c11e87ad033e116c4ce89410f5a24dc3f8815514ad116e2d284828693116c228808314b200fc5248083137200fc22e837d1362197c325866d0fde054c0948109116e0d241ae4a498106117415d8a490bda1bfa52cca191371116e4ce845d10a6213c30382a303fe018403d878f12ea03c421b81b503b6116c3c9899880c307fc04589b90faa010c03045a58b4a295e32589b18b46265246fca5511be282c4d84a5589620a444cf4a5383fe1f5c5078a5181e210b2524c84f0f5a291e4228a4190c6265251dc3b9076e1a42517c7ad125926064c0899691cb258447246cd8d9a265a371c99703fe1b8a4bac0f112ea056a512c941144928b607b877c944b185c4964a1f85aa029416849eb83fe27aa3c9c7ad0f25286616f82e503de07a2504c2071411284e12d8188928f251c3cc4a1184e604f44dd4a0f8fae280c0c44a0d8bd6218c1f6886c9413221c3b44493934a23dc6628492940f068c0f84a058bd607cc0b181228c3b218c2f584ce83e70c2c30e41ef83e607bc0c44a0380f62072500c0dd0fad26ee46a88d71375124e4de849293ff267407a842d013215824fdc65f0b451e664988a511259167e01f8377017505864cb81ff0f310516100859f028a0582249cd7b13c2346c2ed882309251b360ff86e082c316243668161031527c614488e0917f1d0c334864b0bc622fa3c9c9410f252256099889492ef0a244bb49eb807e279e1bb80b89223136404081b28f2721cc3c941e9922207a437e44939a06124a315c62b0ac527962e885d293c325f4683498390b2260a4e8cc291219196e2f5865a927f24fc4ce49219242258a4e7c57d04e51e7e4cc85c50f3d124e6988d17092526a64b489a8938322dc4dc498182ae27042a7417782ee26024a9c997007e254a4dfc2df0e9d124e4148d2d0f62205c24949bd99b6261a4ddc21f0c7526e60d889cf0365258e5f28962936f00dc0a8496397de1fac5fc8962936b308c43249b3807a0b9415e49b1933a118c4bc49ab8bc607b230ec1850b8218724bcc979133926a63a2853691bf1e9446f486990d214da44ac0e91129269e5e585f9924a17e2249c94b092526963de838e93472f2c4c5c0a717ae2fb24c3c7bd19e1260e5e58bd493032f2c5e9497d8f7a33ca4bcc0f709aa15aa4bbc3770d1525d604981b492c730445ed85fa92b725044aac0811335254e2318150856f118c15b494b9296267c6f6896f1bdd252e6f688431bdd1ef667387bd19d11396269848d09ca294449841f183ea07c40c4470b93322fc45fe870a929300f43c74641826a190249fc3a909aa246a499c735124b2bf42f68afe92432f945fc88e29237267422a86c6923303dc4454911859a07ac37e44e793321d2c273406180c2062202ec32500ba0cb2432c8b510c9243645a85ae8ba322d42e849098cd2168a480c9a1074611542a548f799960a72472c7b912550eee1dd89a091c70f5c60748e19342197c45e864291bf250434948d1934221e4464c9db077d231e308884f0d1522fe2e084c8917b11744cb48b783be07644d648b59862081c617485990b222d44578ba8916b08545e048af97662ed44f08ba09143145c526844a913b12344a08328912b063c1dc870c911702040ff81af110f278c0d648858e7e193a43cc3b50d5921c64ce8591147614f22f1c5e30bce061240ec05b1022207404e4177971e20f44cb8bbd177e05dc5d084c290df160c4ca45cb8f72218c41f42ab8b960aac6028c0717fa2fc44f48bee90db213c3d6884890cb092c14d4859842a2f0a42bc72b1969210e4b884fd13311e563d687948c3b169430e482b928221cc4964291852220aa2f2c7bb0bc920f62e385f290732594498482f876e0ee40bf482b876e1b5a414cd430e25208e39687148bf31c5c2fc83d902ee2e823fac7f504a2266a40ec04f00a206ca40bc7111a7e16da408c05d00c606ca02dc05b00c206ca3facd23067a3492254c021003e1b12249c99d1af636046cc85e109520d84373838b0b7a1c1424947f38cbe1cfc39447ef934211742ce43ed8f120fb22cec66d0a9516662cc8a250b391fae4cc8bef04aa1f865fc8c0e8faf076c21c47d5807e07fc05b47d38f6e1eec0c247c78bd61f1a3e6c99f10e618ec2c447c78f72218c26747b5857a27b415d40438086012c05b47b384720fec0c447b18e1e3612399c73311f214ea3d4c08108c11c8e2f8812102261c8a3cfc74104011e5e3cb879b8f1a197c0f689948f33265c22e87908f2f265c099803f08ba187a391c7310c7a1c8a3cac947126d1e4e4b189368f2300fc0a8478f8506))) (q (q (ReplayFast.packedGroup 6 0xd5a2d0c20703fe16821c1c82f070516e610387268b431fcc4cb449394fa0c4a1e9c0390ca10d4e32f866d02c10d264708a7e856f0ea439f810914e6254a095c9a1132a04ac118c3a90e860424108ca7303c504ae02e899d0b4226543a185eb10c604ac1dd83b5133e25a449f82310f76124c2f285c10df220ac37b8870825701744ca8863133a16843a185eb07a6265c3908a7b1212193c3938a790a3e26a453a899f1286187c108893f0d1617942e088bf105604ac37686ef0db21a3434388a10c560d4a118c99d046216844ca85eb0e86192c0c287290afe1bc437a883910e10846118862480bb268402e828304220d2438489b08423266c02e82b7132e196a02ec99d0d9a01744d0828306921f0c2dc899f08e60844318863710fa1fbc4d589948d9b0d244ce805d0f86265c3918a770bde1de21a4c9951236268422e803f06921e6c366434980ba12c44ce891b11a2267c1a4491b932e1cc43cfc761132901764d0805d08a626544fd8997007e1b362d1866d0d99017602e899d069101764d0805d0f42267c23982830f3d01764d0891b0506266c1bf899b06921ee44ce824708a624bc272805c9237267c23982830f721e7e31b865b132e11743ca89948cb7196c4ca474b932a15f425086130b3d135e4cf80fb1502043c5094023933a115407b802312350e0e26b89a08297218c4cc814b0e960e0a26bc47309ad1a2e3e984930c490e0e4cc879f07061a2a3a5c74b13291c2633587089263266c03c8191128d1d2e2bf874a925724c449547098cd2269c384899e934f11cc4d34931949e24c24d4c51f14d5251e4dc832914020c92480c9a108e6240249bc9a10a3e27c231cc617126d0e0e31c87d2848b09140c4433d933601f419e838289e7020c279492f875226a2381c70313411956336865490ab1044069415585be05521f2c5eb07c91cce32581ec8b7321cc49745a190aa1cca249c5b90b4213ca15bc03f06fe091c24989f5056d1c263848946926f1e9449b49a987760e8c4d449a383ba268a541c5eb0b952a064cf847314c529ee33581ec8403266439f820092a71e343904245848a266a4a8c94112a51cce4a8873294f31f4c30e493f8f0e1edc49f4a738cbe19b434b89968047008c534c0df0ad52996124876712ed2976535899e925f25844974a25860225044cd48d193420a0c46849698e8625a44828868942303c453d49eb807e11744e7c377051208e237cc6f909e526ee43988e4936f266c1d9885314d11ea604187a8914322844ce49a78cbe19b44808996930722540bf474b932a1d2c0e54953891a256c192483994222652415c9950c7626ec4e747d588de11743d9c9490d5726fc0c4414b932a17143a0814a8d171714431833e829729e4431814b14c9194606780b68c4b06141f68a7289431aac4ca449386fe00fc3124491850623820f9c7ef132d05de3d6882a806f064c0c78191006e19442d1865f0cda17ac26d8207136e254c4cb845d062605dc2d1865f132e1174336819f03e61a2c1ee849082ef121c3d98d0f1836128448483431072168c32f85eb1a7236bc3a1807b09521fd44318b8f0432260c4cb8dd919522c443ea8b21126603244d381770a1e32f42e082e7144a33ec24949538b46197c4cb85eb09b6081c3368952936f265c4ce895381ee254a328c0370bd6128448483430c2207ba1eec3bb10e60f7201bc5a30cbe265c22e85eb09b6081c336818f03220c4c0c98037069a26dc1b8834d1336194451749b78c8626dc4ce40378b46197c4cb845d0bd6136c103866d031e0644189819314ba0da44f580370eae1eca4f5c193031e064452e83690b46197c4cb817f033e07cc2f2808313d529762d1865f132e11742f587430626297432889a991ca267a3d9c997006e26a43d98556936f265c22e84cb01ee26da53fc73f0e4129f60ab899689af268426b83b094f7064c2164a79932a171443187410bd6143a53bc6170c6129d622f842494e71f4c49f4a71862a2392537c7a5144929b63d68a24848b0914092832294d7268414988d094d3161c04180b892df210c4b7899e9353265c01b8754917f22fc4ca493f90ea24fa30fc905135116662cc899882af00fc30f40238ac2008c0ab4a6793420ec44ed8548877b26843cc892d133e0eec1de4a658db2062a531c99f0802275c1fe46c9932a15fc2f3848a8047008c36446e58bda1b92530c7b9107320e45278706925f250c4974a2f928228ba52ec9a108ba193c38149a380fe26e2249c9a317e22fa449082ab0e1627444da89e510ae32c42ec8492927f1d743c5410982121e5e4cb879a890711cc12e82d082ab09041614109890604244ce8499096628b42418109127e282c4ce845512f2037c0aa8499096627fc03d818900ea19040aa8797140a04244ce803108aa1b343cd4a0580ea05fa084c77b08ba120c24c84b30a2a146c4ca8a05086a042400e803d14ba00f400d801908ba297e308878e94bb295c22e87ad12822524235847313660df44cf82490f26270637d89c11331295e4cd87b506fe02040304109932a281421a84370a3e1dec22e8483093212cc28a851b14ae17ac01f810914b708e41bf899b0f5a07be4318844821300fc0ff89750312283c02d807b133226e43ea83e503de07ac1be8153021226b252bc995140a1dec01f8611086a11742418a518932) (ReplayFast.packedGroup 6 0x1efc0c2426384c617563b9899e8b9f05340c545c992b2257c4d745bf9002292c3fd45b98a62062a2d6c7671282227a2d1c2d913e60b522d0c11707ed166635b86bd08ed165e3b787f88b2725843d287f88b1f216c43089ae89f313e44b8899888ef202423b458d90a2212c4d74309860e0c240bf4477901a062a223c6990ad2267c1da8477088d15a634f8a270d310ebe4cc81d713ae074a182c3af10fe26720b7c99b0fbe05bc3f14303860a0c0c0bf41fd83fa31922b2c1fd18c515764c985c88ab7263c2d642639322098a07ec98d01f9156614184468aab18d434e45538ec623643c2407780ee01c22a8c00b131200222a3c97f001515164b9800a8a6b242c00545318f06001a296c781000d14a63bf80068a231ddc00345098eea001a283c753000514163a8800289e7195c00344e78c92001a272c61b0005136e30c8002892f175c00344938baa001a248c5cf000d11562cb800287cb164c00143bd8b1e001a1cdc58d000d0e5e2b48002872715940014391800e15740024353800e156c0024349800e1564002433d800e155400242b78006154c000427b8006154400042778012151c005426f80121514005426d8a6a0022134c531001108b62968008844714a4004421d8a220022108c5090011082e28380088403141400441f3873600220f6c397001105de1c9800882c30e44004415584f600120a5c277000905161378004825709b4002411f84d2001208dc22d00010426111800881b7087400440d9823e001206bc11b0009035606d8000812f0364000409581ae0002048c0d50001023604a800480db0244002406b811a0012034c06d0001017e035800080bb01a4000405980be001202bc0590009014e02b8004806f014c002402d805a0002015c02b000100a60148000804f009c0004025800a009400340178002005c00140158002005400140138002004c001401180020044001400f8002003c001400d800200340014023932a00dc4d089b10cbe265c01187c6806f1e340aa899d028a05544ce8097134226544cc803700ba1d0c2dc812b06fe0a0c23989b10cbe19a43358161132e0d0c1dd81090c5e268a04bc097133d04ae0aa899d1342266c095814b133e0eec2398283132a168c0b0c65f03e505564ca89a10bd61d0c4fd899701ee193c0b04097812e26ea0a5c097145d051604b8a608257025c0bb410980ba1f5204bc9a10296266404b82b71339025e0f6812b076a052c4cc873f0bfe265c4b2810908ba025c22e814b13320424372888505061c0a04bc99b012e066c2f7888509260d22095c14b1332267c3c9899b0e7e254c4b2849710e618fc09585a103da265c01f845d06fe052c4cc896502120a0c24881550caa12dc0a28a07122107b60a5899907ca26520a5c14b00461e5a0a5c9950296078e14c8a82829704ac4d8865f132e064c0f184d90f8e0dfc0a541e3936219ac33483430f1a266c0f782830cbe265c09581090c0e071c24e88e0829707fc0a541c783260b9416f8230812f250431c4023812e267c01183771292017422e89eb038e26543dc829303c60eec383892d1332123401b8a5283c711cc3ca4097838e26ec4ca8743133a03dc1a981e280470a4c0118369012e267c51d847314cd025e0e389950bd6008c1b480a1013e0a4c04b899d1375025e26581ec8047071c4ca85eb0f72025c105899f042226743cc88e50e86193c0ff88810e4e080432687330dea008c4cc4211838e082c4cf89ba8417082c239899505260cf40e3809704221ea40ff8033077a113e1b980b8877b071c0c681ff0f72025c4cd846114ca0e0e4a081290bca185c3f88934842308444cd84610252091408e8a6c867b267422a8794848b28344ca4211838e26542f587b9012e0e64495896513322254167862102fe067c2e08732841707fc0e387b9012e0e8c4ce87a9041600cc4f3420b87761c1c4cc83a3133a0e644178621144a24b20e3c51f132a1d0c0e3899d075208420e3c1c70752082a118c7d703fe284450741c7825607fc28f89950e8617ac04b8a6b133e082c1dd83c107861a444d8866d0cbe170432585bb09ce24fc0c9897713d611741bb803f0e9609243aa81c7129218ec2c8848d141d082e4ca87430bd624dc39041ed88aa190c0f642018b7e1cca0a5c9a30fa9025e4ca87430bd608c4149820b0c9e1ee443186c90a1e1934100899b06e6025c100899b06e626543a185eb10c6143c1188293099221bc31586c90f72052c327820b1376267c122848d1286256c44583d301e203a41678357126206241c183690bf909164cf8473125625bc1b9892d077a0eec30b83dd06d214741ac851909e6113c32c85fd143e02f426b88550311025e4ce8901125e267c34b8097073e29c4272836906c60cf427986590489080611889950bd61d0c39084db0c9a0a4c43184c910de18ac36487b90296193c10582010f722404384899f0f32008c5384201933a26ec4a08a6f133e0ef40cd83590906260a011c19b091a246407b86e31336282426589410045052e4ca85eb133208044b2863302961662100c965040108c628f823112c22972315c13501421b7a118c9950bd61d0c43184c90db2143c43187430bd61ee43ff814d0a3e1c84118868d0d1e267453587cc8bcb00fc4db4357913a03744a8402380f6008a04bc997133a11540798981012e)) (q (ReplayFast.packedGroup 6 0x1a72501c80d0b761ffa500cd811b2527f61cc807083d701ec0f5877e93f72f6c5f149f581ee06ba4f9c4d5098d1c6e602871b180d27c61d9814908a127ae4cf8d8f0bfa23946cb8da710fd27a64b084fd133d26ee20389ba93cf200c24987f893bb06040df49d99a3634c2039c073091d04be024812e84bf097c2c2439b8f360e6c34149d79b2e369a092c125031121fe485885b04cb0d842de887f071609924ddc405135911c6238899e93632f8c5fc49ab92a626824d4c5311001173e4ca85c50ffe0cfc2e7850e934f15cc0c24471880a11c42af45718ae215b24c8c57d0d32263e1de8272931307444ea81d2930b0614325856c8aaf265c11c81730aad260e4ce89af0c6623d43d749818ae615b2313c0330c4d25fe3a389778732132249bc09f126d25ce4cd8767125921de29e8529089521d643a8877030925c63ae859492d305fc24380e092cf265c0ba803d02a524c614480a11261254e2a689dd0a912526106820f1359251639e872f0e4904be01980a1025e00ba49bc1ff00ea02e20a8c99701ee053c4ec815082e705cc0ba8188926300d409d802e8c0b214c4278604925f141c0b1858a925b266c4278450925726841d1855892370a0c2a548559afe36521c6cd731a9e0e32423cd291a7520e60fe8d188fe733fc68c47ef99fe344a3f3ccd719d91f966568cc0898332b466344bd898212f2366cc0b183d15966058c24897f2f7c5fd4137826e2eaa110c137174908260fe88551a2907f60fe88471a0107f60fe883919dd07f60fe856519b107f60fe84bf198507f610481fd0d9a088463a4209841232ba0fec7e303fa1fcc61b47e3853e1fbc610429f84f21f9c606427984f21f945fb427984f21f8c5f0427984f20a7c5e840778336004c18180768ef31abc0c187788b9b25ec2e641438902050a081c48102051f7e3ef836e90d721ac1b749198fbe170a485c86b0b8524266cd8dac920336746d548e59b3636aa470cd791b15234e6908d3691a3348469a48cf9a3e34d2465ccf51a1922fe6678ce2914f333c67245b3985616ca450cc01182d227e5eb8bea84cb37f413248859bfe380a43fcdfd1c050dbe6f1836e898b377c26247df9b721f7a435cdb70fbd1f766da87dc90b736cc3ee44af9b6212ba42accfd108f33ac41cccd50acb32fc25fc209195512f663986cc8413088425e84bf18e2082464144bf897e324225ec4bd193d130661a81fc84431fcc2b284c11866088462344c1898231523f9cc1d0fdf30243f3cbf30fcb2f743f1cbcd053f2edc14f47df893637346dd8dc28fbb0acc6e58dbb1b8112be1d28dc91b7636fa1d2c3a51ba50e361c684af1ab50e361c68d668d9b1b343ee820919091f7625f8c928d9b12f465041fd83fa1b341108c488d9b130462b469b83ba1b3221cc439133103860ce813902220382343c6a10d3501c60cd807500e118fe4cc810b0d0d08d60cf823d074e08d230dc1c50c7d154e4b0899f12ca259c2d089988a73071430d452f8356154a0e1c479038a0e2428e8538825b21045108846821b0dd40e185190a5d03ce0d4840b021a05cc079812c8c0318044ca43f787ee267a342c685132d1f56465899e8f87234c4cf47c1919a267a3ddc1c30a5d15761cc855c87431f8c4cd4327864e266a0dec1bd07410cae195899a891f066c03843eb87d626721f3c3e7133908961fc899e837f06fc2474065834601920a7c14f132d07460e8899883a7074c4cc41cf839e26620ddc1bb044907560ea89988f5f228c4ce46818d02265a3d5c67b132d1a0e34189968f3719f44cb4799914e2672301c60313291e5e4ce88fd128a112a3cacc31040630ba3c9cd230cae34923c2c25f04ba164c4cf478397661aa45da45ad8b5a26722aac6a10aa9139e2b484e70d4a062a222c04b0311110e4d0844513fa110a3c0c1dd03b6062412186cd05811dfe0d989d3036d1c0e07a809903690c060cd83010e051de635a8187031606ac0c44777982630546028c0717f227a45f8477590a6213c14182b88ec70a6441f43ff822e0ffa3aac2c10ea7270c15e47518b1a2112399c80b100e26ba060c0c1138602f2394c99903b20752393c47b02621122391c0f908590f8e4ce83a907c515b60c6856c8e431ebc3d5818485e733441798cd28e1307745014707839a2662381c07900e11be63d686e48def1d943f3469b8c6a1a6a37acd9f08323682378c7dd1335139e34a84e70d311bbe4cc810f0d0d1bb60eb89988ab3268423985588cff19fc4cb46cd83b2076c0ef818905ea1b344d646e5928221cc49a42038e72080c4cb46e389ba077c0d946cd85ee0b0235ec1db031e03940db46b7933a0eac1f146a38812102c0c4469787860f040bf468f85b61a3643589948d17266c3f18a3d0fc918de40186370ff11a1e0ed81d4887307340e98087087110ce39c837f08650fa64ce840b01e60fa221fc1a9081603cc0c1812c860b0c1421f465b99f21f3c67d46598f8a1e1c4204657903620540c5463f90ce18fa32ac9610f7e19463b7864f9006286c3fe464d87ca136c0c24649883626b231fc74d1309180624884970c0118e631a818a8c6f124c2dc42678902099a319c8d711aa26ba318c8cf133d18be3008a170c05186e4ae87491309186623982d68c0f11ec16b45ff8d461a9c4d745fd9b3e10346d045e58dba1b6c0c245d78f82) (ReplayFast.packedGroup 6 0x1642570c6cb0da62b820abc15712392b9e4cd837f1447020419441578d9600dc28f85150a36126425684a3096612c449189291a46339c0ab878181021df4511899682af1b4c4cc8ad117e237b44cd8cf9151e32a414182cd15ce10b46878daf02ae045438684730266265c52088450c220aec16087810076089c57182cd0312096c1fe82db01be0d64160885310892b7e420829915bd2ba64cd837f065929e6308884094470dfc1978329044e091c1f7ca231339055e0708ba104660a0c1738cbd07ae1e545ed8aff1b4234e460d8bc9133e363415e877307de21143028b8d0e6a130c0ab8907843217cc05388a10b66174c2ec838f119e1cb43c18bc117aa2f9c5fe8c13184e16bc3958cb51992337c6798d071a3634c46a187130e1e23844728a2f07b22f4c2fd8be50d9a2fe425e8c0f0fca308c3f3824b0fde0a6c4238cb1071a130466d8cf11a061fcc6968d3f0b6e1c446c38d831b2e364c6d38da310b612bc3ef87c3898a0d8453c43ef8506241c21b868e857b267c3e18a270f8100de28f8499096600dc3c683ef0d961b4c48e85e51332266c3d68a8f13360a0c56882cd0f5a2b2c0c4803b057a1e3c1138611101e0eca573c0ef01f216441138754920f159c3868119020e267c2c487c1059a241c3b9868e95cb1d0c4ca4ae3933a25044398a2295c32b444cc4adf81c600fc56ec2cd05791e464cb879082af265c099815695b723c456cc1a303111e0615d803b0f012b364cf82d505b211f43b9858a922b1a3c42243ef895a00dc1f784a31336245436582990f0e25043af87ad0da62b344cc849909662b42511c59114461e62566c99b101e0ecc3088acb157924563af812104f6185c3d68595122a035456e49158ede267c1edc28307b523a63868a9a87df1e3428f803713361eb424c84ad133a2b641f7888102c6267c4208611109e03bc2b086a308162b521f7c99d006e266c3d68499095a2b6c14c87870a0e03bc1f1856101ba2b3406c811901aa062448d81a308fa0fbc318899f0b16239c47489150316209c56b83b295b726743c6851f006e266c3d68499095a128c25988410b2a18444278adb01220f8c2b080dd01b22af256dc2831596121456d83d10ace2b7621b877095b715840738abc95b326740778ad295af184456ac03b0f1d2b3601b899b0f5a126425684b30ace04cc4cb86cb159610b404c818900761e3c30889950ec2247437d8acc957b2af43c74ad3844e0f8a568c0e503b610b2565c0dd02961d5201bc78d006e10dc04085150a36126425684a309662b2c01b84350a3e00ec1bf87b9132a218c26782e505752b3e4ce824709092b2e36586d3159626640c48335066211ac4d680db03b202440d840378102147c28a851b093212b425184b3006d2b3639880ef0ed100de141803692e321ec4b847718ede1dc2565c0e50ace021c0d8477d81d21df201bc037132e04cc2a54ac986fe197201bc0370f1925c63c389708ee31dc41fb4ac580762afe1bf8ab4806f1b2c01b8739035e02542a540378a961b4c4cc865f0e4a1d1c49187b901aa036c5588707043a076c1cc8ac9006e2afc5624037957e26b40f9816103da0aec01b82d495930624095814b066e1a3c3ff4ac78cce152a562c2fb06fe2b0e01d82ba81b71b2c36989990e52076406d81b295831ce401d80b6957f1ee42678a40957b00ec0c44abb8f0e165255cc96512c2267c3868998956f03e42a74187847605fa0c1cbb3176a060c0c38188956b091c15c4ab385061102558c7470e7e07523cbc99d0eba1e5a557c4d906492ab66d3885b0b79299630b897090ff21fc1658a6490ff26741658d990bc21c1443f49eb859627aa44fc2cb10fd21ae165886a871b1bac2d3838c895f0b2c25744bd8d6612f214fc5a904520a7c61242338b5208ca09bc2290b5204da0fec2290d6616a40fe8d1284f316a41148278841308a435985a90411088611485a90441029e053889e907316a435982291071242e165890a8fbf0b2c3ef4919859624623eec2cb0fb9216e165885a91c31bac47042b18b4e35241584aab86ee015a554c99f022e0752553c6fd037a26b251cc58714720e82552c0dd031119fe4cb8685144619fa0a8c997007e07fc0a84aa3934211ec09d83b095430ddc01a80b883eb30140fa8c06953f09844014a9d85ca00ec15f432393360204271832295371b4c4cc4a9981f218b40db4a978e861a7a035c61700d60612135c2290b5209ac3c183d8952b1bf415d4a93859a2a4612d82da951f1e24546c84f108115b62bc856f0ad92a2e4d08a898262152a543c07b03ba06da27fc9e909fd292e2718a4a8bcf1c942f385e4950b0b9c66d4a7f8596366453085e11232216c53dc3610b7a29e61c586e69303237420b899e80d726744a0875f0895013e035804f017917a62f4857f130129de3c18b8e8dc311cc1fb4045932e00cc370402f808a00c401748f3997a3312478c8f311e2062a53ac5e90afe15b2539c37306d526a60b689a894e308fc36b4a6f92c22842176c2ed031129b627b84c680e702140394a6b8d42062a533c9650b8a1fe2532cd990bc221fc530cda71b5217f46c68d9294bb137c3dd4a4b810227d2517c783177928860be80cb0375287e66d8a139962331235dcbb30d762ed202bc0bd00ae02e2508c4770c9e0c843b685bb0315281e31a858909e6)))) (q (q (ReplayFast.packedGroup 6 0x1ee449a899f07220d2431d88e702da134c1d489a082db1ee454d8391164605b428486f107ca1b2c2ad85b10b9a1ff4380855c89a7267412384d307d52cbe14186fd135a11ac16d4b2d848e0b02595c03b058501fe3eb818900fe06da296c99d11b20fba288c5110a5a0af2594cbdb07ae2f8c3f04b2781ee2c7a592c3a909aa1b1a591c16b0a620af258fc1ff150d2c764cf876d057a14c43274b1b93420ea428f8952963306143e985948abb193c2ae87fc962f11ec14182d0957703bc07045298fae1bb2284c5090a520af2522c85719911ede3db8aba8d8f267436346f193361bc45228586947f03d40d847f19336213c1d945758f1215d23f4c0d304e518c604180810b0d162623b87e90fe21b621bac631147e16221b6c36d06e92c564328c0f18452c4e45a84bc961f22d42d94b0d946624d2585c48d126927ee4d083a30a9501a602e80690e0d15864ce80f50816158212acc130baa09544fd4201841608042b04b0989c606ba526c48d128606ba4c0c41513020622360cbb30d822ed23eacd7b1b0102d64c080b489a313443dd458b933e162c52687d485db334466982f305d921e64d08878960f2bac36d8752942b28543414b058e5e1cdc4d74b038c22213c32e4b01872619fa56dc1ab031502d620a8ada816702cc05a82b895fb0e640e846e18dc2267a303c2cd0c0d2bee4cf811712592be64cf847f0b412bde3068613031529e61b98a7895eb171436c4a4382aa037c19545a1933e13dc2d045718f1215c23fdc7f914861fea40ec1890fae01fc40e4af384a234b2578c9970d4218a43414aed88ee062c3b6880295cf160416a437586ea26b24e5c1b5139606da196c99b0656272c1964a37946e24d2566c72d15990ac61588acc8e2b0ac438a4ad384662f02566c70f11c12aa63878d8694cb29946948d408b6b1cac35985b5197529c63958cb694cb16dc3884a399a8a1c4a503c5a31599140613d8a6489ff13fc280496580d6267237fca07133d0bf614782fd14e1198656989a08b4b266c27185a48053059401445e992ca26644b089e9155115d633085e88ae715cc2ba86ff132d246e48d89a092a72684144895287ff267c27b83fe80ef003403b44e9891a13a24b8c7c512e10fe651c899a814b267c05280ff07f1156e041855a95c3258449a4ad781ee265a27ec4fd12690c2e18581850a0e200a556c6fd05812a36217899e94d734b440b49899312266251ac6a514d519661cc85c50cb1288e4ce8d7b1b0236642f0890b06c21b9c1c585bd0e0a216a4e1c2030e4a28d24aac8470719241e6be8d808eef267c205810f01f51bd60a58188811b06bc04681b48dcb365c5564175807205d40ad4659813a07744cc464985fe1364263414587ee05142af462786e60284313462f847609fc36b413f806a0ae2014c0d5005204fa2eacc150eee2fbc5fc443b909e1eb454786590309106e31789948833258437243e38f5a2a321edc23b05850986074815a842b081c1a841579b3e368437a864881d709842ea4037896212cc25184ad0932146c28a851f006e03ac10a878d1252267436586d315c2055c4cc80ef07c6158421682430832106c0ec8189135a00ec1be82f9019a06f415d868d0ec5085625884ad0932147c01b80eb042a0d744cf809507b50d761ae87ad15cd0d7646b88d5132a258443180e9132e17ac3a1865f128a2bbc51142158f1a2bfc39a835d01d600dc28a851b0a3e12c424c84ad094612cc491892915da1b2c21686d3133207640ef8ae10b1e035421d8437138636bc57886d3133203845d0858f02662e3426180d50cbe1b2c1eb879517e22f6c57085c7042a32a456f8d231a72306c6f68bc919ce235446b88dd085e32f417389070e6e1e7a483c907059a09244aa868f0e4a047c3b4818915ae1bea483c8450c221e3c01d81890482047c67c84031b1a343c4834af1933e157c2078415135a06241be82f915852bb64cb81ff15d9163e32f88e9133e235446b858f15ca1c92511c8450ea2288a2c7c6cb0e3a1da439787370102266c2c7875115df241429b4aed932e04cc3c849558e76163a1aec51f0962128c2568499006e055e49386d3125226642a78aeb0be2055c08ac5e50f0e16541ae876f022a267a2a7c84f12aa153a575c65910822ba63c485e495bf25045734a238c22266c51149ed93da0ca256ec8f10c76267c08a80fa95a711ec48d492d933e11d41fb4771933e11d42af4415882a23744cf47538be217bc0c246a98102020c496454f8c22213c194448581f2145a075c0eb124d0fee354856881d703ac3c6435d8ee21dbc1ae41578be206742f78185049227243af875b133a2b4c0738283059a1d4c24240eb81d629041fd40eb8a3e055c01b85150a36126425684b30962153c2588499006e272448e819d0a3e055c1a180eb123a055c01b80ed893212c457480ef133a0fbc3af85e481d7265c07580ed133a16443b38adf0c220a0c32e454f8d9610b4575854f13862ae62b388e90232267c55c87c1156f1dbc2f249c388762adc4e18adc95d7272442786590bc927264cd832d13920c9a55bc2c103ee1a6c54d454f893212cc57043fb893212cc570851f033a055c1a184cf04922114308883f053224741fd851f033a055c1a1891d099e0924422861107de090c55e43fb932e04cc01f823903120fec2a78ab701d6) (q (ReplayFast.packedGroup 6 0x2a8c5f083b08cc32c6c3d68283049211ec5fb84a3093212cc369899918162c6c6068bfb0cce19825fdcb1b17ee1b4c259849909461eb45fd4c0d8cbe2bba605c3ff15f203ac60186d308f62b1c5fd4c0390c61b4c4cc84b309461eb460181dd181326246044c03933a250443187ad124e248c60183ee98130e6449187f89807280c05a4aef933a092457188d511ae25042f587ad128a248c29d858d10ce1d245774c018ce219bc225453b91aa235c2f5884510ba219c3198b050a752fee4cc85eb08f61f1c4318845123608f41218611027604e40bf80750d962fec10387250e8e18fc55e8019010a10e25fdc6110e12022c55e4bf785062f7a5fac85d0ea12fce2f588d511ae25143d688630ea22fb6482853897c304e40bf4b1b8a3e0a4c12487a506ee24c458d899d12822f845f5c3bb02360ed425a83c3096e1a5c1f78691133e01c446d836b11aa235c4ca83990d1a17ac1cf8593100e11dc45586d90a721c7439e858d0a7618ca5f0c51f05262f7e23d85488a7723ec29d4bdd81ea10b2498c04912612f661d4854897af303c4e84bb190ae2ec25e8c811031111f623e89a092c7337c45a4791932e07fc3c849198e3607d448c45f79af6278468d85db104617da26fccbd05ce258a1bcc4df06f12f3e4428274979b064c32442c3807e0b0a5e5cd2d14712da63a18b68978f1a344364bc594e233225e1c14d08352efe6978a389703213c5c0416b82d6062a5dec28916792eee2f681ee97732cd457b8b32976f07e42614bb199922ebe66f89e0975b343c3f74bab91b618da43fccc919be22d4467887e974f0c241b5487f998a27844de8d1b10fd2e0658387870ede1402471cbdb17c612fc4714b4b9a3a34c24b5c8f3137921a64b588689693364c5a442f9916e0be45be491997022eca2fbcd030bed17465548a231b2e17f46d385e1123116d62e885b4961f2c3c2da497d961e174a442cb4b110922d64be88b4968f25f46844ad395a62d1a42cc859168d2d165df8b4496c7081c05e46b58d6a266a268c4d1132d2c965b1899a8a03048428043a7964a267217ec3a705f903f607c80fc974b13644454ba3833201d40d74b9f9a62343c68d4b8384b216122fbcd311a2e2e0a20ec41d1b3d17d62fb87490bea1ccc1904b65904634c45b240518e0e01440ea4b9d981e2ce25becb7d0fad2e6e6878d1690cb03e40d7429f853e21925ccc46f09b220724fac4d513e91d363a68868972f2d3c25f495586a625525b4c57f0d292d266d1885b1691261e66e898685870ddc1614a1f943e2da25bfcb3516662dfc3624b498fbe12bc262cb4b098a22145a4827497272e4c5894b959552365a5c9cb730d992e466548cbd17170b9c4654963998a26f2471c96311c52e262598499035d1ca64cc820d0e5121fe6988d031052345c1588a6b10fd2436613890c970f367c4c08da0970b2ef45a24b83905234b43d8881714452e063bc8bb496ff06a457b4b7d85ea22da5bdc4c3169d2de60cb819902fd278e10681ba8dcb346c5a58d31110a20a413a87b10dca2d220e7c9e3039d107620e8da096ef2d3c5f24b75873226225b9cb4f0bf52dc62628b4896df32cc6624b37966e07425b6c5fb0a112dae66d8b69930e340a542ca85130d1ad64a086b48d5f2ecc5da8183034e1aba5b3cd1714d506e63eb81b896cb20a447287b11b2e369c48cc85b12312976556836d14b92ab61408aac883f23943d889d7113d107620e841f03112d8e3b3894113e115ee6cf87211b41134635086290d010e16102838509a115c62bd857094631d0c3ddca310e490de61bc87ba91971f944654955867a11dc2dd839e815f0ddc15c40ad815e02b415c4209841209444aa495792ae24d25b0c1df03b20db45a043e787ce26725afc3af07321fea273c555031615f42734b5d8e8e07525acc76d0c9d08865d08220943f32f465482e7143d08861108b5896b71f5c0e84b59969e29dc2fc4a85997a32cc6628a84820f076437640e3820e038a35ac76708a11abe35786b503152d5e4f484f7126907c660281f1180d2d56431884896a703a42b34127824e0ef434c417786da26b4160817706d52d462e2896d0ff527ae2de8b488ad712344a0856a90ff252c554887f13d61f522fcc3eb0bf1288e4a58a2294ff252c53f426b87d62494135489f9296227a465c7bd0fcd0a7e49283eb053d22d63de88ca826f249409b41fd8f7a24941f588b503f909e649283eb04f108263de83eb124a22d41044221924a088238bc9250e2d07e649281f8969f0fac1ec4b4d87d6029a4c5c3eb131520e63de83eb124a22d441c4b4b92960d825a4c94b07152d1e1f58bd4968b0fac5e94b4382321a725a0c2c103ee03fc3eb4375933e18d446d8374955b0db45564b3f820e159a59ec3770cb924664a5891914f525fe1eb8bee8e4326040d388f08ddf2664087899903b61bbc4bf81d089b7266c4ce876709b6061439083e512e5136e26d84e508952cee526895a967315944324b3782321a52584c0ef1611024e04981b68fe31d9c3f840e381c6159a36ac0f716110fae5e481958daa06544cc43e787d6274c1f34b318fae1dfa473c7430bcd1ff610387248e0300f417287b48de31ec46cb413f86fe04fa2e6c37f165505b64cf816d09a7267446c84d28abb11bc03f45098d9a2c4a0b6c99f02da134e3b682bc82db) (ReplayFast.packedGroup 6 0x1b2c54d8c4d1952040c30789330b8e21644c5847b0f4a17ac431899d15162e343308be905562f6c5f18bff0baa27944a0884510a2212c4cf811705ce09241e88afb01f603ac5338bf11652274442b88bf183625144da8cb111ee22d430a889f8b9223b462846158f4a17ac4318daf108a34e41288d0f1bb22a7c32d84df0bed0f4654d83d1032201d46268ca90206183c58889330b8e21644c5847b0f4a17ac4318a8b171a19845f482ab17b62f8c5ff85d513ca0b9c69c884518860f5c6d78d7b133e09446878dd910861b4c5f88cbd165217644e888571992337c45a88cf1046306c4da8cb109be2d1c2fb8d1b19f2196c698831f06321ffc54f8829073230dc3d88b2100e2288c055c0ab102e09ac69685fb1a2e14245c88d0487a311ec3078a9b05ce313465481031a72311c49985c710b2262c5ed8be7055609446878dd9047633e46d78a8b0da62e345f88661197a1c2c59489e513a2176442b89a51992337c2fb83cd89be32c460d89b482072654365899f02060e8c1dd82490c1e26744a083ef02360ee4348893102fe2a6c0e18377189a045c3d2847b090e01d4369893516ae1ca41e88519079a17a44c487470732021461980eb0bd6218c4a287250db2143c400873716c611dc30a88eb0b910f463d2810307762a6c4cf8117189a0ddc49883b90746267408d817f1282121c3698b5704920fbc23d83d100be26241e643d19536306c6268ca907ae2f6c5a6860f0f4a040c1dd8d0f04a2363c4cf811706ee24c41dc83a3133a35ec08d817f0d22250424386d317e222844be82e708f624d45ab8c19171a086442c8be717fa304c4868857117e36bc03a824907de37646188071164217ac04281f90cc22ca44da8cb111ee22d446783d11b3e08944b58b471a3634c438a88e5113e369c6cb87b1147234b468b8d0319f20c7c1e685e913fa06ca619c99f044a037c20b840f070e30ca4fec7470ff90f4620b898115a90f360ee81db0f1e00ec62487d682071b2c081823d08f62a6c621893106ee31344cf8117090e2aec0bf8691079a30dc3b880eb10861524431836313fa1fea1e6c3d108160f3462b43e187be0f845ee8c57885a314e0ee8abc82071b2c5ef836917be11ec3d28a9b126226744a081951886267c08b824918a6040c075886306c61b4c62b886308f6210c3fd839900e2311a62bc0fb034a0e643fd8801101a311c62ac085016a314648f83ee834b01c44c48969034a1f5c0d08aaa965f306c5ed8b4d07ae09446878dd907e2367c6d78a8b0da62e345f88219114221644be8be717fa304c4868857117e2694467882311ca242c5e789eb10b609be6d38d970f6220a46988d1b13c2337c503410388f631442b6899d0c1e1e944a0847b0aa624d436e86170da62a2c4cf8a9b022e24b42788c3718a62f7c28c819518a2310c0e1824910c62cbc501826f0a9604e45f0810300ea0c7c61c4c5397be146423d860f0f4a2a6c4ce8941032a3144621899f0386045c124819f002e026c11d8553186e24b427888631516313e36985e51406040c2b6c2e105b5040e43185eb08f62cbc13781d903f6041c1cc833f020601ec37d8c33106206a42b6818a8207313c0db84eb011e040c07e4107841a041a628c35917bd313e2748c38989b265461f4c4b933e03ec39489ba881f104c20789ac9893260408f8224988f2f842a5417b82f605e60bc89ac8dcb2d1c3724c4587ae2f6c2e3885917ce2ff4609890d10ae267c2fe8d8f169a22844be8daf188a2e343308b2916cb26d465888f7199627844538d1b116a234c5b24a2194420622622c13113f510663d284189887037c08f8c36987f17ac431886d0f1230ee3c385e4987326b445b81fb0365070e27d820f038502ae59986c50156076c04781ac986f267c08b83fc986b26741f788d711f530ce0c482cd008e0b72618c69106ee0daa5f0c13b17c130be3988768985723d44d74c259b5e216a0ccc19900e125ae1628cd112d5308608f80a905ad307e60f89b493070a4c28f837706d6267c0cc8075091e0e643d089550d1a17ac3a1899d0db218ec1f7894091f726744c188fb133a260c4a7844a983f2ca45c68660983b21bc2644c198262110260ac0eb05ad2c6e3fc864f101e1962576c99909ee045c3834a07997a33223f0cbe30fc226d2330c83d0f062e120e5c7410395183e4ca865f1636198450583a9133a09241da899f15c6235c46a87ad0da626642f5828311b6250425b849d08f6183c3a38725128a248c36582070a7616343848867140e282c23d81690881281e56c808b00ea1a5c09d8ab28c1f2c6c33083a9133a09241da899f15c6235c46a87ad0da626642f5828311b6250425384b7093a0eec31f853716361eb433083b5133e0ea44ce86d3096e129c505824915c623542f5828311b612d423d886f008e012434b88ad0d1a211442885f500d2059422045f580e225541cc896115da180c264860f0be922b62f587ad115a017460a8438915b01c44aa83991482258457686030992211430788510be914de4a2853712461b2c29d858d0d1a1d2439282070e122b6229bc7ad0bd60a0c369899911aa250446b894512461b2c29d858d10ce1d2429b8725115a281c1038c178e120b3256cc607023e2b645084c15823e02a416d4c0b862a1e2a330c66113292f760ed8bdc97f7199c1d84bf788f6))) (q (q (ReplayFast.packedGroup 6 0xe64461887f820e260c37e8aa70e3a2b9c3f4441f83f626b20bbc99d0b9e25043d286d313320f5c49985c710b2262c5f888a10832363c4cf82511a1e37641738d7b01ea17ac43181771a7206ec2e588451952212c4288611160636bc54e8b8d0cc22fa438589e517be0eec365893516ae2ca40ca86dd13a2215c65e88bf1992337c45a88cf1046306c4da8cb109be2d1c68d8d31083e09446878c1b136a32c443f865b13321e944ce894115662d2631e875f0a0e0fbc4c0880103ba2dd2559c251133a306c4a289b50b9232c4476822d10fd107e4148d9f083d08b65ac8cf882ef218c2f5899d0b9e25043d286d3133210644cf811701ea24c45ef83bb07720edc365893516ae121c0bf86910db61b743948a0d15660ddc54e8075133e070c08b847b06aa01c4039839915da230c3aa8b61059a023c208842d036e08b40bb4aed844a03ac12d85bf0fae06242f481a90e8e1622559c96d00be26240ee81db059a1d524c1c9990db61c945068747153a14a24b6c291186123ee4d288ce91870b8c3aa45cf8b9e26521c2c515070922ae6bd884f160632a45c6885704d624846d78b6490d3240c582469b8026005c47d468589b202041bf8303065d173e23d869b14160f042e7819b17c22aca2e7c65f0b9e17ac3d08863108a1a6c1dd83b5133e2674428884b0d0a1b3e3e487cb07de25143198bec8d0b267434d83b5133e10bc6c68d7b0b9e34e41288d0f037632a449985c710b2262c07a85eb0f42218c4228b03171a19845f482ab02460eec2cb870b13ca0b9c60d890d10ae22fc5dd89b5196223dc45a88cf104623944258daf10a2137c29c8b4716b2346c67c8d311a0620a468b87b11a5a365c40b8da71b022d222cbc85110c61e844ce87410d9e17144b68b51073e165c3e487cb0c7a0fbc46a88ab10d21a1234dc6dd0b9e03d42f587a110c621145818aed1306048c0dd8611153a27744cc85930732145428d81950946262434d87548dcb306c33082511a1e193c4618b011b1a26d44728cb11216137c3724539933a25844a2864f0a7218ca5ddc66116012d663ed87d907dd164e32f87a1073e17ac43188450f92214409186db15c6267446a89610b261a1429cc8ab0a712c065f8899914622ca24eec5eb10c61e8436785c512da165c4ee4aed933a260c43985cf037632a449985c710b2262c07a85eb0f42218c4228b03171a19845f482ab133a048c4c186d10e162794173847b17f6306c4868857117e0ec46d7899917e22aec1cf8399085e065469c82511a1e35ec4a086cb12c21954594864f0bca26d40758a07072e32c466f84df116a2d1c4678d1b104634c441487b112021bbc6c68d971b4e216c3ef8bcf16e212bc511cda31b26360440b8d2d1a2e340c67c87d914451bbe4cc84f715da2624377816903ba181a55dcbfb133a17ac3d08863108a1f243e58873133a288e1f78bf28da3218c3d086cf0b8a25b42cb86d110c617ac4eec185072e072a4c1c47b0b9e06ec07a894d8bd61e8443188450c222a740ca85a18b421b4a2e7c99d126225341dd83b507820f0c34b83090d22066c2e789538c7a1d7c4c145cf929a0ed44cf83c107861e8449883090d2e1a440cc8399073e218c2f5837716f203d41008953009f0e6423d874112da2d4460e85cf182a06a416689c3009d254e4cc80730eaa0b340d484770e861b624a6c47b0a3e15222d0c99f1332168427b80eb04b61f5c60442018dba080450645cf8db2173a47dc3c317ed23ae042898889df1b4c4cc899f15f62d5c36e861685df1f5c17788b682e304c40b9817083771e8430e415d9332064c042898909ea13bc4d6894903f6041c062815d037521f64ce88fb129a30d2342c3210b2e202c4038733030a2c142cc8b008c1f24cc33045ad8d4a1a021e4cb050d090f1623b8b59031503d614180f4831f063c55d4201933a23f4311887d0b5903d632f80f482071f5c06688b681eb2a6c30787a508f6040c4b084190d962674121823d01ea0eec1d683c7078a0f2449a819517ba10b40ee87d7059a27745dd899481eb265423d860f0f4a2a6c08186cb0832267411e8a23048630cc3078103153610644ce823d04861b2c23d83771262121c55d869102fe066c03a85eb10c61b4c36d8a0d13fa1dfc10381fb040a1c943a389530a3a0d8c1ac8071073223ac2c980f50c7e03ac16d82010df930ce3e385eb10c6211430889fd0a962f8460fc075042a1dfa5ddc47b032a10b43eb804717ba07741668c1512c21e9432787cb177601d40d78205151606545ee81dd059a077c16a8387071230e25ddcbe102fe24c45dd802e951717ac0f74a238322311a4fec1db18a523ae1cc80850b260b340c4804718290f863bf86ed040e1d1c2f343d1808e0b52081c9950d960f441238cf90486040c30787a50bd6218c4228611126634e46268ca915360944687847b11d60f840ca48eb9afa37643698bf1183631121e8c60f0f4a040c2f5899d1b5e250449985c710b2262c6268ca91536363c1738dd907ae0f441dd86d3126a1b2c5f8895912be2f6c4508be7197a2ff460989e50bb232f44ce894104920fbc6bd893310c634e43d282511a1e306c4a2890d0ea2215c47a88ed1992112c6cf8cdf01f222d4467882311ca242c5e789eb10b618566d38d970f6220a46988d1b13c22d1c67c84df063e222c60f8cb087a3) (ReplayFast.packedGroup 6 0xeec1d184cb133e066c4b089350f960c2a059c09d037603d42f587ad10c621140bb875505ca0b7c3ba803515361f5c05983ab0996121c60f40b3813a06ec6548bdb169a24cc2e3885917ce0aac07a85eb02ba1eb4431884516062e343308be317fe17544f2817705ce09446878d391bb202cc20c89611b5e35f460d86d3121a2c0442b89b5117e32c447b88b5119e208c26f8b471a3634c441481428167055c0ae809d153606ec6548bdb169a24cc2e3885917ce0aac07a85eb0f5a218c4228b03171a19845f18bff0baa27940bb875505ce09446878d391bb211ec1628cbd0aa617646d78c1b0da624345f88857165233244da8cdf196222d426f88cf168e346c6988829056202cc20c8d7d0285055e04e8a9b037632a45ed8b4d1266171c42c8be7055603d42f587ad10c621145818b8d0cc22f8c5ff85d513ca05dc3aa82e704a2343c69c899f02ae21bc16381cb197a2fc42ec8b2913a2306c42b89b5199232c414e84df116a2d1c4678d1b1a6220a415880b282af06ec3aa82df05ca2a6c3eb85eb0f5a218c4228775006a11ec0ab875505be0b943eb87470e4a0654103841f0efe2c5c4e9807504ba25a20abc2d101d6097453384870bd22d7a0a1c7b114fe360440b8d2d1a2e340c67c865b0fb6193c49a88a91b421b92059c15d013a17ac431847b1b5e06ec07a81770eaa0b7c17287d70f5a21143088dd9133e363c61b85fd0a5a01ec472890b179e27ac42d8da71b2e1ec46be83cf07aa06540d8409d932a02160af815d02ee03d423d837902ae0eec1d583ad0da61a444cc8c3f167a1d541bb893111860b8417282df0996121c4fe819b00ea1e944b0877f126a07ec059848d17ba06240398085059e262404e8211101e2ab41a089490caa193c28e8389068a1bb431e80eb02862c5c014844082af05740af86d313320f5c5ed8b4d17e2228460d8c3f195225f417380f5167a2e3410c885917ce2ff4609890d10ae22fc1bb81770eaa0b840fb847b118624c41f38d8d031e0de46ec8d0f0c1e094420c8b291afa26d465888f7116a233c0ca8daf0a9214740ab837709c6020456782cf065e0ce461c415799f2055c4f08d1b1a621c54472890b179e27ac42d81eb9b4e365c3d88a391a5a345c26f8d0282af10740ab81fb03d50f9e0ae815f0da626640bb837901ea070c1f38c3e880b1b6c50643e78eaa0b8420c83e7080e17dc0ca43e197ba283a0afc99f1536045c0e181770da60e8c1bc819502be27a436e86db01ea1ca42388771080e1e120afc177133e0e8c23d854b0dba1b6c0ca817706f22a6c4cf83a3038603d4455847b02ee267c1d1815d1536199c09d819502be0de436987a50386063c4a0893510f61014075825d04b605fc03a848f00ea06541bc81170386017c1f087d7008e1a8c2d1448f8d221e94247839910c61fe2202c195133e30dc2028409079e0f5421682ef05b522ae1f38405080e17dc13b8785941a2ab2351c2f105dd057e0bb837915361b4c4cf83a3022e070c23d868d070e0654625884309e217dc61b80eb058a096c3fd8399020e26b40df81810fae0ebc0af854a8bef1014204840b137622dc4a481fb03d628821bcc519040a0de2296c40b059a2cac351415d82ee0ea423d815d123504b642783ed025910e62848b910fdd05760ae817708f60ea4258854882bb265462680f502ee199c36585eb0eaa0b7c17282e1118606541d484d5070a17dc10389c7138602cc39289990e8e1f5c5ee82cd02ba1e844318be104be14b458d839909f210e22fbc4d5032a107c54d45cf8f422d52296c5850f09107e5ee8755182d104649a81950bd10ae64ce87650a5905de4ca899d0b9e250407a84190f4a1b4c4cf8999022e10440dd85eb10c6172c4228611153a05dc1dd83b9076e2d5c15c8755032a00d416f817f0fae26240ea8399010a1d1c16686d9099206a41cb8477083e17920bbc411037617ac2e787a510c621146548d39133a1b4c4cc8419133e045c6c782e71af611ec55985cf133a1e9420c899f082217ac0ca81bb19521b4c4cc83d7162224cc2e3885913162fc445080f510c621145818b8d0cc22fa438589e50c222a7469c81171b1e09446878dd902ee03ac12d83f10fae26240ea839916421d1c2df86d91836202432d857b121a2dfc45541778b9e26744a087a50832267c20885eb032a06ec65486d313320f5c49985c710b2262c5f888a101ea218c4228b03171a19845f4870b13ca18446d78d3902ee045c1288d0f1bb20b9c23d84ef0dc2154c089866504d213c43658cbd165217644e888571992337c45a875516820b7c60d89b51962137c2fb8cf90cb602043ff8399020e260c37e8207044606ca559c55f186e210c3658a9f0cb62cba20fc507100110460bb899d0b9e25043d286d3133210644cf811701ea11ec49881c30a32107c1dd83b9076e24d45ab817f0d22121c36d86dd0e5217ac4318363141a01cc03888c30eaa2ab416683990352104431f82250e8e03ac2c485be883f05dc28c899d0b9e25043d286d3133210644cf81c306ee045c07a847b032a17ac4318359156603d42e7899d0832267c0bb836305220da423d86d31332065428c81c306ee1b2c2218be100ea01cc10088c30eaa2d0417082cd011e104420f81b69567157c61b884316ae13c4075825b0c9e139443d86dd0ff6203c50681850c7a)) (q (ReplayFast.packedGroup 6 0x1b4c4cc89950b0a26743a189a10a92156423e899f079e21cc0d58ae1091a051c44e459d949a0c944cd809504761a422c2c9a10efe15240ec81df13fa11e4235824314b914b632f86350d0e24bc1cb85e48a3b0eec22484af9342065432f808306ca20ec1a7899506a2081c050809f1476132c4cf899d15c212345268941012e0c94247c11b0d2111264d0844908e30f0c22dc3c10d2111261b4829910f2101c4918927123a17b441b83690532267c0b6854908fa10d657283cf8cbe0f3c4ca440786d2101c20ec2991355101e37489a1032a197c1dd8083106e0d9441d834f0bda028404f8a3b132a132c34b899f042a0d444ce809d07cf0f9c4cd86d3133226543a181950afe09cc4b08935091a0d14067837c87cf17940cf8691012e293457042d985b2271416d43cf8c02139a18dc2490636219422543c989b2064c1a2437d81021cc4103837f15820d164cd8081064a0ca404580dd141d0d0602b83e0864f2674271899d047e0c9a19cc0f709c6221c36a431380620bee27b8bcc824b34943fa812485f3266c12385a485ef08ec19242e99336136417f8324858f065436986cb08da266211ac691154205fa0f4c5291331072e6ec8157155210644838a7e807b097411a40379742265c5c6878316f500c628f89950bd61ee40f7851f1a72306c0188b8d043221644cb8b2103f219845f489950bd61b4c385890d141600f44cd809d0f06197c58089b514e21b2c5d084c3169e057c65988f7150a2d1c67c8d031a3a1b6c36e843b17221fcc699882915e6205c554898b055616d466588a7134a234c15882e71952249c48e8bdb162232f44cc83d703962fc424c84a309660b1c01b802517ba076c4ce8d7b085a2e1c6c0808f01ae24046cc80fb1b4e0ae45bf820910aa368c3ee87df00f32f3c5b88daf095d00de163851f007a266c42586110062265c4ca85eb0da6282c04e865f0d961b6c36e843b1246249c48e8351128a08543a182831332072c01b8499094612cc28a851b059a062403c81e9058203e423e84730492090c30d887d133d07a616681890582308406f811f0492090c43781e9080101e62168ba303b601e43c782c1007600d40c4823702fd0b1e28f8611132a17ac01e899b0db61b7421d81cb00362b520f4cc010ad100f6493803c83971b2c010801f003200c40d0c997132a1b4c4cc84990966197c1a88207141d00de3658031132e26542f586d3133200dc0ee8021003e006424c84a30966283c2168207012207543a3865f0e4901de11e841e80db094467d403d807a26540188061932e1264259865f06a20204617403d8a3e26543dc861d00c212c4040849906fe0c94123899d058e037412482830062265c4ca86d3133200f43dc84a30966145428d891d0d96248c1f78147034207ec0f486d3133212c425184b3007600d4058807700e601b40bf809103a101de4ca85eb0da61ee425184b3141600dc0c4898102fe06a406b80fb00ee07541cc8a410e8e072c1cf41e985760b9437e83390676062443180d715fa1ffa0e5c6d90cad051e045881115aa283a030c7b90062265c24c84b30a3e145428d86cb0dba1b6c36989990cbe02044ca8215025a0a0c04581b30dc607740f4837f0f1e1d3c01d87d6807b00f411d8ae5002e00440cf87b90062265c25884990966147c28a851b14161b2c36e86db0da6179431e875313322a3c3928287040e02042c2808b036601e41bf8685057e04ac01d881c807b08ec258849911bd00c6505803d133a25e4018804d848e266a018c6cb007a267424c84b3145a1b2c01e83a7141625e406f8061093212cc4ff807b031201d43208061003200dc5028a0b007a26744bc8249052e00c407b81ff02b601343d686050df6247203cc1db03ba0be417b82fb031100f63bd86cb093212cc28a851b132a01e421a8147003a00f40e5803d0036006452f41cb94ae1eb44a088c708d626cc1be82490da627020a3c99500f210d421b851f0ef61b2c24c84b3028e17ac01f8a5b007e07fc4ba8a0f1535051e4ca80790ef600fc30884350d96294203cc51f0bd6172c28f877b00c2126428a851b1416072c50582990d96018424c84b30a2a146c2a5859d0c8201e41a889b9040e28640a38b8883970a642a5864113361eb42f581cb1336286430281ee839701d40e54147828e1ed2151c2e9116d028e166860480c312c424c8061014629220dac47b1511028e22d8061833e1264259851f0a2a146c3d683130492026c051823b046e08f44ce89410d96018422889f1010626e452c892712461b6c3698753133224543eb847d034611cc4cf816d0c721f32030c853109e181415181ff00c201ec3c780f1036a076c54d4313941612c428f849914aa12cc1898a0b12f10c4e36989990f5a005c00a8b810d960c4c5c189b314a50c9e4ce80f70d6d0b1e4cd89ed064d09565f1870b17fe095214fc49109260fe214ec999090e1f5c475427980ea28b20fec9970bfe197c0fe8b05142907f64cb865f0bfe0f220c1c1830f06265a0e5c1950d9626e2022c99703fe01120bbcbdb13322fc41eb81fc82bf2f6c4cc8bf107ae2db20abcd8f0ba2267a0a1c9330b8e2ea45c284c3169e238c5ed8279053e25fc59c40f58aee19fa059c6410891027614186cb132a02742f5815d0f5a05dc07a847b0b96218c4228775006a02cc3328663158e) (ReplayFast.packedGroup 6 0x4da515cce113c128866708b46942b338445a48df94e2237a502ca71199527fe42b88de93fb215c66549fb982226d218dc31b17cd27c618d898a93db21645f344bf90b22fa21f1c3e3097d277e1f185fa92870f8c5f2483d926620f2438c1f91079216e42d81848c47188c438462f802e18ba18ec5e30639005600c8014826704cc4a1486590ca26823f8c3770fe109fe090827e93a717b43fe47d390c61f4c42448eb855623ac58749bb93322fc44dd49cf83f2171a4e2c99b059e0be24e0cc1b12fa27144c589c105562f9c5ed86c2938b21644e1c9330b8d1d56121875493832fc44cc898b13770f5c450477b8ef6265a204c99f074610224dcc48d09aa24d2212c66d08491c9e0c98bdc8b3b1c9c2ce49b3810213640cb877c93571fcc57947a3813a266a328c7a30ca10ade1248767177909fe15b85d704fd2646020803f0f3518e667d87f30c71261e26c8031130b0ed42634693930e32f43f242f993360dfc17c42f78d260bda4bfc6a3133d25d64ca86ff1322062a3bdc77b0d01188e4ce862307de1d740c2494387862d4a236c1ff08d91c6604086e283c31c640f089988eeb32f417385d885d70bac15146b593361ad44a08774860b04c418247758eea1142497c03f139d241e5d08783116523ae12a890c806f00dc2fd48e3877625bc2538934880f101c0924409933e096c2048a6291bf229c50348c39266130a459cba9170922ae3d28b568dcb02040d9891116150a362718bdc827f0a3409f4239817608e437248a993122cda44ec66d13f5219609a89fa87f3161c1fc877490b71dac3ac8b188edb1db44ce47f186fe266c30887ad1089063e4d0847b0506063a3b6c0f9090a293c3d7452f8f1229d2288c99f0eda2c8c288852e8f6711bc3d9462f859e18ba3efcd230666349223fc2cd08fe0f4434c47dd859a096c16b478585be1e123edc99b0102136417b47c18c761f023e6c17d1359039e0738b3e82af0ac40ab47ab85061c023c8c63b10e616423c2c241057d1dee51587aa8e9f2684144874e8eeb09245de474f93422f6238dc57d0d4a15a2372c757088a0aea36ac99702621e4235bc03f04711a8e4d0829310f11a6e1cc85c503a11a6654981888ce317a43fc41cf839e1c1a331cae11465195e40b8639975a34ba30ec081035e2cec26c89348bf3065436585848bef26840c7859d813a265a2c2c1ff149500de499803687c709ac2fc899687230e441a98bb913290eb61eb871b13310c4e1d483b5133a267c1898293075a1e1c2f282930f120eb61e183c10d2212d401883770f1a0f8c5e3836a863b06142bf898486372b4c5d9885904322e3c5c689df17690a7618e831a802b005414e43138f5a2e0214ac3b5062509fe13d8c0a836b06d44d0418f983226820aec7f1133500f613f803c828f0eb40c7412f852a04ba092c1251a4502b602080b8810b12344a1895b0ef9014e16d805305a101de4ca85f702ba1b6c36e83ed0d96065432f86d31332051c41b8365106220ec1b4835b069e0a642f683510e860854056819f030a0e5c09e8085091a01dc2a2c99d1282256c17b4085934215143a180810df6266c0b78249010a28d436b86628a8b161420fc99d0d36092411d8450815b26543a1809f1332268414c869117ee02b44d0848d021a1514077841f085a090c4fe4545933a25044ad899b068a15142a3c48d128216722a2c1b30dc600ec1d881d908f22a52056c0ad13420a642828163126a114437d89e916121af44ce8c0107de14d404a854c8a6b2a1c166853501aa151423e84730c3a1a722a2c2d510de15a409e80b501f514d61d8856708fa2d0a056c185072e1b24139813d073214d42c28657015914d64ca89a1133a087c439899f0ab1087e39b8743133224d44f4821f04922a7429a8671146a19bc43b453593322a5c2b48119133e1b8431c81d0843f267460083ef0d32151456e85470a6a087a17bc2f713351a6e36b899f0d0b21cc57046638ad2267a32bc2490df518e612d87d68c3b22cc4cf45f7934217dc2ffc3ad07561a422fbc15d012f1b2c32f86d3107626744cc89a11476267c20c89a11476267c4ca83bb06ca0d3c4cd808112c224d4246832502361a4404b8a0906a1057632f89a10142027c34b84490da626640ae81a3134220dc1b2834f053217b42e882070e3a265411080850a3917461a889948a3b26542be86d9073226544cc8193034609cc1de8a97024e15a408c847d133e13dc0a28b5a889317b4518899482bb1b4c4cc89a1106e20ec0ae851d08e20d941b4819313e613e4224852d9406265228ec831028e26840ae86d3133220dc41d899d08e20d4c1b4844908b711dc3458995140613e45e6444993360c4c20ec99f133613641b2834f0102265419485bb10360e7a0aec9a106d20a640ae869b08b605741b4841c82bb057436989991342051c418883b06d20a642388923124e24742288313133e05b40c5852d088f11f42a4415d8da626644d0814706ca0da41a785ed132a1414124829906a228c40ca82070892057428e87430a0a1794124883110760a641cb8789153a247422383c982de1d941e44447946a111a28ec99d09aa2ba420f444993360204174440783521e4a110c3c9133500de1108036828f101c1f2865f106e0d9441d8369069e17b436d83ed089214744ca8351040e0a6404181950d96))))) (q (q (q (ReplayFast.packedGroup 6 0xb9c4e085d880a70b6402986f48e8321c43a0483d81d21a440614757907a26c45ed86ca888b167c3ab8444829f01044cb81ff029d21e64d0803110f10bae4cd837305d52976040820509c206ca343ca050d0e297256acb6f159d2b4e65e8730959f0b9c3dd4a3f85ce293a435cba1147d049e4ca857d024e128203ccb95140a28044358da300f12b0e5b78abf85ce2daa1fdc86f07f5115e1bb803f0502115a55ec85b15ed0f1632f8743078915362a689a09567020c0564aaf8b82189251fc997171a28fa550c7a112a92a365028a5d14ef10bc6c78a008aef15dc4cb45ad8afe15a22bbc5770b5929261288b4a8a9b0ea42a6495d8996039e32080e683e32dac0f885088c37257430d4a33940a297450ac75b140127ee414890b8de228123adc90b1af91b0618d86c085db1d6c4fd41f185da0bcc0f8486193b222bc1288a148c3f218430f47ed93561fb250bc25114651a1e2fe8d8d140115563438a170aa9285667d8b6a8307343c50a413797b604dc0c146f393861bcc52b47e19492273c3f04a5d9b523092502cda71849258e6598a048c5f36bc317486b9b5e21aa479c96311e5285650a88f294a326944794a4f92c6233a468c96311a128ce50a88d091531a4c682485d937a341209bc13710b9090e1218abc86eb11cc1ba443f821e10fa01bca51006d00560108014826f04dc51941d383a622a2525c8c3081128de14c828915051efe3df887b1269181e0238606826f04dc52b49578732073a036ca6b00da195a485ca8d1af5195e3f98656915f2e6c48547dd94962efa2b8c57103150dd623e83748b33166439943ad97b626645f883d714ba1422160c8af133107d66c786f0832f1f740c4418397b62e3441e8be3132e065c38b8b1503ea2f6c5278b15075a060a121c28304860b7c160405b80b6062249dc93b12ad158e5d08562887f076c21f4563932e2e343c18562923328dc4cc485d92322a8442e8a77032d2ab64dd8909085e363a546c5fd15192a862eb891997de2fe44cc8b151232293a52bc9c314ad2a2617285cc87fb09741fe46f38de620f252ecb7314ba294219ac331066a26b2525cb8b0fdd1e1e3f789f08de71bcc45941798f0e068c0bc413790e21bcc09b4a2b921226ec2fe8d8c928736044a141799a463494092833b066605e24f8cd2d14c926ee3d8890092871ec46cc490b9a3a34ca479cd1b0bb51cfe5a688a08d8327c4155462f9bb2242a143cdd913d508fe4e6823e84730a1c11c42eb8e7e266a151c2eb05450f8e008862e802b003400a41cf839e2662178c2f1133d065e36083e28267065c09946c1907a250a0dcc19309aa06e209bc137170901463a380508d772694468413f848e04fa142c9f11375060e35d86c1030502be142803f047a02ba176c02500420bb20c1cadb030517de4d082830bed21765cb85d68fdb1a4c68147e1975221722fbc5f713411f3667d8bae8f7726f45104731978a1cc23dbcd23067634921b8ccb106e11e1e6918d25080e0cec19987cc8eb72ddc5cb474197c6292a2fbc47b0bed0dc65028a2a84ff0b9c5d840518e82014211cc37107b500b64cb817f0c820112013cae502ae26743ad86d31332064c26a827f0056009c016866d0f1a1e844cc899d0f761c945ee8207047218441bb8a468eb7267413f8027005a2afc4cd440993322fc41eb8b9284ff19b401381350056265c13f899508660d4213fc99b031a10242f287870eb609fa398c2e7175d18e61eb87e08baf0f5c58a44bf97b6293a204c157133a00c4495899e82af19b40ab85d081eb265c47e8af1146a03d40c541cb933e11cc2044157826a2e3410c89970276241c25f878318362e840158027031a1cc45ed8be304aa23ac461890d149e237c369899917e20f5c5b98509196628144798433039617943e2843319f2266c65986db040e376443d89410ebe24d44db82510bae1fb43db8d0f197a2a145c88daf119e33146818a2102ad072e67c899b0432241c25f8bdb04aa24344758be30f062e844618a4f11be1b4c4cc83d717e22dcc2848cb3140a23cc36d86dd04a235f44ce83d717b6230c5b98509196632f45428a89198a340c5108d1d1a6209145c88639147236bc0e58a651759055e3f987ef1a3a34cc6968a651472055a544ccb3197a2a146628d0314423474469871504a234c21e2c71b078929fe2f58a308e7f020455741d38e8e1cfc0e94a5f8042007c00c82070e62283a52ec4a9030527f665889fc82eb04c40ba477b932e28d40c585770ef526ae65984c08c7326ac31c4a5b932a218c2f5874115e9259e4cb813112cd23ce4798a1494b306241668a5494af20f44838b8e94ab0ddc5614a3f8f062edc5b943179a46049418b81db147d09e64dc827894932e845244a2b945623ca4fcc75507c10b4e16b89f905a522be3eb81e90ce30e64338475585be1d52273c7430cbe139a41ec83d170a2d1445788c2949f2e5c4fdcb1513f60f5c52745d78bae2b8242ecb850de621c2426c85d109a2122528cb730de6277a11fc99b0b4a138c11f8a0901de1a42445c4e311150bc61db825d0dc10bbe3358b6885470a8c17887d685470a8c177498789ee064c4c3456391862dca0f0c1e10ac5293e5f78b7294972fe45eb487190e22e145a288af176d29264e78ba9168a241c5c78bb69467250c5bb8a7691d72d344754137939e) (q (ReplayFast.packedGroup 6 0x266c2e0840480731d0c08981210cd615fc3c48575063a15a43bc814e806700bc019899f007200cc4cf87a9132a02141b986db155e19ac0b540398832266a019c995010a014c04280390f5207fc019844f005e06340ff87b9010a266c23082b7070500e601c899b08c204a412286da80a7267436d84550bf228344cd40398f522654042839906e6065422a86d30db60c044cc83ed112a05fc0cf85e50ae60c72017c6cb03fe147c4ca87430bd61ee4017899d074e13541d480f7084a25e412486d3123a1c940ca89991412023438186a908ad00be36581ff005e13540ca89f501ee07fc0ca808d0b0a1b4c01c8bdd133100be28f8995010a0a4c00a8455005e067409983c302321b4c4918999112a267c22382ef0b161dbc0c240398106266c3dc829301461ad2017c08508aa065428f8015132a1d0c2f58293005e027c05083650d221a5c0cf891d1246192c2e285bb1436266401c84d913362654042802f013e02844e686910b8a266422a819f0c96147c34b819507320a4c24a86db0bca28342bf892f118e1f5c22381d2807329b4493816d088e25d2017c08508aa065428f89950f7216ec50d80c3005e0ddc064402f832a030c042845503fe147c4ca8293007200bc18480b3080a266a01cc1950186265404285c5133216ec36581ff0a3e0a4c11881ab014a0bfc4c38039133e0c4c029402f826a00ba052c995010a16ec4cd80a4819307fc4ca87430bd6123426c815d12e6266c3e88ab30d46267c30f893f0c9614bc26d88750c9a23e441585908187265404285c51332286c36581ff0a3e1d0c2f587b905262ef44978377007e0e143a58249118e0aec5cc82e105c6266c118848d099a26dc2cf84770352062406480c504e626b443783890c562e9a059c3730102030c040829306e626540428399016602141cc86cb033226cc34b817f033e0c9c0a682b70d9600544ca87430bd61ee414989410da6266414a8ba5133e25540a984470bca19ac093414d810a0e640cc86cb136605fc1b987da816702cc369899908ca20bc265899f133a1b2c0a680850cda197c0ad866b0cd22abc4ca415b977a29f40c3414d82d6056a059c293010202143698999073211945398643029a2ef401f823b0f6a0b2405940c3807e030a0b5c5c10db618941f6857314e9056e5de892f007e08ec3da848702fe012c074855c829b26542f586db010a11540ca8a7f05261ee41b986d3133203cc4ce8a730d1a0fb402b80ad10da29d418e89470c2e140424687f7126903ce19c86431461038e0ee807b0efd021636d8085106a1b241a140858d9607fc36989990dba1b6c0ca89950e8617ac1498085133603cc16381db01e201d4216848d01c61b2c0ff80f3058e020c04280f1032a1b4c4cc81db085a12341fc81a913361b744ca87430bd60adc35a8831105a1b2436c850f0bca185c0a6816b0b29038e4ce815b105a213c58184c9015e0f1c437864101c618ac0bf415b8df609245068bbc81e70214079899a82a703e407b879081e71b2c0ff86d313321b7436d8195132a1d0c2f58863141a1b2428785e506ee00fc0cf878f00f62c7c064883c810b1b2c0ff86d313321b7436d8195132a11bc0428a0d177a24bc3d5831f1039021607985f9133a1b2c04086d3133206540ff846f06e61b744ca87430bd60a4c43186c90992143c2f2861710de189c0cf808515c224fc246812e810b267c2398085059e05fc34880730f6625c41e980eb031218640a58c21065904be4d187b281e7147c079896112fd03ce4ca88630d92218c14987b90ff217943b78879133d02a643484e6814b0c4c28f829312fe014e3c68873127e1b742f285490c960dd42b8403993360dcc11040159536065436581ff0526056c4cf87b90072006400f8021164e283c4ce848d002a267c08b8895025e0a4c098817f05e22d5c1ee403982b6267c44a8131007226540ad899f025e1ee408b847b052604c449782790f5206d4417805306b21102029c99f04b6009416d805301520294471848d128228944e4403982e603cc01c81750102266c04e815282eb00e40ff817500360a4c51d823508fd05d60ba835b046905d6023803908f60a4c0ff82d50906012c3488237018503ce36587d7031203cc23680f102ea267200ac09f00e60d8c18286d316ae005211bc34d0a9108d61a380b8836b267c12d847b05262a0407f86db0dba0b6c5068355068e290a0bac7a907f5056e097829302b6198c02281b482b71b2c0ff81750e1200fc1bb812f0d9607fc098893702b60ddc01f8937052607fc49782df0f520b0c3be82370469056e0b9815b02a60984078809d02fe0b3411c899a8cc71234552851f08f60a4c60c41758d9607fc4ce827901ee05d41f043fb807e24bc36581ff0262056c0b98a87032909e64ce81cb04f2009c0224279925e267413c84e31336313213cc99d01ee29a43634045933a0eec1d484cb032225843dc866304f1009e4ce80f703fe0a4c013812f00660114050899502b6197c36f874307f51dfe3bf81948c37241430d4085912a021448c4aa58f721a12408c32900ae204455249a7934e0c7231ac80710be0c822cec3a9052616720f0c63b146a062c31a81e095bb0a240c583750a91181e303818895b70214342474193320f5c5f88bdb139e27b438587408127021c06b89ca8113022404946f59952) (ReplayFast.packedGroup 6 0x6e64ec81b886af32f4099434d90a6213c12142ef8286363c485427f85ce21820f8c8a905dd04de5ca89091466050a099cca904fd04be4a18aad151a050a01bcbdb006e04dc50981f1158501162f287430cbe179c3978737008a1e944b0857f025e15a448186a10b320f143278133117224ec4d743499afa26744a18a2b0d0e050a1a3c349132e15dc07a8207153102963c180a4868309445cf433986e21aea164cd0f05910c9e07b81ff110e28b20d6c07b03590c4e12886ba860b35ec4148715038f36344cf899d1af610bc0e342f190522b3416142ef9a2e01b2176c7bb10c10b2652788f304a21f32163c0151a710b0e6be899d133e363c2fe81c6856f33ec6878a50853f2e34461429d93322fc431c4295936208fa13cc2e507a1098627189f881671b2c059424586fe00fc3c286cb03fe1c6438087b50fae297437e403393120e640d4810b0066062a11fcc1b162908e60cb847f06b62aaa11bc725032a081c1a0423592622712118c03f03fe04c41418556835b07740d641e18d7e02da0e9c1d913c506e641181b8838f23940e341b991ca06e20e3c90b028506e64fd8142836b28140a140b381660c920c3c2830c0d050e0a180310c5d05d622187630a9505ce586861c82d71b2c1d6415d92b60d5a0adc4f709f9054e36580e501c22b4424688e2829f23ac3ba414d840e26420a1cbcf050e00c209ac215132904ce2dd8634825f1e9432f87430bca15fc2b486a711ce1cbc39b82ef0aaa1c6c0188a6f12c21d3423b885f0c9e26bc460893a8253258423b86510bc900c601889a080f317ac582872f00f102a6687825116cd02160458bd080f315445fa4031953601e41bb80790f7202144cf8961002a265c05488730f1a00c40948941013a197c0b6812f093a265443187430e362b7401cc13d0b7620342bf8038825f02144cf80a910e62584094894100f200544cb809d02da197c3dc8193132a218c3b0874312aa297c38d84e7146a062c046847d0ad206a4075886f059a0b4a094c079002a265c32f80791336265436584d905fe0bac0c9812700f2266c17f82eb0492265404084d906521b743dc8015132e02144cf80a910e61e3403b80c98f161b6c3b08743063a19dc06441279336020410a80b281931b2c4cd82ff05d602040c9872513a6247411f829c8167022c4084079932a078c36580790cbe265c0c980b309b21f1c061c37f019102ce03c866b0cd20d0c3c6899b03de0a0c32f89970d9600c430281c7093a190a03cc0b31af61b2c1eb8bdb1a7202144cf80a910e610bc3c68c1b1b1a00c43698bf112c226543e38a8310c61b6c1a88ca90532247436e816d05ce1fc44e08cbd138617644f6870b121a291406189950f8e32a4042899f0f1a1ee465e8c1b0d961b4c5ed8863108a2c444e189ed0e16243452282e7138217643f880a910e6258448e816d15060a6410a861f17e202cc6bd83d7032634e42178d8d09b21b9430e80c901f2265c5c689450eae2c5450987bb0306208c47280e301ce33ec5b588af105201e4079c6571722142459089de8187266c67c82510bee2ebc5d08a5711a226c44118b1511ca284c5b58a49105201e453587f3172214242b180c30d6e2e3c3578a4a81cf1f64425887c81c72cd459983910c260782064c1ff025d030e3a1809d0cf219cc33a85ad12c902ce36584d50e4e00c41d4842503261e344ca87c710c608543f88709048502a64ca87430152008400c899d07521e34018819309aa01ec2128725040e297c56b81b8815326544ce878d019202a406180b281931f1c36588630fe2135439382428187267436584d5032626543c680310e861674392899b040e0dcc17f8081068a08fc02b40b3815200c44ce874f010a267c3c68995124e25844948b1d0e8611f409386ff031616ec43180af97861ffa054c995133a00c43368a370a9902963078ba11836230c17640a3971a2e845888142811b267c5d582bc810b00c41da855880a7202440580a8808b2584482874c8073201455b403394b62d7436c402f9336202437b4027933633e41288786802b0a4c3dc89950bd61d0c01986cb177a24bc1bb8249118e07fc013899f08e60654369899914a6123400a83bb005e06a4163846f0c62266c23b874b06d21522017c033004e267c00a83bb052615641b48038802b00cc365892f06ee231c0ca86d31332294c2468027133e22543eb8015132a1ee4042839905262d5c0e88119021e00bc01c83690d22111c0cf82ef0bc900e60ff8377007e0aec4978444805f00cc4978377118e009c4cf86d31332065404283990fae0744087818900f607fc01f8a3b0171009e0198377118e1b2c497802f004e1b4c4cc819514a61234552402780661b2c0ff829306ee231c497899d004e02bc0ca86d313322cc40228b2700ea2964073817e80670a4c0198369011a00544ca80330db60da40ff87b9010a014c1dd88731102267436980f7084a266453f85e50bf2245c071829f0071014e4ca86db010a014c4cd85c1141902364cf8a3b0d59014e3dc802f0da626644ca85eb00660da4050809f03fe0a4c0408053133a0654046808500660a4c4ca85eb03fe027c05083690da626640408053133a115436d84730b7624fc4b08aaf06ea192c2888570811b15241b289cd154a2b6c247895080a7132c0794033806626742fc8995010a))) (q (q (ReplayFast.packedGroup 6 0x63c4cd80511a46349419b881516fe32f44d085eb00621b2c040847b024a218c21c817502d72dbc5888c1b0e2e05aa0bac195051a35ec0ed8a5d0fea1edc3ef881b006625bc40c8813080e1ee45c3874115a60dd438a817513361b2c0ca808108da1ee44d0815312de076c4ca85eb10c61fc401886dd12620b3c0a683f9075a05ee471899f0c2e0f8c0bf86910c420e6436441759a7220a418289bb09f6050c0bd8a050de2363c43983f907e61b9424681fb18721bf40df414d93360b3c0408995032a123449e834505ee1c8c103817f0d2218841cc86d90e3e1d2439e8c2b073501460c78051021b2c8443886d30d961d0468789d9021a343c59088710da61b2c5ed8c1b053a1b7436d8995197a283465486d316421b2c3a089fd14260b9c176410d99f60912028c051134220a45e582c7132e26844ca85eb16221b2c32f809d00b333ec17388630f721b4c5908b8d10e22f6c60d829d17e21b6c36e83d7197a016465e8cfb07da32a45098b6b173501664248d0f1a2e2b0c5b585091426277c6548b35166623f43ce89a70aea13440ba405185620534086899500a21b2c1fa81c70da62c844d08015171a21c45ed8c1b053a35ec4cb828900622fc404e899b19f6088c3dc89a1002a35ec4cb8195003e2e1c4dd8143140a1bc46c7887300b20a56103876084471b2c1eb8bdb197a088c130c4a91a1e345c56185091622277a111c7b906ee2e1c0c4847f13760d540a1815d140a0f440fa410d934229ac4f88d39058e265c1ed89a1058e043469c414d80621b2c4ca85eb032a268409b812f1b1a363c6bd8475074605441fa87b910c628dc1c283d10f8e1fc4563899b1132226c55a814d04c1063e01886cb132a17ac0ca89a1171a2e3c01f81ff002a04c404e899b06fe1c643dc8863146e1f1c22187b501861f5c17182e1031e0f74246822312920e42122c6cb17b6306c14e8ad282eb21ec55e405180a21b2c4ca8b210da606545ed89a1013a266c67d8037038e343c51b8a830f8e345c65e8ca905ce2dac5098175041e083460d829d10e22e341224175964226542f580310d96045c43187b906fe1b4c5f883d717b605d42218231971a21c414a4175832a1b4c0f482c10732141c078c6c90bc901460a881c7022e268423a86cb0daa265c078813103fe00fc4ca85eb032a1ee44318a370f8e1fc40ba82310d6e0eec0ee807b0e120784246815b00a21a6c28744398da606543658bdb08da2e344388c1b053900de4d089950bd62c843698bf1032a1b2c4318a370f8e1fc465e8ca90eaa0274202899b19f619741468d0f171a1b1468b8b110e2e306c01b43f582a20f6e4d0814705df027411a410d8d9626544d08c1b171a265c59086d317e20f5c5ed809d19f604341778347962215d40e942ef932e04343328995038e268404e899b08ea0a2401881951af62e1c4dd8143140a1bc46c78873038e0ddc3dc83d104861b2c10a80588487062434c835502b904364ca89a1132e02744cd8d7b00621b6c36e8195021a090c15dc99711fa0fb430b80810bd6069c0ee87d310b61e7432f84d1068e062a121cb871376050c50282398de218946c7410d8dba185c36d83430d9626544d08997013a266c67d8c1b171a00c459086d317e206541eb8bdb0cbe08545888059021a074e25489df1a1e10e2086c9a105120ddc35540599af6007c0ed8b870dca26ec4b082ee806326542f589a10032006c00e803b10c628dc3f8818703a603ac4ce82bb0d9626844b3809d133602044ca85eb007628dc3dc886305ca043402387f1048611d402c8031041e1d1c0be801b0032065409086650bce081c38c8239099e2a5215dc5e512e21e3a121c99f003a006c00c81a3132a26843dc896110c6090c046c99d10e6061c075808c848726544d08a3703a7259c04e82e5080a17344cd40599342259c00e801b0032068c08c8117133e061c141809d05ca03ac520899b0f7225844f380590373267c43987c080b3267420285cc806301644cf89a112ce00ec00e801b003226542f586d3032a061c141847b013a0b9407582791482266c3dc89610ff21fc41cc81cf0dda09b40ef80310a06099c13183da806300c427f4059803a006c00c86d313420164094c18701d60fd452087b912c204a202cc9a112ce02744cd837f134200ec00d8019132a17ac14182e508fe29043dc810d00b20e240dc4059832a1b4c00c801b003a061c07583af0d960f5c5ed8bf10e7e2c844e789ed0e1611d40238171171a1d042da8775050611fc68782e513360dfc67d8d8f007601640ca86d3075e0e640e980cf819e106a0e9c019008e0b941bf803b003601940c088b7070e06e6267878e80b3073c1f88d9f00b201940c08179116e23ec1c38d39099e090c1ab8d7b037105f60fd817d0196074a086c37f09c2081415d810d099d016600e8059037e040a1d7c3af0ce1110e4d08015107e133c14c86b6884b2c9c0ca4411890e11b403a895d02fd101612387a302a10fee3dd8182862b0d8c69c412992ae1fe203cc0310e86197c38d89a10f5a005430d87610dba19cc2b4857f062a24ec03c89030aaa04a2022c03100890fe60188aa487a700c43df41578062055a1e8c0310d090f1e0188172875b00c449a43a780622b821c8c03108210e160188418870700c437c41f1919607c2164c9ff13fa0b221bacd0f04fd) (ReplayFast.packedGroup 6 0xb43c78ca905ce1b2c369899907ae00c45d08bdb06361c2c5f8800f132e2e3410c890713622f5c3c189a105060dfc01687850d8a2c8405182850b6a0b244fe800d1af6267465e8a130f760052017c37f010202da016c9a10d961b4c4cc83d700622e845ed831b0e162fc40078997171a086448389b117ae00ec590886b173a0a0c1bf800d1af626744df8ca9197a291436982850d962f6c18d870b0b6a27fc1738a1307f61eec3628189002b1fd465e82e71952265c3c18b8d13320f5c5f88bdb1836016c5c88b1110ba22bc41c8715179604bc008c9f11a1e05da007c9a1132a00540f18995134200543e3800f1336268401f8ac904820dfc0ca86cb03fe1b4c4cc846f010233ec4ca82c700622e845ed831b0e160f5c5f8800d1af632f437a80c30f561e3c24687f516421f844d88bd706ae0adc41187430bd600346bd899d1a1e0fe44ec8d8f1052078437884a1121215f42bd81b4801f26542f589a1002a1b4c4cc86db0dba1b2c0ca843b0506003c564831f0185003e36e89950bd6268400a86db197a10ec37a86cb058e1b4c0188ba117b60c6c385899907ae2fc40068d7b133a33e437989b117ae0d5c1898823068220a409780a9143e08fa006ca9b134200341d58011005e00dc4cf80f7009a1eb411e856b074d00364ca86cb005e00dc4cf842513420134018800d08220d34028400d801a003a008c037133e00bc0268031134200f403a800f006e267c44188810ea61b2c01784251342011401f8011005e1b2c4d0804d0506104411e805280231e3c52087f0801f003c008802d00f22652022c9a1005e005402687ad109e2c1a01ec9a1009a1eb401b899f110622043a986cb005e10940ff80150efe076c01e403793420a0c4d086cb005e1b4c4cc8037010a0274022804d04a2343c07b888b19f200c45d08bdb06361c2c65e82c71836295c486829d029e1cc447d834105e2250444880f507be014e581805281eb03dc0ff87ad064e06b41a686fa813b11cc14b8864810b00dc369899913420e8c017804d0f5a02143bb896f115626e44a083e8810b0134365802f0da6266421289a1069a014e4ca8051934200bc00a804d0f5a2a2a022c47307461044087840b07f900de01b8283134100de01789a108e621943c686cb005e1b4c4cc84251342005402687ad006e2684239889d0d9600bc3698999084a220446288bb15ca26840178015009a1eb401885e50d2a1a741cb843f069a210201bc037007b0d345234037934211cc1d1802f0d9601343d68411021e102c12e840312de0e0c4dc8560805f2a6c01b802f1afa1b2c5ed803117420c6c5c68219132e1e0c4598255009a00f467c8045195227041288c1b014a010c48688df06e21fb419c88af0e2a0b0c5e58b9a808b0134427878d132e26542ba85cf1875010e369805a807b265c32f86cb009a26842718043032a265410a8283007a0f840dd8ac4808726541b986dd0d9602044cb865f009a08540ca803d16621b6c02b804306ce283452a403d806e072c4d04037932a00c44cb804d0ec2186c550804512c219444038052805f01341c2802f1342267c1d186cb009a1b4c4cc83d717b600c45d0831b171a08644cb8783116609545f889b117ae072c23982831256246c68780a500b6055c1288963197a2dbc56a834110522f2c18a8d17007a2afc67c84e3048e2a24028402f805e363c0188ba10d962f6c360831b171a08644cb878311660954369899907ae2fc44d88bd70b6a2684052805b11be258c68780850da62664017899f1342072c01b8994810b32a4123837f050626ac09f81f7159e060c13f82b1026e138c4cf86d3133226840e582e7010a0bf4028408580622e8436586d300b62f6c4cb8b8d014a26ac69c8cbd03e101462438050806f1e3402686cb09c602044cb865f03761d0c10a837305fa00dc11b402f9b1e00c45d086cb17b61b0418d8b8d0432265c3c188b304aa0134369899907ae2fc44d88bd70b6a33e40178137014a237c569831306820ac202dc9970f062f6c60d829f081101464cb865f0d9604d41f0402f99f226844cf804d0da6266401889970f062e343658bdb1742072c6878c1b053e029420480510152345c69c802717221b2c4cb804d0da61eb44d083a308e626644a0865f109e1ea4592802f01ea081c495891b06d20d8c0ab8aab007a121c5984051997a2b0a026c995133601344cb85f8809b197c10a85eb0d9601344cd84e301021f1c541886305321fc412381f7165a0c8c0a58085032901364cd8373009a0c8c2d2819506be0d8c1b289a1002a265c32f82150d960dcc1bc84e3010206cc58482cf02ae110423c846b00a202f4084833480a31b2c02b80bd032a022c02d40378d2206545844031953626542f588630fe2268451b8d0f0d9601444ce8151028e35f40188b210da62fc40ca83d717b632f404e840505de266c67d82f9064634e43e380370bf20a34271831714d632a437a8acb171a2c4447d86c50e82306c4ef8823026614241a489d90fb9014636586d317b62c844e789ed0e160f5c5f8873f031e1d0443885b500a205d402886cb07ae2f6c3698bf10e7e2c844e789ed0e16063c0e3c7410b6a265436d86dd1a1e09445068cbd195227fc5228a3e82eb33ec3ba8245056d014602882510062014409281950d96266c040846d132e33ec36989951642)) (q (ReplayFast.packedGroup 6 0x23bc0c481a311e2209c1d985870b561da4392827b0e8a1c9400185f1030909ee39d858c84cb267420682038abe109a0f9c99f0f1a147c033899b0f5a12b425180e508e60fdc095818903db291c3088a9c80d71e3425984ad0932019c0d68431133625043af812104f6185c06d899f03da266c090827b033a03e4077806b047d07b60848453047e1e62084c99b12821eb446a88d7101e0ecc2c3845d132e020c365865f0ed21c9439d87450b19036e229823f089603e4474407993361d7c4a083b280cf020428f85150a36126425684a3096610c4213820308ba1e342b380e501b61ee42b389950da6218c2678845070203e4033833b00f208742af81ed03a1019e0338157132e01541988189158204220f6c399073d019e0f98067135904264cb8453133a23fc32f8109124e2474392804108962ac4124821d049e07b40ab420388ba265c04886cb035e080c3cf423f88ba08fa127c9f7057d093612682cb04c909364ce82cb1b321784382824c84530b2c1274213859609320fec2cb03f9078616581e083ff16a411487e283ef0b2c0ff418f8596063a0f8c2cb0425078e16581e283cf0b2c0fb41e58d66169c37582cb13322fc41eb85fb181e159461481e503ce0a940f88cb50bb233241c78cdf119e33cc2ee8d070bbe346c4728d3103fe350c1b082ad0dce35dc1c58d850b7a365c6d381f6853f031c0628156852f21cc31d853c817f062c3b58636817702ec4e380be829f36844448d9f1b42223447883bd0d01002e005814e851710a44ce427d8c1618244d7427187321c1a132cd990bc209345304253892612441d040cb81960622127c99f1b1e17f44728d971b4e09360ff81f704c9001e22580070f3109164f782be847f23fc4cb423d932e118a11bcd7f1b21086e4bd8646820b086c082422f8902094a10bc525042d08ae29184228447148c127418f831e0dba0fec1fd06dd084e0c785c283ff07f42e141f183e232e20f3cc2d03cd063e6dc818e83fb36dc0c741e39b6a078a0fbcdb303c507866d881e083e331f415441e798820a2a0f2cc3d04e1063e24d8dcd031e370a0f1c2b31b96063c6e041e1874a37240c78dbe82b307740ac414f904a053a0ebc747042506fe0df89a0839b06ac13e40c1823203020e5c453134107063a1857d0d3d06fe4fb843c836b160c16b41ad933a114a0c7c18f094a267425d418f932e119a0bbc99d114628f4452416d932a17ac245415983b2076c0ef818905ea11344d64157889a11644d64151934211720a7c821103e209c0c586b1135d050e4cc84b90956073209fcc0503ce301a09bc773119904d64018a1d100104ce23d82d4825f18a40c5410b92c20c8419f8149031504264cb867d145219ea07bcc0503ca301a07ac1c10676144a061c9990216075a060c9930c8902ce4c6824c8017243c00540078ca6001a001c59b000500260048543001502a6004854100150276004853f001502262998008810b14ac00440798a1a0022037c50b0011019e244800880ab0e740044043872a0022000c22f000100c61158000802b01bc000400f80ce0002002c055000900364ca800f132e197c36d86dd032a00344ce85eb042a00541f689a70aea23f43e2887b0eba25c44268043002a1b7436d8a0d002a1b7436d83ed1506268423986dd0db600541f6800d133a00c40078997134e21ec2ba885b10c6268414985eb0f8a266c53c897101d61d743d4865f042a1b4c4cc819500a21d0c437899d132e23f432f84c9027a1fdc51a83c700ef1a7c07c876d02b21dea028c2d105a60e241ad8355016613843cb82a31531010e4cf861b0086266c0288053922622c43114051878e0eb4026c0f90eda24e449e88d503f9010e006899d070600b64588ae2802b00344ce8015133600c45d086d3050a1b2c5ed831b0e1626641eb8bf1001e265c5c68219120e26c45eb85b5195227fc67c82511a1e23ec6bd835706821c54052899b04a2343c67c8a1f1a2e2f2c0978027804e010c5c84015805a005436989990d96076c040800f132e197c10a81950126022c24681a90e8617ac36e800d133a1ee4431803d0d9602040ca800f132e197c10a801501161234006899d07f2267c43187b9005a1b4c4cc81db1396023c52e80890dc61d0c2f586dd134213ec0ad86170afe1fa423482e3037d00f634d86c90a1e185c2f28af70eb226a41f7402d8d962f6c3698bf1001e265c0188b8d0432241c4d8899907ae005400d81db0102197c10a86bd032a024c045848d164221ac5ce89cb011e00344ce801f170e06a41bf8ca917420a1418d870b17ae16d401686cb0da626640078997002a006c0ed80810cbe08540ca8093011612344e5808f003e0e6401e81c9001e265c32f800d133a020410a802f006a1b4c4cc89a107f201164cf84d7105e0174060403d8da60654006899d03aa25bc43183d301e100b60e8896f007a343c3dc83f907a6238c17382c9005a00fe02080b6807b1b2c018800f132e197c10a87430bd61b6c36e8195001a26744cf88730e361b940b68037805e1f141a1818b00820c742bf8833027900b62f2818d1b1e1b2c369899907ae00c45d08bdb06361c2c5f8800f132e2e3410c890713622f5c4fe86db0dba06540068d7b13420c7465e8a81142609743dd827f02fe1c544728143140a1bc44148d3900ee0c0200ac9a106fe) (ReplayFast.packedGroup 6 0x1a5c57b807501bd050e56c81db0e46112c47f401582ce003c1d4899d04920ed44cf8ae311ae23543d686d3133217ac14188db1282129c25b849d077618fc29b81670f5a003c1da899f0752267436984b7094e092457188d711aa17ac14188db096a11ec437804700921a5c456868d108a21442fa87ad0bd62114308807510de266402e894513121d440ef81c50e920abc22684590fd2005439240df855e02da00ac207016d003e4ca847b050609ec2588bfb04f612ac25c83190062059c3d685eb08f61b4c4cc800f02ce27bc577400f933e0ffc08b80df10c6211430881cb0166088c188830f00be0054007898902861f5c3a387fd00ad09ee124847b04f61b4c4cc828f02ce114c606428f87fe2be407583cb180509ee0b387ad0bd60a0c124847b15460ec436981390cce26644a2819313de26744a0827b133a199c1248bf315c509ee4cf83ff15f229b403780eb013605fc431884500ea212c428828f11de23b44d785c9038a2a7c50187f9101e09ec05a428f87de249a13dc29f0cb1059e28f829304921e941bb8931039626744a08beb0a3e0a4c23d83b102720454369827b052611ec28f82a106ee0ec408a86d308be04e40e5899d12820924439844b0d96059c1b586910503026c16d427b9332064c1bb851f052611ec4cf83ff15f213dc08b8a6d00de026c394869106d60e2413ac38702ad059e4cc819308b211341c48387116e1c8c266849502ae059c394421d9af6278468d85db1046087209fc28f027d08a66988d030e2a345c472822884cb1fac4da42279992337c45a88cf044d094e59a80d3166508a60d78d2d0452369a113ccc513c226f468d8226849b360c6c98da903ce063c442827516e207846d18da50bfa35ec11b42459b260912125cd9f016a368210ecd03043904fe18386d680c7018c09f4233966a2ccc11986c4843b34c468b821c8427208c6988212848b368c11fc1e7031e0784262423383562bda0aac8e502a908a66cb8a390f61089e6988d031052345c1588a6b03d908764148d2d0f62205c03541cd85be0732109c82911ca1ec40aacd971b4e079c0aa420385020db437e82be833b067458941ff91ca1ec44eb81ae8197031406541f3929222dc37641f183c60552095c99d0eca04aa076c99f1b1a364c07641ed92962aa412682290fa901ae4a5806a83cb1ef44a581e4835f252c109419d924a0fac0ff4155929607c453d414b946a070209fc1550132062209dc7690e4904de41d8831076504ae4ce88d90f31047e4cf81cb09a5045609c813b0611044622f845302ed04264d080f78cbe22f2077c45f08a6145a043c39b010e1a0a076cda31b4a10bc6be823681d3268446440d9933e1b8423980d90801039623e83b081c3047c095832a81bb160416840db852e267206ac48d15bd02ce12480b2814f26744a0887681231e9c2e08320810f13cc0c5406b933a35ec6c08d990bc207dc1b086e7071616f438281e680cf04fc07b89ac80172674314844a800706b43dc8927096212cc25184ad0932147c001800b00ce01ac1ae8adf0f1a267c0488095050603ec04784150312036c12481ec80d71e34005851f093212b42598923125222f4218858e80cf147c25884a3095a126400189270da624a44cc854f15d617c403381148017249c005878c80cf17c40ce85ef030a09244e4875f0359002e033800b095a12cc03588bd123a002c00180ec80d710c455c4067917a247412483ef08a5002e48e86cb0006147c24c84ad094612cc25889291a46339c3c086d313322fc46f6899b19f22a3c654800b1a1e36bc033870d0861019e0708ba104660b9c65e83d70f2a2f6c57f8da11a72306c5e48d8d08ba2e3439a84c3117a08642f980a7114216cc2e985d9071e233c396878317822f545f38bfd1826309c2d7872b196a332466f8cf31a0e346c6988d430e261c3c47088e5145e0f645e985fb17ca1b345fc84bd181e1f9461187e704961fbc14d884719620e342608cdb19e2340c3f98d2d1a7e16dc3888d871b06365c6c98da71b46079c0f0818f0f85000e28d8499095a12cc00189270d961b4c491891d13322b4414182cd001610b410e81d90862109c0ab85670e1a058408c899f026e0b6a005c0ef01f2267429e823e8007249c45e828300ce266c25684b30006024406a88e900161844427899f01221e3403385150a36126425986cb0da610b44cc821d010e0764166806b00760624095844d135a109c06e406b93360914127899d044e0422005c4b3095a147c3c6800301220354474899f023201ac033899b0f5a126442086dd0d961b4c48e85e50c7a26641cb811115ca1c942b486950e721cdc3508905035e002c04183a081bb058416d4003800612b425982028007000c035878d0a3e019c07780e901ca1b742f2863d084e266c3d68a8f133a235c46a880f01f203744cd87ad133a250446b88d501f2068c31d81f310820ecc129868b07260e5c44984970f361c7427640dd83120374095814b122a184415f823f00821e6c340871d0d1e20fc1cb81f304e60ef431d41f38f5a26544a2858d10ce1d2441f83970279000e25684a3133e0994035878d00ce266c24c84ad094612cc00182270ece07cc101c5670861000e001899b1282080c07c83d5089608fa001c99b1282267c3d6819d0ace10dc33383f70abe1b2c095841711da)))) (q (q (ReplayFast.packedGroup 6 0x1cf4399406b9a3608a2024c99d1282005e4ce863b0a7a04ac097400f8506197c007401390522e440f68d0516cd003e0078013083226744f74013932a114c00787a5002617ac4ce8daf128224cc2e38859131631346548a9b1b1e0b9c6ec83d7002e0eec36989350d962fc44ac895f17b622845f38cbd17fa304c4f285d9197a26744a0824907de35ec49988631a721e941288d0f18362514486875110ae23d44768cc90896367c66f80f9116a233c41188e503ee2f3c4f581e70c29005e3658a9b189a32a4009800f1266171c42c898b0f4a17ac431899d02a22e343308be905562f6c5f18bff0baa27944a0884510a2212c4cf811705ce092400b8afb01f603ac5338bf11652274442b88bf183625144da8cb111ee22d444f80318f4a17ac4318daf108a34e41288d0f1bb22a7c32d84df0439005e54d8017032201d46268ca90026003c58889330b8e21644c5847b0f4a17ac4318151171a19845f482ab17b62f8c5ff85d513ca0b9c69c884518860f5c6d78d7b133e09446878dd910861b4c5f88cbd165217644e888571992337c45a88cf1046306c4da8cb109be2d1c10e8d1b19f2196c698831f06321ffc54f8829073230dc3d88b2100e201ac055401788f6003c54d82e7189a32a40098d390bd6218c3d28845002e26740a889411096267c08b8bf708be0a8401881c5011209a407d809d00920b5204ec99d049225a4242809d06a100c622682af08be021423d8c43001e26744a087a50bd6218c42288511096048c4cf8117049200c457d80fb01d602d40c689450a42149c11780b30f9e193c40085c90b8223b405440b588be0214007899d12821e942f58863108a2144425824912d2121447689450a4217242938a9f045e1f3c059409d91de0272054c61707dd00c64ce88450c2213c45ab887b0bca06341cb839312d203e43cd82070e3a14843f48527016e08bc04080b2802f24cc2e3885913162f6c5f382ab04a2343c6ec823b19f236bc0a886d3171a2fc43308cbd0e162ca44f289d10bb2215c4d28cc919be08741e64013932a1b2c009842b0f4a004c1dd8a9b133e045c1bb893107720e8c4ce811b02fe1a444a084870da62d5c03a803100be1c1c3a382af01be005a018ca9b1836313465483d717b62d3400787a500260eec68782511b1e267c08b893103860ee41d1899d1af6046c0bf86911282121c3698bf1114225f4173847b16ae11745c6821910b22f9c5fe8c13121a215c45f8daf0e5209241f78dd9186201c4590868d070e0e640fc8661165226d465888f7116a233c0188d9f044a03ac4b58801168e346c698871511ca06bc6d38d970f6228e46968d171a0633e418f8459089a055c45b80f48063104c0ab40178bd61c92009c9ef0d96004c1b480130a3211ec3d28a9b126226744a08195016a310c4cf81170492005c01880eb0bd6218c1b189450da602a443185eb1282070c4988377022e1e9423d84f110862d5c3278a030ff621ec0a88809101e0e642f28071020e25a437e80f915ce117c22680ef154e021c38e87e8815303ec0d283990ff620044ac895f101a31544038151133a25a407c845f01de0a0404ec8ed1609026e60d8bdb169a0f5c1288d0f1bb20fc46cf8daf02a21b4c5c68bf10432228442c897d17ce2ff4609890d10ae22fc4d288cf104623940fb8bcf13d6079c137403188f602d42b6899d001e1e944a0847b0aa624d443d86db0bc61b7430b86d3133e2a6c08b892d09e2004c28c819503860ddc43180d0802f004c28c847b001e1e9454d899d1282065405a8c43133e070c08b8249033e005c04d823b0aa630dc49684f110c605446274013816a004c04f8166802711ec00787a51536065405a8c43133e070c1bb836b00620c64059822306220c34009819b00ea017c23d8a9b188602cc11784eb04ae041400785eb0da6218c4ce88ff08ba267c08b8249018603ac0f5809d015213a400489890e0e076c3a380fd027507ae4ce8941133e045c15240c388f6310c4cf811705460b840df82dd008e05a4294400985c209dc054809d001225043d2847b10862d5c54f8617101e2b9c553829f0fd203340c48747018502d61ad8c1b164207e41c48387032a0ddc1ac80b481a30abc2268157116e2524376857f0732180c06880ba816b31346548bdb169a171c42c8be7055625f4346800f133a250423d8a9b133e045c17387a50492117447f8b8d0cc22f8c5ff85d5121a215c45f82a9133a35ec4cf81171b1e1e941288d0f1bb2026c11d8553186e24b467c8a0309e226946d786d302ae233c1578bf103f62ca405a89b5196223dc4f08d1b1a621c5447281af03d50aa615180eb14ce0a960f980fb0e5211642268157081e22dc03787230a2d07ce08b84f110861fec1cc8459089a07ca151c99f022e24b42788bf702ae0abc03a81fb017102d66d080b500f60a7c05b429b818e0a5e0668188842726d465888f7199627844538d1b116a234c109428f9b5e079a061c7d701850a06404880d133a0e6c341808708ee145c35c894f0e6509ee4ce862911b61eba0b3c47b17ee0a8414041438c52044206fc2070171005613585fa801f265432f8167001e0ea44ce8249076a267c57188d711aa1eb436989990bd60a0c46c88db128212dc24e83bb002a1d1c392894512461b2c103853b0b1a1c24308886702861d1c437804904e6) (q (ReplayFast.packedGroup 6 0x65436e89d110ae32f445f8cc919be22d44678823183626d465884df168e346c698803104a2343c60d89b51962089c32d89990f4a26744a08b4904a2267460d8945136a172465888ed045a089a018c8291b3e07fa009c009037632a44ce80170f4a1b4c4cc83d71266171c42c898b17e2228400785eb10c6211422e8b8d0cc22fa438589e50c222a746d788511096113469c8419133e045c1288d0f05ce35ec23d8bfb037e1b2c4a28c1b032a11645ed8b29121a26d442b8cb1117e23dc45a88cf1046017c00481bb1952005c3d286d3133224cc2e3885917e217ac431884508ba2e343308be90e1611ec60d890d10ae2fec3658b29136a32c447b8bdb08b225146d78851109611346bd8d391a1e0944654899d0da626641eb89330b8e21644c58bf1114219845f4870b13ca0b9c60d890d10ae22fc45a88cf104610644cf81171bb22c84009803112d6210c2e4821d0ee223b467c891f16b1017e02f825b0fae00c442185c90bd2247c394877111da083c0b4806f05c204ca02fcb21002734e43698999133e045c5f88b111bb211ec61b86e1041613ec26f8253168e09ac68d85fb1a621424009400990c617ac4ce801712821e9436989990832267c08b800f08f60ddc49881c300120eec1dc83b70d9624d45ab848702fe1a4436d86dd0e5228342268a9d00be0ddc54e899f0386045c23d838706aa01c4039839915da0ddc54e844d130201ba02fc96d00be262438381dd03be076c3eb8747059a096c16e822508b2055c4378063012100264ce80170da6266420c899f03860ddc43185eb022e003c23d8bfb032a00244ce80170da6266460d89330b8e216423d8bfb0d962f6c5f3845d171a1984385890d17e22ca44da8a7107ae262c45085b517c62fe420c899f032a23fc0e1837710c617ac6c782511a1e37646bd800f070e0d541ad8087052236bc5fb8459089a01d40388073116e2aac05680bd01720e645c38a990f360a9c15a871d19523074287861901a6019c3718cf880cf0e1c1c482c500ce334465e8c0f117e33244da89a519be32c446789e112d601aa004c1bf02721164226896d06ca0224075825b04ba2fdc0cd807500be260c5b18103131200240f940918fd206f2037c45902ae044445b806f0e450226226845908f625043d28419133e1b4c4cc819503860ddc4318117001e13bc61b86e101ba0474089820b141a022415382da811302ec10180d3020e0e643014087933a10644cf8999032a070c08b820703f608143928747089a055c45b84f103a9013e04782cc802f005c4ca40499af6213c22e8ca9171a215c13589211b5e084a00bc99d00921e842f58863108a214402783bb076a267c4aa80870b8202443e487cb11fe0fbc00b86d911aa1d2404440878cbe01242f587a110c6211402783bb076a267c4ce885110961b3c4ce804f076a267c2178d8d1af6012469c82511a1e06ec65489330b8e21644c585eb0f42218c422845d171a19845f482ab02460eec2cb870b13ca0b9c60d890d10ae22fc5dd89b5196223dc45a88cf104623944258daf10a2137c29c8b4716b2346c67c8d311a0620a468b87b11a5a365c40b8da71b020912027c6dd0cbe012400785eb0f42218c422845d010e013c4ce81230376184454e89dd1332164c1cc85150a36214442581950156203c3e487cb10e61b2c4a284a309322b8c319898911ba1d243eb81dd02b207343928003049e09641038c0108be010401a817f01522e8a055c04f133a21cc02487a10bd6218c0dd884510962144007845d010e013c0918611153a277428d85151332164c1cc86db0a72065436589610962128c327830b04be26240c681dd02b2000c127817f022201d40cc80f901622e22054c0f90d01021e4ce804f10e601240dd8ca91266171c42c898b0bd61e84431884508ba2e343308be905562674091804f0da21c2c4f282e708f62fec60d890d10ae22fc1d88daf13322fc455d839f073210bc0ca8d3904a2343c6bd89410d96258432a8b290c9e17944da80eb140e0e5c6588cdf09be22d45a388cf1a36208c69888290f6224043778d8d1b2e369c0f3818f179e2dc40f08a22809f11ec02481bb001e2532024c99d1262021c1dd83b507820f0c34b83090d22066c4a98087076a267c1e083c30f4224c418486970d2206641cc839f100e147c6188389070e255443185eb06ee01d45bc83bb08ba11644ce804f1332117c2268049116e1b6439e8749015218b454c872303f613340ab40a988be04441cd87370c65021e36e847b0a3e2fec4ce88ff001e080422e8b8d043221644c58377153a32a422c82511a1e0b9c6bd80a9085e1e842f58863032a250436988730d9626645f8809d02562f6c1eb8bb917ce183c4508c1b0e162ca44be890d136a215c65888bf11ee22d446784df1b5e0ec45a3844d0272045468d8d3116421c5404380ab1332147c09f84f7022e070c5368c310e52133413a40ab9b1a2394055849509ea1c8c5be87d7116e0e1c618825905b502ae3248cf91a06345c6968a390f62365c6d381e7031e2f3c5b881e11b46364c6c08a650fde2e4428485fb162209aa043c6db133a2504439812b013a2584088896514062844043856f0af21c744c78680815311ec1bb800f04022a74498899f027e2de43d088630b4102764ce862911b605da024c3bb009102264ca86d9073e) (ReplayFast.packedGroup 6 0x249c08f86d3133217b436581950cbe020c41d836906b60d3c14c806100d22b8c15e875f01d601ae2f2839300d610d2030c927123a1b4c4cc81950106266c17484d9049209041f7806103461f5c0d8801581f2112c00a406f933a072a035c9a108fa117c07282db02ee276c17282df01f21f5c0db82070e4a1a2433f40698cbe17b457283cf144e2654300814b0c75018646d810b092218ea02ec195134217b41b4836500e2020c41b883b06b60d3c14c806913361b4c229845908f62a8c4ce83b102720174174832500c221cc4cf806b0d21017609c823b04820a840bf813300ba011c0b2816903d1018623d89991336123426e893513d201bc4b080610aa6267c12e8be080e31ba44d081950cbe0eec041883706ca20ec1a785ed0142027c51d899509961a5c4cf821506a2267400783e680df26643a389d5041a083c37e813305b2011c60e80e107322d6a035c23b0dad01a61b4829908f60ec40988067801e265a031c08307de09243e882e880c326644b089e9133e045c034405f9b4637640f8404f80060bea021c62901b500c600585b90f31009647f828a802b268422f40038a3e26542f587b903de147c69c8c1b08ba2e3410c8859132e2c840fc866117d226542f586d30e16243450580031336003c3c1865f160226d453886cb1742130c5a7815f196623dc5428b4719f2340c68e86db0dba10ec5c887f31a6620a457988171552262c15585b51996229c4d288d305620b9c6548927123a2f6c5888cbd13320f5c0188bf10932128c2598015008600945ee81db133a35ec2168b871b02023c06b89011b3203ec6d382b916fe082442a8da303c6063c024cbcf16e236bc0f04043802a147c001899b1a72306c22e8b8d043221644cb8b2103f219845f489950bd61b4c385890d001e1e0c32f8b01136a29c43658ba109862d3c0af8cb311ee2a145a38cf91a06347436d86dd08762e443f98d3310522bcc40b8aa913160aac2da8ccb114e269446982b105ce32a44938bdb162232f44cc83d700622fc40c481ab08be114c6d7899d1af62e1c6c089011b32369c0f3818f179e2dc40f08da31b2621546c78209013a2ee200ac51f0c2234e460d845d171a086442c8997164207e43308be9132a17ac369870b121a000c4cd800f0f06197c58089b514e21b2c5d084c3169e057c65988f7150a2d1c67c8d031a3a1b6c36e843b17221fcc699882915e6205c554898b055616d466588a7134a234c15882e71952248c493891d17b6085458887b9050632f44cc83d717e2126425985150a36068c00d801d05ca2a7436284530492082422f844d1b0636bc005844b1b3203e439185e1002a2e2445b8103049a18c440781bd1b1e1a345084003924e000a018c6cb0042007c00c845d0341000e4ca800301f200c2001c003132a00c622e8060802f0cec0ab4003800612c4040849906fe0c941238249123a112c22f40038dba1b6c001812108a6259422f400388ba265c00786db0f72147c2f28753151e0a0c22e89970cbe1b4c4cc86cb123a12c424c84a30966146c040837f132a1d0c1a8857f042a022c0d986e303ba0764229800301fa040410b81d70062046454b8c0104920cbc0ab8331002d00c63838a4112ed005e1038081011620741bf8a9c802b36346c18d9301da36a411f401380fa0dec06380b6801f0a0c004c1cb132a00242158031037617ac00b87a510c621146548d39133a1b4c4cc8419133e045c6c782e71af611ec0278017133a1e9420c899f006217ac0ca81bb19521b4c4cc83d7162224cc2e3885913162fc4450800f10c6211422e8b8d0cc22fa438589e50c222a7469c81171b1e09446878dd9002603ac12d83f10fae26240ea839916421d1c2df86d91836202432d857b121a2dfc0244013802e26744a087a50832267c01885eb032a06ec65486d31332003c431884508ba184454e8daf0b96113469c8009022e363c1288dd908f613bc37085530cca0e5c1c9826916ae13c43658a0313320f5c58889330b8e21644c58bf111422e343308be90e1627941738cbd0bb22ca44e888571992337c45a8bdb022e343c23d808504a6004c6bd8d0f13320f5c58889330b8e21644c58bf111422e343308be90e1627941738cbd0bb2274442b8cc919be22d44678823133a00545f88933171a19845f18bf90b8e21645f4870b13320f5c4c588a11a1e35ec4ce83990ffe2c84301865b04d6053c0f24015820e055c0b08043164209ac2fd8b391962137c5a3821d1a3633e432d8d3101021ffc41486590f622e1c0aa4013802632c459080151671013e2af8c3710861b2c54f865b013500c6004842b001214644ce801712821e9436989990832267c0e18377022e003c23d81950bd6218c1ac803100120d641b488630bd6005c4ce8419133e1b4c4cc819506ee045c0078201153a013c075825b07e21f5c4c481d507321d1c3fd85bf0db2162448f87210285013e2f580888063157c61b884316ae13c4075825b0c9e139443d86dd0ff6203c0c2863d0732113443f401389be0b6c10e8a190dfa0a9c67c81fb010206dc05b80c5009d00264ce801712821e94369899907ae24cc2e3885913162fc445084191b1e267c1288d0f1bb20b9c6bd800f0bd6218c0048d390376172c4228ca910962144308845d1b5e2a745c6866117d21c2c4f2801307761b2c49a8b571652))) (q (q (ReplayFast.packedGroup 6 0x322002c0f708a635ec36583d717b634e4001899f035a10bc60d8d8d0da62fc44ca87c719520b9c4e08cbd138617644f6870b121a291400289950f8e32a4001899f0f1a1ee465e8c1b0d961b4c5ed8863108a2c444e189ed0e16243452282e7138217640d6887312c2047c10a861f17e2114c6bd83d7032634e42178d8d0dca187422e80f9132e2e344a28757162a284c3dd81831046239407180e719f62dac4578829010603ca002c99b19f209440278baf14ae23444d88823162a23945098b6b149220a40418a6b0fe62e44284856308b9000e00286cb002a266c040800309b226545418299021200941a883bf012a2822012c003000a00544cd899508ba265c0848a830532018401a8351077e00ac219401585ce001436587a5002a265c0078c1b17b62e3410c89ed120e095448688eb0f06197c5d08d391622230c03488df0da62fc42048963132a2c8410a8743124e1b6c49186dd025a32a465e8b91135601f442e8a17149220a4158802504a2218c0e5845f133a35ec6878a031a2e092c0148a6b1376363c04140258f062e8436583d703262f6c69c80190042069c3fa84a900f6077441c8b31122229ac6bd8cf91286009410480291b1e012200ac00300b900160c9899500ae00141da800309ee131c22e8997002a266c0078453133a25043d280250cbe11cc3a18351124e1b6c49186dd10c6280c01480430afe15f42f2896500c618a405f83ee80871d0c0b680710232021454b4029933a250415c871b0085001622e8997002a266c3d28453004a0a4c32f8473132a249c36d821512461b7401d8377034626744a08863141a2a741248029000e2aac05b847706b62a7c002405788ba265c00a899b0f4a114c01282930cbe0d2c1b28995124e1b6c10a86dd141a019c0d18a9d00ae092401440678d96005422e89970526197c4cd800f132a1e9443189231406127c1a88a5f06aa11cc27b83b5013e1a640d48067078a03ea04fc29308e6043c34c40858cde021203ac99510c601d2024c909009102261418a9c80270dec0098297016d021634f845f014e28d2038c99f0b8a266427b8145013d012e31d818b0c52072c47f8176800b012c0024067811e019a024c085011201c4024409d842209b404e409f8fae1a6a041cb95013d01260418048813f021c50080831b460122002c00505b902760b089ac8137021c0448a768133021c0448a1480e3368c3ad8070812f20a4048c6f1010d02266d4828e810f369c14740859b06364a035cdaf00d5020e6d781fc80fb1a4c5104073826a16fc039864e80f3006400d847e80eb16ec20d405f9b4e26ec02f407392de09c200bcd23002e3492038c2371b4901be68d8d3280d737640fb40698f062ddc3c18c1b097e1b0c1328bf117f2175a030c30309ee064c0304067813210b2031c4d909aa266c3af899c80c31364001898480bb268414180e880ab1e4c0d181248087010c0c54029933a020c040895b0c6200a4018404f93420544033402993360cf41a984770f4a161a00ac3b5009d002e51a85688013265401480090db61b741f686cb032a197c36989a1001620dc1b2883110760da41ad834f053217b41a88215002a015424684530a8901560e5841e802b26543a1809f1332268414c869117ee00544d0848d08a626744a0895b01aa266c2a381b30dc60df41d881d900aa11e40ab401580ba268414c850502c624d422886fb13d22c2435e899d18020fbc29a801480bb06141cb83930d9209cc09e839908a605444ca89991342267410f8873133e11cc22f83b109a20254543805d012a06ac0b780810d7a018c54e807e80bb062c51a81a30d02223c22886fb0d7a0b34548807e805326842ff8009012d005e19980168013197c4d080a1013e1a5c22486d3133200a40d189a1106e0d941a782990bda1744103871d0442002428e40298da626644d08837107600a4030847106ca0da40c989f309f2017429640619062002c4d080290da6266441b883b133a11c41a9836908b601764cd804f083900a601486d3133226840058831107611c44918927123a1144027899f023e062c22f845304f500a636989991342002c1b2834f0bda26541a88a31040e06b428285e5049220c441d82990f120e4c54e845d123a0f240c5845f09a1002e1f281950cbe020c41b836510760da41ad834f053217b436586db0da60fb44cc89a1001600a44ca83510e86081c30081cb08be01a44ce86d313320654439805d083212345268345064a03e40d1824900c101a64cf84730762018c1488a9d0d221af404a81b7150e2a4c3eb406385420abc16d85a3016e097412d80050d221f5c04a81b680c318ec3d7405d933a1a12014c3bb095e002e4d0847100ba248c493891d07ca1b6c4d086d313321b2c0ca865f106e0d9441d836906b60d3c14c806114da013c0e580e9077e11cc266899b133a117c226800b00ba26841b4829900c2072c4ce85ed0d961b4c4cc804f1336248c493891d032a197c041883710760d6c1a782b900d22b8c031875f153e01aa005c02900de05243e880310a6228d4005855b0b62265410d80c1038101be491891d0da6266432f8837106220ec14c8079026e2a7c2f2889714c60b6c1c982e50d021a94390402988e613dc0318a9f07ee298c16882db01b200a407f842104560502030c06f039620dc02e8923133e) (ReplayFast.packedGroup 6 0x26840008151132e197c3a185eb03962674020803b00221b2c3698999000205444cb89a1032a197c10a803b05061d0c2f581cb133a11cc0038d8f001e06ac16f825b0d1e06d409e800a800f26842398ca90d961b4c4cc83d700022e845ed831b0e162fc40a88997171a086448389b117ae32f452282850b6a27fc173865f00762c844358b9d14260fec3dd804105060dfc04087430bd61e0c0e58d7b133a004c01081ab05be096c5c386990d1e06d422f813d04e6134451a8af7046619fc5b18b1106b6067469c8823000d004e6548cbd148a1b4c14286cb17b60c6c38585b513fe0b9c50983fb0f761b1400181888023267c38d801103561ee422f84d10316218c4b085bb015d00460a889970cbe267c0e5899d0d9608543698999032a003e507848d00c5001e687802880071fd465e82e71952265c3c18b8d13320f5c5f88bdb1836016c5c88b1110ba22bc41c87151796010c0084001953626840d686cb0da62f6c59089cf13da1c2c1eb8bf10e7e00643a088710b6a00040ba80010d960f5c5ed86d317e21cfc59089cf13da1c2c00c81c68003000c1288001000604940ca86cb13360204236899719f61b4c4ca8b210032266c0018d231a4a0cdc40a8b7f197a26842f580010d9602040928863087205ac0ca828d1af6076c3fa87b70fbe206c019896f1032204c20387b9170e1d0456983750e2a001c4cd86cb032a020423687b91342054c4b781db132a17ac43187f100021b7449882cf029a018c02b817a800f34e4414802b137613ec00280870de2363c43986e503f6055a001c019021a000c4d08bcb08ba265c4d089950bd62c44365865f001e0162001c2b1003a001c4ca80170d96005401286d31642268422e8b8d10e22f6c60d829d1af6265c144800117e2003c4cd8cfb00261ee44d0845d1af6265c0ca801f170e26ec00280870de2363c43980030529004e36583d717b632f413087b906ee2e1c0c4847f13760d54002815d010e017c0fa4007934229ac4f88d3908ba265c00989a108ba001c69c401d9342010c6bd8452803326845c6845c802f005c4ca89a1001e33ec68787c71a2e32f465482e716d6284c59086cb0da62fc41eb8bdb02a208c200bc9a11179005611e80139342051c0078234800f1b2c4ca89a118362e344cb8b210da62fc41eb8bdb001e33ec0038347132e001c3328995004a2684007899b08ea0a2400081951af62e1c4dd8005010e1bc46c78873004a0ddc3dc805f04861b2c10a8002800f26544d08997001e266c6bd80010db61b740ca800705762e1c4dd8005010e08e2003c6dd0c2e1b6c1a186cb132a00944d08997001e266c0408cfb038611d460d8b8d000217ac59086d317e206541eb8bdb0e86197c10a87610e322c4400181d3148226841448377032e1a64437844d06b611643f48b62800735ec00f81db170e1b944dd89610095000636586d317b62c844e789ed0e1626542f583d717e21cfc4d0801900360074179803b117a05f40018001041e306c48685b5000e343c4318a370fe232f40c3877500f2003c22980eb133633ec4ce8d7b0102005436589a1117a003c4cd8081132a00ec0018001041e1d1c0be801d0036065409086650bce081c38c801302ad00562f2897119520d5c22e82b7171a005c43889d9053a1c545098b6b1a2e2f2c0218a6b1a720d6c06f8760800f267c00e801b0032068c4ca89a10f72258443181cb0119000e4d0801d003600640d18119022e267c0c380eb14821ee44b089e7035a06e2000c007133e05f44d088bd003a006c00c89950bd61b4c0ca8187050611ec00780eb04f229044cd87b912c21fe43f884590732073c376826d03be000c281826704c6000411d832d089a0272001c00309fd001e00e801b00321b4c4d08129134222f4007899b06fe33ec6c789a108ea0bcc00e801b00321b2c3698bdb1642273c4f6870b132a17ac1eb8bf10e7e065465e81870506011c68780eb08fe29040b887b9171a1d0443885b50eea0ebc22c81d9002a0e241368d39099e073c0e58ca901120d5c1cc8d7b1836291422f8249056e1fe4411829d123e244c509800716d60bb402a8048802b06543698019003600740c380eb075e1b2c1eb8bdb17e21cfc59089cf13da1c2c23a804702e22e343a085b50eea0a0c23f8d0f05ca266c67d8d8f007600540ca86d3075e265403983990ff2247c48980cf008e22f4172837f0076068c0328181116e0e1c26784530112117c1248031178500560e783f11b3e019c032818102f222dc47d83871a72133c22983571af60052024cd1710520122033c1df019a055a014c0030051018e0018aa480c3000c3df405f80061a1202ec00302e5015e0018934809f000c37c404994d6012200ac9d90029012e0028d8f012101265ca890901320012021c943155a026c002403990de168a015cd7b10521c54012cd8d133e26746bd842f004900a66548b911152345c03788290de2017c0368a00802b208c00a402591ca009200ac8e5002900960488004802b025c002c005000601aa002cbcf050e000e4d08a9b000a0ddc3dc8003133e258422e8997035a21cc3c68015001e197c08f899510c61d0c38d804b0071005622e89970cbe00144cd89950d96136417f82eb0326049c002899b05fe0bac12489950102136419486dd0f7211744cb8003133e06b4439878d0012)) (q (ReplayFast.packedGroup 5 0x72c4ce85eb042a000c1f689a70aea23f43e2887b0eba25c4426800500061b7436d8a0d00061b7436d83ed1506268423986dd0db6000c1f681cb133a00040a88997134e21ec2ba885b10c6268414985eb0f8a266c53c897101d61d743d4865f042a1b4c4cc819500a21d0c437899d132e23f432f84c9027a1fdc51a805d00ed00164cf861b000a266c029805d00ae0132002c1cb133a013c016400383962674001899b00022e8436982850d962f6c18d870b13320f5c5f88151132e2e3410c890713622f5c2da8ca913fe33e41288d0f11f635ec1ab83410e2a02944cd82511a1e33e450f8d171796010c0134003800a000c36989990d96076c0408151132e197c10a81950126022c24681a90e8617ac36e81cb133a1ee4431803d0d9602040ca8151132e197c10a8003011612340e5899d00c6267c43187b9000a1b4c4cc81db14ba1b8c3a185eb0dba268427d815b0c2e15fc3f4844c800b1b2c5ed86d317e205444cb8001171a086448389b113320f5c001801b03b6020432f82150d7a0654049808b091a2c844358b9d1396023c0e5899d003e2e1c0d4837f19522e84142831b0e162f5c2da80050d961b4c4cc8151132e000c00d81db0102197c10a81950126022c24689cb011e007c1cc8007039205444cb865f039626740408215005e00d436989991342018c02240078da606540e5899d03aa25bc431806101e100160e8896f000e343c3dc806300c2238c17382c9000a00fa003c6cb000205444cb865f042a1d0c2f586db0dba06540e5899d133e21cc38d86e5023e00da002c5e5031a363c36586d313320f5c0008ba117b60c6c3858bf102a2265c5c68219120e26c45eb89fd0db61b740ca81cb1af6268418e8cbd1502284c12e87bb04fe05fc38a88e5000a021c37888291a720024180400393420a0c1bf80070f0a00043658151132e197c10a802f01960a6c35f80810016267c00185eb001d000e6c786c505ce065436989990dc62e841428bdb06361c2c1eb8bf1171a086448389b117ae16d465487430bd61e0c0e58d7b133a2c8405189fd002232a417386cb0da626641eb800117422f6c18d870b17e205444cb8b8d0432241c4d88bd70f062684141837f000e1e143628b2101460a142da82c913fa072c6bd899d197a284c3dd800280231284166824b197a055c01c8a131a1e0b241c487bb04fe34e438a805b0051003e03a860d016d002e4d0828306fe001c3c286cb000205444cb865f042a1d0c2f586d3133206540e5899d0c361c6c00580890492117c0078939127a2cec3b6863b11aa09f403a400f8396018c4ce400b80fe062450780f9034e123422f80da800f) (ReplayFast.packedGroup 0 0x64ca8151132e197c36d86dd032a))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 17, ReplayFast.get4 done.1 6, ReplayFast.get4 done.1 0] = [0x4080400088040000804800010000000000000000040a0000420000060000000, 0x4080400088040000808800010000000000010000040a0000420000060000000, 0x4080400088040000808800010000000000020000040a0000420000060000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x4080400088040000804800010000000000000000040a0000420000060000000, 0x4080400088040000808800010000000000010000040a0000420000060000000, 0x4080400088040000808800010000000000020000040a0000420000060000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 6 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact hg 17
  · exact hg 6
  · exact hg 0
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveNode0 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4080400088040000804800010000000000000000040a0000420000060000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x4080400088040000804800010000000000000000040a0000420000060000000 (by simp)
  refine peel_all [29, 30, 53, 58, 77, 79, 86, 156, 175, 178, 187, 206, 215, 219, 234, 243, 250] 0x4080400088040000804800010000000000000000040a0000420000060000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j16.mp hpred)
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
    exact (j8.mp hpred)

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveNode1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 53 ∧ (z i).1 = (z 0).1) ↔ False) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4080400088040000808800010000000000010000040a0000420000060000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x4080400088040000808800010000000000010000040a0000420000060000000 (by simp)
  refine peel_all [29, 30, 53, 58, 77, 79, 86, 108, 156, 175, 179, 187, 206, 215, 219, 234, 243, 250] 0x4080400088040000808800010000000000010000040a0000420000060000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 54 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 53) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 53 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j17.mp hpred)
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
  · change Q7.OrbitH7.ext p d 89 ≠ false
    have hv : Q7.OrbitH7.ext p d 89 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
    exact (j8.mp hpred)

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveNode2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 53 ∧ (z i).1 = (z 0).1) ↔ True) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4080400088040000808800010000000000020000040a0000420000060000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x4080400088040000808800010000000000020000040a0000420000060000000 (by simp)
  refine peel_all [29, 30, 53, 58, 77, 79, 86, 109, 156, 175, 179, 187, 206, 215, 219, 234, 243, 250] 0x4080400088040000808800010000000000020000040a0000420000060000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 54 ≠ false
    have hv : Q7.OrbitH7.ext p d 54 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 53) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 89 ≠ false
    have hv : Q7.OrbitH7.ext p d 89 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
    exact (j8.mp hpred)

private theorem collectiveNode3 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) ↔ True) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 53 ∧ (z i).1 = (z 0).1
  · exact collectiveNode2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 (by simp only [e0, iff_true, iff_false])
  · exact collectiveNode1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 (by simp only [e0, iff_true, iff_false])

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1
  · exact collectiveNode3 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 (by simp only [e0, iff_true, iff_false])
  · exact collectiveNode0 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 (by simp only [e0, iff_true, iff_false])
