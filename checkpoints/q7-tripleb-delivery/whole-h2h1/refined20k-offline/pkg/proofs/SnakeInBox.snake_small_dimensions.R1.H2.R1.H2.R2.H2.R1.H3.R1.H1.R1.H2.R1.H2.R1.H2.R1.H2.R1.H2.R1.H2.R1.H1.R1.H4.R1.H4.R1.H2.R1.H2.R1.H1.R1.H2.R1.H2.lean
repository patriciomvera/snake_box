import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b633c6588b)) (.fork (leaf 0x102159) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ba2844e895) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13683c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee39c6b8c7)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1d61b43582b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xde13c1780f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d638c658ab)) (.fork (leaf 0x19623c45883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xc9d8c240)) (leaf 0x17a2d44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x10a163) (leaf 0x12c828))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ee3bc73867)) (.fork (leaf 0xf61cc3583b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xb9d6c236)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1bc2782f) (leaf 0x133836))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xba15426845)) (.fork (leaf 0x1da2b44682d) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1161ef)) (.fork (leaf 0x1a62cc49883) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x2a43483905a0ac14c21012) (leaf 0xd95ab248)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(bitC h 43 0 0 (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 41 [43, 45, 33, 57, 9, 105] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b6354698c3)) (.fork (leaf 0x10915f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xb1d5c2b6)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be3746d8cb)) (.fork (leaf 0xfa1b42682d) (leaf 0x105e04262))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xee19c1b827)) (.fork (leaf 0x1d22c454889) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xd1d9c244)) (leaf 0x2023045f8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1be3646b8c7)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x640a813024043084)) (.fork (leaf 0x1c22844e821) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e23a4738c9)) (.fork (leaf 0x2022043e879) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc2d7e23c)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1e61dc39863) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ba3544e895)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16e27c4b893) (leaf 0x143856))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xdfdb836e)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 9 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 5 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 13 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1de33c6384f)) (.fork (leaf 0xfa1742a81d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfa1d42a835) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1be36c6b8d3)) (leaf 0x17e2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1d61ec3584b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1111a7) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19a2744680d) (leaf 0x13666527e))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xcdd94242)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ce19c31827) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x6a054)) (.fork (leaf 0x1c22844f891) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1021fc3d877) (leaf 0x13b846))) (.fork (.fork (leaf 0xb212422809) (leaf 0x11d88a)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf61d439853) (leaf 0x10de14426))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xf61cc35863)) (.fork (leaf 0x1822c4568a9) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1aa2744c895) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xdcdb224a)) (leaf 0x1ce35c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b635c69853)) (.fork (leaf 0xd619c31843) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x2023fc778bf)) (.fork (leaf 0x17e27c4781f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1021e42c839) (leaf 0x139842))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xb5d64234)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xde1ac3382f) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1d62ec558a3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16224447889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xd5da4246)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1d21c434867) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1322240c809)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1111e9)) (.fork (leaf 0x13224444809) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xda14426845) (leaf 0xc658523e)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1d639c728e3)) (.fork (leaf 0x1e61cc31833) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b22644b889) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xe2dbe24e)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d636c6584b)) (.fork (leaf 0xc21742681d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1d639c718a3)) (.fork (leaf 0xfa1d439835) (leaf 0x11762744c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1de3ac678cb)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d61bc3582b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xea1541a815)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x15a2744688b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xde14427847) (leaf 0xcbd9031e)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1b235462855)) (.fork (leaf 0xee19c31847) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x4f01e)) (.fork (leaf 0x1822844f89d) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x10817b) (leaf 0x125e44274))) (.fork (.fork (leaf 0xa212423809) (leaf 0xbcd722e2)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021c437851) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16a2744a893) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xdbdb024a)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e635469893)) (.fork (leaf 0x1021842f821) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023f47a8dd)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1021e43b869) (leaf 0x11e635270))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x11a804)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xe21bc3584f) (leaf 0x107607262))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xde1ac1782b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1da394668ad)) (.fork (leaf 0x11318f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x123896)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee3646b897)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x12620c09803)) (.fork (leaf 0x1662ac51883) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23a472869)) (.fork (leaf 0x18622c41803) (leaf 0x12d653278))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc4581300)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x116a2b)) (.fork (leaf 0xf61cc29833) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1da394568a5)) (.fork (leaf 0x16e2d459893) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ae27c4b817) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe0dba372)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 13 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfe17c2781f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1da3a4728a5)) (.fork (leaf 0xfe1dc39837) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3cc728e3)) (leaf 0x1ee2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1b235c4c859)) (.fork (leaf 0xfa1b43584d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x7a0d416825)) (.fork (leaf 0x1d22a453889) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19e27c4888f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x122814)) (leaf 0x10d1bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xee19c23827) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x79072)) (.fork (leaf 0x1822844e891) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021fc3b83f) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd216424809) (leaf 0xc0d7a2f2)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1be36c6b89f)) (.fork (leaf 0xf61dc39863) (leaf 0x1348b8))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822c456831) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ae2644b893) (leaf 0x14267d284))) (.fork (.fork (leaf 0xb215422815) (leaf 0xdedb624c)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 9 0 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e636c698c3)) (.fork (leaf 0x1c61cc33863) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x2023e470881)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee3a473867)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12263d272))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb7d68236)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfe1bc3384f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1722d41c835)) (.fork (leaf 0x15a2ac5288d) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x16228448889) (leaf 0x141852))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x124898)) (leaf 0x3883906a0cc19031442044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1d21a433829) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1da3ac6586b)) (.fork (leaf 0x19226444809) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xc7d8830e)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1762dc598a3) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1722844c889) (leaf 0x1448d8))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xe3dc037e)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 14 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d636c658c3)) (.fork (leaf 0xc21742a84d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1422744681d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1e63ac738e3)) (.fork (leaf 0xf21d439835) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1da3ac668cb)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1d61ec3786b) (leaf 0x130830))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xba1540e815)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1d638c5586b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xcad8e240)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1ba3646a855)) (.fork (leaf 0x1ce1a433827) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x7)) (.fork (leaf 0x14227c4e899) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1de39c63867)) (.fork (leaf 0x102a03) (leaf 0x125643274))) (.fork (.fork (leaf 0x109147) (leaf 0xbbd702de)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fa3746d89d)) (.fork (leaf 0x108a0f) (leaf 0x10c611266))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xa213c2684b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x2023c4778b1)) (.fork (leaf 0x13a2644a893) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x12589a)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b635469893)) (.fork (leaf 0x1021842f85d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x10ea1b)) (.fork (leaf 0x1be2844f88f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x106a0b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xb2d5e2ba)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0x106605262))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x10d18f) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xd2d9e33a)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be3646b897)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16629451883) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e23a472869)) (.fork (leaf 0x12622c41803) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc357f2fc)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf61cc31853) (leaf 0x11161b268))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1be35c4f897)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x144681286))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe05b9370)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 0 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 9 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1de33c4784f)) (.fork (leaf 0xfa1742681d) (leaf 0x129822))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e63ac71863)) (.fork (leaf 0xf21dc39837) (leaf 0x13783e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1d239c728e3)) (leaf 0x17e2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1f23646b899)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1422741081d)) (.fork (leaf 0x1622a453889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x10f18d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xced96242)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ce1dc37867) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x72064)) (.fork (leaf 0x1c22844e899) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021fc3d83f) (leaf 0x128649276))) (.fork (.fork (leaf 0xb214424809) (leaf 0xbfd782ee)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xea1cc31853) (leaf 0x10e615428))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023e440879)) (.fork (leaf 0x1622b454831) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1aa2744a815) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xdd5b324a)) (leaf 0x10d1c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 12 7 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e635c69893)) (.fork (leaf 0xe619c31843) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1de3a4738a7)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x107145) (leaf 0xb6d66234)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c23746d8cd)) (.fork (leaf 0xde1ac2782f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622b4558a5) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1de3ac7386f)) (.fork (leaf 0x14224446889) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xd65a5348)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1d21e434867) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x19222424809)) (.fork (leaf 0x16a2b4528a3) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1de3b47586b)) (.fork (leaf 0x19224444809) (leaf 0x13065927a))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xc758723e)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ce394718c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11462126a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1e62d4598a3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3e83f07c0f51e43505a074)) (.fork (leaf 0x1722644a889) (leaf 0x146685508))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xe35bf24e)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 1 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 122 [121, 124, 126, 106, 90, 58] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 14 5 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x19e32c6384f)) (.fork (leaf 0xba1542681d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x13a2544681d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ea1d439835) (leaf 0x11862926c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ba36c6a8d3)) (leaf 0x1722dc59897)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c23646b899)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x19a2b44e88d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x121892)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ba35462855)) (.fork (leaf 0xce18c23827) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x5702e)) (.fork (leaf 0x14227c4e821) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1021f43d83d) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd212423809) (leaf 0xbdd742e6)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ba3544e85d)) (.fork (leaf 0xf61dc3a873) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x20238440861)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xdc5b124a)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1021e43b839) (leaf 0x11f637270))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb4d62234)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xe21bc2782f) (leaf 0x1328b4))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1622b41882d)) (.fork (leaf 0x1d62ec568ab) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x12223c46889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd4da2246)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ae34c63897)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x18620c21803)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1d239454869)) (.fork (leaf 0x18624c41803) (leaf 0x13d84a))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x11f80e)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2023846c8a1)) (.fork (leaf 0x1e61ec39833) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1762d4598a3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x13225c4a889) (leaf 0x145683504))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12789e)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 1 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x2bc3783f0600be1682b01e) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1ee1dc39837) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xb0d5a2b2)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x10e1d9)) (.fork (leaf 0x1da1b43584d) (leaf 0x1318b2))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d22a452889) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xd0d9a244)) (leaf 0x1141bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1b235c698c7)) (.fork (leaf 0x1ce1dc33827) (leaf 0x12e82c))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x610a212422843084)) (.fork (leaf 0x14227448821) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d239c728a9)) (.fork (leaf 0x2022043f879) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x11e80c)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1be36c6789f)) (.fork (leaf 0x1e61ec3b873) (leaf 0x110619268))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1622b448831) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xdf5b736c)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 47 [48, 45, 43, 63, 15, 111] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 0 2 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 9 3 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1aa34c62855)) (.fork (leaf 0xe61ac31823) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x2023c460881)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d239c63867)) (.fork (leaf 0xfe1ec3983b) (leaf 0x12363f272))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xb8d6a236)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1de1bc3384f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x17a2b45582d) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1121ef)) (.fork (leaf 0x16625449883) (leaf 0x13d673282))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd85a9248)) (leaf 0x10e1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1d61b435863) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1de3ac6586b)) (.fork (leaf 0x11e23445883) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x120810)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d6394718a3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11562326a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1be35c678c7)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1b22e44c889) (leaf 0x148689510))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xe45c1380)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 11 4 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 14 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d633c6588b)) (.fork (leaf 0x109159) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1e6394718a3)) (.fork (leaf 0xf21d439855) (leaf 0x1368bc))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ba36c668cb)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1d61bc35863) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ca2b452825) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1d638c6586b)) (.fork (leaf 0x1962ac45883) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xca58d240)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1ba3646a895)) (.fork (leaf 0xee1a433827) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x85)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1de39c638a7)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x124e42274))) (.fork (.fork (leaf 0x105147) (leaf 0xba56d236)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1de1bc2782f) (leaf 0x1338b6))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xde19c27847)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x2023c4778e9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13e675282))) (.fork (.fork (leaf 0x10c153) (leaf 0xd9dac248)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(bitC h 43 0 4 (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 5 (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x10aa13) (leaf 0x12a824))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17e2844f88f) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x104177) (leaf 0x138840))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xb255d2b8)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1da1b42682d) (leaf 0x105e04406))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x620bc1682b)) (.fork (leaf 0x1d22e454889) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x140850))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xd259d338)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14e29451883) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23a4738c9)) (.fork (leaf 0x2022043c861) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd613425843) (leaf 0xc357f23c)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1be35c6789f)) (.fork (leaf 0x1e61dc39853) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x10e1b1) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe05b924c)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 9 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 13 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x19e31c4784f)) (.fork (leaf 0x1ba1742a81d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ba2744681d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf21dc39867) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b235c64859)) (.fork (leaf 0x1d61ec3582b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x15229c52889) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xce595242)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xee1bc33827) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x6b056)) (.fork (leaf 0x1822844e899) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd212422809) (leaf 0xbf57723a)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1e61ec3a873) (leaf 0x10e615266))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2023c440871)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xdcdb2362)) (leaf 0x38c398670c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 12 6 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e635c698c3)) (.fork (leaf 0xd619c31823) (leaf 0x12b826))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1be27c4781f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1de3a4738c7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1398c2))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xb6565234)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d62ec5588b) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1a224447889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd5da4346)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xf21a433849) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x15222414809)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1de3b4758cb)) (.fork (leaf 0x15224444809) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xc6d8623e)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e61cc29833) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1762d459833) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1422644a889) (leaf 0x146685286))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xe2dbe37a)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(inc h 1 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba3346288d)) (.fork (leaf 0xfa1742a84d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ba2744a88d) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1d639c71863)) (.fork (leaf 0xea1cc2a835) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1b235c6a8d3)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1d61ec35863) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x15a2744888d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x121812)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ea3646a895)) (.fork (leaf 0x1ce1dc33863) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x5602c)) (.fork (leaf 0x1c22844f89d) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1021f43d86d) (leaf 0x126645274))) (.fork (.fork (leaf 0xb212423809) (leaf 0xbd5732e4)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ee3d479873)) (.fork (leaf 0x1aa2744a893) (leaf 0x142854))) (.fork (.fork (leaf 0xb215429815) (leaf 0xdbdb035e)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021842c821) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1be27c4b88f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1021e43b859) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb4561234)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xe21bc3384f) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1762b45588b) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1da3945686d)) (.fork (leaf 0x11518f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe214427849) (leaf 0xd45a1246)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1be35c698c7)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x14620c11803)) (.fork (leaf 0x1c62cc51883) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d239464869)) (.fork (leaf 0x14624c41803) (leaf 0x12de54278))) (.fork (.fork (leaf 0xda13425845) (leaf 0xc4d82302)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023846e8d9)) (.fork (leaf 0x1e61ec39853) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x145683286))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12781e)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ae354698c3)) (.fork (leaf 0x1be17c2781f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x112a23)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xee1cc33837) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1de3ac738e3)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0xda1ac2682d) (leaf 0x131832))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x15a29416825)) (.fork (leaf 0x1622a452889) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19e27c4788b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x122894)) (leaf 0x1101bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ce1dc33847) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x2102202402803004)) (.fork (leaf 0x1c22844e891) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d239c728c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xc157b2f4)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1be36c6b85f)) (.fork (leaf 0xf61dc39853) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1e22c456891) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16e27c4c897) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xdf5b724c)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 9 1 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 13 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e636c69893)) (.fork (leaf 0xe61ac31843) (leaf 0xf15db256))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x2023c470881)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1d239c638a7)) (.fork (leaf 0xfe1ec3986b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb8569236)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xde19c2782f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1722dc1c837)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x10d1ef)) (.fork (leaf 0x1a228448889) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xd7da8248)) (leaf 0x388350660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1d61bc3686b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xda1341680d)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1922a444809) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xc8589310)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1d6394718c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x114e22442))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1762dc59893) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1b22844c889) (leaf 0x148689288))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xe45c124e)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 11 3 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 14 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d636c6588b)) (.fork (leaf 0xc21742a81d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1d639c718c3)) (.fork (leaf 0xfa1d439855) (leaf 0x11762726c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1be36c678cb)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x13a2540e815)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d632c5586b)) (.fork (leaf 0x15a2444688b) (leaf 0x13466127c))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xcb58f240)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b235462895)) (.fork (leaf 0x1ce1bc33863) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x87)) (.fork (leaf 0x14227c4e891) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ce31c53867)) (.fork (leaf 0x104a07) (leaf 0x125643484))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xbc5712e0)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021c43786d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x2023c4748b1)) (.fork (leaf 0x16a2644a893) (leaf 0x13f677282))) (.fork (.fork (leaf 0xb215429845) (leaf 0xdb5af24a)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1b635469853)) (.fork (leaf 0x1021842f859) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x110a1f)) (.fork (leaf 0x17e2844f81f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x10a177) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb355f2bc)) (leaf 0x1ee2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x10716d) (leaf 0x106e06262))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1762b4558a3) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x11018f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x123816)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b235c63897)) (.fork (leaf 0x398370680ce18823026) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x11620c05803)) (.fork (leaf 0x15629c51883) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14622c41803) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc3d802fe)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1e61ec39863) (leaf 0x11161b434))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x16e2d4598a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe0dba24c)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 0 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 13 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xc217c2781f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da3a4728c5)) (.fork (leaf 0xfe1dc39867) (leaf 0x1378be))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1da3ac728e3)) (leaf 0x1722dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1f23646b859)) (.fork (leaf 0xe21b43584d) (leaf 0x103e00260))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x14227c1081f)) (.fork (leaf 0x1722a453889) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13e2444788b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xcf597242)) (leaf 0x37c3f8600bf16c2b84f03e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ce1bc33847) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x73066)) (.fork (leaf 0x1422744c821) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021fc3b85f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd214424809) (leaf 0xc05792f0)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1e61d439863) (leaf 0x134838))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x2023f44087d)) (.fork (leaf 0x1822c456891) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e2644b893) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x12681c)) (leaf 0x1101c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 8 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 13 0 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e635c69853)) (.fork (leaf 0xe619c31823) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x2023f470881)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de3a473867)) (.fork (leaf 0xfa1ec3983b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x11b806)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c23746d89d)) (.fork (leaf 0x1de1bc3584f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xf61cc1d833)) (.fork (leaf 0x17a2b4558a5) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x16224446889) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x124818)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1d21a433849) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xba1340e80d)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1da3ac658ab)) (.fork (leaf 0x15226444809) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xc758730c)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ce394718a3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x114621440))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1e62d459893) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x10f1f5)) (.fork (leaf 0x1b22644a889) (leaf 0x144858))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe35bf37c)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 14 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be33c6384f)) (.fork (leaf 0x1ba1742a84d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ba2f44e895) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1e639c718a3)) (.fork (leaf 0xf21d42a835) (leaf 0x118629450))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ea3cc6a8d3)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c23646b859)) (.fork (leaf 0x1d61ac3182b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x4207c0e81b)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15a2744680d) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xcd593242)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ea3746a855)) (.fork (leaf 0x1ce19c31847) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x5b036)) (.fork (leaf 0x1822844f891) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x11d80a)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xee1d439863) (leaf 0x10de14266))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xee1cc33863)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16a2744c895) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xba15429815) (leaf 0xdc5b1360)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b635c69893)) (.fork (leaf 0xe61ac33863) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021e434839) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xb5563234)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xde1ac3384f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x720dc1a833)) (.fork (leaf 0x1d62b45588b) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1e23bc758cf)) (.fork (leaf 0x14224447889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xd55a3246)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1be35c63897)) (.fork (leaf 0xe21a433849) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x12222408809)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x18628c41803) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x11f88e)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1e61cc31853) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1762d459893) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1422644b889) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe25bd24e)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ae35469893)) (.fork (leaf 0x10615f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x2023e47a8e9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xb155b2b4)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1101d9)) (.fork (leaf 0xe21b42682d) (leaf 0x105603262))) (.fork (.fork (leaf 0x104139) (leaf 0xde19c17827)) (.fork (leaf 0x1722c454889) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xd159b244)) (leaf 0x2023045f8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1ce19c23827) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x2402803004003004)) (.fork (leaf 0x1822844e821) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1d239c72869)) (.fork (leaf 0x2022043f861) (leaf 0x13c848))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x11e88c)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xee1cc31853) (leaf 0x110619430))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e22c456831) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xdfdb824c)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(bitC h 46 0 2 (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(prev h 0 3 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 9 4 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ea35469855)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x20238460881)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13a844))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xb956b236)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1de1bc3382f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x20230440841)) (.fork (leaf 0x15a2ac4682d) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x114a27)) (.fork (leaf 0x16625c49883) (leaf 0x13de74282))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd8daa248)) (leaf 0x10f1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d61ec3686b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de3ac5586b)) (.fork (leaf 0x15623c45883) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x120890)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1d639471863)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x115623444))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1de39c678c7)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x128820)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 11 5 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfa60b5846087cf293c0af827887cb1b4436b83ae87c70b5410c82c687c308fc33a86a90cd90f6610682ca87af0b2c55b82c4879321ec5808878878f079452643c5921a243c11943c38a3613d21e0c8cf11ae29921dcc51d1432293a1d7c883075d0ede45d88b314c90ec61ba8857075f221c11b43ab949e146c1c8c0a104dd0e3e08f812104690e365028a52870b206c40f823286ef293c13c8aa104e90dd642981d310ad0dce1df83bd04610c1e40c830686e3106c1b7c81911550d961d083a704690d8e7758efa85e70bcc69e435985e634ea1abc2f31a710d561798d3686a70bcc69a426d84da31321a8c26d18950d3e1368c48869b09b4623434b84da31120b7c16f187d0d260b78c3c868f05bc61d434582de30e21a1c16f186d0a9e1538c2086830a9c60f4335854e3072199c2a718350cc61538c18864b002c60842b7856e2f02191c2b7177d0c8615b8bbc863f0adc5dd429b85362e82155c2ab17210c761558b8e855b0ab45c14289855a2e02138cb7304e20a245b2431b84e22d8218cca470b450c5e52385a0862b291c2cf43139486164a0a9ca4102a50c463db8a54861f229c58388aa861b1f3c4a44309905a0c1e46a88a4860308ec2e688250b850bfe6a88d5305f71f4452942f39a62000469942e583c2293216fc05b14990b664888913046507160e286cc80570dec015838285a3292c3658adb0d910abe5cc8b9b0ba90a9e60a823f182d05be6198c3502db29340b6816f149e1a3452b42a198462a6c612428b989e3144143c1a3149909b66208243188509766008bff152a2f5a005cbc500160acc15b8bfb04ba2ec45e08bd100160adc14d8bfb04ba2ff45f18be517ae2f345df82d1175d09765f68ba7151a2ea2005c2d905be0adc5e182b3176a0abc5d282ab172e0a9c136828705160a8412e800b1df23bdc593400b80162cd212ec25d16850a861508b4c85170a2c5ad4287850e2daa136c26d16f50a9e1538b8885bf2f145ea42d9856e0acc14d8be717d22f5c5e28bd117822ecc168cba117322a1c5cd427184e22d3c11c8b5084e309c45a942b7976e09045dc42b385360abc5d1429b85660adc14d828904e22dd45bb8b6f16c62d945af8b53023a2d4215bc2ad17090ace1558b92855f0abc15682a7170d0abe1558b94855b2df40018b7e85572e2c11d8b8c854f09b414d8b7884db0a1c1368b68850f0a2c1438b5885170a841458b4a85430a841538ef71dea2c92153c00b16650a8612e8b40853709b41448b6684db0a1c1368b56850f0a2c1438b4885170a2c14d8ef51de62c8a14dc00b16610a2e12e8b3e851309b41388b5484db0a1c1368b46850f0a1c1448ef31de22c82144c00b165d0a1e12e8b3c84e309b45a28271050e3bbc7768b1c850f002c595427184ba2ce2136c26d04e23bc47778b1e84e3002c596426d967609765228b3680172904594400980122b64005425780122b5c005425580122b54005425380122b4c005425180122b34005400780122afc0054005800a29d40034243800a29cc0034241800a29c40034003800a29bc0034001800229b4001423f800229ac001423b800229a400142398002299c0014237948e290c5304235948a290452f42339486291c52e42319482291452d42299466002a111ca3100150886516800a83ff287c00541fb938e002a0fcc9c50015077e4e1800a83bb23b400541db8fd2001a0ecc7e5000d074e3f1800683971f7c00341c98fba001a0dfc7d9000d06e63d1800a836f1e8400541b38f3e002a0d8c6a3000d06be350800683531a7400341a78d36001a0ccc699000d064e34b800683071a5400341818cd6000a0bfc669000505f6332800282f7198c00141798bfa001a0bbc5fb000d05d62fb800682e717d400341718be2001a0adc5ef000d05662f6800682af170400141498b7e000a0a2c5bd0005050e2dc8006828316dc003413f8b6a001a09ec5b1000d04ee2d78006827316b400341378b06000a099c581000504c62bf8002823b15f4001410f800e15ec002410d800e15e4002410b800e15dc0024109800e15d40024107800e15cc0024105800e15c40024103800615bc0004101800615b400040fb800615ac00040f9800615a400040f78006159c00040f38006159400040f18012158c00540ef8012158400540e38012157400540df8ab2002206ec5510011035e2a5800881ab14b400440c388520022060c359000902fe1ab8004817b0d4c00240bb869e001205cc34d000902de1a58004816b0d2400240b3868e0012058c323000102be1908000815b0c7c00040ab863a0002054c31b0001029e18c8000814b0c5c000409d861e002204cc183000902460c08004810705fc002407f82f6001203ec179000901ee0ba800480f305cc002407782e2001203ac145000101c60a1800080df0504000406d827e0002035c0c3000901a605f800480cf02f4002406581760012031c0b90009018605a800480bf02cc002405981620012025c07b000101160388004808701bc002403180da0012015c06b000900a60338004804f0194002402580c60012011c029000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x198e00087a88cc3249c52a465f9296295a32bc95314ad19564a68a568ca709545114651800a1faa327c94914ad153e4a88a5684af095c2a745ff848217fa323c87b14a5190e43a8a528c8321f4529432780020c9a31fc23f028d18f611d80808c7708e401641e783ce29321adc00506b5118e2318a5688d711ac52b446988d2295a233c46714ad0616121818483c7078c52641d783ae292a0e8c1d1149501ce0018072839b073452541d583aa292a31cc23f0cd909ce1398a4e84eb09d4527427784ee293a31bc92914a918d64958a548c671b2452546318d96292a315c6c51495189e4968a548c4b095c515462390f2294a307c87314a5181e4eb8a588013002451a460593a22962301c92314a9170e4ec8a588ab7275452c44f793a62962239c4f714b10f261e48a5288df08ec2e143358012156a190c46f08e6298a156c3350642302412e8bff1802302c3268bed17e22f6c5e282ac86430c843018321178a0ab45ee8bc7063e167c157831d051216cc18d8b5d14f22d7a301cbd717b62f1415641cf839e292a1b4c8bd061d0d9e1b38369046118063b585d30c3517f636e83ae8bf729340ce816505c9103e526815f03de07aa014c0450052103a021c043046916ce2d98b708a1b143475f45f98a1a3af2190c32117ed0abe1578b9c8b3f167c5d545f7935a264225ece991d3617dc25e8a568bef3a644da8e9a8beb368c1d48da48be7335c3a08cd88be337dc4448df88bdf335c3a18cd88bdb0dec05d837c8bd7001411a45e99a2e0c0c68a45db99ca339c66b8cd919962aec66145d78e56293a2e3c16b08d117061c18a7706fd01be037806d05c916fe4d0859883d307a452645bd8606293425d805b05c916ee0b38a4c8b730edc45545b7910a220453243c3878629622dac19705a60b222c2c4b5031a1252232c6a90d5e08ca117c22f045a08c21fdc19705850ece0a88538864b292c0a882e7039d0ace35886b304650a9e2328a56854308e42c2415182a20fec525429b904a2084119426d9b460ecc6d2416f91522c34452400b854216d4136816f055630c4153800b178a0a6c5e6832504ba2f7a005c32504ba0acc5f18bf90016304a2dac28b18b50a866378c6d0b6a31741508c5e8b6b0aac616834906a20d061458c5885570d042da832117f20aac1598be48b6b303c1908bf517da30346008a9717fd0c861558be1178a0ab61388bc8855709c414d8bce84e30c842da85b705560ab42d982708b6f0abc5cf45b58b3e2eb22d9ca4d16de01745b645b19a46001c69245af9abe00146b045ad9ada20246b7451d9c52147471345a58b4a295474789ab1d2116965258e8f09463a42286ca551d76143475c43239db6095c76e42b79dc6002477242b385362f4c15b859f05662ec214dc3230b4a0abc14d45a58b3e2eba17fcd531aa20bfc19f8a5684df09bc52745a3949a07cc02683c68b432964212840113a1167e5d380a3175107965ff8c010cba195c11b41e1949a078403c81e48b3b29644118572837f29540e581bf124516664c88b091315165e2e7870a8b2716242c2458d82da028c394826e877729544948afb12550ed61dd83b50469161e52781630aa5160e52c89d1161e275a13cc279149d160602c8061049115fe2868a5489f713ec52c457d86ca08d402783fe8af72964502890513a115e647d88fd046515de3638a4a8a1b27942868a588aeb191c11b4211841e0844118457393c223cc4ec4571951209322b7ca4b029e07bc0ea456d84fe053c127456b871e08d401c80ea8ad3084404045678ffa200c1194565819a033c1184563887a10ec118456187360e7c53f455f8f6a22e441189e110a5157642b8afb10b115661b2837c8aaf0b0c1668abd0ec115564928a548823294c43e841110e5154e13f82768aa309bc13a807b0a9b0a0411a454b8cb2196c532454992ba25644ab895b046e194c32a8a648a8b39bc4af8e708a870d941ce453f931223fc52a453984922a0c126453385fa14c60c483d68a5f046c11b8005071d14b632f866114c914ae2e586168a531b6436f8a648a4f293424784b5087e0e540f080b500f208d2200c83b080114965028a0914ae0fac527451d91b6294a287c82d14a5140e54e81e689e321dc52944ef9212241c11944e999163282270ccd7050a336226fc41714c5134643e8ae710f5133652681eb153e0f1a265c2fd0235132635384c78cee19b2129cea304a63a92208c1710821104e3b782f5082510763b7841c898b294c46c83c8896f2a2c08a44ab9b8e3772128ce3304a238d2240cec50901129e4788a54894b0bf408a4497959613f2249c735149d123e25a8398885710ac767448188563b3223fc95912ae299222dc94f14ad0b161628ab10581115652586c7034e1b12227c6ad1321113633e8236888312d41cd443f949a12d41e3442d912a2992215cec904aa3b2a214c7050e0608ca213c179046d109638086ff0465108e35689908843295c4828949140a294a0f5c1eb1499107e46e88a8883b1e1410c82c285f70bec52b44138f0a0f620bbc177046d10460ed8236881f05ac25881ec880f20ec38085c2880720b446a88ae880320e411943ff873a2b0c1cc43fd84aa14ca1fdc68314a9028e0518a4f0bd6294a1fbc2fd05950fce27c8a5887e30d841ae823087d729340b584b105c9072643981c910f1) (ReplayFast.packedGroup 6 0x19be6568cb48baf1194337417999ae1d1c66c417382f205cc42b41938cd2064c2eb417590b605d44294215842a085c11847ef940a147c52b41718c8205c4307466f8cde18e23f4c7390fd11fb605187eb85fa04423f4c73f14c91f9e6ec87e59bde380a3f1cd3f0622350219ec33d064d050631581410c611f864cd89a314c91f7e232898a8fbb399c73c47db8e66156421586bb068212041a847d9864208d2299c2db0a651cf639e82368faf32d466547d58b9a11ba3e9c1db0c8d1f462e4846e8f9715540d486268f930b0455282c68f87296410c87c18a1611ca3dfc7b513e6214a3dec5e308dd1eee2e9877b0c2d1ee632285cf0c351ede45b88c508fd1ebe1398a9d04e91eae4db80088f5301c412347a78a921e4c2c584fe8d570bd416646a78d561a9c1194211846208443d14439922a296421c890b14ad1e960a681670c7d1e8e0a681870c7d1e8635384c68f3f19fc11b41d98c6a07642aa479b91ea23dc11947978ed21ab43b0479589262bb4334468391ea1a0a3c9c95b12ba08da3c5c9e309ed140e5268503078d1e2635689a113291a0e3d886828f030cb4193477994b2142c10f84fa8eaf059431f4755886e10d41184753839a2a8c0e7475183de07cc11a45bf8d5a16fa3a7ca4b05ce05340e7474394b2278447c84f68e83240448182328e6f1f243314735900e2292371c14d048d1b167278e6486ab390c70f83548d8337ec70646a59ba237b2351cdd11bcd1a866d48dbe8d3f35fc6c945b19afe36622d6c5b10b591a6e66e8cf08d33337467b46978696331a34accb1198d1a4e6588ccc86870d0c650405580aa31f21a9cc6318f90d1602a8c76863b318c63b42ff85fe1a946e942ff85fe1a8c6e042ff85fe1a846d542ff85fe1a7c6ca42ff85fe0c741a283531a8d0bfe17f8d80863b1a4c18e869b1a111a4e2d9869919e516ce2d5869719bd16ae1a5869519910d2e1a5869319650d2e1a185b319450d0e145834b19190a2e02a834318f10156198828b18c900b6007800d047201541f8802c899308fc4818703099116a647485aa8b4f26fc2d445a5943625c22cfca270f35151e51385a68a47289437143638a8e148a14fc547053d09c613886c4855f09c45f882af0b4a301a198c27106620d8c5f9450d8b3e1432129c2530d811cce2cf86c08e6339b473f472f9cd639fa396ce6d1cf91cae7358e7c8e4f392472d471f9c92396238ece1706b11c6e6f98e088e2737d470347119be6381a386cdc71bbd1c266cf8db48e0f36846da46f39b4236da36dc34f1b1516be2d78d8a85e733f417946d799fe0bca34eccff0d391b4e66a8ce88da3334c67446cd99aa33aa365cca919791b266558cbe8017002c64c46c78016325a362cbf1066109c6362827117951b165e38bdc856f3b4c15b43519da20ada1a4ced31dad0d067688ed685570aac640431b855631fa005c2ab0016320a156c31b18cd0aae362834106a20d2415682ab185d1b1618d8c6a8d870c6c63442b79daa0ada215cec70855143675b850c8d833ad428645f99d6617e235dceb10bf1094e74682528b3f3a2c12945599d0e167a28ece830ab10d66712835886af388c1ab42519c42094428e8e2c84a3094471c46a59b7a1a8e6d386a19b221a7e17f8d7c869f35341a745af9a9e0d3a1a6cd4b06990d1e6a483468b5b35141a242ff86a616b42d78d4305fe35522d7c5af1ac516b62d68d7085e73444179469d9a260bca199cd0f066517a66868332863f342c18f45b19a0e0c721a9c69b06a616c468285e91a3116c62d88d268d3733bc34cccdb0d2f331434accaf0d27327c2d9cc89069731d41a1c28b18c10cc660282ae85171694145834b0686309c601833085170a2c62945a597de0d8e5e38bd885132d7c144432396ba0a2215bc363056e0c8c77042b7856e3ba21b1c3630b4a0c8c76f45a5856e3b9a129c2531d42169474b425384a63aaa2cfc59f1d3e169474a459f84a63aa22acc5591d3a1694749455984a63a9a1acc3590a3a38c21acc2511c790d5e1ab851d1c5d0d5e1288e3a86ab0d5428e8e2a86ab094471b434f869e0d5417f8d5c86ab16bc6b5434f8b5a35e21a6c34d069e0bfc6ad434f8b5e35a21a6c5ad1aed0d1e1a3834d05fe35621a6c5af1acd0d1e2d68d74868b0d141a382ff1aad0d1e2d78d64868b16b46b942f385e60d142f48d20868b16c4697433386b20ccc2f48d1e866716c4696431f86ae0c7c2f48d1c863f16c4695431d86aa0c742f48d1a863b16c4694431b86360d3c1568c2b068d0c6e1458c56855f0abc1a68345066630a2157c28b18a90a2618f859f055e0c74144831b0b6514be70e8e1b117d06b62f380a30bbe14ba0d5c1ab035a020c2ac45518aa2293a2b4c23b014215a2341c0010ff61f2c3d440818476022404045938476031c05080808ae3292c4d086830d9515b613f814f0ae215b22b9c2390b25131e11f84c68aa715cc52c454b949e057c2a9454992ae25642a58548828f08fc0cd8167028d1a465028a571412282c1f48a4e880f08ec203468f86061e5a346c2d507b11866377830089ff1864570861e89f30b0c55382c6896f296427f8ab709f1046625b81188393072452940c58482031227ec4fd14b113d627a8a588cf713fc52c446188c2295a336c733149d19ae3978a4e8cd31cc452746678e5a293a332c6cd1495))) (q (ReplayFast.packedGroup 6 0x273e07c881b0f9a273a4f8c9f10c49288610c82d50495287e43b8232943b17343a4405380a6132a43bc0fb01ee1b9c43b436f917a0dba50dc0d101a608c2507c52f0e3d282e2028a6294070a2c1a184e9101631c2500ca530be1017602e8a4c823722f44554117822e29fc08d405980b2018412549f991e226cc3c4491f9bfe094648f8e0f04a11ebe00f8017149e11a404f87ae894b32142948c8680d7016c252406780ce01ac125406380c601a412549f7803e005c52782f70aa1187630d8adb0c3927d6356876f13b21d824f2c809116a0e0a2fecc85190e205c2fe49d98df61be4119484d909a213c2aa49d7835e08da4eacc0117fe049a4ddc0631375274e4f6862493a31ffc45249cf8af21ec433149cd82da1e82360cda3159236921aac6c106a9272e45289c99062294a4e3ca63095a07d41e349c5900a0aca4e1c05b022526fe02d8a4c937701a4124455f949a06842af49b78d6224244c449b5917a22c20eaca4b03ae29ec0ea49ab930a08cc40288a493531ba42f287d093332f1412e8bed0c9a032c5eb8330861b26cc18649958b921ba43a447d5870a1f52032c24700ca09324c7ca4f198217cc6658ce08a9b0b64402866288d309fc2a6446188c202e42344985905620bc1194981900a20ac4534749905e179423745bb8b7616f22f7ccd719b217bc3a48a6490b30ef4196835d10b1176e67385db1982332a4bfc2c915220b022a9ca050aa525d62c482a092e30abc0bc8236884f208c19fc8bd114d074652582db03a10bee19f82fa84170dfc560837c8327064c334842709e10826104820b14c5031e06380c9046125b645f88aa92d3247472a455f896a0b92074c0950abd039e07480e7048d25960b487f892c7174411b496188ee257c52b495982222a3c0894955814613c24a9ca0913b525462e587b10465227e0b2826e891f016c24746618cc22952293c41b113d01165268527149a014425a8399008a10fa4a7c04f0231253652a89e111e619824a5c76f029a292a4a4c76b0ba6185a49dca4b0936073a330c66115d2189a49ac6fd140e276a0e7c03d039d24be3e6866284e7293c13b8a8b04e524b60a682e7048d24ae46188a68a4f016c2934735914a1cd4402842892530f045294927860a0b92492c8f3140a276a445c11500be0442435c03d093e0dea3edca59121a294c416855a8c8b281c30245758c8a15d23ecc1cf00fa07423bcc8c3115101fe123807f0495057619783828297052c0ae863e8e3b292c34089a10c551b0e52c871d087a1b0c2b1471d94b2142c27e867b043a0dca361c3730ef1079e526816103de079a03cca5708c211ac03c87d8864721ac42a42ad864631cc5268a4b18be202c1568c7b191d12f625e87da8a1b12f4286452f8a5e1c721aac88b0a5e0d5228ec4bd0a39094629782508b670c8c36145ad8fc616b21a3c7e3068d0a2619182890b6633da1a6c7e306991b6e3f186da86370c8c18d492386460ab202ac28906460152155c32305550bfe14487e306460bfc6f3469786460a2434b45ab86460a242d5434585120c8c1a2492185120c8c2d98cf086870c8c144834285170c8c144828a86630c8c144833084bb0c8c144825c86970c8c144834b19991b2e00586ca8d93002c3644733897a1cca129c4bd04a5156625e85588e4f222c393471f91161c7a1abc52f06ad0d662978e1906b1247e4458e44923b222c723491582d218fa489c2f70d19244641d88a4921f066c0cf8230921b1fbc529490b94ae23fe0b5827691df13846724889932e2674532466594961994574857690db22f4436469d99ae0a6466c45af874e00e41c043338fc614bc44584bd149e330c270869519c21a6467d83330d3a0d342d78d870e12366c2558db10e22371438e8dd90e3e37bc3958e030e66384c21583571112391c2408e550d76399c73c855891db296437e8a090c0923ae2ef84f091d30b5427c464d980219345ff48e782a21a0412748e18342237e17a82c891b7292c2c4877b0c55234e73784bf1ce10b1e17b80cb058d2346144832318e60d0a464c8bd114d230647c85c2916b0e8c1d28a6291472354458489f850209fc2be889d86ca0ce41cf489b86220f7c2ea8852812f025404b88529133023c140824e844f1bac3788a4f044e0bd416548978bea36c236ccc8510161b64525489588561aec240888888f3257c23c8a56912712d426187f51123267c4c9487f94aa2784363c7b10aa9002e19186c7112231c4447887f0015224618d800a911f202c62e488b9c7e10e4720432398460544612428991160a242c783229117292c19180410511222676c82b690ff0ab415545e18bc211ba43ec197095e125225fc96d12d608da258c4bf0962263243dc1a10346262a299c0cb0a6521e625f84b1132521de11984ef0d160f823e9c8f913b519d6525823308ca19d40a041cb83961f4a43aca591412156a439c31110db174c429486b95c2216a024c02f009218ea434c7cf12a9219e0d082fd0589217e5268057149a12ec0b5819f05c9216619d8326875b0eb411a48578a361402420ca531412179c3074837990a081464342af99ae1d1466c427198e60c7212ec27104ba0aba41acdad1053360c6cb4817990a1b5464348139cde25b4738480b990a07dc64347f994ae0a9c56184688fef394473147478e8e08da3f8c7c7046d) (q (ReplayFast.packedGroup 6 0x1c32255c6c9095501565e2805485ff1b245e28afb15060bfa34bcbc515f61a5a2d5cbc515f616aa1a2cbc5068924865e28afb12410d0e5e28afb06850a2e5e2828a84bb2f1412e44e995f613a21a5cafb178a0d2a365cafb0d95002e57d800b195232fa215cb0108551206580848096571b246e14aef95f6329a55acafb19491cf63648dc48b23164439e83828b23231c2c886168f7f231c3df48958ffe225231dc4ef0d16193a023c0470c7519ee52c867b156a11ca39ec8cd15dd1cee39d873c965322f44534b27806a00b2451c09f0225225645e88a284a72c041298894964b13846604b239496053c0ea8083049912fe23c8241097d06060be81810aa92c866718cad0d292c7e4d086ad1315073e25189a1039e292a58ec47908c51d0e52c88230e852c563ff88a8961f1a6418f4b0d8946262a584cac506f12c1e11a836506520e02582c9a113211e5e4cf88f91315026604c823480631e343728796804b009401884cc960723e444849518f6a2542360c6c11b1d2c065298b0114ae3b0450a8ec296033b0428f8ec28d9336e44e48dba8bb72bec65386c8853333442ed429585320a5411a4aff831e293257dcc9b04363272477ca4f1986333c4774af980760e9c105480192d2399a3fdc7fb100208ca579ca5512b6189a578c69b0b59163e2c7804114952bbe020861689530d7c45a8a6309520e7a330ca5512b61982575c2f7032e0b6c06585410599190e52984f11622190a331c233130a198a574c4b506be0e52572c46904f10cc65e2833093af32dc66589d695c70a6c4534adf9032294a56ec7851b352b6e46385d310a1055e0ab814909e12b662ea824695af29544cf86268c9b1bb43778232851f0d9414788b486630cc412e864d17d9254645c885a86470c8c4a8855c828f1d540a346398d6218e256ac45b1602153a569c1510aa90fee169821907f50ed66d183b51b492b3618f8ce119e92b2e041823487b30b4c1ec495392a6181218fca83063d16b654185ac8bd32a0c2f446d795061b5a179ca8305e5254e57a85c28a0f26cc4c942578a0e095a134c82d12a5099e134826705c92b260b5846c958f0b4c35548979b3a225a560c05b0fd52afe52c882d0c092af63b58760957723f45124ab98be2378a337cce50bb617cc3374ab391fa16fa23cc96108f208d2554ca53142617941534847908e2c545544ab1990a1b7464349d789c23382323c14113ae18c20acca53110e05643234aaf8a12095a423c84b108e180a554c84b108e15521d6ca570c9e2c5432f426d9b46369413683ac954f278449247718eca1dc453243b389e60eca552c005046d2a7e04780ea953b293c17b827500f609ba530c86508dd297e52983af14be177c1e44a45885224924b1c963076127de4418a609207240c2634543813e27da220c365088113ce141827d14c502be52980af0ffe0c22271c09f022d02be5298a4509c613cc05580af117a0dc45268a4f060a016c3d7854b0a852a56527827f02c609ca53fc39f14fe0e6a522ca53152a28244188427100e28644ed8a4505b12a6e25d805b07292a5e3e98a54952b278452a4a918d1618e2544ca8914ad100e3ff8402951f036c06c8380951b130c23d899095171ffc1834a8989760fa2543c281011e2882251c4a314aa26845254a85949a0bd40d083ea94b7296447c8a5a9507340c1758d0085570aac6398c7a94fb180c58a8554848b02541738247155e091253cca4b0ed21c721f4ca570a360fa23e0ca5906e61f0253bc1f503e2298a53ac8f90852276a539c5cb08dd0a9e529860f1616190a0b4c013001e295c3aa851b02d20a9a538c23508d2024c537c06300ce01640624a6d93262bc44c4488d98be0d4c5258c8f1922202c638831c867f0a6c19f46ab841a1aaa09eca4b0b1604f2216c88d085929ae126806501060d92534c2df05c9299e04a824694c31ecc1914a5f94a60ebc11b87c70c8104f609e86648ae703e42b94a5d849a2a241274a5b90462472528c82d11b222922b9c4650ae5292666b829519b12866402880708490b0e1618a93059124764f0871e8fbf26843ef46d393d6194a366c6d30d9a335c66c8ccf19862aec660485d90ba218445247e3900e262a393c2d50c6f086416641ff8aaa07fc31b471f94b213dc57c85c28a4f2354293452f8a5e1c9a1acc3590e4d0d1e1ac871e863f0c7c1a3431b8636324a155c2ab19291c9e48e8726869f247472b434d869a1f8c1a78d8c939f0d346c44785869a361a1abce1506ad07162c781c48987130c526451f94a6286428f8a4e85d70bac3c28a4a8fab03ec3ea464594b2086c322490b8202273a186c30d14ad1f6e28d87da8fdf28245278a050fde242a460c8c114b1291e37785cd08dd1e960c387a48b8f295c28d85c690ef040c43b4859886a21623dec82f0f791a0e41086828db31b6464343538b660d4a522c5cb080f17942034a43917a22aa520c23f046128763748a1c8eef11fc2a487770c3528fe37b86f5147b201c4028232947728142e149c385fa270a219ca090ab510c62188433046128e63d383ba946f278452c44d189a2294a51ace1306ad28ce28f85c29463294c40f85e3079128be02b863a945b128412b49e58fea298c24f89e49457296440382d90c0928a647c89e10b85289e52585890e39289633c86389447295c4ad87c70ca9) (ReplayFast.packedGroup 6 0x1cf438681991cba295c52985f11d020acc5998a4f1986138434a8699063e20d45958ddb0e2637846f78e03146a0d642ca8e4b12d11656733873114aa094e2a286bb1cf23abc129404191ae233c40388bd14ae292c26185d312921804020813f062616542cf888d0eee2952446c807100a19343b588d714ae2b544468619147a27140bd8a9117061d82446c86f11192e263ff898896bf1b943b04b5384de018413b459196be292a1bfc59106fd231e6708b0e912f2e244eb488d90e2195a3cecde11bd519461d787930ca208da35dc42911c9193e002846885130a2418f45a794aa267c3da855489031e4c32b4199890206622cec5a70f3912063fa88c7114d100e2618989173a20241bd419994ae294c2018a4b03322934299440394b228142ce8a5487b315b42858a708333295c5298ba914a622f4526889705ea292c0c48a57098608942408a05120a2d4c2018a81164e0f645d288a701a21374273880906e2152c3d78365073a0bec327865702da16340cc84f104220ebc0018ba68903295c3ee8e4b14a6225c5d0877f14ae29542a284e1195a37846bd8ced18be248c15585db15de2f5c198888d156a32ec36682f30db6363c2fa8709196a0a6467c85e90f0a366c6d8873d0e1a3abc7058e5d14a617c47408711141e1cac399842b06920adc24086bb0ab239e47338969146a380c6f78ddb165620d418f8cf519c22dec3494ba994b228142ce8a549743294c45e84c3114e2e841b788d7119e22f42e98a57135228f43458ad50eee29525d0cba114a92e9e1b28235066e0e725d0ca5313a217d46c78d7b19da2f5c198888d156a317c49182ab15de32ec4778cf90bd21e146cd8db10e7a330c75788971c1637846bd8c5f12460aac2ed8aef0662223455a8cbb0d9a0bcc36d8d8f0bea1c2438685f10e22295c2a28e5d1d02392c507872b0e6610ac1a482b709021aec2ac8e791cce25a451a8e031bde376c5958835063e33d45bd89d6912f295c527889716a722f448288a716a6295244bca4b112e2964526853293a323544e848979af633b462f89230556176c57782ad156a32ec36682f30db6293c6608ccf0cde33e42f4878517ae0cc45bd898f19ea0c7c6c18d9d0de6225c39e870d14a6382c2f88e810efe20d45958ddb0e2637846f78e03146a0d645d04ba585a6086416448b191b222c225ece5d14ae2954725854509792e8e27486928bbb042c2ee41199406039408c477f91aa1ffc45247778eee26743bf89f097433abc72e8a5714aa1514395873308560d2415b84810d76156473c8e671c9625a2457c8b90fea22ba5cfc8d911552a0e45e8a82973b128c5468b9b91e229525ccc9fd111119463e387b30ca11f9e39e87e714692e5e1568ab4972b223455a4b939b5e2caa5c4cb8919c12e461b28a7a971f30040968bfe964f034c5934b8d85fa0b325c5c1f300e529ce5398232971317cc6614b8791e2264234dc69b0b59075e0eb81510aa90e261c48a7a8f3f1e7c1dd4b85860a04425c1c1b90d1d0e1e4c988a709460e1a5c0c7ff162d2dfe1a78e668633017418c469b8bf21a6a5a3c6e7168d2df66bd8d8f0bea1a8259ccb390c2d2dee62f8a4b16d32934639880b16d12de64c784e119c113b627684d3048d2dde45c87f5114d2dd601b81d696e733e42f44b719cde11e47384387917e0e1a5b7c2b30af226425b6cc8f15690e1e1c3837a962f263458b898882bb0e840ae491d94b223e448e45e1829a24522e6c5cd0bc12dae6d68b2a83a300f40e84387870e0de25b4c31d09d12d9e10e821f04612d9645c88a68dd3142c6e5438b88360e2c45588bf14f5178637485e09227032c4894b638b5e08d25b0c3a106b52a661248a9904952d7e0a68b5696bb13a465b45f989d21a5228ec51d0bf212025adcd851b2d2d666d68b2b1ba92b5e3da8ad696af292c169818903a925c614a800512e12c860a78364931f32dc660898f19962c825aacdeb123d2d4e5038a1916a327844ed4b4f99ea0c7a5a6c23506ca0d6a042c0850c792d2e01d83a706fd094e2ac8252912323c44484b49906a2caa53dc38314f60e023eec8f114a912f639589690fba12f25a3c68b144919c633886870c71151e2a38594955f1e8451e402d806600b2523c8d50ffe22ba176c2ed082a2aba458c8b90fea22c22f1c5e3148d2d1628a850509f91a8634f86a08f5b1eb44974b438dce1ba411945dd820a294c1d785dd09892d0604f8234967f28f42134b3d8cee28f2178c2f1059e0b22475ca53110e23aa599c6fb1665060e52b8a4b12ba19f456a818305a11e26478878887b712d452643d187a20f6c33d4b3b847e28f259cc13f0c3520d66c78d7b0bea20d2186c30d14ad2cde11784f4966b22f430b47378ace1cda599c5e514e52cc61d785d10ab91cde3d888fb0e6d2cbe3d887368f7f174c3df4aa7841a238231fc21d0c7d239640e8aa680132394004489590322252596c47f0cad2bce52a87b315e52c064fb896290a71ec44294afb921a146c2e1429599ae0a5466c4a83947a2364458463f829a18fa186ca13061905ce1208236808f0dd40b98236805f00bc023463b94ae18ec119486d8f6221b2456c81911aa22b2521c6bb0901280e40c88d914851b2657d8bc514050cce3648b010665234657d8bc511a112f658084bc8d431b243504289978a2bec144470d8d92)))) (q (q (ReplayFast.packedGroup 6 0xe9c1464029949e0c14109805b096a295c1f4833b067205ac1d588ff033a11a40f6802904060ffc20b84f297cb1d440f64887902e2ac411b415b94a6221c45e8a531032293c10984b50482174430e815b17c70f2420d889711aa2ba41b282fb0c860ee42a54be18ed21a04318429394aa19f44ae83ba851b0a4c1464bdf85f615825eec7870b6d2f6e18285fa97b3146420c8334925f23d449748eb94a6284c4754bd582962f4e19c8234889b29543c9863515e6113246dc8db04651e26323863484cb28f43c4408f88d2023c11a425b84b609941264bd18ede1d82219ca590dfa10ca5e7c1fd04692f2605e8bc887230c141c84bcd80a20e6a5e5c051073111d652a89a111f21552238c47508e2298a5e4c0b308c528a620d88aa8aa7296440e8552860f28a452c42e394c613cc171824a834b1fec183419d834a06725e3c16d05c90a4e14b829304692f16527830517711e9610e87a4978709c45e0c88f16d9050e2c584ff028619923d3c7a70a92174430e46678cce19ac57b8a4e977f087c0404a6f8ede1ab459487610df228f205dc0b301760e6a047c08f14dd27e63ff89f8977b0bec3e7839a97770f741ea84729773293c28d8bad82d609ba47fca4f0a3623fa2c2c0b30176158224cc49b0b090bb624c82ec84e30d4c138894e82f7268451e897d100e13bc0bd458383c2160a393c54101961c9a271c11f09c52e6e05980bb072d2e0e05980bb14fd06760ce82308e4f068417e87268e1f33842f4467993e619e43878aba95db128c5cd899288b7195c576845a8a8f1e145c143198a8e0c62083c1070cfe2eb25c0c2b317011e563ca8a4e976f032451e8b1695b72c2c56d4bb59b621c325d9caf10be62a3241fca8d0d2e20fa20fc25d083e2fb241fc5f315e120f641f883d15a524ee0f781d483a30744525434994960b9c49d42b786920ada57ec62315fa13c25d8c76b0ec10d5e6ff8356855f0abc0f24aeb8ece186a573c9fd0da5164e4e78d9a87b70f6c575422b8456164a249cae709252ebe4f089348a5b30042968bfe95270b4c12343fb832e0fec5498ba4925f1ec44974bad8dca1cec38543518afe2784239434186820d425c6c21905a6286c5c647e78f0a1c446cd8a0f1b621f9c25e4bab959e11ca5d4c19510b208ba485c8fb12152e8612e831c9707366c5bccdb1131d2d1e4f98b0091bf062446f4b4584ba2cbe5018bec9657142c04a824a964f23f437c86730d0a18e255ec6e515792bbe0c48ba495d7010425d8a4c805f00bc118493591e624d256ac04f00e52b1e6568cb50d262de255acdf11c052a3665685ab15e22c940704a4584560eaa3d5ca110f550a3e46c88aa851b0a3c14688b493af007c04f85508e6f1ac439b82b28757293c18283aa8e7b042c08289628e1f1c3c38546d783221782134ca090fa508b650c8268828f08b400981468a9b03e4080854c8ce324243768670869b1b5c1a642f385e60d3236dc6d70db510ae17986da869310ac1a4434188560d02386c73d0e1926a639e8dda931f1cf46ec431b86362bba155c2ab15dd17a667d85e8929f324455a4921905a291225bc4b714b1178610785e09217206c59748cb968a2962451c22515d5225e46a841b00b60e62423c84714a915ce07985728fab03cc3ea45cd904a1732064c8f7168d00b6064802c911b2b5452b483589462a320e2c15103891e8637c88f70d161e820a9c15102a50c5e02e8316862b017418a47dd912e263a3bbc9d7131d06560ca8b26896f142c1b984b68e6300dc09081f3009a01ca352c2510d4a37fa020cb7700811a66090894e848b142c1224687843e022412345db82a2169a2d6c6590b6d05ee52b8ad502f60eea2cfca5712ba1a1c56a45959c0637846f74327866e0c9a2c1c38f022906660938234808301043ee8a568083295c0208a5314b228140cc85830e061c1451e8b2880830da40204569811a15a2186ca570d160c321c5ca4b030e1d3a042c09b01090c7e46589d2855b062456341198316061c11840e1924216b2020ca5514960664020803d023220241c58807100a382c5268a811b1e397452b8a530be23a042a280e10d763abc1568199149600f408c8a5309860c7a156ca4f0426280c1568ab5195a32d46618ccb149e317c49182ab15de32ec14c8e4b14960b9c2fa85db0d9a35ec5f6830504ba25645bd809f1bc20ccc6e5840d0ada2e42201c90b05650e1e6f08332863f2ccc18f411989860e1a070ca4b149a2a04404838b0332292c01e8a4d14ae294c2618a0301c226a418f40e1949e0c144ac80a30c32271420180e102310c7e4e2859f1321094e3b9876708fd049e09388a2808329540cc8e0b14a6280c5948805100e0dbc0208cad0b2a130c4c88d8f0bea35ec62f892305562bbc1568ab519762f5c1988b7b196e0a643498b7919f617a43c28d9b1b621cf42cf8a4f1986138434a8699063e20d45958ddb14ae15146c785f51af6317c49182ab0bb62bbc1568ab519761b345eb833116f632dc14c86d70db61c24656869316f233ec2f487851b3636c439e870d1cba17c47408de10e2237bc7018a3506b21cac1298e671c9625a22cfc807100a295c59989d9147a2a44345891915a916566c785f51af6317c49182ab0bb62bbc1568ab519761b345eb833116f632dc14c86d70db61c243498b7919f617a43c28d9b1b62) (q (ReplayFast.packedGroup 6 0xb625edc2870d5a293417a82ca88b7116c52b409b91f2026a57ecafd14a52ebe5658161046922be40c88ae8f8b294c1d787c510322fa25d5c51f1412125a31ec09512c9026e4f184f6810f021c04d863c971b0b6452c474194b2208c3a04b51893600f42f64b339cba24dc72f4b1394aa1a044d081d8913b227411a4af58052126452547ef94a61fbc307445188a20b92576ca050ea62bd43024aeb82da157a555c2c71556244a485ca0915791ff63fe890a89f729645d584fa957b207447c8b50955b0ad4154824a952f15fc54b463785a618da0f6c30500b607b2541c51b121901260248230942b083416a88988a3f147c52b8a1514a52156082810b075e207442a417989c205e45274a178ada305218dc31b190a0aac4918c5f18ba2ab4643452194ae293c50b85208627163c189438986ba0e2233cc6e70cf124364868a588287050c5254a2f83122e322ebc81915050d0e07d85d685130d0c1444011802228ba1e2c0f7078929be1a18bea820f043c0834269905a09a251dc21f14dd274e4d98bae93732f6c526449986be126240fc49b15d91eb63c68abc8e7b043439e460790361eb227ac4c31371125e52c849709e913de52c8607162613da045c3bf011519b64048bfa8927293c249866c8f070c0c4e944cf8836133a18fc783063d1e0640f8b328bc7207c2f14147801e051a2a6c8390a991d4e51d8a588e9f006c00b88368d73008400e88368c9300f43a745d98c922baa1c4c32d07121e022e2c5c50bb1096e12d863e88ab1d4c52543b98772146c22a89da8d6f27a44f68a648c2f1adc35c86169733130c4c8490d921a1f6c58ccb190c092b2e0f480271595227e52782f5113d0e7e1ce8a81073d11364d0844c871b0e3432046dd9732195a2ceca5708d62a8423343158d1e167418a45778dba15da0c2c27f03de061260ac2d315f229c207ec0fd06ed1a1602883c68baf1a142eb4c1383e208041684205846a1d4410282d0916320644584bf797ee295a608c90517e1009e0f4802705c9303e46e816e970b2e144c64c0d891e302e55181e2981305b417248ed91da2962603c9a1007a292a562c4bb00b62b1454d4c0591f22c7a572cae5149d300e52c8bfd905a23b62198b1911d9022e045822a97f70bec406839497f3295c3aa8bf786722a225fac36504062a660498a988f2b293c3f486e50f292fce41789d097e326cc3ff8a6c8adb0834169856c97bf106c2b08a810739143e20d850f1149299e16a850b0432299a4b2c2190a1601fa0d4c1af03520b42278cbdf09e120fe52b851b12c90abe41f82af15e12fbe5c183a10b812fae1448b4e97d3294c46a84d082ef2ce40bb437f8b820dfa5f3ca9517ab08d41b2833914fd2a4e0a88a92979f05ac182827a978f2aec51e4bc393c62496416892485c30b8412649a788fe269c423479b8f3629625d7c4c305be0e54562cac5072d2e1658d898a80cf024c03383ec95c728f4571453185b614c25b3c23107e228be4878a2e96bf16cc5268c7318f62f0a582ccb511de334433747798fea1de230dc5d3117a186a56bc28716091f760fe8a4c86972b5c52a4289866216cc63d8b6d196e0d2c3ee8288964b1bbc2374af79342262a0ebc0a30c4500de52581f3006e075a070ccc301c12ba60508b848bb317642374ad194b2100427b4a6f801a0dcc046863c906f32146438a4d106e2f3a4e9c0a30c5a04424aaca59105a15ea43eca59140a2afa163c2d5041a0b1a17fccad149e330c27082fe908f22ec4e94289866216cc63d8b6d063a13a45638cad0b560a245928b0e901f126c43e402986be00a23cdc51b07e51d0652c89e10e8213da330c81914a519463288230878b0f14548465196ce031c0424535873202d41ca446d867211b2295c7ef14a5133e17d880f0729123e1818bc687730ee4529419d8f1a2d7a014ca550052296402d88bd10460c3c51482fd091e2ba41d383a1033a294a22ac8f314ad067602d8a5913c2154c2198a57149e05ac19d846907ce240422a821b085209e411c80a1013e08c40ce843917a9115652c855b034214921f3ca5909ee170c10d87ee875329543d98660851b015c11840298052294a0bdca55134223c4149415b90462eba092c4ab0e2100a614685350a7612d43938819117a22ac44b820307520e8c1d288d71406016c18788a706e22b4452a876f063e29bc52781250052084c18283650f4e23fc0ad82430ca222f43b78a550b1614ac0bd431f934e0c7a092ca4f060a084c3d7809f0a2a044c0928a62851b0a34529881906d10a365378a530e4e1dbc52a88bd12aa0dc424783a707520e841f389a10872293c182805b042611a447f8a5702b6294c40c88bd14aa0a4c328858b09fe1eec30b865d024e175408982350146152c14684cf15ee211a1f3ca6f149e2554182821314a61c9c45e8371091e0e841d3846911fe295c02d8ae905f60ea440c876f14aa1ab44d0849902860f9c121829308aa0d942c481270c3a1e6a57bc151049118762e5861c92ab280c52943e7949e084c23488ff14ae294c1d78651048208d42a583e707722552557c54b06c929be5298a55117a20645998a6f06062bdc02d855f02da229c4c18aae94df20645998a6e97c70bec32a42ed8a6a0bb2141ca4f0426145414143e9883605ba141c28304e90a36527821314a612d45f142038742) (ReplayFast.packedGroup 6 0xad42248a1b084e201c000419994962684356844f0ede19f431884c30daa0f1a011c07514aa2024011835d180a292c0688a1b02ca0842015ca550862295c4788a4d00ea0aec15a802b10120d7458f8a4b143605343ab402b870e2964526824300ea0afc15d82b505620aa406580d30646125c0e28a4d00b6090c50183d1177622f41b8860102ba00ac0cc41c58f82142c3ab816504b62f8c4a58a811496082c1ff86ad03890c8e52a843114ae31cc18d800b01962f5c1988b5f19761b3470585f51af63a046c782bf1b9617c40bd88bd10320dbc5bd8981081e32dc40382990db61c2425584950ce227cc2e9864d147a298419144959d5e392c56385e90f0a366c6d8898f0e26283c25e8a351c0637846f7444982ca1e8a1c3ceaf0bea35ec52a843114ae23c4639831b0016257472e8e811b1e204c03a8e4b057e0aec15a82b10552128c5018bed01a609747058b5f19761b342248dcb0be205ec1dd88bd16f619fc339840f196e32b451e82990d261e041c3444994aa295c4788a4d00b6128c4ae84490cfe0eea224c49714b229343e0850b0eae096c0378a4b0d5a20d2218c07514aa0afc15d82b108620d7c60e8495093a126c525876f0cfa293431886d5078e016a000c0010d750cae1958326886312d4526425b829a096a1ffc1f70daa292a03aca4d0872295415d82b5056201d452c80d301a22ff441689d10dba293c52c8439086205ac25d81ed07fe1124486873515890ffe527816b00b61ebc2a5826f06ca03fc1ff8ac510120ce458f87768dbb295c36e87d1147a103c45e473588361cd23bbc751149515be21c847d16190f7e1b284bb17962272058c36506720e6a03ac0b10eee142c4e1856f149a0ad4154836f117a206420d8981081e034c068805b1012201c3aa8a5707be293402d836f08360aec15884c313a60b94056807514350f7e5ca80b1056a0aa405483df0f52286a5cac3db112e19b45f18a4f14261e0431d4777816232b436580cb17ae0cc42d982ab19721b346098d7b13862e5458286db1c16295415f8dcb151617c445e88191b1e260420780d301a217d440387550ac61c2452b8e8109561aec7578c27008202a450d823f147a1e045bd8776984f22f4207880714aa260450180d101a61d5452b86bb1d5e372c5458d8f016232b436580cb17ae0cc42d982ab19721b346098d7b13862e5458286db0bea1c2425585631d022024526805b06de106c5f685f118be15bc70582bf112e0e541b280ad13aa286c468823f147a1e043bb49c3949a10e452a82bb056226843568c2710121ffc1b780290836264402d84c3072a02b450d807505c9018e02c80631385309e3568a55134210e44c5843b087a286a2b7ca4d16ae1ab415482bb14aa15bc21c82bb0562034c068805b0ac6264426181e098331e344fa4b5780420074525814f0ea22d5a609c7f5184d15be25189a10add256e4ad8a2294732d5c0f98a4a8bb729543b789a1063e28e2125c24b049e15fc2ed495b82da295c3e3895b0cae130c0134b9189820cd2454c14f172122861598b88840f304c53b8a63040e0b4243ec3a1183121c6610824f00f6020c540486f8946301c1bd47e7933a1dcc46289df0c4909b66c7826d0e111f4652c870310f91b7652c870512a914fe3b382530a7d1b3e02e84c305c917164c484c305c914fe52b86dd132102c605886ef0dda28f445e840f91522c4445342798d021b3a034ca4d15021d4402f806904f107563fa899f170902c6058876b0872295415d82b101360754207836f08362c4446a80cb01a603442b1853f114217140b68c29147a08fc50d8a4d14d202a4056805b13220e544d080408b8b22845888a57157628f42e487d10b8a2ce4438886f0fcd30a652b85c90fa2171459c887110de1e4c53486568fcf1e4c32a47779c96330c3bb8de10bd21f9a207c437086a286a0eaca55013630bc1b786b30d6226146148a55013610e415d82b111ae034c068875518561acc358898513a2293446c805b08361ab45258c2901620aec15882a9081e049c1b2889717be02b450d807103aa1d4405983da9857293c4ca8a13147a0acc45380010f9a231450d854900ea30aa617ca57086e10d450d4c2d91b21ef44d54c2b94d2195a614c76b0196186a587c98513a11a5e34b84e1161d302635880c894831acc4d54a258ffe28f45d38a408f2326b4446448d865e29ea004ca0d0f2226c4004433f98122892058c48d0162202421c82bb0562286c11f807514d22624359833e8137026c52c4a69898629a25f1c3a1074e29c25c4c9b3171114fe06882bb056214fc26182df05ca01d450d8be3015a0e525f1c0b1004608c25a6c16d17c6274a22cc459072e013c5a64c17934a305a613c8c3184a2c444544c258fea24aa611c9c913a2294a59dc9c906e62cec4534c2180fa01dc5404685949a07cc34247bd8b921ef260fc33b1435303e3ff8c0e983b293424c86ad1495306e40382a098330cbc1c046498c92292a1fdc54107f5241e00f802106be0d9419c84af14fd181e4838606982f1fd45f544fd94b2147c50984fd044a293a60aca4d00b613040f14011819e00cc0084a81949a07a454081ea97f7084c29c4beb8d5a2e1241cc83b08ca20e44038b849077241c402899290731194277899082e7205c0b98836880320e441d840108ca1f8a488c98b1222))) (q (ReplayFast.packedGroup 6 0x114c3d545d1802e007c53845cd8056293225eca4d097a286a16ec7cd0cc5095e16e85370942095a2c8c4370f49153e2e688bd15c5150e37987070d82366a29fc05b096a0e52293c331063913f60b58064820f1dac2e989f3020d130658a89d117e6185441582b30ec11276526816b124d125e14d83da892b05ac5e44493903226d2238cc7b16d9116645e861c88a71e3c3f4445193c61f6c52b8bc314a50ff653183fd12be11c452b40e98baa03a217cca05103a276a177c2ef05f2298a227ca7d14a9111e52a88f50d8d110e52b86551636197a0d8ca550cfe06c43a6874b111218d2211c8bd11590fae462840e87a7333c67243d1971e25c21e7c57915ed0f2e6128b110ef10eb63fa840e8047267c01143898002294a1c3c7870ec105ce558817286a31d442c8434b917a0cce2e98620857722fc41188aa856b111c22842b182de22f4403829b11550aa658f87a114790a463fa889084e72684211426f9342113a132c82304c909ae52a89e1069502be52580af0c91099645e88aa83df22dc45541ed90120d7c58b414b8622155203ac3cb14ad00ae0af81ef1501008e60384a3070d000615a82bf00ea00040118a4f005629641e18827149a0ac447f84bb16522024293836e820b293c0b5802711fe2ee40308bae814f05ac02e86cf07d62c5a015ca5511f2008c5278a4d000205ac03a82bf05760ad41588323105a12ec02d81ed014e2a0c1378273013e03fc0418365072e0f7c19c880906be1d446028a4a8003295452b80010ebe00ac5028abc80570ad415f80750046293401580010d5a292c069849d149d000615882b505760afc03a8023149a00ac52b8a4f020a0004069814b14aa23c44d0899114d205943e0414b893a292a000c023149e041415882b5057601d45268a5514ae23c406980d1029611241188427100e00020a5ca4b1342113c3f18a6902ca08c40004105857e01d45268af481fb2bb452c402b917a20640a585d3195a1b2c0118cc3149e138436885cb15c200ac07e810903ca04142f88dcb14aa295c47885451cba293403a8e4b057e382c6098b4514062a2c59488ab1af616cc5f68d8f100a201c51e88d70556032c2fa8af50d7632e45eb8e811d5e333c6f08ce516be32d4665833311a2317c33b85da829703f452a8a5711e2293403a82bf0aba221444088ab11ae218457a80cb16721d643b387730a7e26b41e040fd94aa295c4788023149e00ac03a82bf05760ac41d78819117a2c042ae857f13e627842ea85d109fa2ab411b895b0c9d02be251849b1321029e1b780d101a6008c527807514aa0aec15a82b10e061c1451e80fd0836293c483835f0a4e029c1bb833b013e02bc11840fd963e292c2f08a1b07e20cec05340af829615f2055c543149d029e20d8a4f072a149c07e4023805601d452a82bf056a110c0118e0b1332206406580d301a22f5c057841b11aa304c3398b291af608fc404823104ca0d4405580a7149a016c129839514ae1e841ed426594aa242c11f823111aa17d440486b111b22fb46c7841b0b660aac00588190be2372c4fb81e516be32ec366826515ea2932132ce81149a094c52b87a10192292c62f8cad0d922c1436d870909561252129c33b153502be45e8819115501961e88a4c8047008c22182b5057e01d45d58abf01a2034c05782bb056221642888230804702bc011844300ea295415f82bb056a0aa406988f911f6296424b8859143616ec22984590f86308c12989c90296142c28b85130c7e05340b68065048e124c20d8417079e0f4c14888a5145a2792129ca4b02b71dbc12d4101937e2baa057c2b5057e01d406980af14ae29540ad40af8f8208fc3394023856a0afc03a844314aa0aec1548101015e295c479882d17fa24d45e1857f13be277406989d1184a099420d88cf11ae008c46b88cf14ae1c843c383c108fe1e42011c26b04a611fc12d8761000e29345258b23183a016c2248be30046286c1b983990a020e2426084ad0a2a102c505426b856a0aec52a8075020202bc52b82bf1756099420d88f3056209ac5a68a6884d70aa415a82bb14aa01d408080af14ae110c5e182bf175620b413289d1126a15fc47982b10a9e195c0b682fb1502293402d8aeb00462f7c5358c2117c5099641688ab117902be08082b5057e01d45d5844314aa20b45fe8a9710ae02bc15d82b51436178448a85bb1496252c12d42638bce23640e4425b8d5a1d82080c2b5057e01d412d8a57092e098c1358bab0886295415d82b1055223c41d6868b0e4229340698a6908b2040407c87cd100a099432b86631496245c24c8992875b0ad415f807504b6295452b88f1092e098c1358bab08860aec15882a914d20eb43e680d308b21d74526805b0abe26444d08a4b093b11243e0445988a6127452586ad0ede1d82229c99505662ec2221c6f90ce500ae0158a4f14aa2c9c33943cb8d1219f2032c06d08a6019412383d307960d9422184588cfb295c4ae88f10ca919ce45e8781147a103a288ca4d097b016c218449d94b21f04285814d049910c6526816707a312ec1724387961221ba015c02b15150c8e3ff89d1061220c41e1402b80560aec1588a4d097605ac172805a84b7296428d8496842315fc53541c58a2228b20ccc33b14fd00ae609843114aa295c4788a4d00560aec158805b0332295c52a8a4d00ea) (q (ReplayFast.packedGroup 6 0x36142d8446794ae118c5678466913b05ac0b38a4f06e6300c529478b89761f1210bc78b14b102160688217010922465278b4115c919a633487770cd521d65d085f88d830a0454c461596f218543608d968fdf11a457280a30fdd21be57b8a54909f372c4274869802208c242bcb6b118e20a2418c9391639209e14d855c86630cc44a78c730a4d141e2838a4c9037147c28d86568fe7145428c88b48fb72e8c56685cf0fa31384355425184a228046ff47c5949a016c17e81e08f7f248c2748c5d17ae0b9c30e47ab96da223c12e47a98bf2223c2784785898612d44c8455f949a0bf42af477f87120b32391cbe114951c3652983af0c851bce2d988ee8d8f149c2fc46ab998217e234bca4f19861384665870e84bb09744a78c7317411a561a98b5d0d8e3172349c7b513e62b6c3df41e98d9607a2115c59b0b661b34477822a8cdf2024512433f91ee0cfa02ac57300a918566d9898e8c1336cc4d446079b661c322ffcdb11351150e4e785428be7273c6ce45e98f0a150a2f0c7851b39174667185e88b9f338c5a7431b863632e2005c31b00150aae1558cb88b670aac65d459b8556002a2a7c8d10d2513c6468869486a7234465b433186620d4a274c3310b65097612e8352814f029c5264105820a2932144c2890d2d13065d78a4c884b109452c449d95fa13c2224c6f314a506be10c81ae887f10fc526443393662e1a216c01d0ba1098e1318a5284df23e4137410f821e1f12008c36100210d0e0818342878b1bfc1e2432392a6296212bc40b04ad083e107844885e71fcc303423d903624ba0f4c6cd03d108ae5b982f283d3178417940318062317c49182ab064600c462f8923055607a436d842d045600c40f4842b047a1b6a216ccad19722e5c58243238fa21b6c4778c5f12460aac5cb8cba847b33b43728a4b18be248c1558b97047a2da412e849d17da1d7446e84c114a507a60188c5f12460aac5cb87aa806300c4639831a806308ac005859b0456153c656803108561b6c67684e9195a00c42158ced03d229341918a59085a0c8c2198a5913c62952219c43314a513a666084e90cdd153e3e886db063a32ec2a7825d16bd166e65c86cd0db62c142cd825d16bd166e5f68c0e8ae709742d9454f97da303a274c6ad16be127612e87ad17d910b64168a528647068416a854107121aaa11eccbb09d107a6018842b19da1ab41068cad04560bdc2168a59149a1ffc19182bd03d208ac4e4877f14a507a652a89f913422c7c24e8a57096210e4026816b0a3607a42e3879b08c2024411e854f04690c8e10687ff14aa27e458f8a5708720c8c529454f813e2f3a24ec7ff0d5a27e44d08a5709621272274ccb7053110b61388a54883f243c355427191f216fa018c2d5195a08ac3d585f3041a00c455580cb17b610b452687ff0a663174138841f117910b652c8a4d0c3a3174138825d17da1ffc52988e3085a24444d08a54885b166c2b9403180622fb412e8b5e863b293c66184e107a5096e0cd86aa84571ea449182ab10621ea449182ab001618543ed854f149600c441387db0a9e292c3b486e50f52248c1558bed04ba09c43d58cbb0db60a643378cb7198229343a5872714a6096c4ca86ad070e31cc3c787230e2a0c742748c85190e1ae440b8ab1106e1b7c1b28005046e173c216805b0976197c19c819b158a0e6c20d880907e2272c044822a885b295c43b8a3d17d6268c21685ff0c12103a30accad19721b3436d8b0504e209745f686149063293c66187d109c21b6c6728ccf197609c45298b44904f1f6c52c8a5317fa29522a7c7db0f52248c155854f04e21eac65d86db05322da465b454f84ba2fb43c686e517621ac4359854e8fb71ea449182ab19da10ac3d5827104ba2fb430a47d19986293c00584e10da11eae0058cbb0d991ea63d485b305561eac5278cc10be61b6c5af866f9976333c33747ab8f56317462f87a90b660aac0058b5f19761b3436d8b0511de32b43838a5314ae21dc33947ab8f5216cc155800b19da10ac3668b5f19751ea65298b448f4b0e3c07547038e062cfa2f9ccc1149e002c36886cd0be632b465c45ab903a294a070c5ab01c11e8e461840e8027004c51d4791810e08d23bcc2df098629340f18aa314d11dde526830302da30323b9c7af07bd1d9e04a850b04391d8e48c88688ebf0c2c20c8b90843b087449640e1976603823acc99b0bed17ae4ea8b8f0bd607923a6c07304691d2e06582f709c51d1652c83730f851cd606586988e0f293425d816b0cbe0c1402d8c0a888f29544f984468de7179c46c860e8dbb2cdc52c46d58196219a1c3c6e50ec60e1a364ce6f1ce225ac4b0817314961b1e4058a4c835f086c1068875149d069e0d381af07751a7e40c8a4689732dac5c986c10d3d0cd620c84b906691a2657886638e9e2ac44b8465f949a016c25d849c897b295c19d8a88806b08c401a8b6683df233c0f742c5949a0bf425e82c48c9f0fd41f78a76887f016c21f442594121094302456981a215a231fc745050a293a2afca4d00b6157a310ca4b13420b42283cc0b05c9140e6c785f50e110e5617d8b2c816b130c4d982df0a060e545268399016a1d420e6c7ff0a0d06ae0d581cc842b053c5fd4081842a020230ec18907ed18565018a528bc32c145b9402b949a062401540f981f203cc45045db8fd2) (ReplayFast.packedGroup 6 0x23644ac8b9b013e0692036ca5300da04cc03686b30d6206740c78a53132a04f418a89ab0836016c25d8ac503ce0ce41c788ac8267295c30a406d833a1b940c68a5302660674372818d14a61dac4ca8bb103120e1c16d806d0f1e073c51e81eb157504ce52b8c090ed604cc4ca8bb103120e1c16d8a3d0f1e073a0f5c16d0b79073e4ca83eb081e184c45b8611183615e44c58997039e22243f4815113d61c2a0d2c38f00e506760c68a4b14a60694525805b0d5a1da438e86e514a612ec0ce89951762184c2478bc7081d069652b88f1132a0aa20ceca4b0ed21ab438e86e514a626545d88a270c1a15e40f58678831b294c27e818d14ae06742a08450833b292c014418d8ed6294c3048a4f0c2a294c2ed8609149e302402d849b031a0d7c25a819d000228740d28a3d17de0fa417e85828c2b287420146098bb6294c0da88a314b1176e52580288b771794307413d91b21e343d68995027a2902189c057062511fe45e8948844714643af413989d231ec23f8345044604e22d4ca5513e62bcc3c9879e8b2f1ecc428418b902e2ac40c54557980219745ff404d809a1332039c36500e608d22a3c021003e0ed2280c01700320ed227eca590de2026a23fcbc10661062e5528836805b062c016445d8eda26744234403938a100a228c42f0931113605983da88632d4c5f2431794aa292c35689a10d022c4c3c44315930a274215fca4b18ba205c43a42b58f8a1e4212acc7b0f5508be11281ba8453330c30a8a4e84470d4c4478b5c823b1cec08e420794aa23c422641eb831206845258a3d163d04ce0998a5283770bd400082cc836b1bc45e141b396ba1a5a099c06d027a22f450182b11032229c4c0841b026628f432687d501460004560413d8dda1ac45d84139999623d2098c24303fa1b82036c75b00d904762cb823681872dac304406d80da294c053c7f50f4501b60368a5301362952036c131023a1e3c3c3878d00da1a9c529830300ba27445f987ff11aa20ac20783eb056622dc15f82bd0a6e14f405389b302722952053ca57099a295409c81b50376029c4d7816d0bb6299412a89ff14ee19ac051892d0186132a098c11d0f1e1a9c529830300ba265452a813d031207ac03686a7023a294c4ca878f14aa04f40c4830300ba23c46048a3d081e0fac45b81310b8a05b44ca8c09147a103c45b83eb142606243c7878706062edc5c285370a7a130c4d68889078e1fa412a81f103ea06cc53184170e6d07ae52b806502da1d7455d8672826323c43c78787060604c415981eb0e6e0c520dacbf3027206ec2618506827327445f9882b17010476527806d0606017408e8a57057a13f208ec13914a6047209cca5511e201b435386ad13421a0458f813311e21e1415f8a530606017440282bd0a6e14f419f83c7046626142e48b2501461e0c20b8283040d01b65298a5500da1a9c4ca8139036a06ec0c48303000218da0dec9e304d106ee52589a10d0216fc55988fb0a8d04e64f98819117a041c4fb813912c506d63538a5500da1e3c5298995027a01740da81bb0eba08a20ddc6a714aa01b43c78a53132a04f40c4830300ba06ec5298a5500da1a9c3c78995027a062402e875d132a302451e8a13178623c43c7878706062edc5c285c5032a26b44ce816d081e22dc22981b3056a216422e86dc8377295c25d8859086213340f387770d0a1d740c48abb143606541178a3d006a0b342078087037606f4466836504450c5652b8a1308fe1f3432b82a7888605b43bc4229939207bc1de83bf031226540008195006a2cec11f85bb118a28f452b8b85162e272c50989970986106c22987830cd1088e11a832f06f107ae20d89aa836b26543c787870e421c54392870714ae302451e81b394ae23c420783eb116e1edc4468443135a21743698a64827b1dac52586ad13421a0409e8a2705a20c5c2bc85a9055209cc4e081f909e901b6036830314a60624000863680db06cc036843914aa1a9c529876b14961ab44d08681163e16fc139813d144e0b4411181f9062e06dc18a85a90c5e18a43de89c1147a13d455d893f12860a9a0d9ca5514a61dac2e989f3103222f44fb813912c619fc38581b3045101b65278a5514a60c0c02e8451077e0ef4280875d03121dac11280010aae00d43ab806d036a07aa280c6a714a60c0c3b5805d14961ab4112871d0002243c2c784fd16ce295c3ab806d11e21b3c1394451949e2954112850b0cf61144280434b8b26241a199c81703c906e66c18332823b22f409c876b140608a408e81b906951cde2de845f15891a9e2a081a114a60c0c0148a4b000218da30acb5d11ed17ce5ae8ba28a8f292c35388da890324c4208436994ae05c4240422990320da4501836f04520c521c2c6b10f020e1439b431382d612ec283411d823a0c4a199c5f30c290c662fa8546827726cc4db4139827604e4199431382720c64189445788ae117c283492d81461faa493c38919d924661128a9c8a57293c234852a922b293c00b89d6841314141044911949e0c145d6490d8b56276a34dca4f1986138434d425184a23942483c5f516f123de66588f589c22b32477c5f11bc637aa1c8c391149d238e4ea883691bb1ac44c548d19012106c45248cf901222fc453407383e6014403948ad871201aa2f0cd830bc10cce3b58332914308cc1598a908b63))))) (q (q (q (ReplayFast.packedGroup 6 0x17c231bc8fd11b901360c4804c8c63286c17e87c88c5f0d64113455982ca29a2113c91f16fe1cbc1a982b7067e156472582268c5b1e742374185829e0612156c927055913c631f87468667293448782c485c31a7417042bf995a317466084f1149e292c3448a8c836f19dc0db41fd85d61dbc16141a995e206a400281fc8517286c43341b78d5206da0d4ccad149e330c27081a8821b2f5c14589d5195a2f5c62e8331196a292c3ed8333021a062a0fecc5d17ae0afc0fe4333995a2f5c62e8331196a292c14583330fb506a60d48af0884305b42104629802e00641ef46198fde293a30aca4f02d60bd428d8b5287a30b3c1e8460982c21822024c3f100910a5e19d835d073500be1f8802e816302c411a40c581260a5c1fc80c48c27016c562888b17a5184650c8a2a851732b462e8331196a292c087828b0c1b2b3434e8cad0fb62b34170c179031509f613e82e08c131f740f145e385a618722edc82b08c917462c78b668ab7150443344f78436084c2bd44c1977a183a021c8970a6a010a25eca63095a225a230c2ab078903865f680e0884b0a9452e40e181c217d435043d185ae22d200eca4f05ee083400e801f01562a8444840e1995a2f5c29385f901c10c8e40c89d085b72cc411b42af8e1e1f442e8410990ae3752070c2af0212038216cc2d90849094672984bc844f39e42a28250842f123c39785451cbd07f60f284f081eb20b44e840e1995a2bc41e880e0813729644168a090ab500ae52980f514b2295447c89e300560b6c0c484f7044e032a026c1f305fa0132015c02b01ea03f4529402b81ea296452a89e3013610e40fe80f514b200ac37b86f5147907f627b8a528057085c5298a4b14aa268404d8439005621ec52b816b05ea03d452c89e30d0218d425d84f704361bac230883306460f9c57d802716a607f419c84c088c310e410d86f712fe122c3ef421781ea296452a89e3013610e452786eb09ee294a04dc0f5013603f4529409b81ea296404d882d14a5026e52b80f514b229544f18a4b11f2268404d8323042e1c7c28f821b0dee1bd452782f502d609dc5a98a3d10f2118456545c791f22bda2dec2fd0a21026e52981a30342292c07a8a5914aa23e404d8a3f15ed03f652c882d120a03f22ddca53141216ea291c38f056d13be4008e8109dd145e11d8b6687ef032c1fb44e38a2e0cc21f2ce810ab103d607a8a53140508160d081a31709075e10281e2839f051c09841a98bf2238c3d4419f9c961fda0a0c343046d048e6f0834b0fca28d41ac8dd509c5045e21c886e81eb00ac17e80cb01ea0b541eb40f5805614cc0a081a90a82068c07a8a5514961a044d088f1132224c41dd40f587ca075c0d18a55101200ac527874b14a606a440c85370a82050402d85331496032c34089a111e226443ac8785136216f40cf8523022e19b45de812301ea0d943f981ce8b7b22ec3be89f087cb294c40c88c883af294c0a0802b0a66292c43b81d7132a28f20ebca53103223220d4c02b05fa032c1f1411785fa01ac08b841b03ad067e1f28a4a828300ac17e80cb05aa0f5c0cd819f035200ac0658533149629544d089f30d020bf416a83d703461c9c0a08a5514a600ac17e80cb05aa0f5c0d1853314961dec51385bc8283262c3f181d9077620145a181408353295c527806d02610506525877b0352050408e45bd932a15e21f2c5b70eea0f94318409994ae05ac28d85c708c202622cdc90f12fd138e72584e28b0728f43ef454f8a9e2d82271cde11cbe37ac2378a3510021cbc12884e28a9f0fbc1fa8a628a471904321841b0a45094672f8e7b1cc60942015c02b14a9079e25d81e686cf26e41b380448a47028c5604517911e11c2271c35309c513f63a48a3c80ab0974447805489df0d4c73c84e38682156419f44819ca21202262cc7b129d0d3e1a7872c897b0d3c734448f92d21cb2240c9691cd111be6f88e0488bb37bc38d44519bde38121f5c6cb0da10f162cd86cc8017002c36643ab9d5a1cca1c7cead14850d4e7578732867f3abc52143358baa11ba15ac0d105690c564e38a4c86031bb419f42dd85ba08ca154c4ef114107f628f883083ef24cc24041bd8dd606f20e7c919149d06963c58a4c821f06942a740118212043a006c00d002106de07d83c4834b0cc41a9419d811215aa02ac05516d906664788997135a264a0c7c4ab0e25063652b8435097900ae01580a714a504f628b830b066904ce0fb83c680db293c0b58a44805701b45278a5300561ab435886b3149604cc46c85e3135504ce182805b0e0e295c20186ef0602028c4ac841b056104c652b8755097a08c2015ca531406294c0368a4f026604c4016805b060a2014403864d117a2ec4000837100561d2c34c8ae90f0618643374131831a294c27e806d0266202440288070ffe292c4d08723027a295c478827313621e143ac87690d020504326800114f21d840db881908ba16dc098862d098904c609883a1112e0dba098c1b7007e016c527830509c61a3c3cc8523026208141c783650e9904f602d8a4f060a05ac25d865f03c607f425d8a4f0a3605ac18282250336067c1d58b5304620d940cc4133826601b4529876b081e184c38e8707149d04ce52b818d11e22bdc5258b1713662e14261806d149e294c18282df0ef2057c1828c07081e22fc011816f07d2) (q (ReplayFast.packedGroup 6 0x14e52a81af14ae014c0178a53026209a4224890a820720b452682fd0976016c1b281d7050e1abc35485111436009445288090205075e4d088f915ee1f8c40489a1149a12ec02d83650162040c00d89030cee05b40eb4239949a0694151890f011a01fa081c82d14fe225c17d85bb135501764088b1680a700bc07a8a52805f29540d78131035e086413c802f149a292c0238a57035e216402e850b09f60efc199890f0d5a29e41c485bd0ba100be0818a4d00b6295c25d82fd04f2292c4d08a53035e011c02e88590a1613ec1df8333121e1ab41c4876f034a01942de802f004a22741f88b67139608e4058858f100a18ac60c8151137616040294279835e011c02e810314ae04f65d48257149a04f415a424d949a0bf442c890f058216f450d414190b213d2099c8c5133a1892081c05d008e06bc52b850b0432308c27d405d94aa017452b81af028209340988a53008e2adc29b853d056a08844ca85790d0226843bd8541063e174c4f988190596040c37386a907c219d438582d113221c6439f87390e2e1cec0fc83c10391017612681af0a8205043ff805d0442294c5f989d10bb60f3a02ec1af049a150452682fd0ffe26840a0877b14ae06245298bf313a220ac23284b1079e1624150827900ba04ca126c1af14ae011c55b85370a7a292c12682b4859728f440c88c8856b2164526804d09ea0bf40c484bb00b60efc0688087034a0ad41e38365065e0ce432781f106b62b1420b8320849b294c54541198d660e1207fc195049a139436b83728093293c28d806d178a12ec347859102322f9c07f8048857f230c1d642bd84620cd4371424d8a161e6c2b48754825304a424f8a6283cf080c5fa814f049905060d78131008e295c0d78859057e079c0d7854114a60af40a08a5303ce0af452b8268828333b42fa8d8f149a2f5c2748c7309c632b415581e90e122c145b98cb51982332c62e8527149618342c98bb51d02378472f85f10d9a206438885ff02821fd446442bf8c9a089e1df8568804b293420d88d9004a184a0a0ce0b14aa17c43f28a3506b2089c6f58dd714062fb46608d8f18ba292c5eb8d7b16fa050432e82be857b295452589a1035e2fcc4e887ff105611942a0898d079e20544ba41e794a6079c529832283cf011c52b81af10b229342c88ab705fa0b4c0c48a1b059609a20a0ce0b14aa17c450187e501c228d46eb8deb0c5d048e50d85e2808f011c52981230d2e29544ca8819117a292c3bd85d313e608844d082bd13ee15e439e8b43046619d40a04047949a06bc02381e705fa2bba15ec9f310a5079e529869d14ae22f4526837100b606240f38a0307120134108c2fd0c25048e5eb84e9195a0aac52a804714a617c46f0869d0bea363c34b8dcb035e295c5268c7309c62c1410c82bd18ba149c7058a03045a22f45f68123103222f45258a4d00b612ec1c4876f16520dc440483990c520842091cced03d22dcc086870906961b34255845d02463a041b8867e8423292c3568a4d05fa016c25d8a551032050c1a18613048605840d286091602078c152857104210d0e35687810bae1e3437c8bd0857b0bf410c82d30d9e06243bf4047808e2952134ca4d05fa016c25d8819117a280c1c482bd165206941b8811b101222b44458042808f1a5c1348a53103226542e988bd140627cc35386cb149608843bd89a10d022d0c2bc82330cea1c2c1a18046845b206447c89e1045a2322367c819117a16442f18371114e286c404825284d32f5c2748cad0556295452981af14062fb470585411d0217c46f0869d0bea363c34b8dcb1cbe295c5268c7300b60bf42718b050d96292c62e852704d20af4339806511fa1be44e6426999da07a45b9810d0e120d2c25587130fca28d41ac86cd1baa37ac11389e1089209a2366c81916921fd446446cb949a0bf445e8a530d3a06bc52b8189009a16440d28371158a307c30946c7900e22f451e85cb104d124e3ff84928cdb10bc33646a793e62084436469d94a60c8a34bc131035d108e3ff84228263293c17b8a57149a197c42f806d033604c22e1ca5913ba27ec2e1468f952a1dca013ca4d09760e9c0288027052e243a0d4cbd718ba149c6618cad035115de525858b0aed1a26527820d05ea05ac0028ae50a56028c0e4401d802e00722a7c32f0a9d19fe1af8a4d0abe0bf4314825302c2059c33f41af94a6296440e8a5701ea29544f0891d11f206bc5278afb05ee2a5448a8365072110c652782f70976016c0b585e31222062407f843106722b121c8ca4f05ee293432f885f0976016c0b5819b052e0e44118449391aa124a110ca4b0ef60882342ca4d02d6157a055c0ab17cd19fe50d86128893293437f87010cfe086c504882d11f22864452850f11b22b1419d84491342292c27a80d10bc511265268ac506760bec02d82fd10f616f450d8449004b009408a467f8ff60c22326c64d1499112652682fd147a112443d81a50c2519ee2c487ba8cf31c14381405580aa2932336c35f101d19ae4048a7e89eb29340c485bd143600d2110c6af144d077e11081df09e919a63f687948c0b293463986048cbb1ae440b85ea8627293452b83130261181640586c6813729644168a091632026a153ca5911f21812133c2a708b50446526830504ce04420c2c15f03091936487865e8c83202c525463f923e) (ReplayFast.packedGroup 6 0x2ea429e82b4824f03243b58133004a23c40938a4b04e6268434089b107c1049e0648a53024e1bb43778a3d081e22f2093c0c9004a294c0ad813f0146294c064815b0d621acc6168bed17ae31cc16c84e90de6293440586ad18be149c0d981271b1e0afc6bd8add1c1617d42d983c5069a1c240c48a4f0e0e3974182805b1986041c72580250a8a06d407e800104ae132c3f58de10832105c1748829051204bc600413f827e100a0adca4f149a0c1406481890b9a1c1c72e880b00b6049c6c78bd718e60b6427486f3198617d42d983c51c960094478854514a606d40ea8d7b0db6382c384815b0ce20c042f584c304e6378462f852703662b74174882905122fb4501415b8192294c3b587610002056c526805b0f06106c158415b827e28f420788bc827f17244178b24825f04bc1418314824f009447880c914a61ffc07c813b161d041e01288f10192294c3b586930ba611fc45e88190c3627cc09f81b107621cf4083831706e2293c526805b060a049c404840e80770e9c01d8b8a824f29544f985d30ed6180459c83b110e6049c0ad824306ca128c1bf41b183e22c2c52a89f3004a23c400485d30ed6180459c87b90bb206f42ba864b0b521e4c0d88ae7111107c60128a5511e200242e9876b0c022ce43dc85d90aba192c2d488851111077e725818f06a506f64f9859682b7009452a82f913e61cf209cc7e50755032652a802514a604e44ca80c91496088443b8a1f147a08f20a0c359033d032652980250192201411e40c994a6009409c89950282032420788bc8283294c526802501fa0f2c6bd8bd709d231cc16c85b3078a33b4215880b027226541158c5f0a4e056c5b985e916ae077c72581bd11e215142fa804d1cba0504186859f1b1e17ac56e81f1105229bc5f68a0283e3382c6f082e88283294c09c8995059503260648a3c810f152422d404d949a016c0ca818904ae0bf40128ba910b20c840a081a5009a115c03284cd0c62286c1b98087046a11140f881f50a7a153a1d4c5490c690a8e6f58801123e0942064c97b019108ae47888770b0508a62478481054504e652983cb027105ee2d882e88273294c01280fd1c1617d45278d7b149a330c0ef8ced17ae13a452a8e4b0a8a23c41f28229134231cc0e682d91b1e1bcc115870916e62b740368e5d140605ec4f983a917da079409c88291bc20ba2036c85900d9102e0128a5511e226840e68d8f1af633b45eb84e918e60b643798b7315ba17d411587091c9637840fc8a0f070a28d43f28a008453294c1148d8f064508a65268a53004a2954525840b1cba33b45eb84e918be0cc41158d7b0de62dcc2f4880b07ca15147258e0b0bea2b746f082e9105208a463985268817062432f8a4e87cb009452a8a5317861bd437b82ca85a31cac51a82d087c3295401288bd0f4e0eea1e7c80907e229b41028558875b102c202896d0fe612f21a9ca0f06a50eae5078a3504f10e1652a8e4b0a8a123c168c80105470a64160833f056d094652a8e4b0a8a0b4210bc25114aa392c2a2821705450ba606181f9141e1cac2f882e885470b04151838486b72df408b406d949e2934036864c83bf174c45e8a531032077c3bd8b39004a29540bd8b4685f3295447885a883bf29340ef82f914b2294c6e585f11bc231cc5eb8c5f0a4e0b6427485b31496202c0ad83c519da2dcc1a683230a0604942fa8d8f1c162adc0128a551c9615143498a0f1af62b745bc87e5146a123c14c82b7067e0b0440086cf1cb9077e17c8a59149a292c0c482fd174905860b08ab903bd0be601289e7120a294c17c86f50dee2cfa1a9c7e5146a0cca1a0ca551c96151413cc801091e09e20bbc8bd02ee116213cc2790582148a199ca551c9615141994225949e089417a8bb885a31fdc73a82d085530aa41a942d18e5e0b441ad42a18186045c3168a3510020b040ef8deb141e1cac1348341054239d431f87f6820b293c52682f5044a295c25d818d17ee243c082413393de04ca1c2c2691cea0a8415b435b854209a415b43539cea0a821a2c1a315ee292a1a1c1730bfa0e8424e43359bc2077a199c72b09dd067e5bf872f05320adc19f819f05a10ba63f28299146a0adc40082c1067d010e20d88d50085071620582e903890c86526819b0b790b6627484e314990956526857304a90b4673d83e4858339e41f242a99ca6398a151ce510d890a86740851c85333a041a942799d020eaa134ce810a1907e65da845c83bf181c22e41af895611720b3cbb50e210586303871282b72d7414c41478972375a08bcb6b1bad043e3448a4c82070b6452c40858c12293202ac9d90551014e2178116808f24c40ef402f80aa31cc1a28695149a2e8c447810e804b06bc09881af008e014c017808514a620b452b866d149612bc42c8a4d0abe016c17e81a102ce05b40b080f5078e295450d88f9004a107445282c5130e28643f3815b099222ac13481ef0f1e13f4294860b0cc902160178a5511f206bc023805314ae2164526805b09760bf452980f5027a292c4d0814706660b14224823b050e21ec51e86770c420efc04286090205051e52589a1105a23e40d78a5707121bf43f3876f0d5a3014137815b04d207bc40287870f1e29940fc82d10cca15c433b858f028e145c2c1404d809a2932134c9dd13f6276a0ebc1950dae08c2091c5910245))) (q (ReplayFast.packedGroup 6 0xb643eb8acd1af620a470585f11406247c5f68deb03520d6a01aca4f024e089c52a804913422934182802511e20f3c0648a4f09c232b46618bd714aa00940248c7305b21f5c6768acd09d20aac18e870f1822363c2c98461069a150c093806d1cba382c52685f50426000462e852714a60c142a280350d72152c34d8de109ba2d6c15f8b7d1c960a8201ac0c9149e13846568cc317ae2954012804918e60b643eb8ced159a13a4155831d0e1e30446c7859314a628144168461069a150c0938e0b00da293402d85f50a16084c0008c5d0a4e268418280690a2a14646f082bf1af620a40618335025e28d42978035098626b44d880ad07322ef444b850f071a05c44bd80b502e2142c5278213002e007c0498281085a186412482eb02da05444418647088502d60c5869b16fa045c6f5863f042e00940248c111b1e382c0008c5d019229546398a5317ae17c418f8a03110a0d545f6852d05fd02b61e88be280d300d40128a55149a294c5278213140a012460887af06ca20b4093806d044e016c00089a1060a130c1cc8bbd14fe225c287860f12f6028c2c6889f088619f40fb8003046a0cdc50d890f082615dc1e34035804a295402489a1107223c44c88a5313c20c7c45e826508b2172c30b88d70751000652a802514a6154c0648a4f14aa009402489a114a62934182812711e2084c28586c1014e02d460b8beb0d5a09cc4048b990ef205940af836514fe00045268a4f004a0c1405a80490192295447882730ef2057c4d08beb1012305c10981270a161b0452980f900d1000607c8001044e065401a80ad096d02d60648a55004a01245278a4d060a029c3838e5d0bea363c10984e117ae13a465682ab063a330c63982d90fae1c3c529812719da178c577856d159a382c2c983cb1af603b441480c30815029e4788bf0809301245298809081e22f2024cde10192009452a8545149e29340938a53149632b46618bd718be0cc43eb84e109d20aac18e870f016a03d46c78461069a140c70580a714b2084c28586c1009239746bd8add0bea392c17488290c0a231a07cc5190a2a06241698001045e089c12b84d909b6041c1078235065600d2024ca4f0426216402440f581ea294c0128a5511e21ffc07c813b161d03d605a8a59024e03245278213149629341828aef01fe39742708cad19862f5c62f83310fae33b456684e905560c743878a53079635ec2f08461069a150c28586c116ae0ed4705802514aa15143028de11c962bc40bd40b594a6009405a8a550aa502d60648a5502661f9c5268a4b01ea016c0128a4f14a620b427b8a05060a049c478850b057e07bc0888a4f149604cc5298a4d024e0d841ae80b4822304a428a851909ba0714083812b02be053c3bc827d022104ae0648a4f004a294c27b81270a161b041b28235091a293c28c85150a36294c0938a4d004a2954478896d075a235c44b8bdf000e130c1ca4129949601a4099411182221fcc17d8bbd073a12b426f410780b600ec095812915f102d60c482d3045e089c273820f046101a60648a4f004a294c41684f7024e142c3608a4d060a152c1b282bf00b606241698195045e041c11384eb09ce083c118832d06560cf453d8235117e00ec5148069016a1082099cde1149a292c07a805b0bea2f5c27480c9195a0aac18e8461149e13846618c5f06621f5c387834d0a06363c0128a53105a13dc0938a5511e233b42f18b5705a6034456683cb1c16237c2c98d7b1052030c0fc812f146a0d6407687530afe2f8c0998e5d086212ec14b844b03ad04ce1a0802481db03440ca82d300b6293c182850b09d6137412b84e70a7a2f8c107823107e20cb41958a1714f60f6424f8405007613cc076827481eb03d45294109821237aa097c7e50be1044652782130221049e09383cb14a5049e52a8025024e154c5294127825e04cc2fa8dcb0192293c2708bd709d232b4155831d1986049c3eb870f1af6363c56e8b791bc2294c2f887e508c21b6c2f481af117a0dc4526802514aa382c4c0840f146a202440383590d7604fc72e8384827f293c109851b0d1d04f651a814082672254529412f8192293452a8025025e04cc09e8e5d1b9617d46bd8a4f09c233b46568cc317ae317419887d7159a363c4148b5909d20aac18e8b730372118436d85e90bc2058463985451c16294c6f08a030be237ac2288bed06ae247c0d4835916fe2df41a782c10d4609a41aa82a9056d04f652782f50426146c00e8aaf072104ce2118a52825f35ec5eb84e9019232b4155831d08c21b6c6768b730bd2293c52682131b96138466180251c16049c3eb8acd037217840978d8f0bea20a40b08b5914a637842f886cf1bd61f9472e891f146a2dfc1ac8250825f2a2c529412797ae31cc16c41118a9606144af881a820f089c0ca88590eaa075a064ca5501921dac099802514a6293409386e5132a302451e819900b6103c45b81070d6630b44d5841b11ae04bc526812701921b9452982fd132a009460481070d6626ac20d82b30f9a30b44788a3d05ba016c58f8a4b0312284c3838267122e000441d84c3022104be000875d0cd1041e5298127132a00940648c09147a103c45b8a4d00b61b944788b1f149606240cc8a13020e1dac09980fd05fa2e2458b83870ec2171412b89b10f6e2994229816d13d6194c42e8655027a) (q (ReplayFast.packedGroup 6 0x2ad4477846e810f208c5b2408585a6065c3bf85b48107294c35489aa80ef1ec44a64075917a19ea034cacd0cc601b2026c9f30ef61a045a1811c8093081c012400b8636002a021c18906890006529800110122064594402f88b619540b68a68800300040128a55005e012452c8a5312aa1c0437f8a4d16ae26840214049805e01240268025019229544788219149a0bf45ab89a10d5a2e6416f87c500d201d4212404d809200bc5268a5319da032452a802516ae268417e82190a1623c402d806900ea0924046804d0432142c42c823904990136064850b0432009452a88f105fa2d5c4d08bf100b601a403a82490baa01dc5eb84e9195a0aac63982d9160a2dcc0f485031b1e01346bd86b914ba0b4c62e852700da20a456e85f501860cd472e8e0b0002284c1218a030be22fb46f087e5027a247c6f5811716fa03845468cc10aae07943e38a230e521c3203bc02516ae29544d08001036e101c0214075984201f403b81a31732078a034c08300f6078c54081a31731010e41c8a3d0085013647887f5112608143e24049805e090c0248a4d16ae22f4000802514aa23c44d086ad0ede1e845f582730eb21f8c14d8a3d0d8e20144d884590b9605dc4fa81dd06ea1e1c35b4049805e29345298dcb19da2f5c27480c9195a0aac52a802516ae31cc16c8b0516e607a407685030be237840928001134201242fa8d8f0d72382c0268c5d0a4e01b41a587e500d2016c52a8b57063e00944d082fd048623c425d81a5010a068c56b82050c421d644d88677147a1b1c22c85ad075d01a672e813d123e37ac5ac8829057e35ea026c0c914aa00945ab89a105fa0864478818905a61f144388b990baa1af435f8b34809323c4503882313c21f4c50c89930087081426187c4805f00040128a5511e2010c4d08a4d05fa012452a80250086000401787a10002294c339404994b2281c60881b708022304153805b14321c04536850f040a1f7c26189d300ca0b9417d816d0a9a246c221403b917a2064455402f94a600ec67688bd06e2032452a802518e62f5c0178c5d0a4e280c07a8e5d015a13a465682ab05b22c145b981e90a0617d46c78bed021a164c6f08e0b0a8a0afc6bd88291c960ba201dc02514aa010c4788bf0805f03240218219005e142c52a8025149a0bf44d088f105a6062412b805b00761ab460b838917320b341e3853d038607040f3820a8077032452a80250086293417e805b05a6062410c802f0a16268447880490076168c096889317322be435e86bf038e2b6430f4049800200945298a13005e032428580430432095c52a8a4d05fa029c1698aef0a7a079c0c483d701a201340ca805b134223c445e83711406103c4c0839d0732018c40382fb173208d4337804900ea1af400285cb02ee055a024c3df174e0e741cc82fb098618ec11d882f0bca0af2021c001004a294c526804914aa23c445e837100d219cc501836f0d161be431c81511472010a024ca4b005e000401280c914aa23c41698a5314262934024802f010e17d452980c9149a37845eb84e9195a0aac62f8331160a33b45b98d8f14960afc6bd8add101631cc293806d1052030c09781e90a060cd47058a3506b202d472e8025015a0e12024ca5912aa20b410d8a1911820124495850f14a2103c2bf8063117e0d9453d832d065e0d4450d40b58432216409140878646294a017c001004a295405a89a1005e1e845f58a3d0f02294a017ca53140602d4076881914aa0c7c0008025117a23c41b8840f1156260446b80f5005e1aa44bd84650d8e11644308086805f02d452980ed1b1e20645bb8d7b1b9617d46f085f11c162f5c27480c9195a0aac52a802518e60b645828ced16e62b745bc87e503d2140c0928a3506b200041168a03117a0dc407a8e5d033e247c6f58b59105222ac46b81ef17da293402d831f134223c43ac8b990bde0e64566836513aa00ba07aca4d00b60bf41ef82530642286c44540ed94aa268400080250d0623543e7843315521192036c5f300d902d645e8a550002009447880b5149a294c5098819112a0dc4339828f06de2c9c34580ed14460b6c00180439032016c1c482fd00d6222c1b28235008611341cf40ed8c520e2410840b58bea2f5c27480c9195a0aac62f8331160a292c52a800114b6372c0128ced043207a45b98e0b149a02b452985f108460afc6c786cf0a0635ec72e8add16f2063c6f087e5146a0d641c240ad800229540128a07104627843e98a19084d01a6000878114aa00943fe811900d101b647a806c80d326cc50988f113222624401856700d20152036c6ab0b9d0196526805b1536117c03240698d161d8a024c8ed0c8a187201ac5470a020a52000c02514aa294c2a980c914aa00940248a4f13422934182812711e2084c02d80010d5a2e6401a815f04fe07840f1807d054a297201ac0c9149a01240128a55000226845f5880911e21ab45cc8a4f024e142c1098a53006a145428c80ad112e0dba01aca55004a01245278a4d000226845f5880911e21ab45cc821314a61ebc1b2889706dd000601a812700da397467685f514a6378415f80c9149e13846568cc317ae2954012804918e60b643eb8acd09d20aac18e870f11e22fc46c7859308c20d342a18e0b0002294c5268d7b1052030c19a812f146a14bc0cf8d8f149e13846568cc317ae) (ReplayFast.packedGroup 6 0x202c62e892314a6037c05384c5160a292c5588c87190a0ffc1d78dcb0022007c0c5817900d6296410c8a550d921d3c5008de100020b5436f86d90bbe01742bf89ed13d2091c1e08151115e0f246bd803102e501764058a4b0022007c0c58a530bbe04b46568c730636317449180df014e13145828ab1190e32141ff83af1b9605e40358a59043229544d086c91c961d3c35c8a011bc2382c00089511af600341b28031032a294c2ef812d02f2151c0028a59043226846f0800105aa32b40a886b511ce091c09d8063013633043eb870f0bd2049450780691b1e1ffc02e8be880d3294c2ef81791bc233043eb870f15ba2de43f28a350452123c48f82991bd60adc5ac833f10520b04034880119da397472f8a1311d6251c333419582e6060c031410f99861f5c387834d030a23c40e681971b1e09b46bd8add024a060c1b28b79141e2e144c88b990fca202451a8897021e0e120c2c06b14b204c20b9c54714b229544d08e4b025a32b452b8e5f09760ce409487d719822fdc0b5843908ce12fc1dd41299c161c3c2f48125141e1cac14c82b7067e0b044008a350fca2de456e8a8b1b1d026e1308bf917ee033426a8bbe80c7294c4788a13170a2e64404849c802304b40358a591016292c06f8a5513421b24725874f14a6280400082d518ba321464386df156231cc1ff86d9106e0a540b9809b0022294c50a8a8702a215fc0df83af103206142684011998206540968cad06360f4c2fa800114b208646f08a531c160b54491857f02522064053801100c622bc2628d8f0f8e35ec3eb81231cbe1c3c56e8167141e1cac14c82b7067e0b044008a350fca2de442788aa80c7294c09683af09a2106c46c8062832b06540a88a67103227da0cac21914aa268452981bf0332142c094819509a220620ccc1bf14aa294c1d788190f661344301885b11ae259c1db419583b6074c3014129825a106c46c8062813704b410c8a55149e185450a8a8714ae05442bf88f103b101ae06f80011016292c558812d190e32141ff86b900d6202c525801f0316037c52a88f914a620b44d0800105aa026c3ff88d50b32032c53681191022293c09481708137007c35c8365013501ae41b817300d6293c1068194821f397472f8945128205c204dca5514a6037c00082d51016292c17e80cb021e1ab4143809b0305043e4058a4b031623e4529882d13421ae43a785c7173220245ea8a7f112e295c17d8a0502e1026e1eb809a80d7294c094882d04c60bf4065811f00d6016c20d810e832f26943fa88b9170a1abc354829b114d065616a86b90e9e007c50a8173011e29540a8857f134223e40ec41838d5a0a1c080417b905a296204dc21b041a026c527410f94a606b40e4410185aa0fda06fc0df1032294a06fc0df0e4e294c012810f142627441af84b51016292c52a88f103422ac46438c8507fe0bf402d810102f6106c52f417b8a6a01945118172821f294c0f78a55004a202c525810f13fa2834252831e821f293c52a802511e20d7c25a8a530342202c525805b0abe197c0b68a23110e05cc1d08897177a05c206fca53021e06846428c871016292c36f8ab10db21ae452c817b01be294c16a81830daa294c4768a548307060c52740df804a2954099835f0ea615ec50289a10b86277c1e088a5130e25f450c8a4f01be05c417d819681bf202c5258ab10e9e037c4434183841a05da0bdc9d114a5043e2a08a59021e1ffc1848a52821f150452c880b14962ac46438c8507fe05ec20d8195021e0bec1c981830332294c2a08a59090a068417a8a8505ca14940b68411088506665278129108205c4307818b0146032c08f84ca821f06542a08a59090a122c5298a550d220c1a06fc10f01bd065e02d865f0882090406f41958a8229644168a5282f7124429f854114b229540bd82fb14a6060c0ca8a5314b2202c525874f067220dc0b983070256293c0c2810e832b295c5028306830b23643a5418394a6150452c8c85190e202c52586df15621b643a7802514aa2414502875312aa277c4ee83c1114a05c450c897d110e043c1b4417b8a8229644168a5282ef06840dd88e082cb00ac41e8a6682b71bf43e94035837200d45bc411d995a047201ac035118d05064788b1f170a128c3244075894601d209fca5513420a4a09dc28509e2293a08bc5f3022d04e6527851b1529037e52a80250f26294c32b81830fe1027604e80d501be298a099c905004904b601580488257282452941299412294a093c4a3133e01d64d08c0700e9048e6bd85f500621c2208ec1170c820aba08cc20d17b5045e656870f05c20aba085ca4b05ce128c603845481fb2bfc3cb407594960df41b2814f0fb206ac127404d819a0fc2024c0fd0002045c1fd8a4b01fa00045268a55096a06844d080250d0227cc22787b3088e174c3bd8a5300ea22f440c8b390092042c120873d009a293c1b882fd00b60c3c1138366822f03f40008541022e000452680fd093210f421d8a2e822f292c0008029149903f652980fd004904462fa8166821b14ec2598bd88213049409c410794aa240443f40ff923e17e4084402b8056293207cc0c3066a04bc1d540f582c62f4a076c819051d038640c85dc8193382c384834b035e1f9406440ad824202b2064ca0f05a102d640c884d115502b601c83a715a9029e5978ba0811b)))) (q (q (ReplayFast.packedGroup 6 0x189c45e80450002023c00581510256293c10988990a3e295400989e10b5605d404b885b048e076c26b82370006033a031c04514aa0004005815100be293201bc0450002023c52582e7001605440958a4f0426226452a89e111f21fd40748b03133e1ed407e826b0496091c52684c3126200dc26b8098809b01343fa8426809b011400080cb009a293c10d808f14960b9c005815114aa27842d588bd0cf2244c16380e30322134c27680e70d0e226c1f88a7a809b293402285ab14aa018c47c89e1013e086c03a400b808a16ac52a800b00c623e44f0812b121a027c10d8a4d00e9002e2d5800b009a25cc594404d809a002c2d5897716510136022800b0946000452a88f913c2169c06f8a4b007a026c0478a4f042601342d58b171012201c40285ed06fa10a41d383a3074a01741dc84690a121414177855104ee028c0b6863914e5002e06f8a4b0136293c109804d008a295447c89e10b4e16ac0838555062203bc52a88f90776041c06f8a4b0136293c4f085ab00161acc1598a4d14ea08ec17a8931020a0c4c21b8a568017295406f85ab13c2011447c855506220f6c1dd81070002169c525803d0136023c16a8a4f042601343f1898b085229d44048389077224c453d85af06f621ac1d0805d094211a426b8505019e002c54f40ef932620244038a7b14ea29341d083a705ea14aa06fc09b149e084c026804514aa23e44f085a70b5600044d0847504e23014356826f020e0eec1888809100e2e642148a750b5e0ee44988a570155033e52b84790ff203d4235409b808a000416a8a4f0426013452a88f913c2169c04d8a4d05ea185447f80cf149a293c022800101be03ba067ca4b134211d41dd831101e2293c109851b05ea161c47f816b0c2a000406780cd0eaa12ec1b2810b007211a423c846c82170e044048a6d126e0412078c8e90d1a0464273804315ae2e6440489370b5e0262071c04500020e8c1d2805d09a6142407140df808a0004065409b949a397452b8a4f008a295447c89e10b4e000404d80450002032a04dc0ef14962fc4639808c809b011452a88f913c2169c000804d01361ffc04f8a4d18e6037c52a88f913c2026c04f8a4f149a0bd43ff8809043222fc2d5851b0c2a161c1ef841b1155037e52b8e5d019602362fa80131b96363c6bd8ced011e32b418d831d16e62b745bc8a4f09c2330c0228001024608640028e0b1c9603bc3df8c5d08e21f5c566882902c22d64507808d146a200412880df014e294a077c2f50a61038e28282ef07c5037e2fa8d8f1af6293c2708acd10522d64656869b14a62df42f886a4813f04ac50c890c813722fc2d588a680eb0004021810080d737842f88b54809b22fc2d588a70b56295403189e1100e201453a8131140a294a009c0450002004c0478045000205445334013881a011452a89e10026292c23a88491bf2000447c85a71af600c418889a10776041c0478cad18ba248c15585ab012a142c725800504320b5451089651c16013440487ff100e363c2fa85af0e12294c6f0806b149e330c18e84e1085a2f8c5388479070200cc03a8a0511ca29346398471014e1f5c2fc809b1cba2ccc49e81571071026e35d811d118e33b456e811110521a6c50780c3025e1a8451a8147054501d600082d514ae216419c816906e61594118811901022e6412c8466809b295447c89a1109a229a009ca5513c216ac04780450002025428588f905ce087404f8a6702a2103401e809b008a000452a88f913c2023c53381510b4e103410c82e7012a142c2168075008a0004047850b012a087402683f10142004a03ac8a900ea052a04dca4f0256243450c80df00460cbc196809a81bf295447c884d114d02d6000840d02a2295401180b4813f023c0228001012a259204dc0c70f4901de20d88aa802f005c00d857c808b01145278a5314aa08b2034c05b0146027c1b288970981017610983a7074201a2022ca53008a026c52a89e10d0a295c47985ab00ba22f410c82f70a82021452580770342293203bc1fd027e258c2c58143167213fc2e5865b0cb2109c47288ab026e05fc46b8233134e01da04dc727149901165298a4d0e4e1504099821902ee1a1452b8a050076157c0b6835f059e0b5c52a805b096a068417b810d0a16106c46a84cf112e011432a83a3074a1fcc1e8820307f20ff2047c02b009101e640482fb101a29fa035ca19121501a623482e7042a023a031c9e10256056a02fc9a1021501764f089f6800b0014526401191e2295a005c02514ae04d402f82ef06ed001652988191016037c0008005012a29542ea8a4b1562294c6438c8507fe0ebc45e855c800b04b4008880b14962ac40358a590432037c000800b14ce054400f8a551342294c6428c8707fe1ae400288f10776060c1b28b8517322644404889703ed00164058a4b0022007c0c5800514a6321464386df0db21ae452b81850976177c02e880906ca0d0c44b89ff142216e202ec01114ae0ce425d812d000a202c5258ab100d6296410c80df00020b54595813b14ce007c6438c8504021ae43a781830642014c0a98a8902aa0a7c14e80e301de03c42898078801704b46568c730636202c62e892314a6037c05384c5160a372c5258011003e062c0bc854700d6296410c8a551342392c35c8a011bc2382c000800b021e04b46568c730636) (q (ReplayFast.packedGroup 6 0xce034840d011e01f41d0832f14a6021c0228a4b006600a4526403380d2023c206805300fa0e841978a53010e0114525803300d220241b0835d011608c40268b1f14a900ce43e815d006602442b08069081a142c04a8a5310320cbc1d08339016e295c1f68373047e28f4526802d112e0a3c4228a308123128c2b78b8514ae0ce42ce4045865e0e8404a850b0ece00f453d837910120d8424f856f06e601141f640878d5a29345258a7b101205bc46c802c80fb19845bb4053881a014c034840d10121fd443e815d007a292c3568835087229544788bf71499014e04384c300a60cbc03e86ad0d621acc24b40878986293425a84bb14ae0a4452a404d887220fc4788a54808b0254285821307de0fd41e6804d008a037406b82e280fb2c5c52a405388f6121c0ae402d805a00a401686ad14a601ac0348a8b0742014c03583a100fa00b2029ca5717ee0ce425d866b00a501f652988190d5a295447889a1163e1e144048897023500b6034808f195a2fb42b982ab18e60954582806b0042294c5008de11c16151c00f83c509c2292c62f870710162e8452b8e5d0be61c3c1a6802d096a2a2c40c8b7706be126c5f7402d951620646c7826d16ee35ec01e802d15ba392c0b38a0f01b228d43f28b791b96022c3b3840d07e22c1c118406b80d2023c6568bed0ae60aac270821300d6295c72e8a4d18e609545298de1160a392c0488d7b0bea00c47058097149a016c182806917da01ac52b8e5d14aa392c0488d7b0bea00c404388f113421e143a5807c812f292c62f82e707b2202c5d08dcb0be62a2c2f8870f1b1e17a456e812516f2283c3f28a350e4e036203ec545011e32b42b982ab18e609545828de114a6293423484e1106e08d40af850703c6317403e8ba117f617cc2858dcb0052002a048c06b14ae2954526808700d21c9c0ea40878d5a29345258aff060a17343a5823480d701a428d846904260bdc3a5823502c609ec0508a4d0c9a12ec02d84350676078c0488ac880d302b452a874280bb1ab41738a4a8097294c5458a4f14a6021c00085f1009637842fa8cc3025a32b427083eb0426363c02e8a4b18be083c156892314aa392c1558545063a2dcc1a680691cba025c0258a4f14a6021c6c7805d149604b40008a5500d239744788213116223640358dcb013602d4122409797da00b412e80970fae372c56680c880d31c1c527405d8186293c52980870096084c56f805d0d5a397425d8a5511e226844c88b1f1282202409c80691789030e5278a53010e00041634087821a2bd425a835f154e00ec44b822307a1017602581970002363c52985f11bc204b42fa8d7b0246021c000812d149e084c285840d013601341df805d124e0b5412d800d023101760618c5d007a083c02e83f10701030e0968cad12460aac18e8a4f0002294c0258d8f024635ec2f88de11c1617d42708cc316e62b740b38c73014e13143eb8acd1052030c0878a350a5e037a043cdcb024a01ac62e800518e600d2035c001149e0ab40354035995a248c155831d14a617c46f08e0b149e138466180a7010e11c407e85f901d21f5c56e80350fc901ae7058de114a617c452782c715ea012c0918d7b0bea036c5bc804915ba0c745b9404b94ae0094527821300d6063402540cd917e03b2025ca4f0426033416a8389044a012c20f40cd91d20bd4066859a826322f434f412f85ce07cc5ba412b8be2294a094c0250f4e2952040c0cd002a0202063c2d5005618f2005c5f1001604a2009c0c7002503e607c800b05d103be0a0800081071abc04140a581de029208ec0ef0b41005e00c80168087068402140f181de03c208cc00b0e89045e00584b68223146c519410f825e294a086c2130016232a085c02b1441041e00587c2820b00ac53340e181c2294a07fc02b195a0aac18d87bf18e103f6656811681eb07a428140e78e56039c16080f5056d0126639812d195a0c6a015c02b009103d61c7800b067d03c63088a5881df04ac52c40c980160322074c00b0279039e005829881c7002c11440df80160cca06dc00b03bd03660058384815b19e452c40a58a562962051c2bb14b1027e42a8a588137002c5dd409993c2296204bc00b0f81023600586c280d7002c1e1406391f22962026c00b08e5011600583f2806f01ac5294013846219440ce400b808a000416a80450002002c0a8804d14aa23e44f0809f149e004c33b8a3d047600dc0318a4c810f248c23887d71c16294c6f085f1014e03fa031ca57001a073a01bc0450002013452a88f913c2027c527803714aa278440288071242294a01bc03709a60b1a01bc04514aa23e44f0804d0ffe0004047800b02a2086404f8a4f113214e413f8365048e004c52682f518e619dc51e823b101200dc4d0806309ba032c1c88e5d0119018e00084f905922a3c06d80d90346243c5838b99014a2f32026c0450002295447c8013043226844c58a4d030500de3fa8086802729544f0804d0026295c4928a528027004c25d8a4c8027011400084270ffe16ac52a89e111f201344ed8037011e04ac0058a4b0a3e2024009831100c6295c1738151149e084c44c8be70272005c2d78b4b015a106420b8415093e08241d9406394aa2784026892514a5004e52a89e1009a004c4928a52802701140008a4b05ce16ac52a89e111f201344ed80630f96) (ReplayFast.packedGroup 6 0x301c1be4023949a29540218031149a0004006840d05aa023c285821914aa128c4d0802314960744324832f065a0f543a8886900b20202019c49314a500c6000810502a221340b288a6805b363c013400b800e086407f80011b1e048c7258ced011e32b470585e318ba378412e8125160a283c5b980e70016009e6bd8318803301b4019401194aa392c2a280328017200451a800980d6294a003ca55149a006400380110d5a2684018800914ae23c4020875904e6209437d89b100b6294c50985e50e92002c4218881110a212c3b8862517ba1d82005c3c9099e190a004c027064200c4005800900020fa41298868804f001c529803500122014003880713b20c84034801113421ab400c800b00a6000447e87a10cee131c1dd816d10d20bf40138479005900d651e85e514a620640038805100e27645394031800e00444d088090c6e19cc5294011802200c435886b3053625ec59440318002292c01e806905ce00640048053006208fc2c881870716053452b8035094604bc02688f101de0d9411a87e310122e0c14d804500a229ea018c00114960064005800900a60fc45ab8365008a015402f816f0fea29ec028881914a5004600080691496002c0188011000201a4005803114960064029805d008a015400d807300b5004658b87f5100a201c03d8a4b000216440c38011015d01ee5ab801900160024029800106ca011402a805f0b8229ec2518b6f104a0142039c05300120d9400c800701620e6c52b8a5305f62aa4201405f86520a3405d4055807a01cc11a812080a322fc455404586ca225c5294031949600f440483f10b220e2c40f8a568033002c00084c300320fc40f6823f0d5a1acc24b8a4d06da0dac1c54019898600c400c8a4c8063292c13988f114ae12ec52640198986002425d8a5711e209cc000803d000e014c00c80e500621ac43398a5280632c5c3c28805100e017c4ec8151029e2a441b28073092e0ac40598bde803312ec52b88f1009a130c02980310032172c41d82b3132100c6261800700a612ec52b804d11e2006441d899113261ac435989d909fa294a00cc001007a128c02f8b2106f9002e11d8009000e01a40478cad00a600645258c5d1342248c155804114ae397c0288bed14a6097440c8b0500f620243fa8805100e28f46bd8b6f164e130c6398ba10016000c1d3801700a9002e0008031011e37845298e4b0112087c2fa8cad16e22f5402286b9149201fc2f986e9001501ee5298819165101561d7807909a1014602880191496001c4028807183101460b788d914a501064d087a1147a2faa00cc00100d2023c1738089043e08ec004800700a622f452988190ce62ca401d898106e203dc35888fd1012006402a8a4d02a22a4c02d805f049e14245cc88970a6a0d94101875100f60c2c60a401994a622f400380090ce6260400c8819165220241b8805314ae29345ab83de80331be447e86b101ee1e8426389f5149a06240f58a5680132a2c5294007949a0024527800700a2000400c88f100a60d943988a4b0d5a26842df8beb173220241cc841b0076294a00cca570012293c000800714a620645458019119e010200cc819002e046a004c0190011017600086ad00ba292c57f80348013293c0048000802f106c00b400780a60004003823480a7294c0008a030076106c08f88ad149900ce2c98032809b01341798a52809b0134029406b8be2165202bc1b9031d014e15987f5170a267c52a404f946a038a026c82516ed011616a80008083295452982d50196048401c8045117a03ac02785d500062064501840f13020dc401d855d00820454403888310ca21844318a4f060627640c94045812a1034075404180821a6420d8a5300750106003806a806b292c0a7893a806720a407c4021900a0084078402d94ae0cec233402181f603cc08e4009800e01ac52988d906dd001e0038a8b14a5001e0198a53009a1fd40048a4b14aa01a40478cad18be248c155812b1b96363c0918de1024a001c1d08d7b008a151c5268b97005a2c140668a7b004200d420180410976397402987d70f02330a029ce4b09c21c3c56e8b790fca0d1c06c8e0b1469010605d805a806b1fd401e83a1019a0df453d8b9d1705008652b851b09761252004ca53009a011403486ad149a008401680cd00121fd41d08c5d007a29ec1be80b3173a29fa004c041005a01a40198045009a1fd40038a4d004200241d08339097629fa004ce5d18e604ac6e58d8f02463784092801f01c2062c52980090d5a106c40c87f51af62014403854700d2023c4558035116622ec4ec8a130f1a179c3b086230eca221442185b70fc213f448485f6805b00b45264021803e008452b8bf70a360ce425d816b087202c42318a5500ae11dc4d08bf9077608ec59e4041808a014c5298819000e01343fa83a1008a01f456180b314ae170402084a30d5a129c5cc407d874201141cf8a4c80a714d4526805a800f001c40c8a52800f01a402687f505da25e44c183a1008a001c0148a4c800f292c5a8849b117a00f420485c11156295418880b3083616142578483090a12cc2448a57021a12a41a48325000e2b4c1dd81ff13da255c494404d809a2064529404d917a229a022c80916522064529403380d2142c04a840d00a600cc05c80c1017a02fc1f689c90ac223441cb805b1499))) (q (q (ReplayFast.packedGroup 5 0x2b4200dc00107cd00660008306802b00042a9401380022472008c0010131003e0008b8c801b00040bd400b8002018a003c001146d0016000802514a629542a94001800229340038029149608642a082fd010900060078541000200145268a4b0a65001600785410002004c0028ced18e629340478cad14a6002c03680a718ba14ca005c00d14a617c400785410016065c0008a5511e22fc46c781231af615142fa8ced011e32b40248013160a2dcc6e58e0b10522d6401b8010802708640028c73149a11c43df80ca802335ec7258e0b005a015c3168a0f009d002e5298a0314a60034526800f0a82000417e80cb0022372c52a88190be2293402d8bed14ae397c45e82bf02360c8c03b80170016222c5b840119012294c40c88c8801f003c10c8a4d11d2032a007c219149a29540128a53000204c445e81a1096a0d7c1fd855b05fa016c2af82c314960344069816d05d6158c01d831f11e2012c20d84cf11ae04a450980650ca90036526805b001a003c04783a3074a294c10c8541149a068417884b50a1600441de855b05fa0a2c3e282c301a601bc1b282d7011a16044dd8093018a09245018a63013a10640894011801a15045268107087610f4145400f802200940068541149a294c1af84b5112e004c17582d3001e293402d400f977a00642a08a4d077a0054007828a802b0ef44e48a551496268401288f10a82293452984b5034202341b9851f02e2183c00a8a4f0bca020c17e82c5087e00bc2bb87928033041c21d843d0515005652682f50bf5004e5268541034208641614011801a2934393400d8bea023c2858219000a33b40248c73149a32b47058001012a0b54082840d0216003401a843900e2032c27c87bf0a7a14dc01984710046080c6c780f5160a20243fa8b731af6004401a843900020b5452682190196008c3fa8d7b19da023c656804918e600143df8471160a2dcc404803301ea363c285809502160034082807106e6054420680c70bea392c52a8e0b002a02040308127077614cc08080131496317456b8a531bc2006c0538b3316e20062008c8690eaa02a452b8e5d14f631745298de10022029c036403580020864526803d14aa00d4529881911fa01045268a55006a23c452b82190002216411d890f0201010651e88c8807b23a406540358a16000404a810b0a6e14f4101840d14aa008c40487f50062008c3fa8809006614f45268001001a023c285809502161034063810505aa086401a81890346066c15c815317320dcc08b815506c600f406a840d012a018412f856b003614845ea403d8102243c196832700ce2d8a01ac001149a086408040318946) (ReplayFast.packedGroup 4 0x33b452b8e5f001e103445f8e0b1b9617c400c80070a3e032c555801d17ce2a5407f83650006005c18e807916e6009c01d881311a605641d8400f8026295c52a88070012294c40280331012083400783a70032147c055400f801228f440387f5101200140098a55004a003c529803500520064003817f02fa147c0c0863503b20c442d78383070229ec01f863303f6069c0088479019e25bc23e85a5132226f402340118026083400f8a4d05ea00ba004c0050026363c3fa81231bc2294c000820d19da00f40108011081a22fc0168e0b1b962e7c20d85f1024a1d2c39a80cb155603fc18e8b73004e002451a852f0055004652a8011002600f45298023074e0e84234801b00260bd4526401b80362932015ca551c9600545b88e5f006d008e01e80210fea201c404802314a6295400a402394aa001c009800514ae0444015803100720df400b80228063295c009820d015500ae0098005041a16bc055402580620012011c013000a000c251831101f6294c015820d05aa008c31387cb0aaa05240a28151039608dc0128095048e0f7201ec00b14a9004e527803d0026295201ec00d14a50006000806880430004010403b8002042201bc00104f100d600085c280670004081402f80020292016c001014500a60008740804b000404f40238002)) (q (ReplayFast.packedGroup 1 0x294a001c003000e12ec526400794aa295c00a8a5280071ffc5298a55002a00140098e4b14aa201c0048a53100a00cc6c787f5024637844048001041a) (ReplayFast.packedGroup 0 0x2801300022aac0098001149a000c1068a55001601d2001c003001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800082000000000400024000000000000100440a0000820000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800082000000000400024000000000000100440a0000820000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800082000000000400024000000000000100440a0000820000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 59, 77, 79, 86, 90, 100, 154, 157, 174, 213, 219, 235, 250] 0x4000800082000000000400024000000000000100440a0000820000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j2.mp hpred)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j3.mp hpred)
