import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x153876)) (leaf 0x2023045c8b1)) (.fork (leaf 0x10aa13) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1d639c71863)) (.fork (leaf 0x17627c4d893) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1a233448851)) (.fork (leaf 0xee1cc33837) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1822c456891) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a23346284d)) (.fork (leaf 0x10616d) (leaf 0x11b806))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x13e2444788b) (leaf 0x12b826))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x2023e460881)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1a232463889)) (.fork (leaf 0xf21a433829) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x14227c4c821) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b235462855)) (.fork (leaf 0x2022043f861) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1ea2f45a835) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1de33c6584f)) (.fork (leaf 0xf61dc39833) (leaf 0xc758730c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1622bc5382f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1a626c49883) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 58 0 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x188f0a2ac)) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1be27c4d88f) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1ec3986b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1de1bc3382f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1ba36c6585b)) (.fork (leaf 0x14224447889) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x610a212422843084)) (.fork (leaf 0x1722dc4c839) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d636c668cb)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1e23a472869)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x19226444809) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xcf597242))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f63d479873)) (.fork (leaf 0x1622bc568a9) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1be35c4f85f)) (.fork (leaf 0x16e27c4b893) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xee19c1b827)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 61 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x15587a)) (leaf 0x1c632c61883)) (.fork (leaf 0xe619c31823) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1d2394718c5)) (.fork (leaf 0x10f19b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1b635469893)) (.fork (leaf 0x1021e43b839) (leaf 0x12581a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ba3346284d)) (.fork (leaf 0xde1ac3382f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1722a453889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235c64859)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x4f01e)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1d239c728a9)) (.fork (leaf 0x1c629451883) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x18622c41803) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1be33c4784f)) (.fork (leaf 0xe618c29833) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1de33c5786f)) (.fork (leaf 0x1de2bc4782f) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x130830))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xba16c0e81b)) (.fork (leaf 0x1822f45d8ad) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x2b7)) (leaf 0x1ae33c638c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ee3a473867)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea35469855)) (.fork (leaf 0x1021f43a86d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1be3446784f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1e23bc758cf)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1f636c6585b)) (.fork (leaf 0x1a22c448889) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x18620c21803)) (.fork (leaf 0x17e2f45d89b) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d633c6584b)) (.fork (leaf 0xe21b43584d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f63bc758e3)) (.fork (leaf 0x15e2a4538a3) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x15a2444688b) (leaf 0x12a824))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x17e2dc53837) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1a233c64851)) (.fork (leaf 0xf21d42a835) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x104147) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1822c457891) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1b22644b889) (leaf 0x106605262))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1fe2fc5d8af) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(start h 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 95 [93, 87, 127] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x154878)) (leaf 0x1a631461883)) (.fork (leaf 0xe61ac33863) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1b62ec4d893) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ae35469893)) (.fork (leaf 0x104177) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1e22c456831) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1da3446688d)) (.fork (leaf 0xe21bc3384f) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19e27c4888f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x85)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1d232462889)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1822844f821) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3746a855)) (.fork (leaf 0x20220438841) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1de33c6384f)) (.fork (leaf 0x1e61dc39853) (leaf 0x120890))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x17e2bc5382f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ba3546685d)) (.fork (leaf 0x1aa2644a893) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xea1541a815)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 59 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x18c7112ae)) (leaf 0x1ae324638c3)) (.fork (leaf 0xee19c23827) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba35469895)) (.fork (leaf 0x1f61ec3985b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1e62ec59893) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1a233c6388f)) (.fork (leaf 0x1021c43786d) (leaf 0x11e88c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1da394668ad)) (.fork (leaf 0x1da2f4568a5) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1be36c4d85b)) (.fork (leaf 0x16224446889) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d61ac3182b) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1d239464869)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x13623c45883) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a233c66891)) (.fork (leaf 0xfa1d439855) (leaf 0xd159b244))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1622bc56831) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1d639c728e3)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1622bc1882f)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 62 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x185703604)) (leaf 0x1ca354628c3)) (.fork (leaf 0xd219c31827) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x14227c4d81f) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3945a875)) (.fork (leaf 0x1e62d4598a3) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xde1ac2782f) (leaf 0x11d80a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1d22a452889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1b235464859)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x6a054)) (.fork (leaf 0x1822e45b839) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x19e3346588b)) (.fork (leaf 0x1d61b43584b) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15a2a4528a3) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x13224444809) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x17e2e45b897) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xcd593242))) (.fork (.fork (leaf 0x105145) (leaf 0x2023c4748b1)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ae2644b893) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x7a0d416825)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 60 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2bf)) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe21a433849) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1de39c53867)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba3646a895)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12789e))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x2023e47b8f5)) (.fork (leaf 0x17a2d452895) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x19e32c6388f)) (.fork (leaf 0xea1cc31853) (leaf 0x11f88e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1e23bc678af)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x16625449883) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x19222424809)) (.fork (leaf 0x1f62f45d89b) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1da374668cb)) (.fork (leaf 0xda1ac2682d) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x19a2b44888d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2023fc60881)) (.fork (leaf 0x16e29c4b837) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e2344668c9)) (.fork (leaf 0xf21dc39867) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1e22c457831) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e6394718a3)) (.fork (leaf 0x1722844c889) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xba16c2684b)) (.fork (leaf 0x17e2dc5789f) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(start h 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 95 [91, 87, 79] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17def42a6)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1021842f859) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e639c718a3)) (.fork (leaf 0x17627c4d88b) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1dc33837) (leaf 0x124898))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1e22c456891) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ba3446688d)) (.fork (leaf 0xe21bc3584f) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16e2bc53827) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b235c6a899)) (.fork (leaf 0x19e2444788b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x20238460881)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1d232463889)) (.fork (leaf 0x1d21a433849) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1c22844f891) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1b23544a855)) (.fork (leaf 0x2022043c841) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1be33c6384f)) (.fork (leaf 0x1e61dc39863) (leaf 0xc8589310))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1622bc4782f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x7a0d40e815)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 58 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1578fe)) (leaf 0x1ca33462845)) (.fork (leaf 0xee1bc33827) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x720d419815) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1be27c4d81f) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xfe1ec3585b) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1e62dc598a3) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1a233c6584f)) (.fork (leaf 0x10416f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1da2c45688d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1a224447889) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x640a813024043084)) (.fork (leaf 0x1822e45a8a9) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1d63346588b)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1f23a4728a9)) (.fork (leaf 0x16a2b4548a5) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee3646b897)) (.fork (leaf 0x11e23445883) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1ee2e45b837) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1c2344678cd)) (.fork (leaf 0xf21d439855) (leaf 0x122894))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1622bc56891) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x202384688a1)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1822fc5d89f) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x184f022aa)) (leaf 0x1aa334628c3)) (.fork (leaf 0xe61ac31843) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x14227c4d88f) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1e635469893)) (.fork (leaf 0x1021e43a839) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762d459893) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ba3344684d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1622a452889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1f23646b859)) (.fork (leaf 0x19e27c4780f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x104159) (leaf 0x5702e)) (.fork (leaf 0x1822e45b8a9) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d61b435863) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1c62cc51883) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x18624c41803) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1722dc59837) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61cc31833) (leaf 0x121812))) (.fork (.fork (leaf 0x102145) (leaf 0x2023c4778d1)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13e2644b893) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 60 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(filled h 22 (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 91 [92, 89, 27] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x2bb)) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1d239c53867)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1021fc3b85f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1722d452835) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1de3446784f)) (.fork (leaf 0xee1d439833) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1f636c4d85b)) (.fork (leaf 0x12e25449883) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x1322240c809)) (.fork (leaf 0x17a2ec5989b) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d636c6588b)) (.fork (leaf 0xfa1b43584d) (leaf 0xb4561234))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x19a2b44688b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17e2dc4b837) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1a233c48851)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x123896))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1e22c457891) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d6394718a3)) (.fork (leaf 0x1722644a889) (leaf 0x107607262))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xba15426845)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(start h 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 93 [94, 89, 77] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1816fb2a8)) (leaf 0x1c631c61883)) (.fork (leaf 0xd619c31823) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b6354698c3)) (.fork (leaf 0x10c177) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16e2d4598a3) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1a23344684d)) (.fork (leaf 0xfe1bc35867) (leaf 0xba56d236))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x15229c52889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c23646b859)) (.fork (leaf 0x15e27c4788b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x87)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d234464889)) (.fork (leaf 0x10a169) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1f23a4738e5)) (.fork (leaf 0x14e29451883) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x12622c41803) (leaf 0x128820))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1de37c6788f)) (.fork (leaf 0xf61cc29833) (leaf 0xca58d240))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1de39c6786f)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x16a25449815) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x13e25c0f817)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 59 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x2b3)) (leaf 0x1ce33c648c7)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1aa34c62895)) (.fork (leaf 0x102a03) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1de37c688cf)) (.fork (leaf 0x1021c436869) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1da2f45688d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1f636c6985b)) (.fork (leaf 0x16228448889) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x12620c09803)) (.fork (leaf 0x1f22e45a899) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d61ac2582b) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1de3b47586b)) (.fork (leaf 0x1ca2b452825) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee35c698c7)) (.fork (leaf 0x19626c45883) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17e2dc53897) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c2344678c9)) (.fork (leaf 0xea1cc2a835) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1e638c69873)) (.fork (leaf 0x1e22c4578a9) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ce394718c3)) (.fork (leaf 0x1422644b889) (leaf 0x105e04262))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xea1cc1a833)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(start h 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1568fc)) (leaf 0x1aa334648c5)) (.fork (leaf 0xde1a433827) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13e26c4b88f) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b635c69853)) (.fork (leaf 0xfa1ec3985b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1762dc598a3) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfe1bc3382f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1d22c454889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1be3746d85b)) (.fork (leaf 0x11218f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x79072)) (.fork (leaf 0x1722dc54839) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b6334658c3)) (.fork (leaf 0xde1ac3182b) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x19224444809) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1f63cc758bb)) (.fork (leaf 0x17e2e45b837) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xce595242))) (.fork (.fork (leaf 0x109145) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1be35c6785f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ce35c63847)) (.fork (leaf 0x1d21c434867) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1822844f899) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x2022043f879) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x17a2d452835) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be33c6584f)) (.fork (leaf 0x1e61d439833) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1622bc5388f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x13625c49883) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xba1340e80d)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ba344668c5)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1f63ac718cb)) (.fork (leaf 0x16e2bc538a3) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2023f460881)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1c234466891)) (.fork (leaf 0xfe1dc39867) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1e22c4568a9) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1d639c718c3)) (.fork (leaf 0x1b22e44c889) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xf61ac2d84b)) (.fork (leaf 0x2023045f8b1) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 96 [95, 88, 128] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1538f6)) (leaf 0x202304588a1)) (.fork (leaf 0x10c15f) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1e639c718c3)) (.fork (leaf 0x1b627c4d893) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ee1dc39867) (leaf 0x124818))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1822c456831) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da374688cd)) (.fork (leaf 0xe21bc35867) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x15e2444788b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x2023c460881)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b232463889)) (.fork (leaf 0x1d21e434867) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1822844f891) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ea3646a895)) (.fork (leaf 0x2022043c871) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x2023e4748b9)) (.fork (leaf 0x16a2944a835) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x19e32c4784f)) (.fork (leaf 0xee1cc31853) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1de2c45788f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1a62cc49883) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xde13c1780f)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 58 1 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x15787e)) (leaf 0x1ca354668c5)) (.fork (leaf 0xee1bc33847) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x720d419825) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13e26c4781f) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e635c69853)) (.fork (leaf 0xfe1ec3985b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1762dc59833) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1622b45288d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1f63746d85b)) (.fork (leaf 0x16224447889) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x2402803004003004)) (.fork (leaf 0x1f22e45b839) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1b63346588b)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b235c63897)) (.fork (leaf 0x1922a444809) (leaf 0x129822))) (.fork (.fork (leaf 0xe615429813) (leaf 0x110a1f)) (.fork (leaf 0x1722dc53837) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1a233c668c9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x122814))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1822c4578ad) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023846e8d9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x103e00260))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x620bc1682b)) (.fork (leaf 0x1822fc5d8af) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1558fa)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1c61cc33863) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1d2394718a5)) (.fork (leaf 0x14227c4d897) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021e43a869) (leaf 0x12589a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1762d4598a3) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1da3746684d)) (.fork (leaf 0x1de1bc35867) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1d22a453889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f23646b899)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x5602c)) (.fork (leaf 0x1722dc5a839) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x19e334658c3)) (.fork (leaf 0xda1ac3182b) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1d239c72869)) (.fork (leaf 0x1c629c51883) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x14624c41803) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1722dc598a7) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1de33c4784f)) (.fork (leaf 0x1e61cc31853) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x2023c4778e9)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1308b0))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2b9)) (leaf 0x1ce33c638c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1d239c638a7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1aa34c4a855)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x17a2e45a835) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1de3446788f)) (.fork (leaf 0xf61dc3a873) (leaf 0xc4581300))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1e23bc758af)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x340580a012223846010) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x12222408809)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d636c658c3)) (.fork (leaf 0xe21b43582d) (leaf 0x11a804))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1de3ac718cb)) (.fork (leaf 0x16e2a4538a3) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x19a2444688b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c234467891)) (.fork (leaf 0xfa1d42a835) (leaf 0x123816))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1822c457831) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d6394718c3)) (.fork (leaf 0x1422644a889) (leaf 0x106e06262))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x20230440841)) (.fork (leaf 0x17e2ec5783f) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(start h 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 95 [93, 87, 31] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1548f8)) (leaf 0x19631c61883)) (.fork (leaf 0xd619c31843) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e63ac71863)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1ae35469853)) (.fork (leaf 0x106a0b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1da3446684d)) (.fork (leaf 0xe21bc3382f) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1111a7) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23646b899)) (.fork (leaf 0x19e2bc4888f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x7)) (.fork (leaf 0x1822e45b8b5) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b234464889)) (.fork (leaf 0x102169) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1c22844f821) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba3544a855)) (.fork (leaf 0x20220430841) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1fa3ec758db)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x19e31c4784f)) (.fork (leaf 0x1e61dc39833) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1de39c678af)) (.fork (leaf 0x15e29c4782f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1aa2d44a893) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x7e0dc0f817)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 59 1 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x18ff1862e)) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1be27c4781f) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba35469855)) (.fork (leaf 0x1f61ec3585b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16a2cc52895) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a233c6384f)) (.fork (leaf 0x1021c437869) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1da3946686d)) (.fork (leaf 0x15a2944682d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1b634c6585b)) (.fork (leaf 0x1a224446889) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x11620c05803)) (.fork (leaf 0x1722d454839) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1d636c678cb)) (.fork (leaf 0x1d61ec3582b) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1d239454869)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be35c69897)) (.fork (leaf 0x19623c45883) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1ee2dc59837) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1a233c66851)) (.fork (leaf 0xfa1d439835) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1f63cc69873)) (.fork (leaf 0x1822c4578a9) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e639c728e3)) (.fork (leaf 0x13225c4a889) (leaf 0x105603262))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x720dc1a833)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(prev h 63 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x15687c)) (leaf 0x1ca31461845)) (.fork (leaf 0xee1bc34867) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x14227c4781f) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1ec3986b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1e62d459893) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11d88a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1722c454889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1b23544c859)) (.fork (leaf 0x11018f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x73066)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x19e3346584b)) (.fork (leaf 0xde1ac3184b) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be3646b8d3)) (.fork (leaf 0x15224444809) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1f63cc758db)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x107145) (leaf 0x2023c4688b1)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1be35c6789f)) (.fork (leaf 0x16e27c4c897) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x15a29416825)) (.fork (leaf 0x17a2ec5683d) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 94 [93, 86, 30] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x63e)) (leaf 0x1ae33c63847)) (.fork (leaf 0xe21a433829) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ce31c53867)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ba3646a855)) (.fork (leaf 0x2022043f87d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1be33c6588f)) (.fork (leaf 0x1e61d439863) (leaf 0xc658523e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1a625449883) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ba3346584d)) (.fork (leaf 0xfa1b42682d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x19a2b44680d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2023f478881)) (.fork (leaf 0x1ee2dc53837) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1a233464851)) (.fork (leaf 0xf21dc39837) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1822c4568a9) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1b22844c889) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xbe16c2784b)) (.fork (leaf 0x1fe2fc5b8af) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(finish h)⟩,(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 95 [91, 87, 127] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e6f52a6)) (leaf 0x18e31461883)) (.fork (leaf 0x1021842f821) (leaf 0x20238440861))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1622b448831) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ba3446684d)) (.fork (leaf 0xe21bc3582f) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b235c6a859)) (.fork (leaf 0x15e27c4888f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x5)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1b232462889)) (.fork (leaf 0x1d21a433829) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x14227c48821) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ea3746a895)) (.fork (leaf 0x20220438861) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1de33c6388f)) (.fork (leaf 0xee1cc29833) (leaf 0x120810))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1de3ac678af)) (.fork (leaf 0x17e2bc5388f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16a2644a893) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xba1540e815)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 58 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x18bf102ae)) (leaf 0x1ca35462845)) (.fork (leaf 0x1ce1dc37867) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13e25c4781f) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xf61cc3585b) (leaf 0x12689c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1e62ec598a3) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1de344678c7)) (.fork (leaf 0x108a0f) (leaf 0x11e80c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17a2b45288d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1f637c6d85b)) (.fork (leaf 0x14224446889) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822e45a899) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d61ac3184b) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1f23a472869)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be35c698c7)) (.fork (leaf 0x13623445883) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023f47d8bd)) (.fork (leaf 0x16e2cc53897) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e2344678cd)) (.fork (leaf 0xf21d439835) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1e22c4578ad) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x131832))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1622b41882d)) (.fork (leaf 0x1822fc5b8af) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 62 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 95 [96, 91, 87] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1857032aa)) (leaf 0x1ca334628c3)) (.fork (leaf 0xe61ac31823) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1be2844f89b) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021e42c839) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfe1bc3582f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1722a452889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x1b235c4c859)) (.fork (leaf 0x19e2bc4780f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x10c159) (leaf 0x5a034)) (.fork (leaf 0x1822e45b899) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d633c668cb)) (.fork (leaf 0x1d61ec3686b) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1e23a4738a9)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x18628c41803) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x121892))) (.fork (.fork (leaf 0x103145) (leaf 0x2023c4748d1)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1be36c6789f)) (.fork (leaf 0x16e2644b893) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 60 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 5 (by decide)),(filled h 25 (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x2bd)) (leaf 0x1ae31c61847)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1de39c63867)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1021fc2f83f) (leaf 0x12781e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x112a23)) (.fork (leaf 0x1722d44a835) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1a233c4784f)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11f80e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1e23bc738af)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x13625449883) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x15222414809)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x19a32c6288d)) (.fork (leaf 0xfa1b43582d) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1f63bc758cb)) (.fork (leaf 0x16e2bc548a7) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x19a2344580d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023fc78881)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1c2344668c9)) (.fork (leaf 0x102175) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1622bc48831) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e6394718c3)) (.fork (leaf 0x1b22644a889) (leaf 0x132834))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xde19c27847)) (.fork (leaf 0x17e2ec4f83f) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(start h 6 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 95 [93, 79, 31] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x181efc2a8)) (leaf 0x1a632c61883)) (.fork (leaf 0xe619c31843) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021e43b859) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x16e2d459893) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ba3346288d)) (.fork (leaf 0xde1ac3384f) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1622a453889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19e27c4788b) (leaf 0x12c828))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x4e01c)) (.fork (leaf 0x1722dc5a899) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1d236464889)) (.fork (leaf 0xde1b43584b) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1d239c728c9)) (.fork (leaf 0x16629451883) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x14622c41803) (leaf 0x1288a0))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1de37c6784f)) (.fork (leaf 0x1e61ec39853) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1fe3bc678af)) (.fork (leaf 0x17e2bc4782f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1aa25449815) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x4207c0e81b)) (.fork (leaf 0x1822f45d8b5) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 59 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x2b5)) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1de3a473867)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1aa34c62855)) (.fork (leaf 0x104a07) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17a2e45a895) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be3446788f)) (.fork (leaf 0x1021c436831) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1a228448889) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x14620c11803)) (.fork (leaf 0x1722d44c839) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d633c6588b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f63b47586b)) (.fork (leaf 0x1ca2d452825) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ae34c63897)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e2344678c9)) (.fork (leaf 0x1ea1d439835) (leaf 0xd259d338))) (.fork (.fork (leaf 0x101147) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1622bc54831) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ce394718a3)) (.fork (leaf 0x1722644b889) (leaf 0x105e04406))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2ec5789f) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(start h 2 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 95 [93, 87, 79] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1887092ac)) (leaf 0x1ca334648c5)) (.fork (leaf 0xee1a433827) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13e26c4b81f) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e635c698c3)) (.fork (leaf 0xfa1ec3585b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1762dc59893) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xde19c2782f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1d22e454889) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ba36c6985b)) (.fork (leaf 0x12223c46889) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x2102202402803004)) (.fork (leaf 0x1f22e45b899) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d61bc35863) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16a2b4528a3) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be3646b897)) (.fork (leaf 0x15226444809) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1722dc53897) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xced96242))) (.fork (.fork (leaf 0x10c145) (leaf 0x1ee3d479873)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xde19c17827)) (.fork (leaf 0x17a2d45683d) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 61 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x19231c62889)) (.fork (leaf 0xf21a433849) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1c22844f899) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b235462895)) (.fork (leaf 0x2022043f871) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x2023e47a8d9)) (.fork (leaf 0x17a2d44a835) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1de33c6588f)) (.fork (leaf 0xf61dc39853) (leaf 0xc758723e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1de3ac738af)) (.fork (leaf 0x1de2c4578a7) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x16625c49883) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1f62ec5989b) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1a23346288d)) (.fork (leaf 0x10216d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x10f18d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023e478881)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1e234466891)) (.fork (leaf 0xfe1dc39837) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1622b454831) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1d639c718a3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x10960b414))) (.fork (.fork (leaf 0x10815f) (leaf 0x1a233c2884f)) (.fork (leaf 0x2023045e8a1) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 96 [94, 80, 128] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x235216ccb5d0f910b5e3f787c485ab2a8456382d390ae2a22168c72105810b3e0dd82af10562372165cb9502da124410b428786220a1a160cb290ef90afe0e587190cbe195a15ec16d08550aee5ca867f0da50ade15b88048573079c5ca42b78f4e0ad63d282ae8563236462388dc855f23a447181ba855321c455e88d485430d7c1ad8971164a2e7214cc57911d2227214bc409052b140426b42939396274c5d4428993020a22148c9bf13722ea2146c3dd07860a2e1b2836703550a264c281ba850f0c2c0d5408d811a1d1a142c5010a061e0a141c125024e06e2140c905121206b213fc35d06b206aa13ecb8f07ca09ee04580e8845f0c341174279971e0f9404d80e884ef0d8c1b081aa84eb40ac81d421984323a0a139c2191d0109c610c8e7e84df086473e426b843239ea084c1091b3509960848d9884bb04246cb425b8212365212bc1091b2507f60fe8d8c84ab07f46c5425383fa3622128c1fd1b0d093e0fe8d84840308046b7424b840235b2124c2011ad5091e1008d68848b08046b34243844e3432120c2271a1508fe1138d08847b089c683423b842a33aa10dc21b19b508e610d8cd884430884666422b8442332a102ccbd045608146574237845632aa11acb8d0d1108ce5c68598846320e451e422f87aa0f0a116c6e10cca1ada114c6430c8a2ea2111c81f149e288202dc05b0355046e08d8b90843339dc0008e78842f078c5ca421381160202101ca07141206b2100cd63039635920fecd811b0605be3428b9502de1a1c5cd41fb9ae22f6c6b941099b1e07546c840f99a6e03e469c400b8016352469b8d3903f6002c11282271a92042467e8d0d1a3e002c6a58d271a6107ee6888bd51a25042669c8d3719e62f3467a400b845a04241138d0f044a34041118cf10436338410081fd0406084c10b81fb001640e481b8c708017002c63f41fb83f6323210bc217192d084e1098ca48407080c65a41fd83fa3312100c21919a504261138225042a086c1108d231a4a34446898d0d19fa33fc6798cf519da336c6668109040a08046568caf1952327405b8c9a821332f465b8cb9021208a2116cd271a6908ae1158c990382326a115c201193908a630e8b90844f340c0e98d04844b08541118cee842b08941138215040a080465f8cc1197232b46578ca9193a02d464d42278442333a112c21b19b9088e111822104323342111c21b19bd088666380031991086e66a81c919ad08660fe8215198507f610181fd1965080e10982031945084e10b82131929085e10b8219206e40d46374219801631f210bc1fb191508560fe8205196107f610181fd1941080e10982031925084e1098215206a40cc6364215801631ea109c1fb191108160fe8201193d07f610181fd1921080e1018205206640c46354205801631e2101c1fb190d08060fe8c8f0402080c817902d18cd080e0058c74840307ec64141fd83fa0804818902f18d108060058c7683fb32140fdcb8b1901002e5c38c728013002460a800a83bf0024609800a83bb0024608800a83b70024607800a83af0024603800a800f00245f9800a800b00145dc800683ab00145db800683a700145da8006800700145d98006800300045d88002839700045d78002839300045d68002838300045d5800283772e345c48ba483732e2c5c38ba2835b2e245c68ba083572e1c5c58b9e834b002c5c280088347002c5c18008833f002c5c08008833b002c5be80088337002c5bc8008832f2d9c00541859686002a0c1cb390015060656c800a82ff2b5c005417d95aa002a0bdc9e5001505e6427800682ef213400341759092001a0b9c845000d05c6420800682cb203c001415f901a000a0aec8010015056e34f800682b31a7400341578d36001a0aac699000d054e34b800682a31a4c003414f8d22001a0a6c68f000d052e3468006828f194c00141458bf6001a0a1c5f9000d05062fb8006826317d4003412f8be6001a088c5f1000d04362f78006821717b400341018bd6001a07ec5c1000503ee2dd800281e716dc00140e58b62001a071c5af000d03862d6800681bf16ac00340dd8b52001a06dc5a7000d035e2d2800681ab168c00340bf8b42001a05ec59f000d02ee2b68002817315a400140b78ace000a05ac565000502ce0038563000902c60038561000902be003855f000902b6003855d000902ae003855b000902a600385590009029e00185570001029600185550001027600185530001026600185510001025e001854f00010256001854d0001024629b8008811f14c400440898a260022043c4ab00110216254800880ff101c004407d85fe001203dc2fd000901e617d800480ef0bdc002407385ea0012038c2f3000901be15f800080db0af4000406b85760002034c2b10011019e0c0800480cb05e4002405f82e6001202dc1470001014e0a28000809f050c000404d81760012025c0b7000901260598004808f02b4002404580fa000201cc077000100d60398004806301c4002402f80de0012016c06d000900ae0188000805300b4000402780560002012c0290001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x15165cb874f183e1d322a1c6d71729135e26b8b9c89c313845ce442b88562e6a2a0c74b172d14fe3a48b968a7b1d3c5cb453b800e201229bc6db172914d635c8b928a67000440941db83b62b72298ca3f173514b65238b9a8a4329045cd451f83ba2d1a28cca3d1735145e5228b9a8a2b077c29940ed81da2e3a289c1d30bfd08d60b78234858700041614511800616ca0ebc1d713cd143e0e581488a1b072404040e781ce2e3a078c0f1171d03a60748b8e81d703ac5c740ef81de2e3a019c1c1006507a60f48b94885b10b45cd443388662e6a218c431173512c60ed84b083cb07945ca41c7838e2e4a03ac00300e906f60de8b928387070c5c941c5838a2e4a285c1cb0cad0ace00382b28a131abc5c945078d6e2e4a281c6b1172513fe0ef8b6c89ef2bcc5ce44f595ee2e72279c00916e913c65778b9c89df1d1c5cb44ed95f22e72275caf51739139e5788b9c823304645c84117822e2e4226cc4d91739137e31a8b9089bb07242e244db8c5e2e42263c637172110fe3188b90887318cc5c84249801214e211fc439087e2e9a110caa907562872021c0430af62e4a063c249018e355c6ac8d4f1a9a349c5c7812d1a6e34f469582211a22033468940c7847e34dc2638b8f1a4e34ac1108d11018e344a26acf39070a3cea0dfc1bf17250c6e18a831b0355033e06880cf0355134e1f089bd078913465ca819102ce085a267cdd10dd2374a08ec11d1721133655f8a8d189a2a1222ac455197508fe11f8d40889311247ff44c988923ff2263c23f1a8510d621a8ce6883b107467b44c5972e1744261cb970f1e1d2a260cfd915823f6a25dce210f26388a25ccb970f1a19943a744af9e72261c79d44ad8dee083c0dd8005037112ae72e82411cb512a67178e2117e2388a253cee711d63ba224dc3c117a20f2a249cb8f01d22f3c073448d8fde1f02244c6070f8112163e987c289072b342498b9a890305b4219406380c616545c8447f953a0ff2203c2af080e06ea0f5c1eb172911f60b487e9172911d62e68b8f07b203a2238c3c717f20f0222fcac7074a2a1222ec98312fe2ea214ac295173910be1e783ed07950b062f382c087eb12640c5846e855b21942ba88988483090415687f3172909063fb8b9084770fcc1fa8b91044f179c3174225972a1a0c1cb4215885e2e6a100c1c10add07f642b8a9b114107ee5cb874f185a1d2a084cb97160a03e6331874681eb244448681ac801707ec22e810903fa086c6bf8201048208ec0058215044a089c6af8d4d1ac2344469380f51a22353467180d3171d03d66758cff01f2344c6888d4f1a9a33cc67a80f50c262e4207ccd0d19f6342c6908d3101f2351211dc23b1a36349c69742419a4e09046988d470016358222ecd9d1b4d07ee6dd8db908ba36a40fd8daa88bb086c6bd825504ca092e6ce8da48437092c22e823f1a8e086c1208d3288bb357411f8d411a6e34e46ad8d4f17ae353211fc21b1a4e34ba110c2051a2d086e102823b1a39081611f845d08be086c11084550409117e21a8ce888bb107467c445588aa2e4465b85951971115665b80631971114e73480071cd5114675180051d491136758885b1d650fe62268b911eda0fe47b7444d9eda27847b7444b9fa22aac7e744499ff60eac7fc443da036077c80e4243a0460024812424184763484121841d044a33f211dc241087a10d411d443d883a33ea21acce319ca026c5c744299d2a20ec74b4427972e2c14212c66b0e8d108e0b181f103d510865ca81f500a20ae220eccf30bd233d20f3cee11dea3bdc7738ee91db62ffc76941e3973622d44558a4680bf2e540f1805f03cd10665ce8b050e222bda203c81d114110164e389c51751100e1d58adf09c110063c7878d055d0ffe5588a9715150ff65468c4f150d0fee3a68b9687d72a7454543db90ae2a6c54543d19f6610f47da40e5972a1b5c0a680e503750efe1dc87a705d50ef63a28b96877708445d3414d972a0e5c0a686d687731ea43d682ae876f2e543fc867d072d0ed626e8b9c87672e4430383b18fde18ba1d7c9f313ea06b21d6c6b317250eae58c8b96807f0a0c01f80ea87532c0c4f58af8874f1f4c3eb8b8f1726010407543a590d221bc0d643a3818a2e42031c59700c62e521d0c417082a06aa1cfc47308ee2e9a085cb910c66042c317439b9f66294c7da43978da62e521cac43517be10ba1c9c7050e022ea21c7c85d03590e1e4c48ba8870b265c4c881ba87032f740f443738f3e2ea21b6c9ff13fa06b21aecdd71bd90d662ed878286af25ec6108974823f047c5c8435590722b2c16d435392f6308c4bc434b972a07b45ef82b8869329046238a44868f198432b43439fc6076c7f242ff90722c9417f434197220a94090433f82422e4219cc3c518020f0219bcf0b1e410cce563885705f10cbe7bc81d71ef50cb65638a9086534014194432b9806137a178c2f1201d0ca6178900c864f29345258ba88623290c5cd430b8c6a306431b4307917e22cc44d42ff85de25c217ec7130cad0bee5638a8885f32a2c6328a8885ef1b8c3738ba885eb2264625889685e7264c5d442f1a012077480542ef92420bba168c8310359098e0b7826305a10bbe48f81ac83db07b45ca42ed8286054c0dd42eb91ca239c5d442e98d622e4a16fcb1b16422ea216ec97918b225ca16dc8d71896) (ReplayFast.packedGroup 6 0x12847ed46a38ab210d4178855b04960ca413246a181ae038c21f469f9062205c4f985328d3b1e3c0dd469b8f1e144a34cc3c717f60f0a34bce011c291a563488c450b162b1c46d4693913630fc44e46918b162b1c46c468f8b9613721aac59306a91a363c787828d170abc0dd881f03f91a262e889588d0f2ac45d446858f1e177c3c146719722276c338467f851206ec415897a8ce32e442f3859309b519be50e8155144919b62b982008cc319dc3c687848caf056c0a887848cab2a6c329c8230ca3226406f88a08c9f2a6c4f486388c9b172c29f46458d06179c597877c8c8713bc09883fa8c7317c4309463784b2097c10b40cb8fa61f2a064c0c9019606aa31ac7d30f9918ce241849911a918c65588a93151d18be06480cb0b9918b610f821d0b85189e3348a6b1435188633d87848c3f2a54547461d971e00f409d80ea8b7f0abc3cd85be8c3704fc09e8ba686930d245cd417191aa23640b880e48c3315d4100441394162e742098a011735185e0dd82af105a237a309ca251446207c33481ba82eb288c0ba8a1c8c07100415785ff8cd214fa2fec9ed13de06b22fdc8170a6517e63e987cc8bef062c5c987d30f9517d62ed878f0be71e1c61987828be3293c52881ba8bdf2e5414f82ca87032e541c082b88bdb2a74548429f853e0a9c5d345eb85920b0a2eac0370196062401945d3843e08740d545cf84821f022e6c411081e06aa0dec1bd17c606fa2e4c1f103ea06e21cac3951735171630084dc8b870c7418f81aa8b8327dc4fc81ac8b7f0bac3ca82ae8b7b27dc2ddc8310a6516e63e987c88b6f182c3e040f1971e03c45e380ea8b6b2e3c09a85b3812603b22d8cf931f5116be7c98fa484e33e247b282708b5b3cfc7a845ab88523cba2d4cf151e5d166e78a8f288aaf3bb47814555847a3b5a2a9cec31dad114e7618edc889b114c22645519c4e38ea2a7ce271c81153613b8e108a9737f470845499bfa385a12bc2571bd909161228dc88a8f36bc6e44539848a370a297cdaf1b8512b625585571ea512ae22885551e81114621485531e5510a621485511e2d10a6135854f1e0909ae12984ab1ddd094e11e84511db108f6214823d04a609ac746442988523b1211ec4a5047a153472944a5894a152c71e44a5892a1524714449584ee151c709427784ee14e46ff427784ae12b46f74257842612546ec4213848a095c6e240138392004c13b8212848b093c1228db0890b062c2428b92807f007400d8b8f018a00fa225c7ef0c0a1f0217ec9ef039619fc33182fc84c717a4120826283bf1f740ef89c7155a2c545b64449966e1a2a21ecb630b3508de29784a4840b081469e823708963552127c205049e10f469f4343868611222aec3430ab915662ac855c8b4f3ec47e045a59f5e3f022d1cfb11f7d16867d78fbe8b3f3e3c7cf45999f1e3e722cbcf5d07f1165679b8f4c8b073cd47a6457f9e6e3d2a2becf351e9515ee7858f228aef3b8c77c45719dca3be22b7cee51df515b61378ece8433391c10c456b9c9208622b4ce1f1c65159e70e8e328acb387c71a45639bea3822005c00b1bc915860058de2840b15841028d188ac334546964243a026090a132d0110485095680990168497404480b40c7818e373211cc0c71b95002e063800b1b9d086e11c8db2818f1584125826504aa031c10d8d7c8ac308e46db455f847236d2121d01504850bc680382f088933fdc224455d9fea1122264cff30991156e7f884c886873f341a145599f960d0a22acfc908a910d67e38454883b3f1421a43f99ed61072139cf6904e50cbe7b3832f07f23dca197c32f1efd155e79e85559e4e154e78985519e02153e77584ab9daa11462148ec084df3a4c137425d9d22097212dce8f04b511367458252885309ac22684511d1210a474c445188a23a9a226c44d1d69086672c821884a3395c12842479caa091a229ce51047909ae2a6826b08a6393c2558e5e88a7114c736454d9c72152e71285499c1e151e6fd85399bd612b66ea84959b82095e1228dac849f354c11b42458896125412b824f1aea354412244959b3a367a225cd3b087b3454694422b995208aa13acca70455090e13a8243087a4082121c243205109d613a844b087a407a225c243204d0d0e1a18fe108963f5a1a1c3431fd5115622a8fdf08963f5222ac3431fd110d621a8fdd08963f4a21ac3431fcd107620e83f91eed10761978f8284e709cc1fc8f7484e70cbc7c0427184e20fe47b84271865e3df2137c26f04e210a4750427188a23aba137c44d1d79097612e826f08523a7a137c4511d5909762268eba84b7096c12e84291d3909762288eaa84b7113475c425384a6096c2148e9a84b711447544253889a3ada10cc21904a612ac733425388a639d2128c27304a212ac732425188a639ca123c271048e12ac731424788a639c211ec26f047a12ac730423d88a639ba11cc23904ba031c6bc8252847336746d14237846e096c12882471aed08de6ce8da0845708f420e8435047208ac11b8454856f19bc5cb4167800e1f3c15b4149839606440b3814885a72a8416940c18fde1222040c1c90182028c040434783960d1a1d4c3a917390a5e4e889dd13b60e8c1e4422d845a2e4a090c297173900d6377820b1a9e353432084ad026a2e3a004c49500120fc42928538805b2e4401a802d0241))) (q (ReplayFast.packedGroup 6 0x8c2413c827171d230e3358a9d143922fe61a83bc917b383425d8e151c55093e5c78d27049d108e2118b949097212c2e448bb885601dc2194361922e246c0d643019236179426e42c986c20b24180876091732c14406423f825204ac11f8282895338c42548e0d1c290c2e1858b90866b0b2419a444388862e9a3d5ce210f56388a45bc7af1f3122c63ea8aa709fd22b65fa837a91572e6c248842a914f2e6c2488432914b11145298b9a912f182c30481ac8233045c5e7811890ff182c43f488f8fa613ba445c72111132ca457d488586fe2f1c1bc48838fd61df2290cb9b0a5a30c4290409b81362e3a440c7ad000606e243fc7d30f8521f638b8b0915f520d641a853290f72c1457d4879972a07a45df81ea8bf721742fd48738c861eb23d1caa115211cc60d685c10f45183630687310fad21364268b9690e30a9410b486f8fd216da436c9eb164a2bea398c6070e622e3a428c7e90b711f5e5c787d30fae2e4c01e80ea909f0adc0e1484d8e2e109a425c11b008e045a117c527045d083e2538ef0809303a402480ea841737446e9820b041e06e2424c16f0d060852423c59308711f6e094812b174d1ed65c9866b153a140a127c205049e1e9c69b46a38c0a163c30c42bb972a2b2c15d875505b5088640b822085af181c16b469b972a058c0f881e88a7314a43e444c18d3606ea12bc4c11f5a169c40586a284571a946de8b8f0456349c29c8b9506ba1ed412b421b8d4a36fc5ca8b931b561d0c10d8dc71bb5165e26086a287d30fa42cb42718fb60fa4138441d89821072197c3e9065d157e352855e889b1bb4226423d8d4a1bb43e3823d1db9096e376825a84bb1bb412e456d8dda15b211cc6a504712116352821a848b1f1c3528244818f1a9406344298f8e1bb435284291e51094e35286ed0f8e094a2aac7c70d4a1bb42aa454d8d4a1f1c2a644958d4a1f1c24a44518f8e1bb4352845084d71f1c35286ed04d63c0a421c7c70d4a14e2252c6a50f8e1292420c6a50f8e095a109c6a50f8e084a127c6a50f8e093a102c6a50f8e081213bc6a50f8e09dc70b45638016158a2d5c6a50dda1f1c2d54559898215621a1c4c106851576260855c88ab130422a4435898210d22cfc7db0b3d16663ed859884e70fa413943f987d23d7c1fc483f8fb63e2a3d7c7db1f1905ae0b5850e8897112c3f781ad0c021f02018c1bf006207123d5c7af0f5606ea41ec46d1f8520de5cb870b0f1e07ea414cb9b037617c44168310904f03bc5dd80ec8e4b20cc392481d892205a410b481b80f206e2409c1e517ca07b2408c59315962352407c309061e06aa278cb9d0e422ca4278480d93d617c4511480b9f763ef41cd8fa31f4d20267d987ad1f69201e3e386a504260d7412b84cf1b7d20164e889b6900705b40f5480185e2156c19487bc8fff1dfc61a877c8ffb14a43e047fb90a621640d647f787961a6418980c88fe714a45ae8b9c888f294c2238b9a8f6f2a6c54745618fa62e5a005c6a50ac21fcc6de87e70f6e002a3f9c23900151f9e3a18da88fb73e142098f868d4b35c415b8d72898313045cd8fdb0d4a1da23e3c22b171d0fa61f48b8e8f7b406412147b78436031a3dac4cf1b55123e247842a8f5b29ac53481ba894312842488a888f53236c0a682ae8f4f353c0968d4c8f4b0f641e647a3902e2872079c0f3016e06b2358c6b11729016602c87988f432d6c4f88afa8f3f2ca459a84e08f3b2b1c46a479b86de0dd40764799806e00ca3cac0d501c210fa3bdc65f0a051de605b80b509b51dde26f80bf09b51dd60dd8613103e05dc4504773973a2ca4374468d8bb61a323b8cb95158e164c0b8476b892211ba3b4cac7172917fe5cb878d0bfd1d9e5cb878d0cd20fea174cb93155219ac1744765958e164c46a476389de054c2a0476185ce0b0a3afc07d072206e23aac833035918fe31f863d17511b8610b822d809e170a0a1c50109c5027e5c986e10cca08b460b85348107027c041410d821a050c21f47538cd6289a080c12f020210fa3a7cdd1040e374a3a6c4cf1b7e14ba3a5cb970f1e17441ac47499e323cb47a14359972e14fc614854084eb0abc2008358840b349c102417f82fe2ea2115c275008608aa3a3cec71db51bfe6e886ff1ba51d167d98a6b1f6900be076802f01d11d0e6e881f91ba51d0635a873f91d21a5239ecb9b042a2fdc219473b9f2a3e9a39bcdd10dee374a39acdf91c0114de5ca86770a6e055c3c34733972a19dc3c281570a6d1cc60938b908e5f172c2c881ac8e531e0c0a7877c8e4f2a845434725902a14ca38cc4a117291c2618c831303551c1646c8c4511b51c0e2c488d886672a8419946f59ba21bbc6e946f180a20792376ce85104a3a1a1f4cf6107d23d8a375c823144d196632c850a85832ca42f382c1029e1e0a374c4eb18ca13da36ac78b0da91b9e3348a51143518863c6862083fb208c0fe46e58b9606b236fc09b01d11b766a78d4d026a04ec0dc46db8a1606b236cc15507f51b5e1d783da8dab1e445d446d39e623d1a041c0830a191b362f281ac81cb02b405480d701c91b0e02e85d48d7f036c05e843e8d7319fc14489768d6f021c5d346b5855e06ec41588de8cff308c2ef867e8d670f641e140dd8a06037428346b1957e0892357cfab1f751ab61f9849a8d5720e455e88de8d530e2c0dc46a59fb2) (q (ReplayFast.packedGroup 6 0x280c3d784509087280c42144a5940628c42524841940628c44204205940608121aeca3106b909de5188a0304ed158e5188562801728c40058df51c1516ae51c8a3114061ebc2d542f194760bc2194ca3b065129ee51c8f0694ef28c46f94a73946237c2536ca391e11298654d8b5d13e2215c19643a9964a0ea228cc9db0b121ad21b6c36d0d02146252dc2af0e090efe5cd8b2f13d220e429642b5877e0ad41754a59973a13845f784d894af0f0c5e983ca8c6702d43194a51973619e452885168d3b1e3434e494d965e253201dc03b01a10ef615b83bc94ab276c3b24a47819e0f02135ca311472280c129855711e609aa400ca3b0aba2002522c73303a61eb2521ca9d150d29065828b96947f198c49841718b26042c0b8466d9462280c421835d0fce21022c0c5810cd9153e2a78246947b2a6c4f88a868bf31fac38585f891e723cc7694a3ba0022cd48014a399dfa0d7c77f4a379c3612a236cc15b0db128d629487c285db13bc17685409463379c3918de8940b025c2c88a0494570f745054a29916e3eaa2a8c5510899287e2cd85ac942f126c5c74a15971e024c1f2882694230f245fe83c6941b0fcc06283c494170fcc06283c88427280c5c88d390f4e084a503c97518ae25ca299c1ad06c214ca502c3a50e09093e1278a039a2203346894a018fbe3b7a4fcc3d9018a0f1a4fbc85f10ca06b24f3ca9b1449279638987150359278e55f89e91515145e1888c490a2d19163fc864492a72e3c09389ca8ec7091c7158e3e865f130c3b1404b86ee012c1bf426f8f5e0cbc35286ed0f8e12ac7ab42478f5e091a128c7af04dd08663d785651c360864717856d1c8615dc12883370fbe15f476f89151dea168478489530b2d11363d7844c93c31ebc128456b8f5e15aa38dc7af0431094e3d782528aab1ebc2aa426b8f5e09aa26ec09b09ba1c6c5cb40d181a2015c01949d789ca13a44ac49cf89d214524e5cb8f007a03c24e1c95d02ea056c0dd49b982da10da4dac68102de19f44558b94872f2e542c98396936727d449247359c5e12a425d8734936327d423f4733914a111c0dc45378a6e308c39949ad8fd21c7c0d6867d0f0d1c1e6e887071ba526ae415898106a526a65ca85930fde053247acee711ea3ba24d3cf911f292206223888082b303740ac85068ce319c43fc8b908a632e6c28c8c5d0a61268e29a87d9982e141a3e8c7d10fb22ea2440c8a51101123e2478b9a934305bc455469593262af415e40e581ca1a524cfc6810a1526765cd849f0579266e3c887808f5f393414e8e4a818f1ebc06389991b8d031e0638dde933337446e98dbf17d236f24c9c719157a2e6a4c7cb97160a13ba36dc5c10db5262e293898786b61aca4c1c66b104625fe50d8c5d143925f63208647037512de1d584b709e91dde2f3877680e701c4039837c80fb01f403d837c84f72e3c0d580c904f50b8e17182c292cb024c073804d06f9258e5c987d30f69257e41d82e711a90af65cd85010579257650f8c411445256e3008605035925660fb81f3174d255e4b88c5312e525564d8885b0785254e78e8fbb1e623eac7a3893d116d25466d585471726376c6ee87431b7a14ba3b1c763037508965ca85930449253e2578f4285e7262c179494d97361a0c55f8518925b24b450e4225972a1fe4112493f9f6e1152276cb0309d924d63f587c08ad32c3428f45658ad215947108e231c322fc47064931960a2872489c875150d1e665cb8b050c851dee2948b9c89db2e742738c3b09d9167e06687c28b331e645c981c1006606b4021877a87d30fa42cf43f987f2167a12dc3f90b31091e123825a847308e46ef47af818e37822cfc7af0b3d214e3d78f9a895b0cbc79f8f5684df09c437687c70d4a12b212ec25d0dda09bc768483f84ba3b323efc25d1d950cbe197883e84e73d6c139471995a21c6214ec7df053a2e3a3efcb930fbe2e5a40ec3af12691c4600a89308463241c38840c384622e6a02cc0c300b11c9642987248d3f064440e45c590be1a7a2dec91f0b79120638a85cb0b89004e5cd8501090100360068012862b0c5449f481380ae244a164c40f0591110e7d98fb507a2110a2ebc8131729171e38785c70bae13724a4c7130cbe142a4a3c52907562b841da45478abe151a2d9c5b3171d04765c880a102392476387891c928b276c5c844eb961213aa4a1cb2909d5103620681aa9283197c277493f88161d8249ecf5904e524de2c98396926b06b433e870d124924c62e687608c072e5c0fe8b170c0524be5ca87e902e1249e2c88170924b198c28546e98dd22e72444cb1509fd1c465848711111122fe5cb88bf09dd24762e5830092370fcc1e640cd819a2e3a08fcb91023a2efc08f491587d21662489c0c303121e62488c21310820d743a18dbc8f7b27a455e85ec8b633e442d88fbd0aba0bc43de83290ab611547db8fb907363e8c2d7490f9e86243641f8f55065d242e38f87c0920329847da471f8e3e1c740d6415982b206ea1c8cf3907223cea47fc021003e1b745c7480b9f223e547d685a70ab20bc43de83290ab6202c21a48fd8fd62e4247dcb1109fd23e63e28c390f8523de77388eb1dd123ce7738bff1dd116b62d6827090c71fa43e4438f90c60e3a468c59311b1233e305860906d90aa641c82a8919704b45c748c58f0630bc3c04231957a) (ReplayFast.packedGroup 6 0x256c3384bab917a091a5d2cd4f12fa35323bccb910bce276c3bc88ee974717442ef85129743302c26c4b9f8606246a5ccc5d505192e364f985ba971704b41d3436f89d20dba072c0e517292e26102852e970f3b7c5c2cef514092e0e792859a97030d6c5bfc3d514ad2de67cb8fa71f7a10d41a1824b16f2099232dc0c50cb60f0a30dcd4f0c36353247ac99310ae2bca07ccb970e2603e238ec9f50e3a1974339850a8f572bc453d88f50aa61eac2a84b7d84e60fe25bdc90d04ad2596230896496f30ca420e8fb90b5f3e442d74b779d7e29da5bacb9b165e20e4298436f971e0dbc1ba84e50fb6209a5b9c705017a1a4a549c897100908366e8820d1ba529de22984a715e129b649a8623076d2596294899310ae2bca405cfb311023ed23d0cb290f4109f6164827d03551bbe6e886ef1ba51d86429880a86cb0d943b0456b971e25921dcc9ff0e260ee212ec56b04b91c6e38d825c8adb15ac2b642f18e3615b212ac2f104a9092e178824a8af729b42bd4a7394da3c7a502ca6d1e3908e611c8a76818f031c53b49e19c8a27824f7cddd14e51a961ac86a4928b26f44ee89c9078e2e3c0628944924b1c8c3e145bb920a16ea42cc09514091c4600887108e1b27bc49246a38e1a2a4a28bc51717351a7e42c86a28d031a7c5ca43478e3a27bc340834696e300f409381f500a201d25b7cac117352db61ad89f8900b26f44024b6b8d020b8258ccd4f1a9a2c6436e48fd86b60f6434c4883818a23f43e542e18bce220a161c2e105852da614e87c280770c3c01d40f981f22e5a5b3c21d043e203a5b2c5850e091a3e2f2868e96c706240c381aa94570c0c1ee8a2b180a283201dc18900752d6e71b824696ab1c2c3e645d98bb21a3a4a6c94d17352d4e3f4870b0f812d46715854e96770d6c59d4b499e4a3cb25a3ca9b104628725a2c9d5156d1abe2d086ae86170d742a441c58bc60c2a0e1c1c51776070a10dc21b14e503065b080c092a325445394a7b9de629ea5a1c3a70f912d0612087c8967f026c4134b3d897638aa135cb951b7e1d0c1354b3b87aa0f2259cc93d121a0fe412b47f99e8e3b6c3a4c93d1de20fe43a48256872f2e543fc8396806b0d7401a8dd295df353c6a68aef0db92cde41d88da96671c2c49a4b318fb6046a49ac95b12692c8e09381f500e92c862fa8621037500d66d5803517252c6e54d89e2963300144be41c7838e0adc50e482d9736293c416852c962b0a9408b48299a7216c2056c0b3015a02c4414474994f61d244864b11807203a2587cb61161721ac57944898fd61222584c8531f5508ce0318232924b1c3449247c79dce3ba447a87c6906720cc4084ae59b562e4c5ca8dbf0e862b92107c20f14f52c1e76d8af0827f353c09f8d4c96032bfc06288fc95ff03343e047b796ba264c4f888570f6d0e5e33e839695c70d74571403586ba16c401a8dd095fb3d1c78c893d1e5a0fe457dc90f04ad2be672189e095ef3ecc3998fb495eb376c5394af39512317c54244ed973a27c42764af19de229ea577c1d512f92b9e11485f095cb14bc1ae4ae39c060862570c0430082226256fca9b13d22a2a56ec5951e8e245449e8ac495b738dc10c4ad986ba380a264c35d0a950ca6264832895af3b2476d4ad59db62b4e7968ad19de229ec78c4acf9046279a566cdd11ba6082c0e986ee95932c0c57d42479c7e091a252c9e90f6d1136252844c958b168445b86af8d5e165a560c9e9157a0f6a556c41307b5233e7d98a451f690ea65cd83a916c2264c4e88ab7119e28c2492c681124923be4ad81ad0b1e0802352c5410a7e0a74477467590462a6c55643a987522e6c5c7846310721a945c880c51315196e409828a8773196c33a850a856b0ee415a4abf962e193a55cc7d3172d2ade4de8861136d0f0614583c0956b06b4240c5e3090112363f7848d186e1f12559c82315362c5c50e487d93f62d74592887c955b19a451348158aa6155a3eec815106913fe3ee84fe823304645c84aa790c22a421d4cb9b173a2d741d44425972e2c5c2124aa596ba1c5c3e14aa39722276c2f384de8f47215c3d14a9f8cfa142a54bcb610f852a565cb8b170cd622fa33fc7230f850d26619834881f32c5c07c44c1935619fc14484c09407280c5cd4a938cfa26ca4a6c839129920662c8881c8b7720642dd4a8f895a24fe2d088b7127d2a3622a8800947705bc15b850e94732d742464a319536215c54849df93be13ca1a4c0ad01620d2249fcfab1f2a3eec7d3893f1001203605580af0cd22032377c6ef0dee06ea1a4cb9b0be214b41a4882d0cf606ea501cb2f0185269e05f80e10a8524460e981ba8aab15542ab436d97360db40d648ef856e071246dc8db1836237a3e3c8f1037505fe41c86a482f705ec0bf47af93d2030a376c78f0f1a1b5447781ba8d4b276c2f38b2f12ad156e2ad832884af28ec42989a704ad16c65188a03122112ae51d85b084df28e45188a0304dd094651c8a0314620942138ca39140628c43d782710dda1f1c35284ab1ea1086651c8a3b0431202e51d880a8457280c518822a900f28c450188068b2f28ec2cb45579472155a11eca3114061ebc11e457b947215ea19bca39066d09165018244885328e45018a310f5e10a2129ca031462094a2aaca03146215522a6ca031462153224aca0314621252228ca391462)))) (q (q (ReplayFast.packedGroup 6 0x5740b9835313a60a4c1488b4f11110dae1b58b970fa6209454e8b970cd62c5c50e8371137a2e5c58b8a9d0cd6287439184250b960ab21b8c9f106e10dae5c7836b172e2c5c54e88250cd6287453f8825153a2e5c3358b17143a27d44f9895b0bf10dae5c886ad06d5280e5018924948f1f34501c605075d06460c981908d9305bc364821693c31f4c29c49a18e3e1f9c57a443789f2058c220843692db1f843e4478182c607fc2eb477f8efe30e43c0413996c204e2480c9011f651ab618b86ac855b0ab41d7496b907626823dec69f0501195620b8654827321ac3de4075827201d24b2ca4b149a2b9a1b8c37106d61362476c5011371213e3e989e50f851d3623c83f48e3f151c57a874d13dd089e3f582268dbf0fcc5234667815e02cc3338159143506460c881aa8cbb27c4445465581920a32301c7170fa60c42276c857153627a454844619bee38044278b96867b14a45ae8b9c823b2e44092811c86231f0c61287c8852f0f74407829683fb38ac4f0408590ae07f404285291326118457942f58a5a30cc18841fd83fa241c5ce41fd810a2594276408590ae02120a6cb2f16d5021617a81fd1556264c19e8a8b010a127c4f48b9a810b0bd40fe896b029a0cf44c98aab151627a448483af120a11c45448413172e2e4c4818b8f018a1c2c1b48aab010a264c41183310caa0f7c14d808f078e1e7c4ee896d14061b7c3d986850c0624aa32acb93171e240c1b480c5178e2e6c24e890712da195427c84e106dd19565c780c50fb62e9c14780f086630c9419883c2829b05344b546338fbe2e1a0fec1fd171d1646339865d0db50db654d8857151507f64b5836d06d20bd44c9833d03fa127c5cd859112060db22c8cadf10b60594432849b0e3e0fcc597828116d62e42238c9f50ef20eba0fec1fd0e162e5a0fec99305ea0db442b890512121b5c1ed89f50ef20cf44b58633179223b40fe899305ea0db45878b9310ae241448486d707b627d43bc80c5067a25ac3198bc911da1274245836907ba11c45cb89dd14060e9c2c841fd972e2e4c58b80c51536208c24e848b06d225b4495865503fa238c49983d90b220cbc50bc29d01e116461b78bb10b221382501cb97162e13143b382af16ca1ad23bccb910fd61de24d6c0fd016e0eba4b6cae1125518ce5608b9a89071f843c2436d829a25aa17ac96b029a0da419e84911736264c41189e9153625b417a817f17210bd650b89dd10ae118c2488b9b1326120c52b89c905ea0db441c863292db2d84518496b973a241c276cb9d16ba13b24b4cb8f1a4e084a476caed15d62a121b6cb9b120a2424597883906d9226677a857a902b154425d8b968f532e5c2a684bb0aa10cf65ca833d17361a0c4f48a028e33208c44c46ed9046228a33eced3094e205219ecbc5067a14a438c852710ae2bca2c8c4f90fb514de47686ec8907118c5c783dd14ad0cf62418719179a2f1424183690a6e240c1f98b8f067a126a29bc5370e162e5a29bc857172a1fa438c8483172e241448485370b2225b46118969175e0b6c3c789ac8b232e545dc868512ce25ac3d4877d0b2219f41404a1788c6285a5e6c90507512f2e002869c9793104c1ed4bc787a60fbc1e34bc58906241c5ce4aad955a135a5bfce0111791dce4188a5489071dcc2418b9c8ee7053458187210ee509fe13f8b7e86cb0c4c1b24bb98e5e2ee256acec715a909562ed8786806b2e4469b803484870954121497792ee31144ba4b4596c2181c5a24bc195ea38024d6c59113592efe0208ebe977b1fa4385872e87532e545c885930ce20edc4ad414d829a120c24883a8977702f444f4bb78bc2136a1aac9db06a9204641c89db1021153e25d854e89072e3c241814d12ca2e545db8463130d2ee63428bae976f0334062867095b73afc56d4617855e185c2c482b09237031448d4bb5907e3b7a5d9ce0104312a4e10f8080890705342418a9297630a6c4e7472f8cee1e343974689930a1a225d7c2af0d6a162c3824bad98461e1a549c85515362d8454889f313ea2a4a5b7c609075d269e7f7825691eb06b42fe866314392166385869d0a89213e2a48b3c89271d9c2ff829d0136124a417c29d09811ede10e81208e83087c09042658e161a743a8424b8496099228fcb9b0d062dd21a4c84f09dd02b65cd83490159130638587e90f9512a6417853083cf269c0dd414d9536264c42b8a8b13e627d428f8bad094e3b4c5c9896516de2a6c47a87b716c2215c4c98a8b082627cc4fa8b8f15be3e8c71b8fef1e9e12bc7e18dab108a031c00580c5172e12ec0a68743091612742608dbf1b8e2bd4703856506b63c946fb8e0106de386c254824f14b2138457c8ae51c1a22f420d825d0a96091c7d985770aa220fc76481e71db615ec578857d14e63cc47a3893d07f216842cb8fbb1f563e4445b451f9722179c3f5895b13b6136c2c783af09022e5a260cb9712ca2a6c47a8b57169a2d8442b89931516104c4f989f5171e03145d684c10e162c5c2ff878d0ece172c3e781ad10b2239c175845d163e147a260c35b16da2774260451f94ca147a397c787184619820a6c70b162e03145ca87e906b62db44ee84c10bfe1cbc0a644c18e7e1d0435c85d1106e1e7c260829d025a1e6a5d6cb6f093e2e5454d885713262a2c4f989f5175a259447a8b61171e0fcc5b64bad9722) (q (ReplayFast.packedGroup 6 0xfbc0238b950922209c081802d06962e5c032807b00620a6c4f8841911f6275c1c4837a80f706a40d380e880cb06d40d880e8805f0a745ae87211602011c7e183d9142201ec017808b0ac22e5c5c980d9172224d40e58a090b86262c20c402f853a3f0c5ca8491005e03a407680650206041415c81a9096e2e5a032c043056e27743908b5d1722179c3f589351412142c0b7867308d601941c582dc80cb2e444ee804d05ba06e41c280650c8e1a843ca81bf0a210366049808b172a12444a98b410a2a022c5ca80d90206041434085c30816034228ac0f1006e06a443c81690b8606ac205c40b05c512de3e98b9288d70dec1be83ab104a2a6c50e41bf80c607a203dc29d172a00c43e98b96805b04940818107020a03fc01640479f8611ac41e86b280632d743908b0108ae3f0c1ec8a111726062c01881c3037e07c401b806b172224d40e58a09008e01c40d585c308160b8c0dc85b3012601341bd407187b2022c5a2882706f6013440d404783960f641d584b709ea2e5c204898b097a198c2e188a7011600340dc8047104d01ae5c98fc3031606fc01b81c307de0fdc4f88a31157a01ac1d589d709e901ae1ec8b93031612440e18b3d0a2a0b1c038807906f6022c0d5807b02d201ac21844579f86116422b86b28a2b0f644428389148223ec27a851b0a292fce05c88d497e304942d94a5b958e296a5f6c07d00e610c25a2c3d901160dda32cc6730cb10b8e16382e293f72d745cd89fb157a28c232bc90316890b961728b9a80ab0e040f580550cad2fae412837c97d31f1461b87c097c70ab45f0cbe303c92f7e59785df12ad2f7638280b50d252f6e1ec8a0a89e313c45ce4bd989b604b431d49a193422542282cb9d16be2464278c50518c213c227bc717160a13da3cccb970e2e2e5c33587d30f312f5e0458a9297ab022c1be484d813621325e9c66b160a288a172c2e513392f4636a870b0be52f3e7998595122a16842ac82430ab610d45e6cfbb1f5622dc49e8bc596923d224a1c943172d2ee61d58b0514b1265657a84cf12a1017e5c780ed00e60a0a016c05f057200b40dc498d931a26545d446e99f46214c7d586e8970f2cd459484d6906b205c41a4429885216b413884af1e212dae5cd8acb0a610b1616282e296cb09dc1234b5593a20d4a54fc09b09dd26d67a2890c933f026c2b084ee90f71c5c43d48a78a1605bc54f899f136a2e5403bc077114d2d065ca85c90372058c43c426d82da0a9413649318cd624c259ecb8f03e217241418b158126209a581cf2504a105860f8816103d5109e38b87d3084d2bb6045882690db2c1448c886c915b07a40b783810fff1fac3ff43e38c861b640dd4133971e024c1f1813301cd0de645683789343157c5ca8dbf1b8e2682575ce011c361cd228fcb9b1596147a573c29d0e461f0a56fc9dd13aa0f1a55ac3a511dd01a6031859300d11a9e15b829d00861a9c0df40679736058c43c8067086109de127855f1b8e2bd47018277167a2e5a550cfbb086a14d2523cb5d11f1280e1ec891a93a72e540f588bb0b910b063f582c08dcb198c37249bf8ff616ea2a7c4950a9d24b65c880a31629070e0e18b9291f70fdc1f7895881a306ac2e180d090032e4469c87a710851e5e3cb85be8fb33afc33e45358aba20042ad833d04950bde5c982f70a6a1f443ec453597260bdc29a48ab88262d1a1f0c3e1171d1d3e20488aa89d71c2c3e0420b9ba2374c1058b93099e2e543a784ea8c5317a4314811690cf215c55e88059072276c46a47a390ce225a374cf9709551b264df88fa826304bc098853a8d5b3e8c7cb8fa71f7a1574125855b08aa16be2d78fb8828f0c5c0a345f784061e8a2cfc8551009134e29386ac86d320ec15e434f853a046e5c880611682046a034c069042d0ab612086c8828f2a745cb8147173a1c5c3e9884d162e19ac37489f1125a139a0a3ca9d069e051c3858b96828f2e5c3e986e9084a172c0a3887f075d051e5cb87d3084a2e3c2e5814717221ba4515852707e6167c41184d305590d3e54e8b97162e19ac4118a1c828f2e5c0a386e90c050a463f58b5482bb181c2fc4147971e051c5cb8481162e19ac3e986e910462aa450e87eb0e16291a0a3cb9d0a4e0da44828909172e2c5c33587d30dd205744118aa90bee28745cd84130522280c26b870b166a051a155c3370af909261558248869b0b941a7834c8caf05840dc415b82b62eb432b498381920f0a4a1c5cb084925063e9866b0a0d24760ac87bd8ba20992268c2a509a11c466a786491a9914d63e885348ccb2e5c332850702ae1512374c82315422e5c58b866b14fe2872148c3170e221edc3a080c903560644148466782b2288a034c06903d1051e17081470f7917de5548982898f131c612843e8b330acc5d34505973a1c844a144eb83fe06e2206c07b09d501ae035840c89d701c42164371973a1c5c27540098a0a0a9c004415d82ba2e744838b2902ba2e743908b030dd1057618b8b97104a05742098b1711850576293815c86d7182448e41818c0e0602149c71312810a4602e859883031c2c3f585f682e70a0455a415d972e1f4c4128a9d162e19ac50d836b0e9a199c06e828902e61c2c0ae4173904a2a745cb866b162e28741b58b8f14562e444fa89f314fe256c2fc415d9206141c0c08b97162e190c1fd8159030a) (ReplayFast.packedGroup 6 0x1f5c54f882697431fac3e54b0b958e2c2a532ce191c5d297e52f8a6517511f3676984a7160d04d656381348e0f1f843e6430587420c1237fc7070dfd036e06d88ee85eb17c417a49659536288c3358b96894b2184252419d833a18f44b24aa795362a9a21ccb910fd610e23cccb97160a2e4c54e87b70fa61e6226fc66b1b550b865c885dd09be05144b942cb82da018c55082cb15e509a60b7826905c12ba65748b9497072d745ce4b7f81ae237a32ecb5d0cb92d960dd869d0bbe1e22394c7eb0bce1ca258acb9502d22ba624f82169593026c29e4ab996ba28f2163cb9d0a020caa161c2c705852abe40f81ba8a2f1b4436585169543018c4c986d1042d28865128c2d14412a0633586ba93bf2cac3fa8abb13bd131e2638b9c926f263479d4135926e2e52073c1350126039a149c293172d21d643a820093532aa450d4943972e1f4c4a147db9e4a12bc7968f471e86110649e890d08770fe43b0423f847e10ec22087da83cf26a40f3414f854a05b42eb414b8296053c1fd4a498cd6140a3d0cedb15e21e847744a479bee1524520c24f15c928be7d585a3154128562c48229090105f646a817d11b928265c889db044d242e3f4890a93fb02541c7861889db1a741448ba3037507b64fe84ec83d72e540f58bc303d927ee3f589e18e162782488c72315720c4237fc6ff1222082a244cb61091126561fb87da85eb0bd45cd498f972e37dc5bf4533835a20c4299496f875e17b2263c9f1098d259e5c78125142920b65cd8abd105924c626a800300e12466144882b12062d52441c88317392426177888a920b1a1415748f1966a2ca419548a7958e2162441c5c1098f2c14263487d8d0a1ad242cc3af146121361ec86a890832ac456186d4907b13e445d4835955224c240dc1cb12b5121e2438497174d201e7d08a2f1f451eee3dd87bf09b51c0e4748702900726f438c47dd86b6149c5dc47b78cd62a740ba432d90d60cb23ccc7990cd605645e947ab828e0c145c945979e323ccc2ca89150b422f342cb47a195e21eac4788ee68f2f0abc2f8867b14911e5678c8bce8f0b2e0c7a247798a4e1d5e18b86c28e9f09045f4472196521c823a6c86917191d065ce8ba107691c8648389f115910de622e898d06f11c7e0b7816d0ef91b0e1ad8a028d37018c2c9869a83df0a9403081ee8d532e3c1418b1503711a865ca849110050c6e10e821f06351a3e0c5876a8ceb201c2d88b928c1f02c405787a7174a2e42088c1450222120211cc2391ba2031c4228dab1b522f9c6e9454f819a183a238c9f308e1015602a8b9489d71fac27542778a9e2e5a07bc3f313ba20e416d402d81ee00b20c8c84104ed03460c880d08ce721045b246658cca2e4a32cc859172d18a648c87a08c3f033444145f7962e19d206cc9d101b115862b0884c8bb3066c3cb45b38e9e2e6a0b0c1611729167e4f6883482b705440ad44d189a22e522c8c9030b3d089e1138b908a4b10245e44305860a1d321f3c3e717611456484868e8a231d045ce450b8f6e2e7227ac9090bb113b648287dc89cf241c43e44a39326128a0b5c411043a05aa195cb9d0656135a263cb9d09ea3164273436386c62f5a25ecbad0f0912de12086288903131c5c8447d86321b0a1b2c40f06c911ae484848080e301c479c4457932a2682213c71f12a11066293830d1701102e00e80190415100e011801f04150f5e3bc81ac821b042c08687b90f7e15021e7caaf0c3d01be036806f08550ec655e8a3087472af4276405b80de00ac02d41bd837a2e4a15cc9eb160a18e214dcb35080508b65cb89e5177213ba101c723166a2ba426b41bf83aa13520dacf25143d06a62e1898a834f06b44fb895b0c3104261eb83cf12b103664ee89db0746284205dc82506ed01c679d83910d5101ae29283f10795019e0bc8972808f2e442c68605076100c638b8b0509e900be0178b5d0e422c045c7402f80d6246405d802f120e3164491891f16ba0a74390883b06221f245c887e910722e6c0188b8f008e1fa41208fc3172a2e6c248842101362e5c5ae872113e210644c78109081203645ca8b9b171e102426584bd1316019c3a780710459036615b847d0a1d01ae7e1891901761c84017896f12ce248462c891f13e22d740d3891f123202ec017890718b2248c5ae8fc30e422e3c1ec8457008e284441c8a6117362e54018809b01b22e5c213806a834f2e4449a8097039616445c783d90212209c5c8882b146225f446384c68213022c52085c3131613d2018cfc3171e0f645088827020a00c2074c75707f502ee017896712322484491891f171e0f645c98fc316ba1c845808a1101d2025c504865902120fcc42b85f70176231c2bc82cf0f3104265ae8b931722180c5cb40e9972606b42ba80bb92c62e5a017c02f171d01ee490891f0b220bba02bcb95031606ac068805703660d2a017cfc313f629843908921123e2d7448c890718b2248c580802f148e0c445c8807b0136246449183d914220fcc4ee80e9172e02ec05c88dd080207ea074c10905dd01ee5ae872116023f0c1ec8a1113ba00bc523831117220fcc03d87c9048200c45ae87211602011c7e183d914222e5c58083d901d2040c07780430f6903a65c98fc3172a12441568949035a02dc3da407b9f8629d45408bf3040500c65ae872116023f0c1ec8a1107ee))) (q (ReplayFast.packedGroup 6 0x24343578f430e8a13520cdc1a50346067c0cd86e30fa214ea159cb2509ed091e50c889c846f0e14001875e84572c143a042138426120c175422587120e0c4ac4023861a149c237401b8316008c00f801b09222d020e2c1c5172108465c98aa90aea140a0f0cb35164a0caa0ecc99309222bca0e0cb9d120e0dc20dfcac1173506665f08216832b1024163418f916e28ba0c4cab5074a1dca0afc3dd060628320a9c9f107f904fe5ca8dbd099e2f2209ecaeb15f104d617a8b9a819f2e5c58b80ce8247174c14a41199386054c5578a24822f15cc44d40cf972e1c5432640c1837e01c203bc9371e7101661ec8982806b15bc2b888f31dbd00764238b9080232e5c00e80111a6e08144a8846115ca2e443388ac70c02181436b401d802234dc102895108c22b946d580350a4e004469b820512a203045c9801d08c22b945c78b1b1b56033c5c885e70fde1c8c6a78d4d0c8e0164011800516321a7433b8bbd0f122fbc12f8b2f00ee16ca02cc8ff172206e4577811703aa353c6a6813d1722191c09f81d10fde0784391849908fa0fd4425828b0002126c35189dd07e2256c113839f0da21b2c02c82e7086d045e2c98ac713b603b2067cd270ce900d66de852f1a4e00d2060c0111a6e08144a8846115ca2e4439180c0803b004469b820512a211845c78dab0036007436e8d270ce901b65758df680b32e6c59784a916c900460088d39040a254402c8dab002234e4102895108c22e4c3a1896906b901665c78d3908c21e9c115405387e6031408c403784b2098408b401180222e6c5c98723171e093c4a8846103c22b945cb8df71c0222f401b8053018a0fcc02c847d0232212c2948527000213344ff844a80b3093c4a88b8f006e2e5c2308ae500222e6c6d58dbd0a5e0d7420186f50e6e1a0c1f980c50fde1c8c3228b2f04b209845b280050506048c03186b080a7093c4a8846115ca1c8c0604037849e25442308ae500220d545cd402b95960892008cb8f006e2e4c015818f002100ae3d38059006e36ac5c987231a4e093c4a8846115ca16c456387e91a7203040628011031200ac0364029849e14ba008cd27049e25442308ae517261e9c6d585b11a7238dc123801100b22c6c5e68857131e276c2c98ac70eca257c41c8be6802300dc0088d39040a25442308ae503b22e3c3d3822a8023264c02c803717261c8c2328029006e00440ec821b08c2093c5724011806e0164008800108ca2e4c4c980531b561c8c5ca8dbd032a164c06087ef0332150c11b824f171e2544297846106ba374410884a3073a0fdc5b64029979a0624014802b172a03043f78b8f00db261c1ce886902bd016602c824f12a1016671b8247006e2e4c4c7806d08c22e3c3d380590e4636ac5c980c11051016601b8e37048e263c10f8b8f00a60162036cb9500c2127c0b682a517c101661ad8ba2806f093c4a88461006e016469c8b8f0f4e08aa02cc95108c22b946d580371b7a14bc1ae8b93172e1fa45f98b1b0e460164391848880b30e6402c885b00da216c3f48dd11ba61bcc39181c10632164c09a8af30dae2d345ab86010bc2276c4688765125e18ec471840105d620ec0a28acd050a0f04424406d909600040368313072e04d44ad8af3169a2d5c4ed85930fd237446e986f311a224bc471840105d6176c56682850c7621240a283c080b30e645cb87e903c21c8c1b9884b019e14a43fe839d0c46180431280a7171e016422f8869076d033e1ad81c1019e1b7c15943c1888a2c7c2b4415f8e4614a43fe839d150a18940af8764876f057c46a43738fd200041ce8b8f018a0dca1cec7230a5229b43fe439983a2149c1b980c5171d0dce5c789868567164c4ed82db105620c437783b712b606b42e38b8f06be1aca109c8e711ca17641b985be83c3003c00b884a806f254401b8e37048e263a0eec29b0ecd074618e831f10950466384847d078103b6415885711a9023e42b8bae8113215c35a408780c20fcc08c403792a209842308b930e860d745728bf3163636ac5c78d2704262e3c5cb8b93006e18043028087043a087c2e186d6810f204c2e98001103900de5c78723018203143f78b97043a1f2c51c8b53105e1ff43ea87cf16ae07742c9808705160e7401b80eb0bce2fd2043c21f043a1c241268b8f018a0a94280872314b22f1c1e983ab0b26216c5c780c5172e0a940b6806d0bce20444ed870517b208540378401010e022424e81e103a2048c1598399174e03b404786a487a7174c01b802707a6276c2c985e717b10f4e5c780c501d60e6409141dd849a0a940b6821d0a02204c32d828b07be0f4c24d885713ba0fcc08383f70eca2344408883b05d608545f381dd010e07442cc4bf593b62f62352c09b0d492fce563821b08c2093c5724be78a02097c2154269966a09a258dcb1b043611841278ae490e32e540b6887096372c6c5cd840908262f5e42b8bc2949f207c5278a2096372c6c204851e9637215c58d4bd3902e28825e6c84b049e25425adc5c30935212e5e68b5a839b07344254bcd8ba6263a5e4cdc715e92ede5c8895b176e06b25e1ca9b158e2a2a5d8ce3715f120a66938828917b087c45e8b5a975b104c1e18467158e2a2a230c4611c6e091a3d1c7ed0da914ce304860b0f4614ca5d1c70917b5272e045850c823f2e4411f811e826f0a3c09b89ca953f) (q (ReplayFast.packedGroup 6 0x203c37c8b97011a2e4c38b8553061e13da37ccb9106c5143626b841315360ff2046c30d0b8e2e5c187828b07ba0c24064830d0dea2e6c2808b6709ae104c23f8b61078e27745a6885b0dee2a745588ac3076a0eac40787b7075619ac51187d30df21c2c1fd808d030a2a4c2868b910bd2285237cc70b07c51bde26b841307d51bd618689e9157a0db2379c3ab160a0ed21accb970e1627843ae83588de31c2c42846ef8aa2082c26446eb921a24c47a146e595ea1f9c32d46df89921f9c25441ff8b9206e40ff84ee8dbb2aa4375456f97262aa42b746d989c22e5c1d5866b111d1ac64a08b928d4f02d4401456f8aea15ba29bc5370d391a9641189bd11411a563f4877c8d0738540fe4677937e06b233ac86b0f3919b60228b108cb7081457a89ef13322e22328cb9312c6230c2ba83ae85af0b5c32882cb0a95194616b8e371bee04f62b1813c8c9b2a7c5cb46459dee2812312cef714e515ee77b857a8aaf3bd4539425384a6155a01ac83f0069180e41f8ee08bef1f7c01a4239847238122afc2391c0d002e11c800a818f031c702454b818e381a2a4c0c70015151e33a8548895319d42a543b78cea380a127c24f0a8d0b2e127855e840b08142a3427785962e52086cbfd09510406080810c839f00541db412382462e720e6c1cf039906460c8827686bb0c0c1ae4087810e2e420a7c14f172900c60188b9c8b7f2fc45c74515962622c2059c0b312310ec64f483b088af025c4fe42f990b60be21a4c5df0691006e00d8b94884f2d5c4ef41ed90be07b216cc70f0a290b5e22b824f0fd61c2c16b833d05b22e742af89a112a2109c34f813f019636a430085bf158e1b5a22bcd39040a157c22b8d270489079e08581e68b9727541b089b68ae32254449850285af349c2b4824f05b22e742b889a112a21fbc3e982d70f8a033416a830d131515c6127855f018e381c71b85710e362be45758df68ad338dc127855f018e2e4469c82450f4e115c2b8871b0e162be42e585690cea21446d5459f90ba245c2cf456f97261f4c52445699b7e2e545c88d390f4e19b2225ce371b7e08e47068569049e1c6c4d0856e85b317dc16c8dbf172a18944d0860308962e4469c87a71a4e19b2312c205089634e2301c2d91b7e08e42b885cb04ba38dc57c45f785b236fc11c821b0ae238dc38d8af91482172a16cc7170bee1f4c3f482d88bef38dc6d58845018e002c6fb8e050aca1c6c57c8aeb049e254209ec565027917d64188bb6827b04f438d456f8ade2be22edcac707b51766102855e8b97381c7018a368b8f2d744f8847e8b7f0c3423c8a7f129a16ee204868e8b63383425d8a6482bb2d840ae45718016381c2b2456f9c0e386439a4245972234e43d38244878b08ec1e245699c1a002c2b38565097637e47024553853a0c422a1c30f09ed150624a88148a5f3b4c76d820e8a27353c3258d4c89ef0f64184804104f50be64c9846305f113d63e98aa489df268c5c944cd862e2832232cb9107e61192254c62d0285128e5ca824102de2f8a241c3031675066e3f1819a88df2d744f58abd10ae2a6c54844659722018449644618b52253a015c02b172906760ce832688bf1a543b44437972a081c21b444b96ba180a17acb95093e05b417a82a500c22f8221bcb95054a1bc2201c8531f463eac374833d0d590f7e02180410a0506560ca8b9c87a71f2461387ca87833c442d48784876f2e3c0648aec874b1c2c3e7870682cb27b42dd81650e490e765bf88d4869317443c789850a250cbe38587eb0be9076e7d98fb514d222946e88dd308161bfc4678b930dee1d0c5ca419791d22dca0aac30d08b211b453f8a6f15062e5c58b815503b62e3c0aa845908da29fc5378a83032d076e3498b8f0d4e2d1a0cbc8e5032e2e5c58b882316ae1f3c19785d10e72076c157432f971a2e5c0cb8b1716ae30dc3e787b9072e0bac33486630d4e0abc27a81ad040222a445785df163e255a0edca5f144d05565cb870b02aa2e5c58b8541084a2e4c0ed8b57169a0ad20aacb97162e29fc2e8832f16ae2d341a482b5055e0fec0aa85f6869314ac5418a7914de2d741978b97162e208c53f81db07821d4c5c9432f972e1cac53f839c83b72e5c1e98b9703b617442e58a8314de14ac5ae8b9d14fe29e41e085f7076d076e2368a83061a29bc4118b8f16ae1a4c02188a1138e27145cb8b1708b229fc53c81db172e2c5c15b8b4683b70e945ca83d30a8210941a487e90daa1be42a181db017a297419743d395060c34537831714f22e345ee89e4874b29fc1ce846d172e0c5c186845914de29e454186690cd6070c0fa81f1074a17441578b8d17ba1b921d2cb97061a2a0c53c8a6f14fe0e944e4831707a62e5c3348837055d0f4e349870b07a602f438243d3862e0c345cb8663162e2e345ee8173172203143548005065d0f065cb85d10b962e7458b86d9076f0c3441188a10d260c5c18f8b8d0e0a2f7405e81ad0112072c1458944874b0c3441186511142238c1ce8b970cd206ec2e88836873b2e5c58b8b468387070c5c74399972a25640c58878872f2e5c29f84ef0faa0ad21c1c9f3172e0ebc1b9c9e512850dc65788a7b11e6154a1aec3dd12350bd65ca8061093e21c20d2cb9b05ce26720d1cb9d124213c204ac0a5012a027444b890a833f3e8c79885951e92245449e8257116e) (ReplayFast.packedGroup 6 0x275c131c399069605a4131800d0351144e30785131632297c309484992ba05d41f140238316008a423c31f0ba904de5c788cf026e110a41fc06313261b440c8482980e6260a333cb93153a19ac3db8666903b0e842e185d481eb03d455b4815973a27ac17782b29027018c0b786cb03d10efe5cd8abd077d204618580da8c432cbc31047fb86b61f7414d86208a3f3e845cd839b1e4a17642a4854b0aca0bc42bb83370afa24542d083b7146e2be45008b851e623d1c49e88b71f563eec29a84551f6e3e9c7ca890d1e863cb478c8af11db63b1c339851f1b7d131e5ae84c68fc71b5425e45d780c605bc36585d68fbf264c24c88de8d8b018c36281f9070102be05580af0c7105465cd8839157a14b40a880c28fa30edc3f38ad88f8b1c8c3e547bb93ae256427d83b48e4b1c942a8414b8296190c0dd47b380522b62397c8b311a61cba3cec71716be21b23c9c6c50a0d1df620a805887eb0c5c1fa4109973a0d6c19584d909f213a4084877c84ff2d741d8401790ae2ae200ac017002a203c13f478995e2189205dca21075602ea3c2c0c911f91e0e06687c28eff2a6c1d78a868efb23ec1e3470f9166234c387448387e6120a2f5c3090bd51cbe774872e8e933c9455888b300ee3ba47a387488dfb1bf426a4777960a18a2124c4fd07ee092213bc86b16c204e413b8b9a8ee3155c5788b811db60c0c76947699d8e0c923b0c58f02e51d7e039828c875b035405e83ac8ea71f74511817507c51ce656c830a8e6f1db43b789708dfb1bf403b450981aa02f428447358e9a05ca397ced3160d1b8623186e0864b180c192472b9d9214bc5c285968e4f3b1c76d8af10b2d1c966fb84c88b2f3c442cb471b9c6e2be2143c681050d1c3e7748ed30c651c1e71b8ae280632e744f58030867f11bc7f740a197220284092833e8dff1f5444443d590ae2bca19ac47907aa0cd22dcc3c1088108162ec82051b8e36ac6df87ef0b711be61ad83d5173d1bae79284af1e5a3d1c7a18b7c886313f427c8ba6831f16a42188f4904e6096c0c7443b9e923d0c25682730875197e303848c8c8b38dc5ca8b930e86086c56c8a4701b5158e75f845314ee19142cb425f90ae097c5ae8b9d158e147c292833d16c21bac42b873f094e3b4c75f87e906b63d3c7f78f11172e37dc25d89b30ac6085405780b10f1e13545b284bd165e23c414d8fa3043e08747c88e370596031c5c78d270f4e03140d48f2517ae3f0c4f9865f053a1f4c5c98dab12a606f44678bb28cbf38dc6fb8563172e1f2c1fd895b142619ac69c8fb51b56196c1db821884bf2e443388a550c0a1804418881d172d08565ce8ac70a3e149442b873f06b6197c5cb86eb0fd22e741ad81d502921e3439786690a020b1c52c8bb904be13a41fd85ff0c9e0a7404d8b8f018a0f645b6805f104e0fdc11f82148cbf023c4ee865e8dd71c2c5cb42938fa61a7c14981ac89e72aec59584f28d0f00e42e1435792f60d5c5c789dd13a22e444fc465f93f22e3a325c3d901b20d4c35c88dd12762eea0a4cb930fa6027a053c0cd0785003e00785d30291029605280a70ff6079a230c0bd113910c623083c0885b2e6c2168c0b0861192629389828c831fac3bb45bd828e11f45c944ff95522d2c58989c109fd08ae1d5822a869b127c03083f30699079e40b85bc803b2e442c981e7003914fe71b8af88a1b3ecc5338fb4804711e401144f791320a9c2bd413f837a04fc6d54325970a1914153c8f31db503a65cb865f01d22522028c993158e2e54152816d00a20642136c783055a1dfa127c8c1116a2282105c85b0e4d076e39182410f81045e1578117080d06f61278af513de266401440758b9201d40dc41999f223cc42ca89151f463cb45e28bcf127a3ecc7da87450ec2111c375419183322e5206dc191172d02365cb870b098a2e2c1a440818afa24547d18b851e62067c7a38f2d127a3c6445b8af10d5e3b6c0ed8ec709922d42039c08d00e62d9c187828b101e020404d80a3061a1bd45cd850109ee2d7426b8413128e2e5c5c98041037a09b4385879303f614fc14e80da837b176c5ca40db856e0c940de407380e60c0c187828b0dea2e6c2808b6709ee2d741ee830901922d841e389dd09ae104c4a3880f0392216c5c88b9701b62e443a68b970b1e06b43318b4681b7179c3dd848101b62e5c05480b10202174410540db81b619a45a340db8e9a2d1c167866301b503e63dc80f912b5082e3d982ec832312ec3b14073861e0a2c1ee830901920c3427b8b61078e277437a8b9b0a022d9c5ae8947101e0c0c42d836301160a9c0b6819100e6264c55641919bee02346d5880f06c634dc5c9830d09ee1bd45cd8501061e0a2c5b38947061203245b08e371e4a2e445ae8b971e22135c2098f4f1fde2d345ab82d70106176c32085891b7e082c42280c70cb62bac57c8f91101e0c347e183031da60f7469381cf0a1a353c0c88541006a2ed4764852f066e3b6c31286488c8302345c9885b0606203c27b830f05162d9c1ee830901922d841e389dd06c62e444e585e9010612040e786410276191c0dc81d5059d192678c8f2d033d143609d86410c92192c0dc81d503760f6c54d861314c61a1a153cb91172a1fbc2c981010ee101ce03e80730859085e5ca821707020a9c11285c889ef1bd45cd850116ce0c3c145830d0a1a))))) (q (q (q (ReplayFast.packedGroup 6 0x6046938b8f059603a403389f505f2091469c86e500f637dc70089f302f22e444fc89dd018a261c3a0837509d20f645e381211da6129c2a58413052a16c42a485650a7e09742bb84d709fa13e47a78857095e27a47d18f251fde3e44039836f12b2209c0848fc3091638dc11f8bab176a22642be89150d5e22dc49e8f471e62155c5788edb1d8e3afc1988321096106065c989430ca105e65b08173912e1642090c9f513e6104c26b8295170e04840bc81210e161fac2f3846b02e6256c394868d050a27dc05a85810f221e2c0dd8823162e1c2c54d88fd03021c2c1ad88fd0c5e187c26b872d0509060657f8a1b16ae29740bb84050dd905e65c880c511f9048654d865710c20dac5c881ad06ba1a9a074c35b0456019c20988f10e162a6c0908d2705962e3c03d8df7018e12ec0338413058e383453285490ace03a41ad822b171e01ec033841306560b1c47889f513e61c2c54d87eb0bce256c3948c1b0b121a3414281bb103e20ac4b9817914361cb45d040e99a722e4429f825d0f4e031412284a710ae0d6c3a084e9065613f411583d91e2227a47d189f513e63c947f78f910e161d0c0398fc315ea38dc7008bab006a0cdc0748f4f13f22f1c47e89dd1da62ed45c28f310b2a245408485970d5e2bc445b8edb127a3b247a385511e723cec30784c9132e26440ea8843055e06ec3488dbe82432e4c3e9866b075a1d9c45f8643042206ec1d7881f1056179407d8a1b02f225d2084c0631f66110c09b841b083e0a8c06b8691032103a669382cb018e12ec53285490ace097401a83371c6e2e3c5c887a7018a34e43858b61112e2d4c6df88010992154476483251e6216540828dab047a2bc478c80e904d6155475f86f91da5041643f884e81d33cb47d1859b031e10ec7d98fb50e8a111c4984073971e01ec1ad874109d2019c209832b09fa13e416388f113ea27cc3858063092229fc0c58a75160201cc42b870b00c61fac39482690b261a340c0851880e72e4403980b9112e0ebc08485e50f6e204c34a407397221f045a98241069607dc47d8b3080cf0d6c5c7807b00ce2c5c54d8823168e198c4618b9305f22e4442b8741018a018c0398bc701d2102454589930da209245c780c507b20dd45b6898713ae209c07f8105001a016c1a540e980ce208c58b8b470cc601cc7a784a7171e01ec5678a9b056e230c5c982f91722215c3a082cb1b5606f42a5874312d22b6451b85490aca38dc57c825d095e3c947f78f9109ae0a545c384fd175600d40748121171e03145c9836f1726062c0fb8473038504867648fc31516180c27b88c7119a201c397857d12ae155c48a85df0bca3cc433b8f470b0a24f44048ac4821f2c5c411866f137a240c32986890ee903a670684bb0aa213246fb407396c214cc2c84067971e01ec7f78f910e1612ec54d8d2705963c441ad822b0e8237dc27484e5018e21743a1806716c22d5c5a68f4f04be019c5b0870b171e01ec1ad822b10ba1d0427284e907b22a6c03187eb024201cc06288570c56295c5b68a8b178623ec08a810f118e0d2c006858900b603a2039cd37171e01ec385835b0456217403381211f861fac5b08f4f169a2d5c3a18d27059615246fb80c70aca0f647888f251fde3e4425d8a9b094e164c560836d183616246df8fa311a62ac44638dc71da603a457a840f08222bac700898304c636ac014830b03fa09742bb8337042a132424a8e0d1a9e353447f871100e604ec57b807715b508564698ed316a22ed45c2819f1e5a3c6439782151d91097e5c88245018a215c5e38b6d15ea23f471b88fb07ee2bac700813d1da62be42538577066e09bc5b08063092210240c580230f6e204c12f426f9f862a2c5e18ac11b7e200418580db176a2e14137832d099109be7928f310b2a3e8c7698f110aa23b242978edb0b2e09bc3a4432d9c1a05b4152883e84df001c22142159c6e1542090c5e70fd62d841ad87410e1612442048121150629e40c584d711e213f439487ff0d1a14644098317085e275a033c06715360ff208cc6151a9d03a62f384d711e20b1c142868d12e61a740bc811880cf1c2c1ad822b10ba3c442538d2705962e3c03d8df7018e0d6c09085b10a9215947068a9b04561d04248840909ae23c427e8067172234e429f825d0f323b4c2bb8337048a1b9470080c507b23c947f78f910e16018c0118ebf1c6e28045d58b851d8e3cc476d859515e23c645e2825b042a38dc75f8743094e3b4c5c787a71bee3c447c8870b09762a6c69380e91b5612a42a887d9078209cc45b832d04dd085608487b70fd2085242ecb930fa619ac3218666842b1a1410a47b7971e03141ec835b1422062c248834b03d204140b484ab839e06a2137cb8f0f4e37dc7c88d271b7e006c137860f1f2a09447d685a709551e6618b8a0281d31c2c3e9866b0f921f0c11080e9112d183e4988071007a124a033c3d906b61c2c3f585e70e521a3406c85890c2606ec415806683030c5c1ad88fd0f4a05740c083ed1726275c0f442f98e9a1d82131c7d30cd61edc1f1896480f71c2c54d806316ba2ca43bb89f1046221ec49183d91602261c1e382f913ba298400b8a3108b211b44638263123e248449185e70b12163c16e81ad00f60e140e58a3f035220945ea4263972209243cc8bc708120f9c30784e309f22564131460f89ca) (q (ReplayFast.packedGroup 6 0x1abc7c888b683b70d9c145880f0ba9070e6fb8b8f17221e9c69c8e0d1a4e132425488011b5636fc4a18818820b08d43c340699736124420487eb06b6162402c8723171e0c5c1fa849b08ee11cc1a28105166a01a2082c4e1091e0e541d5816f016601ea05fcf391e7613544cb80be81a31ca443e40bf82b6184a05ccb0505de1972059c78f04a9017e02f8b610c0e13aa03ec8970f81017e5c880bf10c22a6c5b08b9b00b21c8c5c7806303b2017c06680b90c120ebc3bf88a710b2062c20488c706b60f644d789a50bf60c1c44b8043039626cc251881307a62cf414e807c80bf2d845a9805916c22b9c0ed8861173607645c880b30e462e3c031819102c605a41ad83d91602254c35480d1031610241a5807d0366017c343868e81a301643918b9b172202cc5c78b6115ce2c044a981db017e21840ec80630322058c3bb8fef00e205b47068d270596091469c86e50e8636fc4008ad91e2215242a585651d7e01b42b68bb10bee0cdc3d38a9b1f862c3c1fe88d30e1e27cc2bf8e37020a2eac6d58ec70f521cbc33e8f190b523ccc21d8f250b3501f65c783d90cda03442e182e280bf2e3c413812b02522e6c0fb81f103662cf402f83e700f902fe02c80bf0e461222073c0e7171d02fe0e189f513e6225c2098b8f07ca01045b08b9b00b2018c0fe84790d1e2d4c05f41fd838627d44f9889708262e444358b8f07ca01045b08b9b00b2018c585803b06b603140ec81db15ce0644078816302d20a0c2a182c504f501f6218807d0729070e5b08b9b01fe2a6c1fe40f58b5a100a05fc1db15ce19b414340b38166218454d8803016a208c4de88a116c222cc45780bf13ea27cc44b80f4817f2d8455340b3971e0f745b080590e4602fc2c487eb01660be438e8b0104d22d0a05fcb9b01fe09ac05f80d503fa0dac0e1426d96c21f5454c86c884d701645c78b9100822c5c39183dd018a124c059808d037504d614e84c4815b02b434e87eb0e160cbc2f981350bc21d52134c97d09d9098e1ee828b1051097e08383a6846336ac3788dbe8387240c5b0858510d60ebc58783fd0c62231c5618a9902cf11745aa416595b20edc4218dab10a236fa0a8c6411721051654e81c2828303240414117968a203a084c40f082220a207fc49100471024011406793ba1fda02cc0671736016456040d78e16187a02cc05900ce2e3c5cd8b2f1072208c1ad83d901b203fc05580d7017a16245c88799022e106452b885b0c9624ac44f40ff81fe2e6c54d8108822f2154355410987b20d6c06c8165165e20e44118b1712fe1b9c33182890ec22e4420c8a5706ae2f7c42d892b022e0a0207fcb9b10462c5c4de89030d122afa07dc6f31091030e3e98aa90cd62122052c70b0bbe1e3c136405980ce2e3c11880a5018603ec5c7835b0462030c02c8497132602941ec8067173620e40f0853101fe019c0618b8f06b608c402c80a5173607843ee858909320f641ad80d9173620e44c9885713d2109c231864f0d5614b452b8987149a033417087e505d62d341d840ff972203141528a57178e175c22781f313ae0f9c07f848681f72e4c3e98aa90cd61424108866b15521f4c1ad805913260f645cd883901b204245cd883907b20d6c06c866b15521f4c07d41099722295c42d87df11c61f745cd825f12fe205c4f240ff89f6138a02cc415082e116c02c40c3814a08c45c7806301862e4c3e98aa90cd61e4c07f80c506c613440d440ff9722030c0528231171e0f641ad8067173603fc20a841708ce260a07fcb930cd61f4c1088aa90a120f641ad80d9107219ac55487d301f71f740f0835b12fe205c4f2822d0ea617f42f180fb12e1030e0318b8f108e0294118835b00ce2e6c41c80ff014a062c36280630462019c2c98589171e0f641ad80c3082a105c23389828187062c1c081f503e201c43a18d27059636fc6e38af5171e0f641ad80d9173620e471b8f4f094e3c440f080231d7e215c4f48abd02a2030c213882d0a5a2e940b782ad037629340c885dd054a25cc69b82e1028a033419f86991da61aac7c881670a3e0bac6d58b4d0bd903fe5c880c513f20d8c07f81a9157a078426886cb0a6102963858231171e0f641ad8067173620e406c8b2f04c62e442698a5710b6029408489930fbe2dd41ce88e311ce100433d81bb0d0a177c3f687e112e60bcc0a087d503f504261ad8231171e098c5c8806707b2295c18f89f907ee03145e38b9b165e03fc13f8268814b0d6c1188b8f04c62e4403383d914ae03643858b9b17261f4c335834704220294233835b173613641d589e902110296052826a81ff2e3c06283d9082e0e840e780ff001909ae36682fe84d3062c1ad8b9b09b2275c40987ae84c7019c5cd8589065e17c41df423196c208c212fcb9b03c21f740a585308463019c1d88b9a842b2e4c4b181090cd6088405a89e4826711cc0c58491070217bc2e481af036604ca0fec7cf0fc21e2c29d41d58aaa37da0e1c7d31501060669381bd171e1e9c1db8e37175505e606b846082eb24cc4d541218e962a543b3894b080d04265c987d3155219ac284895d02ea0f8a074c7eb0bce162438f868d057203a2034c0630fd6179c13485890b261ca4034869b0d1a22b40dd843103ea06cc0d78005026606e2074c43300f71eb4309407396ba27c4118406786b603a44118b170e16) (ReplayFast.packedGroup 6 0x2ec42fb83370fd612ec70684a70b12017c7a78fa317361c8c5c7806311fa261c7698a01170a00e469b80cf031612440e88df71d8e38dc0cb8edb09922bc42a88f190fb23ccc5e283c10b2a24f448683f910a63eac2d380910922102454d8723160a27c42658b2901d102467f78f911f2a3e9c7de853508aa02447db40cf80c6016402f80371e2202f42c48593008a3afc01c8d37094e1d0c69382cb1b7e371c57a854b0b622ec45c788fd1da628045c285490aca15b42fb83371e9e1c8c7e180171fde37dc7c882cb0b2636fc6e38af51c023b4c25d8e0d1d7e3c4471b81971756132476385510f421f6478c8f33178a0f042ca893d04b62dea048c8cf101207d440980b28073129c3a182cb1b7e371c57a854b0b622ec45c788fd1da628045c283d906b60f1c4c385490aca15b42fb83371e9e1c8c08a81071e4a209c79880390b2a070c7a3893d07f202443a182cb1b7e371c57a8df71c0238dc5d540919d8e3b6c5788f191e5a3d0c486809103161b82048cfc3002e269a022cb8f00be00dc1ec835b173601140848059043a20a40d28ed300c607c40628d37019a05b43a18d27059602f42c98dbf1b8e2bd42a58df715d62ec47008e3701fe3f0c06782d70b123c447a78fa30e4609643f58b0101ae2a8c0cb8191169a2d5c5ae87d30616036c245849d046a3fbc52c8dab006a2ed42728f91066e186c2a088f70e5501d65ae8152808b01643a18d27059602f42c98dbf1b8e2bd42a5805f006e2e6c6fb8aeb176238045c7835b1c6e03fc7e1804105ae163c2c483d91e223d3c7d1872300c638345d584bb0fd600d419b81451a6e065c26485511d9201d419280cd008a18bc58080d715462d345ab8b5d053a1f4c0738fef1b56129c7c882350b2e2bc4297823d093e0b246a680c916c6034c09d804f0d362fb40dc40758e860b2c6df8dc715ea2e6c6fb8e01175612ec2a88ec91e222e3c16b8035066e1fac07f8fc3019e01041ec835b1e9e3e8c47e8987078e3b4c5da8075171e2c145ae89f11212154c0e5854280eb3fbc2538321170a3e4429785971f663ed44678809088e111400c81f5016601d40b78137093a02440f242359f663ed4480880914ce18fa0cbcb89108636ac6a787d30c2a2e820a2c3d90c4603145b6825f174102f65c7805f07b20d6c5cd805900c62e440628a5716da02f40b682a50c5a20fc00b852514b213a427281f704c20d0205ec197094e2a6c75f8d27059615245c782451a721b942a58565006e017c5c880c511fa3b4c5b683f707b23c941ad8857178e295c7888f4f1f462e6c02c872300c616c45d8856d0bee280419b8b851e62165405e845903a20f9c7638edb15e23c645e28f2d127a0fe47c8814502f2162c41287b713ae256459e8389110905160e181371e86168448688531f563eec7ca8fa71f6e115429a83431fde092c5828b5d13e2222c194802f083902f60cb84a7006e3c4475f8b8f00be2e4406288fd1da6016469382cb048a34e4372854b0b622ec45008b850a9215942b685f7066e3c947988595097638343d38f4f0e863f0c00b8fef1bee08d406a80bd0b1605146df8dab0022113476387d908a60dc478d8bc507822ce211ac197002e3fbc7e184a7006e3c4475f8b8f00be2e4406288fd1da6016469382cb048a34e4372854b0b622ec45008b850a9215942b685f7066e0f647928f310b2a3d3c3918df71c02070c7a3893d07f2095c4868f431e5a3c645788edb1d8e38dc5d541fd901602a409b41f787ee2e6c11f89950916004a0e1cb8f0182135409386690f1a209c3eb8ac8832f2e3c01b805f1722031447e8ed31a4e0b2c1228d390dca152c1ec8f2506b6295c7888f4f1f462e6c3a1805900c60b5c02080ff16ce259c01d83091f8638342d88df71c6e212c25d8bb1006a2ed419b8f91094e0c8400b8b8516463fbc7988af70b2e165457889151db61abc76488b70aa224f42648f47100203042c58dbe819f11ec1f34037962e00dc17c866313ea2d1a01bc05903862e6c0b6821d043e017c5c78063172203141528053107e07c442b8a9b032e2e443a68b170e46018c13080370682277409683490d6a19a438e878d0bfe033c0d680b517ba1c64454893912520d4a0f8c21d16ce2e620e1cb171536208c0e182f90cc627d450e41c383e22a6c42b882302f2129c75f80731fde349c16585491c1a12ec2b3874d095e017c7a78fa317361d0c02c8723171e2e4469c8245018a1b942a5806d176215b42fb8f2503ee1244124835b178e134c7698a01113215f46fb81c31c0238544c38b511c6e11640aa8ec70aa20f9c76d87a10fb204dc3128f1b1e622f143758f2d127a16847a1890d10a63eac7dd8a8d1f6e3e9c7c88f9483ef2e3c02c805f03e22e4479284af094e349c16585491c1a12ec2b38ebf048a34e4372854b00da15b45d885f7018a23f47698a01113215f47e180731fde1d347a787430e4637dc0e18e011c2a2d447638edb15e218947988f47127a0fe412b890d1e863cb478d87d91c6e15420f8c1f10b1e0be423583af0cc62c5c5a341f180be2e6c07f8fc3171e0f7402082d700e63fbc25d874d095e2c5c7a78fa30e8601643918d2705962e4469c8245018a124c51586e51e4a37dc0468ed31c6e152c0368e010f8e15dc5d88bab176a22642be81c30aa23b243b88f311e8e24f41fc89671016))) (q (ReplayFast.packedGroup 6 0xa6c10a404f80a62e3c0008b930fa6011406b8f4f1a4e0b2c6d481bd0a9616c42a4856500b22ec412e84bb1c1a3b4c4b180b50cd62a743c9850701ba1c8c0318b911a7208cc3d38181094e10f45da80351e4a184444c804f17262c5c41180910ca1013e7888419130e2e1475f846d1e623b1c6fb805f0b2a3b6c2548e371f462bc42a88f190fb22f141e0859b127a24341fc88531f56169c049898708da118c7a7809d039202e40d48fef009e1ab443c85ad040e0302049c54f09ea23e43e58fef169a2d5c3f086ad0dfa16b2048c7231285014e0008b930fa601141658da9037a152c2d8805917623b4c3358a9d12c602d428380dd0e463f0c03a8fef017e215c2538053169a2d5c79280ad01260ebc1ff80910e46188c5d040919a6e02f471b8ba10232024205fc00117262a7403a8fef1f862e3c3e98045059636a40de854b0b6201645d88ed312c602d4335879301ba1c8c5c88d3904661e9c5608857094e167421e8f250892184403e80bf169a2d5c067800117261f4c02c8da9037a0b2c2a585b117622a7433585070f260374391809d0bca034c3f0878b0df60412069c6fd1c6e0242067c3af0a9e0ffc71b87cb01221f8403b40bf808a2e3c5c8805900022e4c54e87d312c602d45b689dd06b6215c03a872314861dfc54489b1082627cc2f288c70f8603f40798971166a1b6205ec4d50df601da056cb17104611ac32840938fa61c8c3008ba08123349c16581bd0a9616c42a4856504ba15dc7888337076e3d3c25d8e0d17562ed45c28f310b2a1fe46938ec90aa237dc254407d97261c8c4a18b1710461942029c9250c021dfa022cb8f00022e4c4b18043016a1f4c02c872316c2035c02983af10b2231c5588ac312c602d402240538e4618241808ae708e901165c984ff153a1f4c33580dd07a62a5c3f0804506c226cc38e876f0eda281c179866703762c341c3404593a2171439b89b3112d000602c8b8f00c600dc4f4804501222fbc10f821d017a062c18d849900a6011405e84990122016418d818b043a087c01b89e90e462e3c0318b6108fa0a2c40e85d3060a21ac5dc83f500022aac03e8381036606bc08783d9058617240e9856b0c7220940bc405380a611f4145881d1722174c24d8bb907ea109c00089dd07da0fc45558477015a024c000882308d6163c47a409391fa0f6416180cd01260e042c382fd0b1a123428b864f035a2d345258a4d0c7e0712049c95913ae1724049838d06f502f65608036815b27a424f85cd06ca0b9c4dc8bb9104a294c4f3407d8d9e0bf403e4091808a00dc4f480590e462e3c54d80910fd602b405e8317149e2cbc59088fd06b61e64066849b13ba054205ecac1006d02b604887eb006e2a6c02289e900b21c8c5c78607015a0c5c52786c313aa2cbc0a88b20815b2d840528091006e181c4f488610fd62a6c38684a512260f3c55d85e70b9626ec5e840a593821452048c091172201145c7875681232b0401b4045806e27a41cd874300b21c8c69382cb171e018c7698045043e087471b8df7018e02447a780a50b12163c60d85931b7e371c57a8aeb027a2be405680a501220164022821d043e00dc55e8b8f00c601040f886f503b6032405e881d066a02fc2f540bd958200da056cebf15362b0442b84a7140217dc2e18847103a22642e9828b177202b410e8b8f1582211c145821f103a2ee442b8723084e1cd43558663077202f415740ad9e2206a45c280cd018a34dc0568ec71db62bc478c8f33178a165449e83f904fe1aac7f78a5911c613a42728f91018602bc5d288b71b56168c2a087d9078224347ca8fad1f7614d422a8fb71f4e3e842dd82e3026502fe42b88eb166d02f62e88396815b1c8c00887d3174102960488059008a087410f8037171e2e440628ac10351024601b8b610761011601b8abd13d201643918b8f00c61c340228ac110ae062c02f8b910b12163c60d87eb065e02b430b85f1081219a43fd895c80bf215c56083d906b62af44f48b6d14ae27742318839165e1aac1ce80a50f2d011601b8b61076100e62a5806d176100de02f8f4f1f462e6c3a18059059615245c78063006e3c4405e85890b2636fc6e38af50a9615940228ebf094e00e410e8e371bee0bc45758bb10bee0cdc048862f019206947698a01170a0314066816d0e4609643f58b0101ae2a8c0c88b4d16ae2d743e98491046a3fbc0088fc31f221c9a048c03700b200e45cd805f008a087c10e8b8f0352005c7c884a71e223afc3a182cb017a164c6df8dc715ea152c6fb8aeb176223f47698a01170a3fbc7e185490aca38dc17885f7066e05b442b858f0b123d3c7d1806304b21fac0c8883f03b21b5c5a68b570c021f1414e87d300223b1c76d8af10b2e233c11a8953154501a646780c1043100e602284a710ae2a6c75f8d27059615243a180bd0b2636fc6e38af50a96159460d858900be00dc1ad8f111e9e3e8c5cd80590e462e3c70685b109761fac5d8856d0bee0cdc01c80cd018a18bc58080d7154638dc69b8b4d16ae2d743e987cf032e08d47f78dab00223b1c3b486031f2237dc264855116ee158c78c8fc31e662f140c5849114f229fc2ca893d04b61a6c03485a11da603443ec829b078202fc289890d08a203d201cc0371e22349c16585490e8602f42c98dbf1b8e2bd42a58565008a3afc2d8856d00b2) (q (ReplayFast.packedGroup 6 0x62c210842303de182c30481c70d52072c4d981dd0b8507be78880230f4e1fa46df84bb0fd634e42ec8dc70dca152c2d88e0d029a1c6c07e8ebf1c6e2e6c385818b04821244210842300e21ddc6fb8e0117563b1c3e68f191e662f147f784a71da6002c2b3856d0aee0cdc2bf87431f4600b447c87d31a4e00646d581ef08a22bdc13984ad07f21684581840283bb05bc0ae414d8fc21fb401180a5005a1c2c5c987d30cd62aa410880dd11f2269430489af038e216438e89b315621a2c071c76f0eda0bcc4bb40238a0a00040168b9b018a14141ad849100462e4c54e87d30cd60f7c07187e10fda21ac28180dd13a20f6438580a50ae2223446e870510562ac434e83fb0a7a0eac586809b175203bc1bc812d03ad038e3e9870b0f9100b60718b9116c214ac08083d9005a2cbc38580e317221ca40a685e7065e2d84295883913b60a8403a8a09019a18144aa8815008a081a0cfc5bd062e1eac20a865482ff05fc5c8419b87b20d6c4c383cb019a08ea0aacb2f0c422412071c05f16c214ac1ec84cd018a00b41ad898700020364154402d96c214ac01680e31722040602f83d90fd60c5c1ad89870796033403a823a81c70c5c29580c507e60ce2016c85716ba00b4295807514121ee45c889db17360f643f58b610e162e74204835b03ba083c022829b02020b3c53c870280cb038c03241379722179c4ed868d04ea0b3c032c6bf0d2501165c88a090c0203344ed85e709021fac385868d04ea0b3c46e86bf0c8e20c447788270396022c0d4402d805a017a01bcf111e3207f479680a9033d00b60628b610a5600b40aa8986805b3c440f9802d0a562d840628e3705962d745cd8df7018e16c457c80fd094e3b4c75f84bb1c1a15242b382f10aee0cdc7928f310b2a0d6c1ec80d9178e2db404c8fef169a2d5c53c818b10ae1d0c248824908123e8c7a7870b006e1c1446a88e711d223ac472883b026e2dc40608f47127a0fa42d0804508022394473870b0fa619ac0fd83fb01362c3414d882700ca2ea4109812d020605bc0cd81e8808b36ac0de8e0103b63b1c3e68f191e5a07c45cd82410fd210846df842300e200a47a184c9121a1544022840283e307c40b785b3166a13e43428399177a023a0fecf310b2a24547888fa31e32165c5e28f2d101624f41c88afa80f336ac0628fa3173600640de8e0103b63b1c3e681fd0b2d00b65cd849116c214ac3858b930fa619ac5548a8314f22d5c5a68a7f0f6a01d406e870511ce23944718401005a2c5c48e86dc805b010c5c9866b0fa603141ad83d916da262c23683fb03f60eac586809b06f60ddc17b80ef00f200b2107c7eb172619ac3e9870b03ba081c0e6868c840f2e4c554866b0fa6000406e82ce816302c43de41f396c2017c20c41dd83ba1ca20f8c70b0fc5039e20489e909320b9c18a88ed104a039a029c7d310fe014a0f7cf431e4a3cb20d9cd270596371c57a854b0b6200a456c81511e22383470a84bb1a7215345a8807d1da6002c2b3825d0aee0cdc05a81b303ab349c76981d483b738dc5d541cd8536190a0e3c3610b8a06b20e2cb1f1335070e5cd85cd034a06aa0d9cf1907823ccc5e28595088106be5c9870b0171068e45d82cd044a12cc25f8884832f2744351886f05a219d20bccf191e4a06620aec08b17d902ee05d8a2282a72e44303822681033c9404041519c1a12ec341414f8e0a237441d845e828b2e6c24f8b9107e60b940d2816d08ca0bd40e68b6303dd04ee4f4885c8273037445c4135972607cc14781c68267062c14f89590d410466419895a820b1434114823481fb3afc76984a70c6503d62a880e997221e9c69c88010dbd039e5298a2081af23ac4748b711489025656380950b6e2162052cb4f0149026623b83e6812f2d8432f40218aae0a9c312401f812e026459940198042007c00c8b8f018a2132069c35116e1033e1a68b40817f2b1c57940bd92b62e8205cc7d316c22a5c43f8b6f08fd00fe57b880b026a00fa03eced3176a01f205ac1bd00522b645d584bb1c1a016429740ad9d923b6c10740ab8f9e25b2050c0a901561f1a048c3d901210276000805e81272e744f582b2812315845f5883480fb129c5c240758002017a031cb9d0e2e068c441405f973a1c5c2634031973a2c9c01840599d921c92027c5ad04e2102c06040458fb2287a000c045009e2e3c0008b930fa6057406b88fc808b2e3c5c8804f008a0fcc5b6405390c2014a027c00117262a743e9866b01ba01643918b8f009e087402f806312222d8453f862d06b61df43a9406380be01640278bef171e00045c98a9d0fa619ac28387930e462e4403a8b91054a018c5b0813904ee1e0c5cd8be508d202840b6814f086e22ec0ff40758c5a03144c5405f80b20004027821f17262e3c02f891116c20f641ad8ac1173605b45c98963016a1f4c39182591742035c30083c3075e1b5c42e8aa100b62ee202fc00117262a7403a8fef1f8601646938da9037a0b2c2a5804f1bee2bac5d88e37027a380476987d30cd6258c05a80dd0e462e3c5c88d390f4e2b0442b84a71e4a151c2bb80c501b62ed444c80531e9e01f4788835b0d662e147c88b67033e3afc56a405396c22a5c304877e809f00045c98a9d0fa619ac06e80590e462e3c02280d700a6013c60d87eb10ae261c1ad8467062229e453f80d10f3e) (ReplayFast.packedGroup 6 0x1f4c3ee83fb0c8613bc06e8157155e2e6c248866b0fba004c43989a8805f276c46e402d894e23a44758b7100d1008e02f802f07b20d6c06c8023173601d441c8abd05b5008e01783d906b6011406c801b06c603142488409049205b43ee802317260264016801b005e0f641ad80d9008a124420487dd00462e4c04c818b0e160a940628b610c520b1c52c862d09ca1e9447d86a10fd20252016cbc7078606a4086850b09ca29841cc40238e161f4c33583fb00ea1004158836911b9006e00d852700bd006e00d8023005a2e4432b8100805b00bc011c02d0036013c018817f005a006c02780311722276c23587eb0bce2c5c3858b9b0046208c07f8a9b10ae01d421f806500ae2e443f5870b0cd2056c2388a2680af0b3c09b863d01662cd45968b1f02de16cc41d88dd02fa0bac20286fe804700b400d804f0062008a027cb9d16520702018c031000220e442b8abd11aa03dc4e88b6c8063215c03a801b173600c4016882301fe2a6c0278f25018a38dc02b8dab1d7e06f46fb8e0103b63b1c3e68f4f095e3b4c422854b15d62be450080211e623d1c49e84a7097638342a4856705e215dc44c857d07f2018c00c835b0e861024385872101de0a744a98af701c601c41a4868511961e6c3cf40e39f463fbc6df8029099215443ec8f1b1e5a3d0c4868f91127d01c65de8a5a80c700640c58b9b09223e8c12087e900c6108457b85a080c72e6c6fb8d271e9e03fc2538ebf0e861e9c76984af097638343f487eb1b7e34e412984291e3616ac7a1890d080601cc7f7405781fe2a6c4118b170e161f4c14c8120809f0f6458b870b120626f4352868915c20abc249403180362c5c3858b930fa6208c554804f172619ac3e9882307b20d6c06c8b17120626f41b586890061013e20c8299024100c61088b93155226ac1d781590db9006e00d802f172204044ea807502a500be18b83d9099a1b0c282401b87b200b400d803106b60004017404590b6215452b402f9072036455e82da803700b400d8b91005e12ec706801b1a6e17642a485671722276c3f585e71f462e6c76983d91e2200b438580230e8603fc75f8857094e013c30380cd0c0218147a780751c6e081421f82f115ea15dc2a583370b622be407e8057053a1f4c3e787d50c3a16d46d58af700c62e443858b2905820112031cfef1bee38045d58ec70f9a3c647998595178a24f41fc85a1114e21646df8ab1158600a403b84c90aa21f641e0890d036a100a02bcb910fd61c2c3e4404f80ea2822017c0630b1e1814504402397221fac016870b17261f4c3e4401b80ea017c027802d07b2031401180e3061a129c75f885b1e4a3d3c5cd8ed31e221c2c25d8e0d06b6102406c80571c6e0b2c6fb8549018e159c2d882f115f215dc07e83371e621654077829d0fa6254c6d581bd1c022eac76387cd1e322f1449e83f900362ef452d8ac70f1e177c16d84bd050a25aa00dc02316da00b41ec80c501c60c345cd8dbf003601c40178113022a041c34084aa81df1c2c3e44057809e00b43858b930fa61f22027c05f1e2200b41ec80c50046038c18680571c6e1fac69c85d90fd236fc6e386e50a9616c457c80fd094e3b4c2258577066e3c9479885950f6209047a78b9b0922013c0c5801b084201c47a3893d07f200ba027c02316da3c94788802d07b20314071830d1a7217646df8dc70dca152c2d88af901fa3cc42538ebf10b63d3c3d38fa317363b4c38584bb1c1a2e4c6d4866b1552349c06e81811d8e1f3478c8bc5127a0fe40278b93155219ac28180430a0e037410880c507b22c140f3856101de049409381030d021e040d481b9039200140a5404f9fde37dc07485510fb20f042cd890d10a63eac2d3804f0d59052e0a586da81c7295c4c3835f09e1015e0168be9061a129c75f870b005a12140118f251e9e2e6c2488ed31e2212ec70682410fd21fac6df8d39001617642b38dc70dca152c2d8856d0aee0cdc02b8421003601c42be871b01fa38dc7988f47127a0fe4017c0231a7217646e386e51d7e3c947a787a71f463c4401684bb1c1a349c00c88010fa22bdc6fb8bab0b4203a476385510f9a1f6478c83c10b3624342d688530dd23eac7f78b79160a00bc32e4057805a2e4c3e988f8804701d45cd84910a0a0924204835b018a0f64016870b029a1e941f780e30132065c0a685051736038c2dd840903160d6c062849107b21c2c12087e90842108c011860b0c12071c35481cb13660b8c0ee805680471fac69c85d901c61d0c3f48dbf1b8e2bd42a585b11736062c248824108461084038802307b23c9406287a71e2200b470684a71da612ec3f48dbf0016159c75f856d0aee0cdc2be87eb1a721c2c3bb8fef1f223e8c71b8af901fa3cc47a3825b02ba36ac4b486451d8e1f3478c8f2d1e8609cc47c829d0b7e075457b859b151d065e5f4860b0c12071c0cb89b30f92006c0b7860d073220f4354415d8fa62a5a071c02d0e162e4c3e987c917261f4c54e866b01ba084442a80a513a200b438587ed0fc2057430489af038e25bc38e89b31562038c167415d97261f4c3858a96829b2e6c282840906b6031424883d9005a1c2c0a681ef17d2182c30481c7032e072c4d987c90036170c0b7860d02ba1aa20f7c14d005a1c2c5c987d30f9105365cd850508120d6c062849107b21c2c12087e9029a)))) (q (q (ReplayFast.packedGroup 6 0xeac4078323168900260008ac117362e4c00085c70046017c1ad850112c61f4c385800908fe26c44f98031146a14e4079875d03f500c628082c70db203cc33f402397261f4c0008023136211fc4f9805500622c5c3858963153a19ac06e805f00ae28d429c80f3135a1d44132875b0eb226044bb405797261f4c0008023136211fc4f9805500622e4c3e989b108fe27cc02a8b910e162a7433580dd00be013c32c8175084901564ad829080633c446d488451a72196c2a585b10002017c0188e3715f22e4c3e980230e16218c2258b910f4e26c423f89f31a4e0edc5d58035066e01f46df80b91e9e258c51a80f3097638347d185c71fde3b4c54e866b1f863c4406e8df7106e03a440485511f2202b43ca40319a4e008c6d488451a72196c2a585b11c1a152425d856700022e4429f825d0f4e0edc5c987d30e16215c05f8dbf1e2211fc4f989b10b8e2a7433580dd12c63f0c71b80b90f8603cc79280310035013e4ee89d116d900f62e38fef1f8638dc05c85511e9e1f642dc403189721352011c7f3004600c42358b930fa62a7433580dd162e02c43a68075034e00be4ed89f50e3a06ec410882b144e05dc0178c4f11ad00ce38586590a8a20ac29b88dc80632e440118b610fe62e4c3e9870b153a19ac06e805f00122db459a89dd1726199421289330d71008e5b08b57169a1fcc5c987d30e16187c5cd8a9d0cd6037402f83d906b6215c1e389dd00122cd401185e70fd60a1434e85371056236c4b989891081008e02f8009166a2d843f983d917261f4c385861f06b60f1c4ee8a9d0d6219ac06e8075004636fc5de8ac70fd21b040768b64804736a44228d390cb6152c2d88e0d0a9212ec2b387f300022e44693853f04ba1e9c1db8f2516c22e4c3e98f11153a19ac06e86b1169a2d5c00785c71f8638dc00dcf4f097638347f78bab006a01f400683371e6215fc57e400f89aa1bec37e400d9da602b46fb80f4801300045b087f307b22e4c3e9870b0c3e017c1ad83c713ba215c5ab8b4d0b8e2a7433580dd09c20eac42e83fb00ea29c429b88d880030004293805e8003017c0048001082600344118b17153628743318023172211ac20a84170192003c32b819e801f23f41c7810e801b017c0118b91001210245cd807510cd000602f803109320c5c00783d90012104c0118b910036000420a841706b61e140648adf079a015c3ce83ed07e200cc0c5847d01320e842e987bb010600342f484810766136c12081eb00aa099c00286f3153602bc4be81ce8067008c5c883d900620c5c1ad80570012105420b80c915be1e1400780010826006c5c987d30cd602942cf8aa908ae088c4f2803d0326017401980430a0500f65c98b91007a1fd45ac8634807b2e4c33587d3082a104c5c883a10ba6022c00680bb0bd205645258a4d0c7e1202018c0310002017a018c023001e219c5c8400f80122e6c204805e8013008c5c8801b0062062c0048b1708d6208c007803d028e2a6c1fa84e700be27a40f680750cae23d430288650402010c09a831707b20d6c52c842f00d6013a01ec4e7173a0004433400f8012006c5cd800f0b7a017c0d2807300be174c163400f9736124454d80090046006c01e805f10ae003a027c4e5073d003e15e883b0026208c58b862700ea003a01ec023172200c40048b1700362e7438580668013002401e8b5d074500f6004883900462e741ad801b00122a6c4f487dd015e000401e87130e2a080c4fb8b9113b62af447082af0bba018a01ec023173a0d6c01e801b001200c454d847d009e27a452787dd015e00045c8842713d2215c5c889db157a238447388e911ca0abc2ee8481025e0bb43ea819d0c7e2c740f14063822225ca02bc607014d013e5ce80e7024500f60118b9d001200044338b908013002402f400f9722276c01782af0bba044416e40099736124400d82bd1076004c1ad80310fba062c54d870b07b2008c5c880091736124400d82bd1076004c3ee803103162a6c38580231722216c18b862d063e0c7416389db03ce015c027829d0f9e1f5403a802f02fa23a447282df00c600f43028439001e2e6c00d862d13e20b1a007c95d00f6299c0bd87f5021500263b5847300ce11f40d281230ba627c40a184e500d20a74004800f056e01c44ee89d5079501c65ae835b07b2257450e8a6b088e209440b80711242178c30084dd12f208dc1be4071803e11f42e9835b007a06b405481cb110205040384009973600241ad809907b201c432480c9039e025c1e6807f026501a65ae831080cf2e6c0c5807509220af441d80130a022a6c0b6806913b6215c5588a7914ea2b0c5638067029e1f3c3ea88e911ca2ea403d8a6703a628944ae89d3102e198c4ad85ce80e311f40e1406993b60b6a033ca790621018e5c889db1736124415e883b0bca24844b8403d87b21cc42e081cb12ba09ec01e8a4480af2e4400d8b9b056e198c0b5895b0b8607240d6858f1411013e03a83fb17221004017403180462e440188b93104611ac58b87d30cd6084455483af143900c601883d917261f4c33582111552008c5c8804f00622e4c3e9866b04222aa400d87dd12fe205c4f2813a809f2e7440a8093160a27ac3ce880d03960afc51f892301222574281807501ba04e45198a2d10ee0e142ee880500ce0b72018c01b00be1c2c5c98aa90cd6) (q (ReplayFast.packedGroup 6 0x44ee801707ee1c2c25d8ed3000627c47f789f513e6104c7a7805f06b63c447d18b9b00123f0c003829500ea29641528e371bee2d9c12682db0e0a3e4427484e513ae349c75f883b03ee0af402980bd09160a742cc401b80161c2c1ec800100be0d6c3f983c713ba0134359800314fa29c45ab8b4d13e23fbc4fa89f308263d3c7888fa3173600243a18fc3094e006c4ad87030fd6179c028829500ea0b2c05e8df716ce1c1431d8bd91f22031c3eb88e7020a15940608f250061014600d87eb009a0f6402f835b0fe60f1c4ee800314fa29c438189f513e6256c005870b09762d5c5a689f11fde3e8c70680d10ace3e4402885e70fd6129c1ec800100be0d6c1e389dd1e9e3c4400487431f8601d416582db0e0a18ec4b088e7020a3c9479d803080a71d0c69c85d90a92031c1228bc10059001e3f4870b17362ef45d7878f0bbe1a1425e8285163e1e7c0b786cb09d2139416d870510760bac1ca842b000e1ada028c5e70fd6256c38583d900be0d6c1e389dd017a01d45ec83a68037002c25d804d1da6000402f835b0fe61acc0018a7d14e227c47f784131e9e3c447d18b9b00121d0c7e18b911a7217647928dc715ea152c00d829500ea38dc6fb8b670e0a3e447008ebf0059006e69c85d900121d0c6e38af50a9616c400585650fe62e44792804d0002000c53e8a7113e23c447e18d2700ea200429f870515b2097447588e916e2030471b801a8007000c026800115360ff2026c05f06b60f643f9800f0d31012e78885f7066e3b4c7638edb00933c4403e81991e32129c578404795360ff201bcb9b02da017c291851d07b2002406282a506c600ec028887902c217340d186a88007000402f80030a522a6c42b8a86802f2e442f387eb0d46011c52a85930be9000e0018dab108a1524769800100be0d6c1ec8f1100121d0c253836d13262b1c6df821b0a9615940248e37004a34dc5c48ad9146e2be412e8577066e34dc5c4800100be002471b8b9b02da14047a7835b1e221d0c7e18017001e3fbc3598f911bee01bc408807d004e3afc76387cd1e4a00da024cf11094e3b4c0018dab108a00041b68ac70436152c2d885490aca00243a18dbf002e3e440118d3717122b640a8825d0aee0cdc7068e151fde12ec7a78df709922d4403e84bb00023f0c71b85511d9214bc7928036804f0d6c1ec830f0212048a012cb9b02da1404152836314ae064403780270ba6173400b829480470f64000805f06b6003c1e38fef1b5621142a585b10a9215942538ed31e9e3c447e183f707de3c9401180011e4a12ec6d588450a9616c470684a71da63d3c78880090e863f0c16b85771bee1ecc71b833703b6054403e8037015a154401484c880473afc2b68577066e008c0088bb11d8e01f43e6803680473afc7f7800100be0d6c7888b9b00123f0c3a08e371bee13a457c80fd00f1003e06280cd013a2822001c00108fe2d5c5a68a9d0cd61f4c02f835b07b22e6c00488570bb60f6c4c9800f00ea05b40018b9b02da1404335835b07b20eac5dc822b0c5e103c10f86b30ba62d8c012802703d207d40d881b70092273c10b81ff081a0dfa001c95d143a209440b805b133e030c1fd837d000623a42bc81850d760e4c4e6814f11ba18bc41d8827085a0134399400f8002176c6df800b07b6264c42b83ff094e11fc5ab8b4d0b8e3fbc54e866b0fa63b4c7a7805f06b60f647888fa300121d0c7e18e0d09761c2c30f8567078e1acc4ee8f91009602a447485790d76038406a870100ee015c792805303f215e41d58dbf094e0d6c7888fa317361d0c0078f2500aa008c165803080a7267c50e882506fa37dc1fd898d04721b540eb8d270032209c44882cb1016041c75f8dc710022bd4383404b8e16030c7c883d90002017c1ad87d30e16187c1e389dd07b6264c42b83ff0bb611fc5ab8b4d153a2c34029800100be2e6c1d587d30e16187c6df85c71fde3d3c00487431f8601741ad86b307b20c84184832316e20ddc0258b4501362d8c0fd8bcb1681017675f8f251c1a002c25d8567094e3b4c7888df70596031c6e385b115ea15b45d88e010aee03f419b80370f9a3b1c71b8baa80a72e443f585e70d3e01d421f863f00a5016e3df861913c9015e5c885e709010156191811680a70b3c38e815b17a62eda018cebf1da6371c57a854b007201b412e80fd140217dc798889915b9008e7d98fb501ae091a007c18702d221e2004c0011582000402f800f0a461474294835b173600245c98a9d0d62258c3e9870b0c3e27ec4f086f111f22e4412080b707e6018408d812b025208fc011851d0a522e6c24f83130632082c20983af039206ac0b481e50e7a08242184023835e2f6a007c00100be00245c987d30e16187c47e8b6100a500260008ac117260024335800f162e22aa007c00100be00245cd8c0b0c5e2e4c209847f16c21fcc2e38a9d0fa619ac06e83d906b6215c4c38bad1516264c007821100462e6c207821f0ba6016c0138636804703ec01883b4801f0024209870b10ba000402f835b17362e4c004841308fe1fcc7068da9108a152425d856716c218bc54e83d910ae2eb46df89871e223e442088f4f0fa619ac06e86b116ae2d3400785c71fde3b4c7e18df7018e16c40118ebf094e15b42bb81bd00520cdc01c8e0114023854040403184422792011c05f06b6) (ReplayFast.packedGroup 6 0x198c04d80330c8e209a00ac74315b238dc5d5400d97221fcc007870b00ea00040018b1710ae003400a87b9098a1d9c52d401580be1c2c00d85da801b1fcc007800116c22e4479280090032349c16585490e86091457a854b0aca1c2c7a78b5d1fde3b4c00184af162e3e8c5cd805f1f8636fc4008ad9146e005c3dc8e3715f209740068df7098a1d9c7c888110f8e202c01a8bb5113215f448a86af116e24f47a38f310aae2bc476d8ec7002a3afa006cd27059600243a1824515ea152c6df880115b228dc2a485651c6e2be412e87f3001e00045b08b911e4a0f6425d8f4f16ba3fbc7698003095e2c5c7d18fc31c1a2eac0068035176a016401084f70afe3cc47a3893d07f2095c4868f431e5a3c6c0118b910f4e34e438584bb094e049c0ea84df0c99008e00c8fef095e2bdc7c88adc802b00ec00a40178fe6003c0008b611722017c1ad83d90e1601d400180090036005c012899307b5005e6df8d27059600243a1824515ea152c4008ad9146e15242b2815104ba38343f9800f00022d845c88f2507b21e9c69c84bb1e9e2d747f780031da612bc7e18e37175600d40068bb500b2008427b857f1e623d1c49e83f904ae24347a18f2d1e36008c253812703aa209c3eb80171b55008e7928f3100323fbc2578fa315ee3e4456e401b85b21fcc027885707b22c5c1d78a7104021c14076804301be124c0dd84ed098a04b450b401781362a52001c70b003627d44f98003002e2d8449a401b8006000400340178006008c4fa89f3112e002400b8b91018a017c209814518be2e6c5c8802d0002017c0048b610e162c2c00d80a510d6018423e83d9074a2c3c5b4874f156222d45618087162a2ba42f4816f004d00b6000805f00122d843858b0b00360294435806107e6031424f847d07b2061c5f480ab161e2da43f684b709462ac445a8027838a2ea44dd824f11362094021836504f5006e00c80c508fa010400d818716d209f2011c001000e000a00dc49f0606034c06740178036000c00b8b6113ea27cc599401b8002001c00140179e2200040018b610012349c2b48e371a7217643a18b0b1b7e371c57a854b10022b6451b8af900363afc2fb833701fa2e4400c80c50f4e0f647d18fc30e161ddc05c8fef1b5619cc76387cd1e323ccc2ca8007002e37dc2a087d91f22063a00dc00100062d8402389f313ea225c000805f0012000c5b0801b172200ec02389f506c62e6c2e682a502da008c41f83d4804721ac4e88b61029e223444389b710ea0d8200dc00300361c2c244401b9a7217640048743000600045b08b0b1b7e371c57a854b0b62002c70684bb0ace349c4008ad902a2097438587771e223f0c71b80b9175636ac03e8035016a0cdc78c8f330b2a006c788807d1e6634e45c887a71b7e1d0c6d58019018a3fbc1ec8fa31f22005c0c784a703a9006e0018001000d005e7da8af7141e284c093864c800f2d8454d83fc8007000c0628b91019a017c38587eb0ffa003a001c0030826017c1ad83d9002e001c4ce834506760f22003c007000627d44f9801b12b613aa00dcf1109763834000805f002e0b2c2a485671c6e2e442418ebf05e200243a18d27048a2bd42a585b10f4e34e4003870b02ca05442fb833717563b1c3b4835b17b6216c00189f11fde3d3c7e180bf1b7e05e45bb855101d237da00bc007000627d44f98b330002017c7d18003082627c425d800710ae02fc6df800b002e2e6c6fb823900121d0c1658dc715ea380400d8ebf1722008c291851d0f4e34e47888e3715d62be407e84a71da604f42bb83370e163fbc62f8f4f07b23f0c693880110223b1c3e68f191e662f142ca844107821f642a08dab0fa62784250875d002607ec11f8b3e8047000402f80091c6e215c7698fef1e9e3c447e18075009e053c7c88f250059006e001800713ea27cc00d895b09d5006e000805f1736000c4f880171722002401d80150f4e34e478884a71da637dc71b800710ae02fc6df82390e860b2c6e38af5027a15dc19b8aeb15f238047f78c5f1e9e3f0c6938801102201f400d80090082000402f8857017e1c2c5cd87d313c20b4c250875d006e07ec0d08278803736ac2a08ec90a5e3c647928198802b0d6c3598015004d005e000800710ae02fc6df84a71da6000c4f88fef1e9e3c44004874300be3f0c00b8ebf003638dc165844b1b8e15dc57a83370a9616c457c80fd004627ec6d5802915b22eac76387cd1e323c940cc402397221e9c69c8f11002e000471b82cb00121d0c0038857017e36fc6e38af50a9616c457c80fd094e3b4c2258577066e3afc706870b0976000c4f88fef1e9e3f0c69381b3100205946d58bab1d8e1f3478c8f33178a165401e84c91bed006e003800313ea27cc00d895b0bf200c4000800710ae02fc10d8dbf000627c47c8802280630274504401b9c6e00243a18001000e215c05f8dbf1a7217646e38af51a4e200456c84bb1c1a152c2d8853f0016159c00b8ebf0ada3c9400189f11fde3d3c7e18bab0095005e003800313ea27cc59980011f8600243a18f4f000627c47f78007094e215c05f8dbf1c6e2e443d38d390596371c57a854b0b622be47888ed305ae15dc19b8e0d0e1612ec693880102ca2eac02c8edb1e4a0122003c3d900be0d6c3f983c713ba1acc0018a7d14e201345ab8b4d003636fc00b8bc71e4a))) (q (q (ReplayFast.packedGroup 6 0x15f2029cad9146d01461b88f1a8087010c5cd402d84ba00b2027c13d005901364078b80805f3e8c7cb8fa71f7a16bc017404b9ba2374c10683ba8093028426a40478bbe1e3c4624043959620e45288679082607845b540239692008a020c857017d00fe5ca81711721009e01385a507363e8a01ec2cb027d00c601881bc80773f0c21a402f88aa00ba01bcf910e7500be00b802e806b3c4448789b51e723cec1c8859b07161bbc3ec4033958e023a018c7e7179100be00a824a804b3e54012402d9da6129c2bb4027916e168a012c8b71f59008e7998f4880433cc42c1400b8016159a00fc5490ac90076005856480373fbc2ac40179fde157200acfef0ab5004e16a83330ef5003e00e8b94801b02a405840098a360262003c7f312a900164ec8b570fe213ca001cb930fa6215c04f87e90e7e2b1c3428088800300045608007000611ac58b805f000a14a400f83af001227dc3318b468013000402f8005000e000c2358008800b001c3f580030cae0014006805f00ea066a003cb9107b2000402f800f180a14a400680050006001c505400f801a001402f86c2800b216c000800300be00142358009001e0014000800308d6216c0098003000a195c006805f0fe623f2009c01f0efd0026294801f0efd0016006885b0002000c0048a9b000a010c349801300122a6c001885b000a010c4018b91018a003402f87f311f9004e45a8af2800b0004001800516c2001a002c009001a216c000800310462a6c00a8af3000a0f8412740058002216c0048a9b002a2a1c5c880c5001a2fec001870b17362c5c02f80130a3a148c00b812d024e08fc1a481251736127c42d8a9b067610b40b1816903721c2400281c9075e124c15781bb0ae61a4a00bc34f01d500563f9801380be2e44062800d11f900260008013000611ac004801f075e2a6c1fe40138002000c004800d00be2e44515826d12061c2c58780ab11922b0c5588166801300343f98b6100ea000c3a6815f17220c0c1ee800908fa017c3f5800f078a206c146400d80060034009800108d6007c1d78a9b07f9004e000805f002e000c006801b000e3d3c0398fef094e3b4c6938009002a15a42bb8ebf1c6e0b2c3a1824515ea152c42b80bf1b7e200456c8a3715f2280444c84af162e37dc0118ec70f9a00842bf8df70a46147442b80bf1b7e2a6c5c880c50f4e34e471b8d2717361d0c7e181d9150e104c009823f1e4a3cc43ed8f1b07b219f4413854101360d646d5401780060034000805f0012005442b80bf000e01cc5c8801707b1008e165824515ea2e443d38d390e16059425d8e370ec620442a382311001006e000805f0036148c602851d001a002400a8b910082000c58b83dd0e16124c062808d10ae02fc42b8a9b17220a940628b9b02da2a240ec8a87107e104c013801313ba047408f80a310ae2a6c5cd816d0a022a240ec883f13a6009c0c3829680372e44004804100062c5c1ee870b002a124c062808d001a01d45c8800900760a940628b9b02da000402f85010006215c00382af14b6008c3af8705029e061c4c989dd023a274a00ac00d000600043a6870b002a11ac3f585e713b62bfc2a98a9b10ae2a1c3bf89f50c0a163c55a8bd9008603c200ac015094e3b4c69382cb0a92383425d856700121d0c1228af50a96299475f856d0aee00040068857017e36fc4008ad902a2280444c8e150006001c7a7882315362e443d38d3900e63fbc38584af162e3f0c6fb84c916a23b1c3e680210afe38dc2a887d91e363ccc7a384411e8616ac6d587d30532048200ac001001a005442b80be802b0004006885715362a245588b91018a0f740018b17011a0024020870b09260abc00088571536017c00a800d150e006c000800d000612bc70684bb1a4e0b2c0048743048a2bd42a58a651b7e200456c81511da638dc5d58bb505ae00d425388991bee03a42a88ec9015a00842bf80071e9e2e443d38d3900e63fbc7e18dab0aaa3c6c79987da80370e0c411870b0fa619ac4f081df0aea15143d189c51145005670684bb1a4e0b2c0048743048a2bd42a58a651b7e200456c81511da6000402f8015176a0b5c01a800300e61c2c00684af1f86129c44c80071722129c70684bb1a4e0b2c3a1824515ea152c5328dbf10022b640a88ed3002a2ed41ee8b171e9e38dc02c80190ee200fc00d40078e9a05cc4fa800680373fbc7d18f251e623e4456e4017818a2e6c1ad8b6d004a0fdc4c9848b0a4a0dbc52c400d8fe601d4001874d001e003423587eb0bce276c00b86a30312256c021882f17b203c200bc00d13b6000c23587f300ea1d3442b802d07b200045b0805f0fe6005c001800d08d6003c385807500120d6c012899307b61b5c302801a805b089c1eb86050cc600b2013c857055e053a011c40f0822098a00bc00d0006276c2f387eb08d61fcc007807500021d3458b800910ae005c54d802707b21fcc5b0805f06b60f1c42b89db0bce1fac235870b16ae2d343a68b17020e044c08a8827013603e414985ff010a18ec00d819106da05bc55880b3038a008a013c22707ae015c3dc866300ca009a016c3af1565009e058802e804708a416740178fe6003c42b83d913b61fac235870b00ea2d5c5a6874d0012005c00483d90fe62d8402f835b078e041c41383a7013603e43e54017844e0f5c02b80f90f72) (ReplayFast.packedGroup 6 0xd6c5c783d91e9e38dc2538dbd1da63e442ed8b1713ea27cc3f4870b007a00c400580c516da2f1c79289dd07ee01c41b784e509d20dd41e88df700ba012c4138aeb009e36ac0968af900520d2401b8baf00422efc249400b800200140018057002100265608005801200143858001172a1fa400b8527171e215c0158b9116da27740aa86aa801300045ca8857173610247d1800d000a12ec6de8e0d00161c2c3f480170a4e2e3c001800906b60f647a78e37094e3b4c02f80d9177a03943d380c516da10645e38a5707ee01c426a8baf1e4a3afc23183ab09ca074c023878f0bbe0bc46fb806b00963e4459a88f10f0e15dc2d8806302de2be4693842b0866280401e883b047e01540e88765104e24543a38d391002026c1ba85a10f12008c0408f11006a24f46d58251004a00ba006c001158e2e52002c001172a2b1c0008b95002e2e3c0028b9b00ca03145c885930fde0034293835b00f201dc5ad89dd001e0b6a002c001172a004c0008b951596005c1ad8b8f0a4e0f6400180c516da01a402280f700ca277420b818d043a20e402181e1000a0ec435589e9169a00cc5dc8b6b0a420ad4472816f0d8e1af4193850f0f9e04c41de401386aa2e42006c01706b62e3c29383d9000600045ca80cd130e01941e3885b0c5a2e6c4ee8ac705fa00345c8806901ee105c0c6858b1072078454d83b113d22ee45b587bf0f7228ec424400d800204645ca400380022e545c987d309822e4c0008b9502922e3c0668019002e0f641ad8013078e2774019800d0032005c7a78b8f1726004c1ec801b17223c940008b9502923b4c066835b045e3afc6d48dbd005238dc26788451792261c2338df7006e1d1c2a5805315f228042538789009224f401d802d10b61cfc26a805507f20f1c4ee80330f4e34e43e98f910cd6349c2a087d900a23cb44878025004e0054032870b039a000a006c00d000d006e0668b8f0032005c5c98013130e216c0008b950c0a1804612859313b60aec5cd801b00ca1c2c0008b9517261f4c1888aa90d621b8c0a48ac7075e2d5c5a688d100b209d40c182ea803700045ca8ac70dad004e0008b950a4e004a00cc00100de2e52003c007002201f45c9400780222e4c00c87e9000e1c8c00d80cb172d001e00e8b6106b62e3c1ec833d003200445c98a9d003e033447e8007078e278c4ee8ac71736016c03f807b166a000c5cb401f803200445c98b970fa6130200dc01d16c238dc1ad8b8f07b20cf400c80111e2203343dc88fd000e3c946d4884517262b1c1f589f513e606f42a5801f153a278c5cd805b099e2e5c6fb89630ade19ac00d80f3045900760208019972a00045cb401180222e540008b96802300440668b97171e03145c88001091a176c4f98a710751004603a8073172e005c00080851f222a6c71b835b171e0f6478889870d320f1c42d89dd05f6278c2538ac70bb62e6c7d1852513ea00fc5e383f71e4a1cfc043806d1bee01ac00e83ab09ca13a4025801b009a3afc00b835b171e0f6434c8ed31c6e007417885771bee0f1c79283f7158e261c42d87231e9e00046de8d2700320b2c01e803900c60084008803700c22002031cfb300c6233c11f87d680371cfc2ed89f51536278c7d18ac7002e3d3c0008dbd171e38345de85b10976135457c8d27007a1a5c3b1801b0aa21324014880100c236aa043cac70e4612d43f4807080eb01cc5cb8017010a0d6c5c783d900ea2e3c06680c50ce101d634c83c713ba2b1c03a81bf166a2b1c292807b177a023c3f4870b0d09021619e804080e301c43cf86610d0a023a039cb8310ae01ca02ccb9700b22e4a02dc40900b5020e3bc8b8e803b37dc5cb80011b7a0072035cdf7172e00046de8238809b01ac026406580d6019200dc06b003500be035802e804301ac010408180d61b6203fc06b0ded01f62e38b9c80f701ac163407980d6144203bc06b0a1501d60358aac80e728f45ce407180d62962037ca61173901b6270806b80d600045cb406b94c22e52034c3630351005e00b8b8e80cf005c5cb401597363e841cd846f002900060008b8e802b28a400a400f9056003a032c527130e18b40ca406390162bdc2618127167d005e5b08001002e1c2c5ca87c10b6e1824453401780021fa45ca4015802e1cec00a4057972a2b1c3a683a8802b015c00a400d962e0032030c7e90e16032c1f589f312b5017658b8b950fd21c2c3a5892700b9005600a824b067a090a026cb9d07ca0d8c52b804d16ce1044163403f97222e545638a7d13ea27cc4ad803e80bf2e545638b910ee60ea201fcb9517221fbc01f400d8cd61f4c00640498da60124011405d86e606b202dc41307d500d62538f1115a600d202cc66b05d22aa42bc8848803b08e400e403b8abe0072018c0310abd00de39c80da80471b4c01184af00b1003e5c889db001d006e769802d094e006a010ca010e8e1e240108037122a3c442d084af00bd00de568803b004600da02ccf1115a1015e7db805c80773c9402b401b8556006a01bc9150b42016a00dc059170a1b4c49e83f915ae2b44796890f1612169400d824b002a00dc01d405f8da6016e00d893d049628a402d801480071c2c0014031859600c401e403b9f7a00ea02ecfbd08a9005e7dd801680b73eec01d40599d92180a00dcfc30035008644c802080af15ec01040559132)) (q (ReplayFast.packedGroup 2 0xc002835b171e0f6434c833d0081001e0038b8f00cd001e003808300062e5a003c527171e2e445cb800100062e5447e8593019a2822002c00516c2182c30483af15360ff2002cb610b22001a001c001172a01bc0008b95000a000c19e8040800700045ca8005158e00245cd85251f46215c0018011002e) (ReplayFast.packedGroup 1 0x2000c5ca400180022e5a001c06f171e2e5c0008b950006033406286708007001c5cb8001172a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8200080a000088004001000000000000010086000000410000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8200080a000088004001000000000000010086000000410000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8200080a000088004001000000000000010086000000410000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 58, 85, 86, 91, 100, 156, 170, 183, 187, 205, 207, 215, 229, 235] 0x8200080a000088004001000000000000010086000000410000000000000 hsat ?_ (by rfl)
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
    exact (j14.mp hpred)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j4.mp hpred)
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
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
