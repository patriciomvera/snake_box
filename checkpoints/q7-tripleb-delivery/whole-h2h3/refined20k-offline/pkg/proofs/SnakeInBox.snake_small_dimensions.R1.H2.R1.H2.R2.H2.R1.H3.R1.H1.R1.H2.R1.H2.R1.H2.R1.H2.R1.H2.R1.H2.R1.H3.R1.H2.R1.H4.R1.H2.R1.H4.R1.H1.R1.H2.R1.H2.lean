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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12a628085030f0512960928127060d128e482890905fd126e1ae835905f9123e5c783e50913022c0744485861a0faa240c36306c20bf223fd02b20750dfe1bf8e8288fb0dfc740447b86fe39fa23ac37f1cf911c61bf8e7a821304246cd445f8212366222ec1091b2d115e0848d9488a704246c9434986923632227c3491b1511361a48d8888970d246c34449869236121a5c34b1add10a61a58d6c884f0d2c6b54425869635a2211c34b1acd10861d58d0c883f0eac685441d8756342220dc3ab1a0d10661b98cea87330e6466d4407873233621d0c3a119990ece1d08cca86af32f41d98357195d10161d98caa85a72e1c1694155970e0552053cb8b014d011e5c3804688072e6c59283fb907228f21f5c3d507850f8e5ca86dd183a1b6a022cb8f008a03a21edc6790db50f4637086650d6d0ebe321864517510e9e40f8a4f1441046e08d8b9086ff39dc0008e7886f3078c5ca4371811602021aaca0714120bfa1a5cd63065a35921a4cd811b0605be3428b9502de1a1c5cd43479ae22f6c6b941099b1e0cd46c840f99a6e03e469c400b8016352469b8d39068e002c1d483ab1a92042467e8d0d1a3e002c6a58d271a610d1e6888bd51a25042669c8d3719e62f3467a400b87a204241d58d0f075234041d38cf1073233841a5834906aa0dc41bc8347001640e481b8c708017002c63f4347868e32321bcc379192d0dc61b88ca486ab0d5465a4349869233121a5c37f19a504261d583a906e60e641d08d231a4a34446898d0d19fa33fc6798cf519da336c666810906ae0d2c6568caf195232740cc8c9a821332f465b8cb902120eba1e8cd271a690ece1d98c99064a326a1d9c34b19390ebe30e8b908757340c1988d0487530dcc1d38cee86e70ea41d5837306ae0d2c65f8cc1197232b46578ca9193a065c64d43ab8742333a1d4c39919b90e9e1d383a106fe33421d3c39919bd0e86663800319910e6666a832919ad0dfe1a4837319850d261aa834919650d561b8835519450dc61bc837119290de61bc837f206e40d4637437f801631f21bcc34719150dce1a4835719610d261aa834919410d561b8835519250dc61b88373206a40cc6364373801631ea1b8c34719110d5e1a4834b193d0d261aa834919210d561aa8357206640c46354357801631e21aac347190d0d2e1a48c8f06960d54817902d18cd0d560058c7486970d1c641434986920d2c818902f18d10d2e0058c76869332141a3cb8b1901002e5c38c728013002460a800a86870024609800a867f0024608800a86730024607800a866f0024603800a800f00245f9800a800b00145dc8006866b00145db8006866300145da8006800700145d98006800300045d88002865b00045d78002865300045d68002864b00045d5800286432e345c48ba4860f2e2c5c38ba285ff2e245c68ba085fb2e1c5c58b9e85f7002c5c2800885f3002c5c1800885ef002c5c0800885eb002c5bf800885e7002c5bd800885e3002c5bc800885df002c5bb800885db2da400542eb968a002a174cb4300150b7e5a0800a85b32cfc00542d5967a002a168cad900150b3e56a800a85832b4c00542bf93c6002a15ec84f000d0aee42680068573212c00342b79092001a15ac845000d0ac642180068547210400342a1901e000a14ec80d00050a3e405800285171ffc00542818ffa002a13dc69f000d09e634e800684db1a6c00342658d32001a130c697000d097634a800684b71a4c00342578d22001a129c68f000d09463468006849b194c00142398c9a000a11ac5fd000d08ce2fd8006846317e4003422f8be2001a115c5ef000d08a62f680068447170400142118b7e000a0f0c5b70005077e2d8800683bb16bc00341db8b5a001a0ecc5ab000d07462d48006838f169c00341bd8b4a001a0dbc5a3000d06b62d080068357167c00341a78ada000a0d0c56b0005067e2b480028333159c00141978aca000a0cac0070ac600120c1c0070ac200120c0c0070abe00120bfc0070aba00120bec0070ab600120bdc0070ab200120bcc0030aae00020bbc0030aaa00020bac0030aa600020b9c0030aa200020b8c0030a9e00020aec0030a9a00020acc0090a92002a0a5c0090a8e002a0a3c0090a86002a0a2c0090a7e002a0a1c5370011050629a8008825f145c00441238a220022089c50f0011043625580088203101c00440fd880a002207dc2ff0009039617e800481c70bec00240e185f2001206fc2f70009037617a800481b70bcc00240d9857e000205ec2bd000102ee15d800081730ae400040b7856e000205ac2b5000102ce0c18004816305fc00240af82fa0012056c17b000902ae0bc8004813305dc002408d82ea001203fc173000901f60b8800480f705140004079817a001203bc0bb000901ce05c800480e302dc002406f816a0012036c0b3000901ae058800480d302bc0024067815a0012032c0ab0009017e03e800080b701dc000405380e60012026c06f0009012e0368004806301ac002402f80d20012016c031000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xf6e5ca86e107b512ae5ca84ab0d2a1b941904745957e1d0e5468c4d15091b9e3738cba883b10746a046cd8d9a3ffa3a0c6cd1ff91cfe20e8d428d871b0c67341e783ce33da39ecfd915823f6a1a9cee706a63ba20f1c32906ba078a39dce210f26388a39ccf39130e3cea39bc49b07b20f2239ac6f7041e0c8400283068e5f39741568e5a8e5b38bc7108bf11c451cae77388eb1dd11c6e1e08bd107951c665c780e9179e039a37cc7ef0f811bd630387c089272b342498b9a8b2b05b4219406380c616545c846f1953a1a8a356c4f50d5a0c820f5c1eb17291bb615687e90fd62e545c8849f00c20de2375c1690fd22e52336cac70c862a12309c98312fe2ea225ec4bd1739168e5c780f1177a03b2217c5e70a31107e24c818b08dd106643283f58aea2262156c3f5055a1fcc5ca43f58fee2e421d5c3f307ea2e441d4c5e70c5d0dce2d18b9c86972e543418610869303e430a4347972603e414881be82a710bc5cd4109864a15ba07cc1530cda2e4a07ac85715362282069c911121a0bfa005c3470dd604241a483991afe0d2c20f841900160dcc1d483ab1abe35346b08d111a4e03d46888d4d19c6034c5c740f599d633fc07c8d131a22353c6a68cf319ea03d43098b9081f3343467d8d0b1a4234c407c8d448833106468d8d271a5d107e693841f1a62351c0058d608dd736746d343479b7636e43758da9068e36aa375c3991af6113c22f84299b3a36921ccc4290dd610746a38399083e34ca375cd5d083a350469b8d391ab6353c5eb8d4c883b0e646938d2e87430d5c68b439986ae106468e4357883a1bac376839907421b9c1ab46ed8d8633a2375c1e719f11b9e3738b91196e165465c46e7996e018c65c46e39cd2001c73546dd9d46001475246d59d62216c75943f98daa2e447b683f91edd1b567b689e11edd1b4e7e88aab1f9d1b367fd84ef1ff11b1e80d83432039108681180092049107e20c8d210842079c1d48cfc8833107c36386c308311b1e0f38cfa8d87338c672809b171d1b0674a883b1d2d1af634187e90f091ace0b181f103d51abe5ca81f500a2142a0f3ccf30bd233d20f1c08f010101fe5ca81e300fe079a356c81d11411aae4e389c517511aa62778adf09c11a9e3c7878d09e91a965588a9715151a8e5468c4f150d1a8654e8a8a8d3f215c54d8a8a8d3b2e442ed863104621e0a34dcfb3087a3ed234ccb950dae1a540ef83208d2f28846218a228d2b2e5430882530dad1a4e5ca87f90cfa1842348cb9d15de315457b468f80f201c412244dd89ba2e72346cb910c0e1a2e3f7862e8d132e7459289fb15dd1a1e4f989f505fd1a163598b9289df2c1c2778b9c8ceb084c10a82fc8ce3129401f80ea8cdf2c0c4f58af8852b1f6c14a8b928cbf1f4c3eb8b8f17260104075465b907225ea32acbc90491194e5c9818b172605440f881c48ca309c40a8824a8c9f1294183803f01e519362788275048d192610a80808c8b09c4109814d0495190e434886f05fd165e0628b9080c7165c0318b948c5b105c20a82fc8c5711cc23b8ba684532e4431982290c5d151e4bd854712e1189e13983068c431f6c5c783e50c3b025c074461b85321f0a30ccfb314a63ed230bca9b10be2a1a30ac245178a0922308c6d31729183e21a8bdf085d180e1908005094917f649d8f108bf71c0c3848ba88bf31c7c38e85f790ba0bfa2fac99713220c822f9cbdd03d117c63cb85ef8f3e2ea22f6c54f15dd00d601a8b8e8bd727fc4fe82fe8bb3375c6f642779c4209dc71145d58bb61e0a2e9cc1b0c7117364bd8c2112e9047e08f8b908b9320e456585448b8725ec61189788b832e540f68bdf0a1516fe5208c47148916f633086568b773f8c19c8fe48a8f08bc2a3458390722c942c145b982422e422dbcaf3187a2be22dac3c518020f022d8cf0b1e4116be56388570ad50cde7bc83371ef516b65638a908b5340142d445ab9806137a2b0c561201d16a62b0900c8b4f29345258ba88b4b218444c45a389c22fb426b45a194862e6a2cfc635183218da2cec8bf1166226a2cdcb930d6609743584567964a159a2ccc6670641160e2a789708aff13b410b84dc8afb1c4c32b456d89da13722adcb2f0ab515ae5458c65151115a646f8c1d11b9159e41c89708acb226462588968ac7264c5d44561a0120cfc805455f9542215c544455d8e521c9c17f455b8d061df22a7c9210a9d15665a88b748aaf1f1461e87ca8aab08d4190453790620bfa131c16f04c614da2a9c22305fd15462948a888a9f247c17f41ed83da2e52130c23104c20c822a6c8e511ce2ea22a5c233064115264bc8c5912e5151e15e83208a8b235c62588d48a87208c5818a1c8a832d743e44403973613dc201453f954214f65638857151114ee3908b9c8a6f1c8428c453589b62e72053c5e9014d14c619084f510562372296cb9502da12441bc44ad862212b2290c971056225da28ccb290ef9145e0b6842a8a2b1a0417f4513972a19fc3694511906a25c2287c979189225da281c5031009142e0f38b948a071e9c3d284f489ff236462388dc89ef280c50282fe89eb23a4471832089a721c455e88d489a30d7c1ad8971099f2c945ce44cd8af223a444e44bf881212f628084d6895f260425744b987ba0f0c259c36506ce0bf2257c985064112b618582fc89572e5436e8c310dad) (ReplayFast.packedGroup 6 0x1e562a6879509e9213e4fb884d90621e4a425c7d30f91212630587c0908f0a241204845971e03c45e380ea9087024c3b248419f263e9223acf891eca11d23edcf3f1ea11f1e3608f2e8f7b3c5479747bb9e2a3ca23d7ceed1e051eb62038ed68f573b0c76b46e39d863b7236ac6e30da91ea67138e3a8f4f389c72047a58b7a384239acdfd1c211cbe6fe8e168afb15f46f6442388463722373cdaf1b911b762118dc28da736bc6e146cd8d8e1f6c7a046c78d821f1c79546c18d821ef478b46c188e21eec782447188961cbc777444b880e1b7476c44078d82101c22584711d191b063608ec4880f1b1c20387af1ca51b1e33f87ad1c7919fe33887ab1c5119c62de87a91c2516f62de87a71bfd16f62be87a51bdd15f622986e71bb1114e21184531b890dc6194801309020dc2211c449084636c2297c01d00362e3c062867087fb27741fe45098dde082c39a44a78fde18143e0440193de0cb433f86630af90abe19689f90e4e16f2131c5e9055a098a054c2af01510b7620082dc8093100402442db894e0b6a1d9c52f0a110e56297839486af0d5c69e83b30da63552224c35708921b1c69f45bb8b761b323eec7dd0d9920fe7d88fc0907b3ebc7e0481d9f623efa409cfaf1f7d20467c78f9e901f3e3c7ce480d9eba11ea405cf371e99202679a8f4c900f3cdc7a548059e6a3d2a401cf0b1e4520067718ef88fff3b9477c47fd9dca3bea3fdc45d1d9d0dfe723837e8fef39241bf47f39c3e38ca3f8ce1d1c651f9e70f8e348fcb37d4704400b801637923f1c00b1bc50d5e3f183571a311f8e68a8d2c8843404c210445fa0221082227d013202d10a68089016818f031c6e64405818e372a005c0c70016373a1ccc4051b65031e3f1842908be113c06383991af91f8e2028db68fbf10146da4421a02a10822b0d0070ac11b367fa86cc8e833fc43a045bb9f9a16ea3eecfcb0b751b0e7e486c288fb3f1c361447b9ed611f21fccf6908f50cde7b3833707f23dca19bc3371efd1f6e79387c79e261ef678087bb9dd61cbe76a86dd8d823b0222ece9308b9115e7488456889b3a3c22646d59d16112a360c4710daa1b7474486c11d311b7636e8ea68dab1b5475a437f9cb20dfa212ce570849106e72a841a8dc7394420344718f5e11c43718e4f0e5e397a371c6e31cd91ebe71c87ad9c4a1eae70787a99bf61e9e6f587a59baa1b9e6e08453884636b2224cd530765108e36986e708a611246ba8d5108451b9e6ce8d9e8da734ec363cd151a51079e65481e688ff329c0f3442188fe1084363902088431084814447f88fe1b4c363901e8da7108481345bb8b763f843698fd68b7716ec7f546c38d863f7c3698fd48d8716ec7f4447d88fa0fe47bb447d866e3e0a23dc47b07f23dd223dc3371f0111d623a83f91ee111d619b8f7c88bb117423a86c11d4111d636e8eae88bb1b5475e445788ae11743608e9e88bb1b7475644578daa3aea226c44d08ae1b0474e44578dba3aaa226c6d51d71112e225844d0d823a6a226c6dd1d51112e36a8eb686ff0dfc225872f1ccd112e3718e74884b11f4212872f1cc910963718e72883711ec20d872f1cc5106e3718e70880f11d4203872f1cc1101e3718e6e880b101422e80c71af21132202cd9d1b450ece1d98457089610946bb43b39b3a36820f3c41b03ce1b0c20383b3080a1b9a3d1c043171d140e00387cf0a05192619480a30c910526196819102ce05222e7c00110ce20cc40945c58652173c2e2408186520224040479f8fde1bd2337c3290182028c040465584e2054432a86508ab30cb42de45518652192229cc66f1739137e4e889dd13b6165c1e440098012156225fc5270aa10f461e88b92892b12fc5ce41c38dde082c6a78d4d0c821cd409a8b8e8243125400483f10a4a14e2025cb9100a6012c09041c1972607045ec81c289b72e7426f8c0509b502fe19880be8daf1b5c5ca479989be2e7226bc4d7173913862708b9c885710ac5cd46d98db22e5236dc6db17291ae635c8b928f270004409477b947e2e6a3b9ca4717351dae5208b9a867f0cfc5a34769800a21423b3ca3d173514ce5228b9a86870d0c299476581da2e3a2ffc3310bfd02962f48b8b01490b0e00082c28b67000c2d94763865a0522258c3290101039e0738b8e81e303c45c740e981d22e3a075c0eb171d03be0778b8e80670c9401941e983d22e52216c42d173510d621a8b9a886710cc5cd443188622e6a0c2c33503090ce619c84b083cb07945ca4075800601d23b0c1c3172507160e28b928caf0cb432b42b3800e0aca35ac6b517251ade35b8b928d631ac45c9475f86862db23aecaf317391d5e57b8b9c8eab00245ba475395de2e7239fcaf9173918e657a8b9c8c6f2bc45ce411982322e4208bc1171721136626c8b9c8c6b18d45c8463386521712318c639172118be3178b908af718dc5c8443f8c622e4221cc6331721109e0048538883b10e421f8ba687432aa42778a1c8087010c2bd8b92818f109c0638d571ab2353c6a68d27171e04b469b8d3d1a560e8468880cd1a25031e20e8d370e7e2e3c6938d2b074234440638d1286373ce42fa8f3a837f06fc5c94315862a0c6c17e474f81a2033c17e474d87c226f41e2474b972a06440b383788e9337443748dd2823b04745c8456f864a21642c8856e8e8f2e3c062812b01d5))) (q (q (ReplayFast.packedGroup 6 0x3c25c5c16b0ec52e2625387ef05fe18043e04b8797360c8445b882d0b412e160778bbb0ec9298e4198a62970712440b4837897032e44062811c96ff038c183468597261ae4615868496fb07945f281ec96f72e3c1ee803901d12de62c98acb11a92dde71082891c452dd6390854096e70c2418782fc96e32e743908b290ea52dbe2ef897490531c843f587c08a8f0c84414854696db3eec7de86191f463e9a5b5cfb314d23ed25b4cb39139a114c2ec857d0e9236fa5b3c29101d12d964e889b696c72e3c0758bc501dd16062c0857102112d6e048827304952d565c7804107ca18725a8c16d03d52d2e1a98edb1d7e3b1a5a3c5610e8216a459b4b458efe30d43be4b438a521f02566c7eb0e3e2b325a0c85310b20bfa59fc3cb13320c4c48a4b3d8a522d745ce444794a6111c5cd4a8f95362a3a535cb8f012d1f8e4ee89d10b69002e4e687e3167a36f459d8a6b00152cf6202800a96772b046d44aef9f0a104c7c349cd9ae203e46b9473d8e7a2e6c7ed89cd15dd2ce60f38b8e94ab29545c74b37a0321082535c399018d013e3a48daa806b013c01a803294d329ac5348320894312842488a888a2b2e442ed869d0efa163c28a4b239a9e04b46a64b1d87b20f320f0c1e103320bfa4f3c9e71729209e4de882680b3016457f4b1996b627c457d4b0f96522cd427042a385720a8c4bd4b07958e235257fc03700652be60db81db087d2bde0cc81970c5d2bd631a81ad0c5d0af615a82bc918b0c84462881f05762282579cb9d165228f24afc5db12bd2bc6248846e80132c8c0044aef958e2e52574c83914912b9e563859311a92b8e17382c295c320cc17f463f8c7e18f45d449fd89ea27f419043e3972a1b8433b83e295bf13d4190881f114128ee51d88a087a32e4c370866507a2305c35c409f813e020a115c22b046210fa56ec6e10641282e4b88a0b12f608bc1904adb96522b662f3897095af37441038dd295ab38843ce8e2295a71d246df86d28bab13d435385d4959b17843be43579a4e0d5a23fc04301d104de09b82b283cf11fc02181e695933b1c76d46ff9ba21bfc6e94ac59f6629ac7da404d8eca01340744ac19ba207e46e94ab791d225fa55acb9b02a62fdc2194ab3930a17744bb4aad9f2a3e9a514cb9506961a0c5144aa39ba21bdc6e94a9f93be273c5d44a979c2a2a566fc8e0095272e5433b86db04da1e1a546cb950cee1e1413686da950323a44bc4a7b824e2e4253ace210f42388a539c78304ae1df2004cac3001129be5508a8694cb208c54d826494c720543c94a5f89422e52413c82703b1297618c831305f9028605080be94b7236462288da94b3162446c45af954216ba52bce85104a3a1a52acf6107d23d8a523c5df12ee08d43c14a4592f608bc4b84a439046289a520c6730cb3196432b4a3f9652179c21782570f0528f631c8c650eb928a60db86da8f171e2c5144a3b982e227a51cc593172128de3348a51143524063c6890081eb208c07a4a35807a0c1a519cd4f1a9a28c609a813b060d28be32b82fe945b1a1c34f4a298f222ea250bcf311e8d020e04184b09423179417f469982fe05ec0de8698941f017444741c7838e06ac21f4a0b905625ec15c88de940b2814504c4af12ed04360868ba6940f13d4190882b11bd281661185df12a528061ec83c293fb207c44e41d18d62074435b49f7955213324f3cabf069527967d58fba93c70fcc38d49e190722af446f49d387160c1a4e6cfd909423f6a4e5c7dd08fa15843a084290b52117a4e3c1bd03ba10fa4d3c0430ac9268e418881713e61e4a4cec78f0641266e2a6889c93330f1c5fd83c29327380470a497f92d631144bf49798af225e24bfc58b158e236a4bccaa112db226c61f889c92d7162c56388d8857b0af44bc49698b2617222a5cb910bce25dc290854b0c69257e3c7878292b317444ac495790560c824aac78f0bbe1e0a4a8cb9113b625424a9c4af064220ac4bd49519722179c2c9862e84cb28741328a24929f19dc3c68784929b09ec12d87848c6318c46108438928f2a6c4a1c82303b322640ec88a0927f2a6c4f48928927b13b426c4933904619ac1d0492d8d06179c597877c925322dc46249258fa61f2a48ac0c901960bf2489c7d30f99206e249849911a9173e40d85ce922303240658882921b042417f490b843e087443b49018cf61e1247fcac30ea923f654a8a8e8f3723d42ae479589ea1e6c3ca48fb8436086443b48f99752169c5528a208b7f16fc5cd48f791aa2364151869891eb15d408448f3806e1872209ca0b173a104c5008b9a91e3053c477c1690ec523b60a781870ec5234611582310c69233619084f5105a237a462ca251446207c3348320856f288c15b8a1c918727b44f782fe917f205c3c948bd8fa61f3245dc5db0f1e22e63c38c330f05052617e8675029122de5278a51064117ce5ca85f30a1522c654e8a90912b0c34065887a8c3b2e3c148861c91270a7c1538ba691230b24161488f806e032c0c48032911b2e74276821b09b915fe2bf8b9c9113087c10e82fc910f2e3c148808901d122160b387629107104420782fc910307c40fa83068c1f183c5cd45518112154243fcb930522053c0df487d973a2c0c4f8863690f700e40c9803290f318043194877863a0c7c17e4871971e010c4e180e9012d21464fb89f905fd) (ReplayFast.packedGroup 6 0xd2a125cfb70d8509261248bc904952fc671082851c45204658188108fe71fac3e0433f961a0cfa3f3c7f30fce38847118e1917e23832643cb051439243e4de890f136d21d643a8a8698ff14a45ce42d5943a0b545104c3b89de2c0c6214811973a18dc61d873e901f18043028354901b2034408447b88f62042226c47b101d106e20d844c880b10146ef4b97818e3782408cb97102131b65cb8f9a88bb0cdc79f8f5688af115c52b845d1da12e6622b8ecc95a3115c7654337866e2e621fccf5b07f1297e5688a5e85330a645c74c31802a321a600c17718d92e0e5c78127185603ba39ec1770e7920d60bb883496cf241c60043fb87f62e6a02cc0c300b115de5c785750aee2d9c5c94a6390a6298a5bec19117050b2e16482cb153622824d1c85f1345173e4f685ce909f247c42748f18e2a172c43c487b830e23c2188c31110f516565cd85010b290dc6006837091df015c63f4301881e0c022b7c5750add1a6e7d98fb50d3630c2387c40d11dd175e5be8b948b8f1c3c2e385d70c651b9e3ef86e69087210c5c74bbf8e1e2efa439c87510e60bfa64fcb250e7d32764118a9b11312c26584863899372ca431c4c998816103417e4c97973a18b426c4c9596062e72649c839173532462048b9a991f3d641fc4c8d8b261842645c9090bc6143a644c3550ea5321e4418ae28e231c445ce48f7972a1fa447b4711920e2c243888af2990b241c5ce4b158cc6195a41ac173120a20d46364a3d947a2e723afcb150ebd3006584871118012efe2e586ea823f0fcc1e640cd819a2e3a08ecb91023a2efc08f4c838d0e2a1a640c80d101d31fe061818915fd01a62298b9f0bb22b046de406580ca01a41234c7d971e02442d142d3904a0b4a63dc9e9157a22c263ccf4315bb2e647aa833694c331dc3e045fb94c23ed203ccdd10bf6374a039cdd10412374a038c07100f2091a036c06d00e6091a372c6e515b931de38f871d05fd31d613c83208143008400f80190c4e02825b6cf3907223cea59bc021003e28cc5c7483f9f223e547d6883f0fba158459b85a90e822db423e4c738fd62e42638cb110ebd0a5614a8c6f8f8a30e43e14c6d8d0e20643c94bff9dce2ffc77447db8fb611d2635c7e90f9117de43185f691b3164c46c4c698c1618242f54c679722275c31749ff93fe2a12269c83909a531963c18c2f0f010fee55e83fa970b2e145c74c578cd62a7450e406f848601bc1244c559c1a1cec70a8e2a88932e3c69384488d671acc5ca406780ce2202050c4a50141189e138862698a30d6c27684e2989b10ac06f843298972e3c1ec8b8f019623ca623c6671439310e5ce8501042e136a61fcaf514e6152a376c91712360bfa375c91b0bca18ca1b0c6eb0dd90c061b082c906022b8a20ec12902561074252472d9c621cb47068e14987b22dc299459f8b3e2e4261acad514ea0c82618c443174d07260a781c88aab29cc3c1855512e930ae06080c305f930a65cb8f98954f1f54553875e9843025c1bd4c1f973612442154c19973612442194c15888a294c5cd4bcf8c16182417f4569854615a208cc117179e0462609c5e912e123be0c888ee9823270c4de837a97eb182c5fa4c0f81f2286a603c9d112e1300e3908c0196522bea5fcc7eb0ef9026e04d8b8e837f2e4c23c81be97ef29a4001830697eb1f4c3e14bcb97962e525f9ca1f185628920dfc041037d2f9601f8b6297c320d43c94bdf960a2bea2e4c9d10b9120de41a883694f72e540f48bbf03d518363068a7b17092f760a7829104852f6e42e88be906f20dc2154bd795422a425eac2ad0e421f0232dc9d10cb52f364e189bd06ed1f5e3068a7b0fad2f2e0288bc7854a0de25e2c7e910912f064f58b2515f529ee3038a7b171d212e3f4884a8faf2e3c3e987d7172600f40754bbd812a0dea033c11b00ce045a2a9c5270909069e0d382a10aa52ee63958ef0976f0f641af8998976b22840ec82b90641083e5938752841737446e9820b041e0c1a056c243015a091a0a9c16f0d06054a5d9c59308712ec6094812b174d057e0a6815f0ec52ebe5c9866b153a1ac2446cb9d175e105c446862c975f2e74276879909c20864240488d89022232224c35708922c8c69b4bad893628025d5c6050b1e23d2577c4ed06ed272e29487c88e7b214445f46dd9572239c52d457d8e7a3eb441f8b6d1395079e4e68dbd171e079c69386dd172a1764027857c873327346df8b95172636ac56083991b8e376a52ac73d1395203652a880c88eb2bbc52a8474866f295419b47df939a1f7a36aca570da9101e4e68a571672101c76e444d94ae113233fc9cd167219fc720445794ae115a3fdca570ff510164e68404974b27341cc44239672273421140c7939a031a360cb3914ae27343608f288897273452b8b3908951eb659c89cd14ae1eb23d2c9cd16721e92338c9cd167219c2363cb3914ae273436344719672273452b84711e052e8e59c89cd0db92e8659c89cd0cfe38ea5cfc9cd167215f2229c9cd1672114a224c9cd167211221abc9cd16720d5a2dec9cd167216f470b47e580161f923e3c9cd14ae2ce43e347dd8e7a1f722ddc73d0b751b0e39e86c288fb1cf423e481195de2042407caef101d0fe652a83f888f729547af847a97332bbc7c54b9795de3e32154c505091a0fdc1548525084d2e365c78127007a)) (q (ReplayFast.packedGroup 6 0x1b364fd8b5d17ad14e629c8b9b171e118c41c86cd1722031466d4d8991de12ca6c3cb17127d361639187c09b0726f443089b69b0312cc1e04d7f85fe23c62f188f09afb1fbc37c8c370f890d4e1a98ebe8f5f1eac3d74815902a2f8208cc119172135ee4308a908a732e6c5ce8b5d0a7135e65c889db0bce18d25ebc85717ad35de33e86568dc32e4c54e86e092a7277450244ab93b6254a1edc3db172a0c842c384aa9aeb20bc2e64b6f930a2dba6b9cb610f8535c64f488b09a6730cc6994d5b9b7a356c5ca4ced99da2e6a6b7c67d19f1354641c8d509ab72e8c6ad484d90322132125c45d102630a41254d6d8d862d1a6b5c5e3196935a65ae86f89acf01dc1834d659536215c5484d5b8bb2013c0344d3593be1d52699c17f030616fa125cfab1f2a3eec7d3824b168d34864108d208def206441987928ddf1bbc37b83209717053c5c54d2d9c420a2471145bf973622dc3b985bf105a344633d832099db2cbc1fd41ad835a076c36b493d973a0d6c49e4b9786620c823d6c7ad0f5d2ce65cd8d5b05fd295e46d8c1b11bd273641c86cc8e8327a41fd46cd93b6179c5978cb48b531d042d4457d9a6a31b4676857c80d334b46888068866f34cc6968d11066d11d66998d111a5a2e5c23a8a57167227343668f50907f34d441f41e79a2234b40f34b699a5a34445b44a559a6a29523d7cd330f5d101e6968d11172e101a33fcd111a5a19fa401cd33100516c669985b08847344421146c19a6634446968b970d811eb66888d2d0f591e966888d2d0f4919c66888d2d0ce11b1e6998d2d1a222e5c3634ba39a222e8a5d0cd111a5a2e825cfcd111a5a2e7a229cd1108a50d5e68883568bb334b42ec45bd9a5a34442de47e59a5a1f92005cd2d001637d470547c79a6634b46888b970f8d158669a85608b5334d42d44d639a663c1a6b0cd2d1be5357e6968df09abb34cc78445ad95362d744f888570b5914e659285388ba7174c31a4d5b8bd61a043b34d5989ea296a6abcb9b165e27a46aac8390ee513865ce84e117de1362598cb3119692f4e1e18bd30795206e0cb881a9aa72e6c33c8a51189126763c6899c9aa32cbc651403b807603426a5c9db15cd11c63a783c0889734b46998d1108961ebc5ff8470968f34d42dd8b469a9309dc7064d478fd61f026a2cc15066229a26a1c713124935067168df90e69321e3318c869a7f34b46888ba30bb22cec5cf47a78f4e106a69ec0f90e1d34ee54d89f1150d22f627788231449014e3f5870b117900c601880530b812ffe5ff8ed29a6b400459a90029a673bf41af8efe8e5b386c3964d31973a2d744fd875685130a2414283069a5f14a43e14d2d9bce1c8c6f44d1382e216446894d2b93ba1c6a694c3dd1a3534966148faa90db219c43682fe9a472a845454d21949e28923d4c7a90da9347e38d8b8e97fb0f245fe83c69a3b0fcc06283c49a370fcc06283c89a3334445c88d391646114a68bc2ff0dda1e4a689c64314b511262248d119a22033468948e18b26276c4704d1595a23b7a687c3d9018a0f1a4b2c85f10ca0bfa38aca9b14491c4e389871505fd2576257895d12ca2bd2686cabf13d22a2a624c5a1189214ca685c191032612ca684c3ed07a60f12683c18f031a12ca496c7f9125934165ce8409188533f65c7812719f9340e20d8e2b1c7d0cde5cb8337139a295c59c86cd1ead106e5cb841a8dab2e5c36a4425972e10923fbcb970fed0dfe5cb837e88972e5c22547ad972e1eb2238cb9708e1034606880570065340627284e9197133fe274834299fb2e3c01e88448bf3218c2fc4cfb82da10da308cb950b26184267cc9f516292a56717872d0e762a5267bc9f50de1305660a8447060d33d659785e5196933ce555869695272a4c6118a8c99e31fa463b82ff0cfa1e1a383cdd10e0e374a677c82b1302170a34acb950b261fbc34a4ced9f223e525fbc44717ed31d60e88c750d6d25464a887f9172133ae275834298bb21b42c888d48ef72e6c3b38c5d0ef5305e3fc86830f111ae635c8c170d6d254e559895299d31f443ec8ba899cf00141904bf7982a2fda04cc0990869028604880a099cb05c40ba86610cfa28ba13ac27504de2e9a4bfc16f183d1a6634c897e99c72e3c0928c7c99c31a0432b45179736127c28b4cdf973a248c3a947918f221e025cbce4d0532392a063cb97018e2fa46e340c7818e377a5f4cdd11ba636fc5f48dbc99bb297c55e8b9a945f21445174cdb8a4e33661ad8a0099af286c62e8a1c99ab13bc581837a8c83190432383209717084c2068b8a99a7025c1488beb84862fac1204cd19062163c17f4ccf8bce2bd2666c7e90f81332e06d80dd06f9332607d80e506f930464de89c31822331e071837689132e3c17e89150911331617182c29987024c073807706f92ebe5c987d3175d145e5cd85010a2d33065ce8481127932fe0c78058997b2e3c1f280410e3131066158370943f287c6208a229977180430282fe997307dc0f98ba6996f27c42ae8afa996b25c46298972996727744e883ca996326c442d83c2817f01b40388065017d32be6d586e71726376c6ee8ac11b7a1b4a656c81501a61e4a5e4cb950b262f22655c7391e8532a65ca8ca7958e2a422b1c98b0ac5329655f86e50dbd1b865c986e10cce1ada651cb9b0d062afc3b34ca1812e090a5e4cb950ff2) (ReplayFast.packedGroup 6 0x2a3c5b0885719ba2a2c2098b8f1c6609e44a98e3b07b20d6c24e848b018a0a4449e809706e6397c5c284f9020a040c5d881a319fd21e65c885e70fd632ec4ed862f0b1e1a1c63b887906b625142768b0f12ed254e7208e3d19ba39445b08a8f10ae2a6c5458413171e39a47198ab70fd21c2c1ad8e3b09da377458789dd129e281236dc7871846253a13cca9b172a1fa455b8b171046254c5ca86690cee09e436d495386b638ec2768b0f12a509e613c8a1a9c672e4c7208e3d153639445478b6110ae33745458413171e031473482911cd6122c24e8e6f1c7a390466e8e5116c22d5c5478b4d10ae2a6c545841313e627d45c78e69018a1fa455b8e650e462fb410b8e3305fe344c1ad8e3b161e27745028a471cd939be1ad83d91c76025c097861d170a33fc0828103034706cc0d185c09cdb19dc3ca87849cd72e543f48ab706b624f471d84ed1bba1c8c4ee8b0f15262812734ce3d093e2e5454d885719ba2a2c4f989f51cd239047288b61171e0fcc71d4e69972232ec4a84c5598aa36622e2c5c501d1399e6a786411a992bde5c885e713b62bdc6c545ff8ba2177c2ff4e65927a302c2b64e6398161362730c9f31099397e148822d0e310dbe274836e8d331a645ca4e5d86ae1b4a72dcedf1cb33bd46b04e579e4a1eea6dbc35b07ab0f545e94da7896612f22b6c35b0ad935066a08da71c5617640028db69b1303146c483c29c6717941ad83d909da025c1e38b0f1c660e0272ac04107ba03a2729c4ed012e091a728ccdd10ae36e232bc9f50e3a197433986569c8311847204e4f9f222102723cebf1c8d39365cd8b2f10721dea1bacdf91c021cbc6a0436f971e0dbc1ba84e517622e12725cf331e8d39265e78e389c8f1b8c3958db49c8b1fcc31186929c87182471c412f971e0a4427680970702390c3b28151176204bc1204e43971e13b404b83810eca2ec41c484a48dab37e433887a91a921b52720c52919ba215c6dc48ff965a23fa6eec4ed188532de5818b29196d14262848dd09abb3ecc5fb8fb4891f2ca458c43018602123c17e4d479ba21bbc6e9483f98da20fa571c36515c50986130869699cb03343918d4699872e3c6614c41802600546204cad90ba05e465647f782f21c9467244578fee115a1bfc37f08ad1fee3fb87fa8ac30dfc3fd444f8ac2113a214c5610851200e6ae88029adf357478f4d619aba3c72202c4051ac1031e0638d60884b39142124d5f9bba357a65bcb5d196d03b614c80ec8d9b2af436646f793da1bda426c9051099344e0ae8d12917b2aac45e4c0182e63002618c011186118363068b8e8e7b05cc39e4b1593de2c52386c70d1add31266248b9a975721645d54b7d96fa2e5271fc71d13de1a042ac415581f2055203ac03d024e07d402880749c7b36445cd48158bd6205271dc35b1a1d38e64de8b648ab71c7c2f287e90ab52cfe3408bf8868303240658bd1122a297425982c306822cfa71ac0890cdd37be6a78d4d1bde28ca719c98713ba25da718c35b07b22662639c0c518e61f2a5fcc5e717f138a65cd8c4904721a5a170c2e10585389e14c87c280770c3c01d4649811e192243fcb93030e21fa042c09d01092e860c4818705f91b565d086d49a530c0c1ee8d291c4b301468e403b831200ea70fc70b0f9935466a88b9a9c3b1fa438587c09c2f38ac3d34df786b637da3b4cf251e5919fe25788b70ed20c821f5c35b07d5106e33f841a9c272a6c4118a1c9c2322dc3b94e0f93aa360a4f2c81313c920564b2881505fd2eee2ec872e968b19045b1459f8bc6167a3b4c82f10421da23b0cb2f0bce1fe43418b44838b07145dd876087330e646af479f96c21e7a657ccaf1abd382e4e58c251a5d358e7798d629c13197c3e44dff855a1f226fec4a5023937ee39d8e2a9bef0f541e44611972a1fe43084dcd8bb237346e94db39a9e35346d98a329beb1c2c3f9ccbb0fe537ce45d8901064137366d58dcd172537c654d8d0c9bdf0014320482d9736293c41687729bdb0a9408b4b87832a05fc0c18b869bd7016c0744de996c2379e4358db88deb1fac37a4de598da3eaa58ac70d1629378e4198b789bc33eac1fc8c289bbf36ac5c98b951b7e2b046d84bb99772358a6edcedb1b6904fe6a7813f1a9937666eb80c518e5375e06687c09a83350413b8e2a9bab03343e04a8f96ba33744f88857151d184633e86109b9f0a140c24dcd8bb201a40e18dd09b973d1c78c8c8f1e5a11ec6e4cc790af9371672184249b873ecc60a8fb49b83220c6214dbb9bb6357a6dcca8918be2a126dbcaa3186920465ce89f1102114262848dd29b6b3bc46b14db3866a19026d8c6d30bb10ace10c821b05f90a7e14f82b29b27010c020889897b3202c7a38c81191e364a122c24517b2091a6d7c5d91c0536b62ec87349b4f350471585d916ee082a6d2cec91db5368e7788d631e31368669680051869367e6e88dd304160cc43774d419c0635026cec41b1c0638fc6a0ce0d18aa38546a04d9b9e5a31e26ccce3f0835365e00f802317e2082c71585d91c063852042c085096136564f48a8e99d70a4c6754d93902630a44f2c9e514a936464f48abd0d3d363e209869e87c72e543f483e29b1b3ecc6a28fb498d32d744f888b08a732e6c29c8b6119ba27446c18c691ac92c563408b148623015c06183109b1732ec17f858f0211)))) (q (q (q (ReplayFast.packedGroup 6 0x20ec4bf469d939a2e6c2048e8d062e149c2f38e4106e61c6c59a89dd07e632d434e83dd133203344658e808d3b3a3418b85271c8227345cd840906e62cd42f3871b13ba32d41f98501153a1fac4128e9b1d1a149c18b871b07e639044e68b9b08120dcc59a85e713ba32d441d850109322a743f588251d3a1c8c5fc816f08623a44330824d14422874493869d0af23a5a34eca6911961a7274ece8d062e149c4828e41139a2e6c2048373166a1c6c4ee83f30a02209426c8e931d3a181465d8c77049a2fe274ec5e7196a232c7404e9b92ee3a64391871d12a60a3c2578a1b8cce35c450d428f8af2271c57a896d051e32ea74cc977187e29cc06684af133215e44e383e1112d3a5e4e388969d2b2bd44688a689d232eac25142b5943a2fcc33082b519762bd47484e93874219845d584a29d2323441904e8f8bce2bd45978ab30a9622dc3338a1b09de254c2708723187d02fe04880be9b9b105c6e64e8d9206383a6b8c25b04f61dfa4dcc86b18f517e63e085f9136d169e4398d710f8a26dc55d89b90b4d23e6071862685ab1f4416a88f89d170a640744e89926e12bc3338a1a9d0f1f4c38987c29d0b1c8c3f587c08b4f1f643e885a7153a27a44398a9117e62abc5858ce89d0711e420f4ad38dce36ec5698d5e9d031fac1d440e181b603841a64e7f816a0bf2238c3f308e139f60c882fc9cf7017444a4e798e1e12ca72dc06107e623ac1a64e41920e2d74581820193e2300a0fdc1fb04020c1a6e6c9150971363e38b87d3167d34c64b28d709a3f215c54d89e9152130ce2948b5d17392cfe3e18c250f911096715842490231e746738288825f215c408812f0a5233742308db8967323a46c645a18ee630cc2d048119022241c5ce4811825e3904408412f90ae04ba246c2391439068e5978b3e825f2e3c66e848d025e2aac54581a31726241448481c1018a208c49583d91b2618720d1c1a3167133b65688e5a9813018c2a24a2f84fa0612097c12f171d1976339865d145d2a3654d8857151507064fa8af70d0d04be66e848d18122e4c42b8905121228b434f89f515ee03140e08b3919da2a3424e848b06d204bc5c98a9b104624ac7328d9307b2397a097c3d9053604ba2f8c4490be12bde5c887eb15ed344e11181990d0d33b66c88b9a9813068c59c4a5f8bce1e0a246cb3903460da40e084911736337441189e91536302424689cd1721206e0388306891b347c4ee885708c612445cd8cdd091a2f4c4e4856514be20e440d4c0996c2359259ccb9d120e20465ce8b5d10212bb65ce8721164e34c2549cb8f1a4e3462546caed15d62a1252fcb9b120a24245978839167122ae77a880291471ea439d86d48daf1b543d2873b0f5117c63738dba83832e540e08b9b0d0627a4676459190462262284c823114506fe5c98291037d124e4d789ad0f81114642a88ab11410d06769872b0f5d07066c781c10a52297c29388571b7107060e08d8f0e421c8c732420d94ea2ddc28441c18382124c6c78369172a1fa41068903060611445c885e7171e0f7438d899913ba033448883410c5e0cb42c684a288a334a45c7420d8382124c6c78369172a1fa452f84511212241c4818e7906e62a4c42b848d1b7228b45ab8b4d041912362318b8f09070f745e941c18926297c73c8d8f09260da40e0890307e62e3c19e871a88cb364c07841c18926297c0e08e7888a3297c6048e76838337342498d8f06d2297c0e08e7708a21c8c26c84ec88a3297c6c781c1172a39dc42b8dcd09260da43f483731b722cd45ab8b4d151a2424516820d90ae164468986dd11ca13d42ef85f1095107066e684931b1e0da460481c10e46136427641c190ae124c6c78369181237341b98b3514be2e543f48a8d12062e4c4118c5309f21234241846308ca114454d8d1f171e2f4c4ee83ef07be27247358ba701ea364c2ef81c112e6083445486d69a3f118c68f4e79920a14e273bc4130d3d0f4e1e983ef078d373648384929b1f124c4838b9c8337066c0784d419b1e135a579cdf91c1a357c4c98d4089272bcc2498b9c95e7068c581872115e50f5624d83d498cf1c843ae4ae386262b8a51cca3918cd25ae61a80031a591e1e2ed8786889f2e4469b8dcc8843113c21046d9972a25ac2c586d8988b25dc62289749c1f2d843038e0e9ceb2db43ed46db8fd21c2c36d4539972a2e442c989510d2632ea0d1c1a30926124429c4e738356227a738c5e10c5d39be10b8c5092d3276c4b44b799072276c5bc4e6d8e761e9a249cb8f0926068c7208b951cd2118c66c4e69819a2336062895089ff13d4466858909fd047e062811e99ff2e6476f478d807a0702337c21f0cdd124e0d184931cd10a6e14d8cfe8db719dc3c686da86970d2c5ca4959930a2562735c4f5140e162c52d4c2398461e1a734c85515362d8454889f313ea3922728c6090d0d38f65928b350ad92e2e3a7811e831b06345c546d983be1b62719c2ff1186198c50e434b86960bfa6aac21d092934ce10f8494869716443f4834a9033182c3048bcf118620645f04b87819a181c6718b90951f1c2c4ce875092a713bc58184d888bf2e6c5928d54885310a422f494597361a0c7264879973634cc5c3482f8e161fa43e54279905e1dea0d6c1ad0641068e54d8cdd1c82215c545841313e627d443c8e691726390471e8a9b1ca2) (ReplayFast.packedGroup 6 0x3e46858367110a052448a80351a12305421e828d16b503d60dd806107e62294062874d06d2342c2378c470a2220ec172892701ea208c55484191a160da4204811d01f2198438784b301a21e8c2c8885f1cb504763f585e71552208c1d08799166a32d44ef89cf0aa903d611c84091552208c1b0815f0e1e129407c811d07421a5c2f48799166a2dbc6b884f501e908e625980d10f4615920ddc23903760b445cd8409093227140c980cb006a11bc17484db117a0a3c4ee83c507b10a3e41183a10cc22e443f585e717361024554897f12ba170c41d828f112d271611c81bb05a22e6c2048823138a2cd41b984db096634f41d049c597222aa441189db12fd249e070840915c62aa441182b301a21e8c2b248979a8a10d2174c1930196017401987a317222aa44118b3512fe277474642d197221fac2f380e1173610245718823056a1264391821b0566339459f87c1076e017401a87d90fa2180401987a305a21c8c5c88aa91046131c59a8d2b112d0b461688b0b163e2fcc174878285a32e444ed8b910fd6179c5cd84091552208c4bf8b2d124e25943308af90d2e1ad41688d450c26241421a49279552208c4588591113a0b3c35549059076170a0ddcb9101c22e6c2048ae31552208c20f81bb141e0acc38784b306e61c6c59a89dd12fd08e65c887eb0bce03845cd840915c62aa415a849906d224141b9871b166a277465a883b138a1c8c10d82b319ca2fe43f983b700ba00d40b78239111e10c44938696938b2e4426c88231d25249e57c8d44906b1bfc38383208f7f1f4c33586b68ba31744547474b854a1d2a372c6e50dbd1ede2248ad28cff3ed46c68a1303a10ad615a8b5d17390ad65b082b48a1f35ac17f42b586b60ad45c88c33114a2e3a15acb5d056a2e3a16ac4af1aea0c8215ac2b5082e1054619891508d20b5415a4469862e39ec25c42d590462aa420a8417122a10245cd8413062e30cc5418469169a2d5c41a850f06d212cc192805d111e00cc3d1896d113227244e2874d1a3a277433f81dd03be06f4342857b0f721ecc3db85e305fe1f2c33082d48a1f10245cd8a83106a29e42098aa91046260c20a8417122a0c5c619871b133227741f08947083212bc2878e3f09450ad615a8b8e8a1f2e6c2878c8b0bba0bfc45b8e28856b0ad41ad42bd87ba20dc41189db0bce1fac4e68af517360af438781690f7e2aca41bc32d019a32ec1e28c01106a277441d8b9b0e1e05a407c8837086233cc0e88b35156629a215ac2b51a52249a15acb8f056a0d6a3dfcb35181d14461b2888f03760acc73c42b5862e30cc55082b5114a1c6c1b989dd166a208c61987eb0bce32d441d87bf0a2e38fc2888e8e8f7f208c6198e990e461efc4a98af51436152a2ccc8b7144634842cc42b5856a2c246948b8e96130ad41b48b8f124f179c6198373166a0c5c1ee871b078627740668cb511963a0215aca7f06d230cc15a88a5171d0ad61b48c3306e6241415a8bab18ed0ad615a8e3f1d210ad659a85e718660da418b8b8f0e36277465a883b0fd62e6c28b84a917f229cc0b78369062e03845cd8c310bce1fac4118905093230cc54e871b13ba32d441d82b51d2210c44a98927065a198410d82b3122a1a5c1db80351506251c6a240bf8c4e02fc183457b8af6309421f4543955219844fc854290c72e743908c9a8a0b0edc17e805d0a5903960ff830681b7039406d4443826604e4183443d888610f45d340db81b610b21facb9d0e2e2c22153c86307e9048628282a7024128f6057824081c303845ce8907165203845ce8721160628f2288c511197530e641d8430977f0a942964bb58c122efa364c4a31afd0ede0c98e7c873f0d3442a88eb14750db60b786c906f10cae3e989ca850f0cac1978b6285070a1c141830686d710245c783111a160edc1cf84b30432057c38780f906d90386070836a971710245c78d0b076e0e7c43088990f4603445b184b3094a08640af487b843221ea4f1cad3167636ea3c9c60b0c122f3c06988730f25038629380e0886f13e40b18441086d1e06674869d8fc21f221b6cb8f094a2d8c3d1803f0d620c1c04880ec81c30c5c34e8b9101c202ec20b8b8b06d903860708b8e8eff1dfc61c878093732d844dc45fb8bf63eca023c7a3008d26c610d80809033240c71f8818904f024407845f982c60792070c69d17222294720837300c2209424c831707e6047c54e80e113860f742288825166a209c4e88903172203144bd8cb5130a17a408b811d055a129419a85f913622ed2413c903172203144d989a9104e25ec65a84af0bd20cd46fe48a5862e278a33fc983095e0c942878c8b0bba22dc33f86970cc20bfc4528be09307199c5288a20857b0af45f9869709de199c26d8321166a148215ec2bd0642199c63a469d8d3a2e3a382c7230f951a7634e835a8aab25d44c185550af2074435a870519d115564ba89810aaa12bc38f8e88981f1e6460f8c1909de20ec60785c3130a29a257cc1c715f21ad272dcc770fe5311e72d80f492bb13bc1d08c470cc212bc4ae89c712f2217c65d497f973610242f38cb512ee25fc2f387eb0e3a1c7c14784af0cce3a224bfc89712fd3a266b886971d123a5e20c8686912f179c4bb8cb50fd612a461f8a730c02181425786870af2271c147889702f224dc15a4e8d8e9a15924bfccb517f2)) (q (ReplayFast.packedGroup 6 0xb964818e0e84f70b945cd40558be607ac02a827a986f1f1461b87c0939327245444c4786c22f8e5f181e498772cbc2ef8cb498630f6468d486390c62e72615c0cd16a904b6317812d0c75309648a8b7b05f927164e28cae96e32e745af891910c7218c6308b70982b21445ce475d8e2e2c143ae466f811619ba1bec08b06f9303e4e88b25107224645224c01973a2c9c63342b185620ae446b42e585ca145a3c5c78b0e1622e25f9cf331016320440987dd084216a423e8be19f763eac6148c8f17bf1da47a44b8b89de13b43ab4b6f89de2c142704a839b761d2465749959b7a2e545c98da90e9236c204cc0990855142e5c787651996129208dc5b9023617a44ee8b29123225c203fca83048202c404685d6809701fc285804b060d26364c6899517512d6e59a8b2909ad2d1e40b8be089d7129420e84ea8d831b043ed847516631ce478842c5858a3312588c40d1b312c2e4e885c2961316043d48af596ee039256bcf4515b92ace38b8bde953f124464942dd82aa0b4c16e8156950701f405585d681bf037c60c4a79972a0c1c440808d14f51e363c6830694d30a446504a41972a2204183816314f528fe5c781f111021294515c093170908e618a8238942707c40b081ea810702740414a0d960a214457d4a0981162e124f7cb0512322f023a6cb95031612643a649e3971e0a4401e87188a2314445ce49df972a1264030874a939f208c2d2ca9b0b4927266318a86938b1f7c5ca8dbf1b8e278a4dfce011c362a524a2cb9b15962512374c6e903fe2e524bfc2990e461f0a4aec9dd13aa0f1a49ac6431b1516f60b8865c881b11243ef8dc71b76380c2de8dfb06e9102e206840b122924ce7dd847d106d047e1ec811e924f2a7454348bf8fd628fa45ec18d10ed22965a0884c912f216c44f48858ce239b2051cb91014637b20e2c1c5172521ce17e887701a1219e5c88d3916462e8a42fc6010f811e5e3cb8794908f3afc1a048378b762d1c2d48c33085120667a18de0902b104c70943e187c22e3a3d3c833117d1e8e2048c1e8c531c2c3e0420b801a120404784b081cb37446e9820b17261d245ca8ad701c9045e2f48629022d083e5ce8721041d1e6639087528ccb215c55e86648e9b07d402a85f28cff20e459846659072276c46a461b86b6337a2f1cb270bb61e222e2cb8f012e0a4465e45a790ce2f3a2c0cd27171e2e4469c8b230da9106e4df8c7086eb11243ef8dc71b761b4c2ec83751bf219c420d8d490f4d15563618e4f1f71151e5f88dee8a8729cc5044035862e00d2288c5010a6913ae1728434887b2e74581843c88d3215471c445197560bfa21ec8510c6d109e29388a48833128c40a4085810a0bf21d0c4f719c10e7e14c836a810b0acc615808486db1994547436b972201846ff811a86c30ab41b6434f8122211a1a6c7eb1c3d0ba64ea82e886672e74594873e856b3ed4506867e806b00d45ce8b03056a241c43142d1971e0a4472a42c1842e3832147c5b1100900d601a8b8e81c319844f78a1c806b00d40708b911a522744160828f165e38fc01a80e1172234a4481883919ea170c65a886d0bd22e446948061056a26dc1f9893502320ab42d342c1806a03845c88d29051e38fc304887310310a3e5cd80e117220a3c01a42bd85663302155c2ab084d0a3e2048d2900c2126429383dd07e6047c54e8e8302be0daa090c7eb0241057e172834f069903860708409139a2e6a070c0e1056a215c63d40e18a4e00d424c828f1cf60f7415a80e117362b8c159815f073e0af40c885e308de0ccc1d042bd81c22e6c57184191a52149c7418499155239ec1ee82b509de2c0c5858b1112a630ec3cc8d0b09662cd4237832d0e1e259407c82bd0bce1fac19680cd0c0a32ec1e2868713ba20dc6798ab315f21ed416842bd86c21a1c15e87d10581106620c8527019a11a4196870f197603e44f98e1288330e7c196870f01f2259470986870aea163c08443a18c021fac38f861b1bae17121cfc527122a11a21b0c5750b1e0422160c5e70fd622c467982c11ae22a7c174caf50a950b464a68546851f2aa441180351cf60f7429382b512120da4483890318a60f0c38d80cd19ca03244ee862d192e254c1b98b35051e39ec1ee852712060da41e180c90c5a03845718915065a2eac251428f973627a41d087150cc225942518d310b0228ac2cc85dd12e500d601a8b8e84f705841834035806a0ad45ce8b03120e218a01ac527006908e665f82fc837709ec611894c806b2aa401a89bd10460a9c15a89030376104c11c81bb082600d455489bd10460a9c2048b9b107232b455489bd10460a9c71f82ff13a233d211ccb9d1606150c31b87290aba17dc42741bb806a240c15a8239006a06ec4dc8b9a84732e7458188628377126401a8aa9137a208c0af8b9107e601841cf82e508a20ad45c5890310c230044de8aa9104622841538cb718ee0dcc59a8b6f09ea390c7248e971481057e4818e0e806b0ad401a8b9d1606241c4314035806a0fcc71d41218e3e1f0201ac035139a2e4208ec915078500d601a89f1023a0fcc71d411d9736102415a80e115c600d45c8893d05663a1419280f58c021a1a01ac2b5006a2c0c4838c02806b03845cd840915c62aa441182b5093203d45cd84091552208c24c8c3b024234142ca8217143a2fcc2758933092a) (ReplayFast.packedGroup 6 0x21dc38d4067839a019a76ecdc71b7539c65c88cbb1ce20bfa76cc7230f3e34e46938b689daf2a6c5638a8a9dab2dcc1ee811c9b3b38dc6e242ed842e38dc6ce42d985da0afc16c8ba885870c2c16145a78c12182c2d38d169da329746184ecf8fde1f2a766cb9d16ba1e62765c7eb0f953b164e8883112e1379e5638de69d8738647174ec18d0e249a4bbc5df12ed3af6769872b1bb53aee5c887f9075114ce5cd89e9157e14ca646cac719193ae63f087cc860b18b41824eb792ca34ea5cbc707172d1ba636986e89d6b1c843ab4eb389de025c1bb45a1916e16826cac8611b2935ee54d8d7a8c6b2e442ee8635046625ca134c16f04d22fe2751cea317293ac652283209d5f2d745ce4ead837a237a174cb910fd6179c174420196ba0802755c321133a177c3c44ea981f2053c3584ea78fd6179c5394ea5972a05a4751c49f06f13a8609d80e69cf3126c65b4da796ba34ea69acb9d0a0216aa170cda71739059e0b388ec858f0b1c1704c4985fe17dc73c4c2d8da21b2c6244a25812e13b465b4a21944a30b4510496f8cd61aea318c6311721259e4b789670c692cae59587f5157634d2732ce65173926364c68f3a991b32345ca4e9f8e422fe216ac18302fe065459782d494731d845cd44419e4a1ce47968f471e8610ee6478add083b11ec41f4283883a10ec2208bb0835b1a540d6427f97221fbc3038a3884bb0974136875084fb0a0c13f828304fa125a13fc49704fe0c1a5dfc8611a7524ce2248dde859f3eac40e8932836b235416788dc80af2e540c98057177d06166d58da9036a06e40c24e9d9722276c6aa4a618fd2298274dc2b3082a0dca4ebcb910c0e275c1144bc387b211fa47ac15d0bee23d22ffc99d095e17fc190497d8bbe26144be41ed972a07ac5e181ec9d331fac195c70b06553a5e5c885e713aa1fac3038634972f1bfc5cb80e49d272d8437a4e919722164c4ed87f90bce10fa2d0c5a11735345e17f88311a2d3a3e34388b09d1b19f43f4899d0f0939964f88e649d132e6c55e882c9d0b20ac65a4e838636000c4e94e8182c60c1a0dfcb93031606fa73ec4af1056240c5854e6d9cda2e7273dc95509e939e63768b469cef2b1c730443d973a241c21e4e6d90a2399658286369cc725545034e618d0e359204ec3d91455021e043809d0961397e1aa8b9c989b0c7c477448d89f23132126c24d0919395e04c83069cab0cb465d4e4f863e126a24bc487092e2e9a724c3ef079e2ff2721c417096529664748a589c8326f42c8458586b6149c5b745718ae216140844be1806a0c145c94a559e323ccc4058c8110262f8452a4e39818a2d8a71ac4f5116e19ec5244e2995ba387e72b8f449c37149c707c317191537fe1568c369bfb2d7c68f4dfb90d239826f6cb9d1cc613726eec7e90f95322e1ad811e8a272e542c98acb0a25155e14c855697cf0a9403081ee94572e3c2528a2b060d2d465ca849116a10c5610e821f06292bc60c58af0932b11244ca4b6996d201a45c94b33830606045918e671721243617f858d121910162028dd1018e2e946d58da917ce374a283cb9b1666141a442cc8b171d07064f981c080ab01545ca46298fd618a21bac88506e914162828b9499bf24247214c2587e6277441c854481ef102466f404b81ee012a5cfcc25171d10365cf840c874305c41d04873876e21ca588cb9f1621342672f8b8e891f24642474c73819a31ca3cbc9d11a110bc61788796977f2efc5ca47a38f462e6a105c21b0415284e5098b948f4f27b43d34b4793da2d1a0ddc25b03751d2e3a58b9488d3240c2344d559d022e421f3c4091ced0c161828e8285370f9c14d4d339caa2e3a62ccd33173915b62b68b9c984739945ce4a0f9aaa2e72337cddd173916ae5ce85ab09ad18de5ce875718b218da2dbc5b717390d8e1b1866e81070304041478598461e1208bc2ad022d15ee2bd8b9090230c6450747a18f42204210ac2151c692b8e2078ae29bab30cc6ea48f1921223c24e9c9d31e712a0e54189c495a72b4c6574de18a4e0c346db45ed82e605e45ce8b250bd936c600e801901c92bde011801f01c92abe57b82fe91fb2abc47e40d9817a03642154d7f808603a219cc8eb067135d655e8d649ae313bc582809717b9347e55e8d1e95cb1c8c2778ae509b11aa659a86a89adb0fe47a18f450e723c443dd4c9f93d6327a3ccc79917392b665978ad89ab70cd418d49959ab626522ccca9d0b3135ae5ce82b3127935662768217012e0ddc1bd80ad01c602fa6a4cfb71fda35b269ec87719b534c618b8c309a572094690c09706ee342e4f88b8a9a1327744ed859717f93416412837699e7359c3b2427184e207c40c24cdf8a4e140473749d39e762db44e945258a4a0fc41e546e99a4e2e3c69b8b910bb22da46e88dd30dfe1ba46f74cc78bd225ca345cb910b1a18143454cc583162e4a660c717160a1d5a65fc0710c9d32f608180f2996f0b241bb4cad81f2334a650c7970bdd1976490891f0cba153a28fcb9503160bf44398057036617020d8c1b5036203a21a1c51f0685326e03181e8809704940818107020a03fc0254c93998e0dea645c3d9011619cc5c2837b00ee2dfa421c125108531c65638d5898cf332466584308ce70f6404583768cb319cc32c4bbd858e3312278c4f1071a2ef2631c5df12e5314e276835b06ed))) (q (q (ReplayFast.packedGroup 6 0x167e2cf8b908e87216c18b8b788de72e4c55485750d6116ae59a8b250b551bbe66e84911b710fd65ce890707e91b761b4890709b11b466c88b9a8d4f2f8c1bc4693973a140461982170ad918962048a868c47102469a42cf98520b3a30fc3e51449184604b85ef824e176601e80f2817b164c05e45c79652297a2d0c3dd060634722b9cb951b7a1d2476e44eb937e3712262c5a1173511c626e8c0d0a69111627784ed15d910de4ca8734878315cc44d439d88262cd426285b6873706540c086ef03f22e5219fcd5b13a50bb641c8acb18b90b064c68f3884f320e4603425f882221ea0f3c1f102a2373a0a9c3d9023904fe3fe87ff17fe3b7a09eca5d1915037e5d98b9080b336ac02c8b911a6e0d5c65782ed171e037c6fc82171c0238dc7068e151b3238ac56a8bf11bde349c5b440df81be016469b8357195e0bb46ef8b9112a22b1c30086051459037e02c8d3706ae32bc1768ddf1b560b0429380591a6e0d5c65782791726079c1768ddf171e293c6d5833f1722179c3f787231a9e3534323813d004600146f7899d0cee1b6c3c48bef04be2cbc06f87a2827b2cdc5c883071b660e6c19a8d4f1a9a04f45c88647027e31c43f7839d0e461264408841f056612cc000871b0e1a27741f88cbb1aaa18ac36886cb02a60b9c21b439b8b262b1c4ed8eea867f349c5b442c19b7a1b4c693844e84f3016469b8357195e0bb46ef8b910e461e7a0f3c0591a6e0d5c65782ed171e36ac00d801d1466349c5b441d79c5e3864160415397362cbc13c8eaa80b3016469c8357195e054c6d580591a720d5c65782ed17262b0454985d882a72e3c69c82ed1646079a03dc3f3018a360202cc449195e0bb46ef805917361c8c10b892c80d32b2c5e44059971e01645c98069031e01ea034cb2302a601646d58b930e46349c2248caf05da377c0348ac70fd234e43cf80c500f6062401681d6844b1124369407b9a4e112465782ed1bbe1fa4112805917261c8c5918dab00d234e40a9807b149e0acc000839b0a52382c5a184a70c02187c19f439b8002215c39184b3158e085c14e86010c3e18943028cf10d4e236219fc2170e6633c214ecd69105e0dcc3998b350bce3192112cb93089232bc1768ddf018a38dc6cc81531bf2085c1488e011c1a38547158e21044a2e347718857156d075e66c869310d20a720cdc35b1da1054e02c81531c6e36645278449195e0bb41ad8b93171e0cfc6d58d2716462da469c84491bbe085c3f480c5043601ec52e83f30e46346c38d83df0a5213042918b430c46066c66e849f0d2627cc3a1419b9b56349c5c78b2316d234e42248ddf0fd201ec5c98723033606240eb82fd00020b9c3f9842b158e215c4ff419b8892377c6d586e7195e2e4c5c782911c1a36f44f386d30bb2365c5798dd109d608b40cd433f9a0e109a0a9cdab171e2c8c2248caf05da3b646ef40598892016205ec9db0c75016665782ed0736016469c8b8f1646079a02cccaf05da377c6d5839b1b7a1b4c2ec8b93154636c477187e91dae293c39180590e463a4a02cc5ef00b2216c05e885b0fd237446e986f30e460c9418c8593191a36e45168b4d16ae18042f089db11b22b9c47b863b11c61a9c2a6883b0466367c254833f02a502f61598001017a0c4c3088c8d197636e45a68b5713b6164c3f48dd11ba61bcc46c88f711c61a9c2a685db1b3e12a431d815304660cfa02cc5ef154636c477187e9073a1c8c2e382b3078214a45a186930c4618043128179171e016433688690db90f061ad83250e9e11c41e0433f888a2c7c19f429d8e4614a45a18693150a189414e8ae68dbb0a7446a45c78fd200043498b8f018a171a349c7230a5239145a145ef98e2149c2e380c5171d171e5c78cd88783164c4ed8545105620c46a3869319760bfc2e38b8f06be2802178c8e711ca0bc42f78794873b003c00b82b287370e6c1ce831906260aca1ceccaf05da377c6d58b93158217645c78d271a32293c76b821707361fa41e08c3316ba2d345ab8b890b26216c70682190bce276c55b86dd1dd630d4259839d1c5600a46848a96971338dc6cc43c18736216c76b88fb1b710e6e6d58caf05da2e4c56085d9171e349c68c87231d263b5c65782ed1bbe085c6d58b93158217645c78d271a3223bc15983c1002e1c8c7468a4f1dae32bc1768ddf042e36ac5c98ac10bb22e3c6938d1911de0acc1e0885706ca3bb41b280010fd21c8c1cd85e717122d745a68b570db92e262f387e9171219f45fc851919413bb638d85290a4e36e2746cd891d1a0a647054e8d90ae2e3c47782b306ca03142c9801700021c8c1e48d8913ba041c294854514b203ac5c4882b007a3a347714ca1966a0dca1e0ced717262e3c47782b3078232bc1768ddf17262e3c6d58ac10bb2349c68c87e90e46181c5a18c8a878303141b283f310ae0f04213852915362a22638c31d063e0aca36ec8570e462fb41b98b0f095229cc3be86cb0dba296c63888e51941360652e88111b013bae415885711a93b9e42b8e6a940f215c503411980c20fcc08c4ed7958e0e6417684491bbd09a659a8268949f293c1cc82ed0892377a5e3cb9502da2f1a527cee71736102420988571dad207e40f8a4f14413b9e773840912893b9e42b8df080d701ac2dc4ee5902e2882771cdf9042e380471b8e0d1c2a36646d08e2a839b) (ReplayFast.packedGroup 6 0x38dc11e800b0fce0dfc6e28d630e5a2de40df8c33181a2e74170816b168e08f469380f5037e30cc1708b2b173630345ce816b168e208c58b88f107360f745ce804105a223dc5b1823f020e310c1e2841116e50e6e5c98c5717561a1a07acd3707361c2c4118b170fa6315c5d580f51d950e6e5c98dab044a11246d78dd11ba62bdc1cd8dee96f32e4469c8b231a4e219c579c4491b5e36ac3a48af31b5113ae3f284ea96d31cd43ef87e71ac6373a595cb2b172605ac5aa4b4787ba025c1f5832318a52cae59582e102d630345ce8b690c0a180455e8aa110ae17ac5a38a8a96d30b846068b9d172236446f04b47861a336a595c7d305c230345ce870b157a215c7658b9111b23782211cd9708452c4e77b8d6095a73bdc6b748039dee200a568cef51add04fe5cc813e954f2e647704a9595a204fa541cad11dc128267168d98880b1014702400b880a002a063c0c71c091f7e0638e068e6b031c005472f96d21cba373cb690e6911265b48e0286af112437342f988921f7a179c3570dcd0bbe17982ef05f2153442a8a3a8fff005450441cf93ba1ffa033c1cf00cd21b64368d16921b3a6c5ce440d997624321bac40d06e916f639285bc93f7215466f415b8322056a4e2cc9f1739245e48b8ec4823304645c8493399822e72492cb031d65210e4218b8e91eb2c4c55347a7832a39f23cac9e91ae91d8e0b888f487431c941d0420f841e2e722b5c85b0ad5174e0678cf08873174c5c8411180c60ab408884388da71e545ca447188e22e720b3c21302cd155e5ab8b2a894f03342ab444f90a61e9a170cb61037d08f611e84490fd61c2c0df8c33181a2e743ef89c5195e2b4c5d58573124a36a43008d51158e28b211ecd3906ae1f7c5418d271ab505ae71b80cd018a2e4469b83570fbe031c25380c51a6e0d5c5c880cd037e30cc6068b9d02d6271465787ef0fa62eac7678d430e46214c5bc8b9b122234d20b5c0c51a6e0d5c3ef80c70192032c71b81bf186630345ce89fb1c0e0dfc39d8dc503ae363c22780c51a6e0d5c0658b9d12220b84621816b047a39a43b18b951b7e377c0c38e44889f2e6c5ce844f1279129e7068d470e161fac1bf8dc5152a2494657444f8c5a3642114c229035908ee4ea86ed136d06fe6938b4719061c2c0df87d3167d06fe385844f1266129c36987eb037e08ec61b80cd05a11b4e70e870d153618043694c8397261f4c3858b3e968f38dc22487df018e2e4469c8d5b16462a0c4fd837f0e1637146c78d3f16d2212c6d546d392ca320a227cd2708921f7c0638b951b7a371c54189fb1c6e0dfc3858dc51096363c6d586d3089e2e54385884b1726171242ec85d122e2d1a5b2c85516c91ba66df84051a6e0d5c37489c51bed30064f58c009a7f36fc5ca8b911a722c8c69f4db39c6e36fc2028e0d1a8e11241bf89c51b6530367158e1f1b7e2e5471c89c51c5e30345c88d391646349c69f4e459b521ba2527c359149d38e61ab8c0d1a7138be70f8dbf080a27ec6c784571c6e3712715ce1f12651ba622486e8926736fc202839913f638dc1bf8dc51266363a70fc7171c3e1f4c3f485409c3f387c5ae80cd0fd230da70fcb9316a913ae3f384ea9c3320c47384df79b1e27ec6e7cdc506fd13ae275837e9b672a546e24d9f958e1a7a646cc8d1729365e1ab87de9b1f381c701872c9b032d744f886f09aa30c3423c8a7f1aa235a62048af09ac7383439d8ec2982f179c5978c1693f7002c70387e6841f2d744fd820e947337e412f8a38952b381c70c8a949ab72e4469c8b23084532962c38ca49a9f0eac1e24d4d880a37e40058e050fcd351e706800b0fe21f9c39d8df91c09331601a8cc49a330a6459f48a3861e3462289cb950fde144a338c671114534767698edb177134661ec8309008212222b5ccdd08c615aa683c5e9166a3112678c35d0c911ae635c8b92996f2e3c1f48764995b0c5c68e40a397220fcc051420b8026082a623cb95055a05bc6234cab860637da650c3dd061a0f12505cbc7141531765ae8c5c98e3025c2768bdc98bb27ac55e885715362a425eec21917b929a618684b881472e4403080a28bb329a41488151060e12942ec4615816618525e6c89d113620945e64c3d8f7a32aa1a5cb9515960d2a613ccad1725304e248876680d301a45ca4c0d96ba363a5f1cb95093e05b44ff82a500c22f8a0adc14d02b6105c3b146e582fe05ec3f486830dc9301e02180410d61188e3118b9c97f31f2461387ca97933c443de8e1e94132e3c48a8a0894c71c2c3e78eb8854327b442682a114c52f1e75688d49767215473548bb8e161fac45d4b899c722e3a579cac117292bb661e8b9a95cf119c18f831d0a562d746b54ad5972a32e40c58a7a956f248c5ce4aa389da2a5e293840909c51eae6da8d6317fe1eaa542c7a914c336c43838da094bf187c1594a4f87ca32da4ffcb9500c2127c5e3442f8ff219f421749e797360b9c28b4995973a2484431498d82ee05740ba8bcf14c124b65c889d51d7523de5c7808905a123664f486a08afb3e8c798880b1e923204647857d18522b744f28f43158a0c6a258c0cf182612c23aecb250eb921ee50c889c90d32aa44fe47ff8bce25ca1ebc85b062e13d44f04343960a37b2149c4f305260f5c1a147fd861a149c23747958316008c00f801b092229023a7c2910ca1)) (q (ReplayFast.packedGroup 6 0x3d63858a9b00c62d74594848f160a27c45b38ab3124624841ec8dd919b20f1c2b589dd0b5a33c46b2845908da231c07a891f1242248c2f385890b1e152417f865d0bea0cb46438d3d104a0df207acb910556098c07a8d2a84c70f4c204829b1abe138c27c8cb904c5357e2728d0104c72b542e0816904c60dc469e47fd83161ff21b6c31f111d06560be819506d92a8e5c98da90dfe2a8a6abc62d10ee223a069c0d31b051d765ce89eb0a9e1d726a9c3170b693546031816f0d9607a25ddcb9b157a355a588cbbb04ed2b763d58f189203371c37446a9965e24022c2c35b0b0a1aa448048379f422e6c30c8f251b2e1cd43ef87e70ac220042d888051902204c224872d1b8a345472c8f311e8e323c6148fab1f7620dc3618fb71f4e3e5456e8f431e5a3c646da8edb1d8e2c444a28dbe9a8f2d747324d4380c605bc36585d69a7f337424c88de8d8b018c36281f90be534ce0be81811251096e5cd8839157a1dcc12d83fa89f7340465c84fb09b9345e4128aee8b3327a42cc4cc19166234c66049ef8e2e2d7c4f7441f862e107a682cb5d0f2933c642b8da687ab3c4472c4015802e00545b983d499c336d45694a21944213bc6824cdf922a38c2667ca9b0d0e2a1a324ce3718aa13b43248852993f22cc4698c9e99570fcc65548918612224233fc5e90cfd33067748cc08dfb1bf418d448f960a123a155c4fd07ee0aaa589ccff162529be7638a6e8d93163c3644ccb9b5e2eea37ec6fd058133165cd8a451c2133067698dda94df2a9c5374caf904a314a52acf1114a912b65be84ac993f3ba47698cec92672e744f58932969731747f748539b822e723afc7d50ebd08a642982288eab27643aa49ff972a33144ff4b139cb22d2c589427784ee340a167cf31100e3d1c6408c8f059d320e6fc877c98af13f427c8ba697671ef45d98f4907f21134167441d9e923d0c20e445d98ae2e3a20ec45d07f2107262bca6b07b23a2a413cb8f024a209a577c09715dd03c65c785a301e232dc0218590987b358c6fc89be95073b1c5414c17973a0acc6114c0d99c20bfa605c09b196d016e02d88768b9b25ec2e68b8f13ba27445c88d0e97e70f643cb85c3140a237449d8e7287a32e4c3e983d097d303341e143c587c20f1256cc9db15b105de0bb8179168208a2371cec90dc52f0e0d5889c97330c341ee8b98976730f45e4442d973610b4605843089cf13e42738a969733149c08e4a3d8fd6333a427c03510222e4a059c0b314790d0e277834282bf127c03083f302bd08a640b884e81bf2e442c9822901bd2de6186848296d338dc6e24b2b9f66299c7da47fd88f21ff2583cb9d0a9e218a562c8ab1486200a55fc0c9175915ce1ab85731b552a8e72e8dac853b36f414e4a6f9cb22c4c521cbff1db50f6e5ca87ef07b50b763c183610efd00fe183803f007a0b7251ccb8f07b21872460c8c1116a228241fc85b14dd1ab639182ad0f810f0627a83c10d590d5e1ab8dbb1abe2fa411247618bce0dfa11bc237047e03a2223cf911e62202c6408fa31e5a2f7c5f98c8f1f663ed4562883f088e1d82353c6a71729282e6648ccb0859263e2778b0509b9246e385884a914b274450547bf812e2f0a3becbbb1a06282413b82d48ec32b747418f428dd336ec59d816a8d7336b459d86e683ff220418381ff0d71199e5548a4285030a045d445f197c62e4a136c66704da1ad2212c481073510663df8b928823263c190439b8a02085c551437f93b632d2179c823137a228213cc91b04f10b864e88bb285ab38346d642d18fd21df211ece150849070e45282fe837f21ac583405f80be37aa022c1bf16c201120b5c2f31b76357c5f48e5c808b011471b8c0d173a34a45c88d371b2e1cd411e87e706fe37146b181c31b7e36f416a82d10e161ccc0b582e085ab070c5f48dbf047a38dc6068b9d008a34a469b8d970e6a1f9c1bf8dc50e5a358c0df8c3317220f745c98da90fa60bcc1e88dbb105e03340b58b471a4e26645cd836908920b5473342e1982e2e6a0e1cc0d173a01146948d371b2e371c0e182e11b76357c560839a85c3070c11e8e37181a2e740228d291a6e365c39a87e706fe371439682e1181a2e740228d291c6e34dc6cb81c3047a1cd43f3837f1b8a1cb43e982d11b5239746d787490dd10b865c98dab05c10e6e6d48e5c85c32b0472e8dae85a338dc11e8c0d173a01146948b911a6e365c3f5870b0e6a1f9c1bf8dc51ac606fc619830310221f2c639816b0c0a18045a384b917360cb420c41c3847a38dc6068b9d008a34a469b8d970e6a1f9c1bf8dc50e5a06fc6198b91172a0a7438581c30fa63b3c0668e3083872e4c6d58e5d1b5e37446e981c31a4e112214ecd971b8e357c2b98dab1cb908f66068b9d008a34a469b8d970fbe0b446de8dbf181a2e740228d291a6e365c06387df037e30cc1818b91047a204414e8c0d173a01146948d371b2e1f7c6df823d02d62e6c6938dbd1b7e2e746948d371b2e1f7c5c88ac115362afc4f48dbb1aa6207c7338422853b28e43b084b909661c2c5cd80cd12220a72168cdc71b76357c72e8da91b562b042b9423d972636a43a485f082d730340df869281eb2e4c5d78c570aea1a1a022c23d008a0be43ef4045847a2cac5cd83dd02d638dc6068b9d01ea36fc17c8ac716d20f9c6218237047e34cc0228bae81eb) (ReplayFast.packedGroup 6 0x364402d423b845a1fac02d8a9b02ee27a407a8723171e181c11d8317103e322c4ea8b2f084e37ca11dcb6104c608b402d860713d221843f58a9b162a365443a88fd1576179c11d89bb0f15098e4e088f4845b08b45c88177171e383a116cd9100b505de07a821700b62af44f480f50e462e3c0318b15045a364442b818b02ee2e442c4858f18361fac45d84c509fe22dc20486690b0a287a0bbc8571b220f641ad8abd13d238ec5e989dd08c620e459789e1178e05dc71a422d80b62d843ca41f78fbe075c6ce405b86da2e6c07a8723171e1fac2f3805b1bb206f45ae835b068207da02dc0f500b62e3c66c88fb00b608b45c78cd9173633c413143e59f663ed42fd8b6b14ce18fa1b6cb8f00b62e441ec835b17a603d447d822d171e016c5c883d906b62f4c5cd8cf104c72e3c1ec835b15de312c05b8c16845b03d410b8b171536208c11682630cc627d450e422d9536215c2b5805b173603d45c78063172203141f2836d06b60f4c24882ab171e0314116822711f624340788d6909f204a431543e5971e016c1f28b91018a2a6c42b88230ad62e6c1ad841d07b238ec4ee861d03ee010c6c98b35113a24ac2fe88a912f510765c7805b1722031407a83e51d7e2a6c42b8823118a349c17c8d5b1a721ba439d87df03ae367439a8e0d0fe21fec54a8fc31e4a1cac2b58fef0e723d3c7d185b1100a08b410c821b044e2e3403d8d8d1da6345472c8f311e8e323c23d89e51f2230a21f2c3e50b1e098c47886870cc62c5c70943e5971e0f7402080f5172234221a0c733095107de1b98c4b081e305a0f8cea71cc5067e3c7878680b7016c5b086070c51017e5e787c080b72e441f2886115362d845cd80f50e462e3c03186ef00b603340cf86090d0e333c73b8e6103161024463835b07b226bc4d28bdb0b3a2f3c021832d19f2311c6a88bf9147e0a6402f405b96c2387407a8b6112fe1ab44308b9b0dde2e442518723171e018c353816302d20d6c1ec8dd919fa28ac0fb818b0812170402f81b303e2016c57841f781ea1c8c5cd8b9109462e3c5b0897f1bb233f435683e510c21bbc03186a702c6123c7f789d302da383469382f91ab634e43748ac11b7e219c6d78f110e6a1f7c3f38ebf0e76075c3fd8d9d152a16c45918a9b1f8637a435188d3193e27cc4038e3708b231546d58ec70dae33041a08f190f7a3ccc20e8f250f75017e5c783d900be21cc43b8bbc83e32e3c5c2812b02522e6c0fb81f1036628fc285829b0b550f9607a83e50e463a4a1f2c50313ea27cc5e78413171e0f940208b61173603d403185cd08f22bc470e84ac8b9b140c4fa89f3179e104c5c8886b171e0f940208b61173603d40318de700760d6c06286ef0d5a25fc353884502c605a425288a3058a12222d5cc571992183a281cb611736096c54d86a2895b1ab44bf805f0959128e2518861153639040cb8823137a22845b088b3115e140c4fa89f3179e034a281cb611af5128e5c783dd16c203d439185030b121fac3d382630cae37642518e0888372d843ea8a990835140e07a8b8f172201041ee8d08898b21e44ce87eb0e1622ec45c84c50bc22b82251c6410bfd072e3098b0a8393072c0e4445b9b5e11245d18dab109636fa213ca3d17210fee54e892287832bdc6f743618ce62dca0f7c491031607ba12dc491046710243fe411d826a3a5a07ac0f5173604746c841bd8e1631ca0d5ca4d149618fa08ec11d01ea2e3c5cd8b2f1072208c1ad83d90f2e08cc0be81bd035616245c8837d06c237845e9885b17e624ac44f423384662e6c54d825a86c321544f0425b87b20d6c3cb82a1165e20e44118b1719ae28dc33184af0d922e446f08bd30b9a30ec42d892b0782128a119cb9b10462c5c4de890312b2361a0bbc70b0bbe1e3c16e411d81ea2e3c559811d06b605dc5cd8c5d127905de20a841708b6054a08ec17715662e3c1ec835b01ea2e6c1198415082e119c08e423397261b3449e417780c62e3c1b6817715660d6c07a8b9b1072109c0bb818b0d8a018c55980f50b2616245c783d906b608cc20a841708ce0472119c18b0be607d40f889d31582349c17c8dbf1b8e36ec5c783d906b61e5c5cd88391c6e3d3c3958f110b561ff475f885713d22af412d83fb0aae3a243b98e6702de0d841908a4d0d4e177415289731a6e18d411980cd1696266476989e11f22140c41b854d1b562d34458442797220314687836316ce34f455e85ab0e961b2c3bd41778e162acc5c783d906b603d45cd88390f2e2cbc5828b91018a109c6878bd307a60fdc42d81770cba337469f8e4d178e238c33d832112aa177c15689731a86265c6808c208cbb0d6c5598b8f160a2e4407a83d917a60c7c68783f7018a0f4c5cd8b2f16ce34143a0417786b62acc5c78b05172203d41ec8bd30f2e2e6c5c987d30cd638fc379817708ce0d6c5cd84d909de27a432e417782ee28425b3cb8f018a0f6420b862d0ffe03fc1b84a119422160a3a0c18b06b62e6c26c8d011aa21d02582c0f51736162445d88b717752ace5b08ab284f32cbc2f28278956703d43ca8b9a92df13b46104943908e1712491c7d312dd23160de8bc28cbb0f645c98aa90cd6287404b8cae8ad72d744f88b6688db2f3c234445997ea3a1a132cb17104609944de89031286256446240f5971e03d4611437d862e047a131cdfb0d91))))) (q (q (q (q (ReplayFast.packedGroup 6 0x235461289d11c75065642b81af173606544118a9b037e38ec33941bf818a26f46c98a38832b0f641ad8797081203140d78b1703461c2c5c987d30cd6208c55486f3032a2e4c33587d310460f641ad8797162e240c4de8bb512b206fa0cac35f1bc20c7c18e84cd043a060c29884ed056635ac0ca8b0f0dba172c50641bf8de62e4c5548cef0d0e31d433341af835e06f45c8869d13aa087413d41bd862e0f646568c8b16e106be1ec81a3037a06bc1ad805b037d0fe642d885517a506fe41c8797157a15120dec1a3037e2e440de81bf17222e6c1ec823310ae0fe430380cd19b6087418f831d182e2e443858b29117e191a1fcc21d1d3906f60de858f0c0a3a72119cb910fd6068c3858b930fa61f220dfc1b3037e2e6c71d86730466068c3858b930fa61f22119c1b304661fa43d882ad07f206fc71d8b9b17262aa433586b100860d6c06283d9012e03bc08180ff16fa34f44d8435f97a633641af8862846708cc1fcc1bf036638ec5cd86728497038c520423383462e4c3e98c6e837f08745cd849116e20aac204835b018a0f640d1870b0b3e2c741f784d3053606fc2cf8b711736134c6b4840903160d6c062849107b21c2c15687e90d5e1acc119860b0c1217ec515832d19f22ef4295851e84671fac69c8d9709a62b043f48dbf1b8e36ec3ef8d631736062c24882ad0d661abc4e98233189a0f6479280c516463c440d18e0d0e563b4c39d87e91b7e002c3f88ebf0ff620042d888050fd634e4385848f1fde3e445b8835b1f462e6c71b8dc50b3a3cc47a3844d0ba236ac26286491d8e3af478c8f2d1e860fe46378299108617fc6e187bb049506fe61b860b0c1217ec0df8cf90f921b4c0b787d715aa123451545d18fa635ca269c1a30e162e4c3e987c917261f4c54e866b03a21bcc42a826313a2068c38587ed0fc2174430489af0bf63a3c32b8cf91562134c29845d197261f4c3858d728b3f0c7c18e8b9b0e16123c60b452b82de167a269c76f0eda158c6224233973603145b8849104662e4c2048a9d0fa619ac358870b091e017a0d1c4d317222d84295869d07b21974597870b09a62e4475381a30bce22ec5b0852b1072276c268821d1d3a03343028cb10eba191c2e846cf909e0c5c5f084151b991b264e68b908d8b0f641ad8cd9079603341d546a9965e1aa473d44d383662d8429583d9195a031432e835b19b2016c3cb84d28d3b06cc1ec87eb062e0d6c66c83cb019a08741d5465d96ba1974295821d1d3a03345cd8b61173a336c18f831d182d07760ee869c8bab2e442f389db12be1754298869d838e25b2323cb911d3a180406689db0bce15ec3f5870b12be175429888dd038e191c4188d8b170a0cb40458d3c8cbb1a740d9457d9e223c6432e8f2d02f615f234ec0c516c214ac5738cd88ce70f641ad80c504be34f43ff80ff13611976798880b19023c447d18f1914aa2f7c7968d5d191e2db46e445d197262aa433587d300b6074429841838306174202fc05f127918d67638ebd1e3101ee3e98bf500f5185e30387eb0f8110ee69382f91b8e36ec3ef8d63044a36bc0518f111c1a385439d8d390f4a385c1168ed300161fc422b88010b62107421d85ff9a4e1b5c4a145fb8dda268c17f45e1963e1e422e6cc67094910ee78c8bc91e662f7c405843a8a6f2e4c385841e837f27443868bc50a6e06fa2d5cf191e4a111a2cfc08b18cd0b3e5108a2284f72e443038d54847b3c9416740a39c1a1cec11e40679736127c5c883f304f6279c0b680a317c6019c5d08be682631a6c0988d5c87cb378c65d43af96560ebc1f2459d9d7e3b4c3958cec8b0f349c42385570f51161669388668aaf2e445918d3910ce1ae2285cec71d79140e5e28e7689ff23ac47480751a89098e5a78262853711dc14d44c582d6349c22440f58dfe1c1c07a44ad93e6185a251cad114862b4a0b9c17102e637d204ec021003e00645c780c501390d461a8807482bf057c520448193d21bc2167c13f045a16c41674463958e36e222cccbb1d95107e3e98b611ae62fd472886f0802b005460b4237971e031402083dd173a342447b82371106136a116ced319fe08b220ec357044a36bc62a8b9102ee34721bec8251b250db67648edb17710d0639587ac862b1f3c34e43059c461e7471042e780b606ca11dc0cd147108b63958e58843f30045ce421d80b606ca0decb9d0e2e265473641b3973a1c5c6a341af973a2c9c49941779d8e171475f40f599ce0392049c2190902297a03dc86116c235cc3048cce80b7016c07a8b8f17261f4c0de8baf00bf089c3df405b81ea2e3c031805b13d205dc1168bef043e0874173818b062a126403d817705ce126411680f5062a062c10e821f00b627a43918b8f00c62d8440884b31aae2224182886b16de107c0008aab00be17cc0d981af04ca0f6416388810662330c4948825118901ee03d88110966355c5c888890e362dbc20f8557000227741f683f1155611dc11d80930002208c478858f1c65024e71883d9058e033404985f30b0e10042c68d7d185a24fc17f8b4d1496293431f859e812732e4680888101260e341bd42e79b22016a11dc9e9093e220c57182e719f62dbc4128a530e29017e367840100bd08b60bb805b13d203d43918b8f153608b43f5823b06820c5c40f8b2f1be638c41ad837d019a1c6c4ee84268683) (ReplayFast.packedGroup 6 0x27d44f98df500663f0c02f8ac11e9e016c4f88fef00ba1cac42b84631b7e38dc5c88b231a720be46e38dbb0fbe358c6e28f111da6011440085b10e16349c22d8c5502ee3b6c79281b680bb0f640d9835b167a0f1c4ee805b14fa29c40df8b57169a01746df81af07a627740d783f700b627c420981b306b62e6c003866e80bb016c4f88413173619bc02e87eb037e0f640d9835b167a0f1c4ee805b14fa29c452c89f513e632ec005870b0e762d5c5a689f11fde104c7d18e0d03e21fc45ad8f9100ea179c3f5872b0e760f6401981b306b60f1c4ee8f4f1e22017c5608fc3043a0be42a28a5b0c76258447383af1e4a3cec0d140078fd21c2c5cd86db1cd61e3c2ef89550f0a12a458f8b0f02de1b2c27484e50a8a296c41d854d0c1e10ac003810c80eb179c3f58cbb0e160f640d9835b078e277422c821d025a197a02ec05b13e2104c5cd866f1a72365c02f8ac11b8e36ec3ef8d6300161f9c59e8b911e4a06fc01981b306b6280402d8a7d14e227c47888fc31a4e08744338b6914b636bc22b88eb11d201d419f8e3700b9016e02d81bf00662a6c35141bf83660d6c1ec8b3d00f626620ddcf11152a16c47698ec71db606de788822d088e3c643958db480b700cc0d9805b0a522a6c42b8a86835f2e442f387eb0e1a1a2c6a585931c31016e02d803303662e6c280835b19e215fa02dc05b00662a34563839919e23e4404540d9973605b428082a506c62f4c35380d9005622244418cf10979022e01981b31fde36ac5d287df1ac61cd43f3872b1da63d3c7888fc31e4a022c0d9807b168d022e75f87fb100216c404580591b3a3b1c1168ebd0af9022e5cd8c2280f7031406682e71d39016e01986f11b022e6c34980331b3e36fc005869f19ba215c35286f116ae2d346c08fef153a19ac3e98f4f03660d6c1ec805f1f86383439d870b18e61fc41e38a0113ba3e4402d85790d76076c0db8701058206f40d781f90af20d6c5cd834309de36fc395835b1e223e8c5cd8ac100f63c940dd808b05f2068a0d7ca1d104a2bba02dca9d0cd606cc1ad83d9037e3e441ec803303660d6c3e9870b18e60f1c4ee88570d4a367c3788b57169a2a7458681af006606cc1ad8b9b06861f4c3858c731c1a36fc005873b0fe2215c3958d811fde2a743358f4f1e223e8c02f8ac11f863c945a3805b008628e202dc6bb00b6022c17c81a2835f2e443f585e71756087421f863f035d06fe68b8a1c837b2e442f3857a83770c8c1b041af8a62195c0dd8ee51ce1068e75f8ed31b8e36ec3ef81f703ae115c2ce8d15152a3cc44558bd881173ecc7da84ff10f501ee0c3816914f5017e0198d91006606cc03d85230a3a14a41ad8b9b00be2e4c54e8419175e1f4c3858c731d320cac48d8c6f17220ab40cc83f300c20dac09581290506022c28e85291736127c1898319107e104c343832905fa05a40f28ab50412315a045c537186101ee01981b300be2e4c3e9870b18e638c45b0807a80bf00cc6c88b9300be19ac0458b171029022e0d9805f08260f641ad81a3006606cc02f8b9b12222e4c20986f1167a0d6c5d783430115068e5c98a9d0cd6287468b408b844e1efa02fc0331b222e6c5c980331b0219bc5c987d30066022c67b86f113e606bc0d18b170e162ebc54e866b03a206cc02f8d2f139607846898751151e1d6c3ac89811889017e0198b930fa61c2c6398d81175e017a0d7ccbb0699068e7888da9174a34e40b587df1ac600cc71b8dc517261f4c045870b18d636cc5c88b231a4e112462a841f1e9e2ebc1ec8c731f4636047f78043153a19ac0e88fc316c604940938f911b860cfc11e419f93ba274471d419580962c7204fc9db13ea195c19088211056289c15d81a3189e235a045c033167a2e4c3e9870b18e636045d7805e80bb3d3c5cd8fef18aa04fc11680550b623cc44038dca80b70c6c37d86fc80ab015475f850a80ab2e441878014806700cc29381b2806706cc0d78033082601544118b1715362874331819f172223c420a8417122a016c17286ce80b738c42fb826480ab06cc0cf8b91035e10245cd821d0cc900ce0d9823309320c5c0df83d9035e104c0cf8b91032a016c20a841706b6337c48a895d079a06f44f783ed07e200cc0c58811053618b444484fb013e0dc42f4857b0d1a18bc15681ed00aa099c002898f153634cc32087fe8067067c5c883d904660c5c1ad81bd035e105420b891512ba337c0df805b082606545c987d30cd6098c42e8aa90ec60e9c389808b0326017401980430d61022e5c98b9101161fd45ac891281172e4c33587d3082a104c5c8862d1112022c1b882cf0bd231d45258a4d0c7e15ea119c23300b606ca119c19f037e19945c841bf835e2e6c20481b2835f06bc0df8b5d1a3d06fe5ce835b032a138427641bd8c0e2fa20d7c1b3173606542808e6e8347276c46e419f836606f41ec835b0f2e067c5cd821d10722af42a2419f86b60e6c0cac1950a4e06ca0cac1af032a067c5c882e50d39067e0de8195834606bc0df81950d92068c0d781bf032a2e444ed88f10fd6179c58b870b173608cc411825b1536215c10e843f03ba067c5c887eb0e1619a40dd81c1144d067e29885d50c7a067c59a8b2d163e05bc3d1883b11ba06d42a686ab0ebd08ce0d181af037e065411941bf973a2ca41fa4195832a016c41c8857157a)) (q (ReplayFast.packedGroup 6 0x9b45c9409f85ea0bba045c1790b7901ee1ac889080eb08640ad406780a61cba030c4770525017e0ba83a080b72cf46584055962608b2029c3570891011656388e08077215c01d8320802b0c3c00a403b89ea25e2019c4231b75002e7128d1a800f00cc6c88053001623c458b81b3000e14a40b98687007625943318e12807700cc0d9800700a6002c4788044800f014c3f5800b05ca00ec00381b3043a1b12029cb9107b200cc0d98055180a14a4003803b0016014c68d4055800e00ec0d98c8a8077216c019800b036600ec478804500f600ec019800b11e2216c02a800b00760b9400381b3167a38c202ac173199d01162948173199d00ee003885b0066002c01d8a9b008a010c4b6805500762a6c005885b008a010c7208b91018a001c0d98b3d1c61015645a8db8808b00cc005804516c2014a022c03b000e216c019800b10462a6c02a8db9008a0f84460404580aa017c5c880c5000e2fec3858b9b0366011428e852300b60a0c5cd849f067610b40b48a5d110d016e1cf80ea80ab2cf4022c1b3172203140038e30807700cc022800b11e200ec0b9868715361a8a022c033001600ec00381b3172234a420d89030e1637a418a88c915862ac40e5403b800e2cf45b0821d001637ec2d08b9106060f7402f881103661fac03d8d4f1caa12e2003c00b000e00ec01988f102e61a1c54d86a28077001c01981b300be00ec42b8a9b1722002c2b580450a3a148c14880c517361bbc54384130b2a310c141823f01e101160058007006606cc02f803b10ae118c029856b172201541ec403b800e002c0198dfb0e1600ec47887eb0bce276c6eb8d191536215c5438ccf13ea18142c78935025a010c422403b87b200cc005873900761cac7698d2705f21cd4706873b0fe2017c5608d5b1b761f7c7618ebf0ff62004003885708c636fc4338daf014634544558b911c6e31547638ebd0946201c0298f4f018a2c8c69c856b1fde3f0c022885710462a6c3858b170fa619ac266818310462a6c42b84cd0fa60a4458b861d0f7e364c1fd886912960972022cdab0dae211c78d8f33088100ee01980070076215c231403b806606cc0228523180a14745c8805f007601041ee80c5001615ac0038b9b00a6097c1488ce311ee08dc5c48b7305fa14bc3a3888309f22ec41e482c51972122c08181050bf20c1a022c05f006606cc005800700a62e445cd80c50089014e6fd846d13ea014a02ac0c517360d6c71d80d907ee337424583e706de1382003c0070016276c2f387eb11e22cf403d821d1bf62c5c02f885700aa2a6c02d83d9167a2d840d9835b078e041c5c2809680b7355455781bd0f72198c0ee805a808b0f74022405b8306027a02acb3d00f6017c5aa404584be23dc5b98d88800f2d745cd8693167a01ec5c880450366067c42b8ac716c238ec1fb835b07a62d5c5a680550826001a02ac0331b3d01165ae8b9b0d26349c17c805f1582356c6dd87df1b7e219c6d7872d0e6a1f9c71b8dc508ae2cf403d803316c22e4479281b319b20f647a78b5d1da6002c7d18b9b1f86315402a813f19fe05dc2518ac51e62011401e861c808b02747f787391b863e445ec400b8e16016c4fa89f3008a002c5b087f280b7011401980528017011403a89f513e62f3c02f800b172203140d9841300ce317c5cd8b91021a00cc0d9805f16c21c2c6f3805b04c621ac030881107b2298c6f48e271bfe2ac445a8ac302323a9475185e902de022a086c0330366017c5b0870b1bce016c131886b00c20fcc062849f10220f640c38c37062a37a471387ed022e311c55888b5011717845d489bb1182226c412804315c6122202dc09d018a2044020805b030e389c18040758066014c022405b893e0c0c1a8815e801700cc022800b17361c2c2478053082619ba005c04500161c2c749400b9a72365c02f8ac1008a00cc5b08de71b7e371c6dd87df1ac6002c706873b0fe2349c4338daf0146115c385848f1e223f0c71b841f18aa36ac116813f083a16c478c8f3310163c441168f331a722e445918dbf158236ac04e80c51fde0f647d18f9100b62ecc2ff405b9b8600f430e405396c22a6c3514045808a03145c880cd03661c2c3f58b4300f5011602d841303660d6c1ec804500a6145c02ec34506760f22029c05d00b627d44f98053197618a2029cf110e76383401981b3008a38c417c87350fe238dc5c88cab1d7e158402f8ac11a4e356c6dd87df1ac62c8c69c805d0e16116c0518a950b6231547638a6f06b630c442d806100b627c47f78f4f07b22e6c7e184631b7e16ac72386d71b560cac04b8a39055a06c40d285c0808b016c20989f1008a2e6c33740458066017442b84631b7e1cac769805b13e23fbc7a78f1100be2b040d98fc3008a3afc0298e3705f236cc6e388011b7616c43ef8d631b8a167403a8e991b5608946d78c551d8e3af478c8f25088d01d65c88b23006606cc71b805f1582017442b84631b7e1cac02d89f11fde317c7a7835b07b22e6c7e1809d087636ac2508aef09da025c51c89e306f60694125405380ba016c4fa89f300ea32ec029803300ba215c231839900b627c47c8808a80eb38dc02f8ac10066017442b84631b7e34e46cb8dc71b76349c4338daf0e7638343ef8d6316d2002c3f880451d7e1fec792805b13e23fbc7a78fc318aa06ea022c05d00b6) (ReplayFast.packedGroup 6 0x2e7459487988a5314a45ce452f973a35c44e241339b8604cc34d452b860209c2294cb291d6909a61348430811b0a64635407d811a01f4120428580fa001c0b1808d1736147c1204007800e2e3a113c2270bad01fe20c807e8047008c00f801b052205440c58241050a1af453c451f93d62e2a058c4b7099602b2055c0ab0161145e14c85408a1b031c4df8ec315ea3b720fdc023003e07ec51740b181620902182cd37172237e413b8d0317460c142a3450b9a4e1b52281cb5d10f913fe5af861685170a2c2d941a38346061c39d8df9018d13ee01e8ea089ef37645aa44f3812204943b244e9818a0f643b244e59ae62ac467440af815e1852269c00712362e52262c3d915dd081604b829709e6091a0fec20503f911b6089814108d9059e0b384b281bf20ac06f44bd8a4e3364485862289732d8428144a9908e111a24ecb61000e12743858b950f8221243048e76894701545ff8e58893b001c3f48b9488532e545638dfb0a7110863858c6a821b2c5c0864353885230cc210433d9b4a0cac1a98da286770cec19e8430891f27c46b2448d937a122e48c8bcf16c912264ee89d11941043633587d3021911f648c88a488db03f45d3418399c2101c21b818288b720ac2b44459972a2b1c34c8c2f0db10fee20986a087d71ce472543c19a6e36a472e8aa30781073e2fa81ce80f301e41f543c19a6e2e446d683c107f507f60fe8306883f3b4c67f841e88a71cac6d142ab9f4237947c8861905550b566818a6104ef332c13b82d5141111466de86d483db323c6f281ec88973c942254437942e06bc39c84368897106c0d78f2d1ad909b6647826c81bf2e444ed80de84db11ec13642ed93a20bb220fc72b0845099e7698da50891060e6408c8f030507c676981e50e56099a0afcce1034a057c6408f1110261ce40f8432b8dc62b720dbc739083d060e69281b7030509ee769832a8307060c024827a884b0634212443f958e1a521bacd15159233840d2837519023c444098739087d0dd66d18407035e0dd2224c72b19c1111e395841a83db11ec0f6415f99c2368c20381af02bd11063958da2886f3c446d144079e4a10da133c28f04cd0dd66408813080d07b641e81ec84cf10ec72c8a17191e11ec6d28da31e5a31e46f2883d02e6099c214415f9902323c0af426d9bca20f40b9842104cf056c133826c83e3285c0b98c8f06ea1082027cdf9009e019a0afcd25036e057c02481f080f3262403c443f942e101e0b98c8f08520dd6692804902b50aee1ba86711d92101a075c00d01d507e617c81f905750a7614e8d97120109b67de826c82bf3eec0af40499f7609b2023c049008d10ee7648aa682e73f0c0b941839f86060a0d2c8ab034910de40181a4885f16c40d244239156201220fc803100d014e029872c883b1eac78d441b9b6a3c6a20cc2990f850fd66bf8b8e809f0fd402743af87ea0eba08ccc7702310976204825c87f71ae421b40d9893a0362045c17501150fd60198af283cb115c0f243f389d607921f8c90713e22c0c5ae8c02846f2d5c11b43ef973a2bf458d873e83973c940e543ed845211421f5c079131620d21f0c1b91b5100ce01982ba846f276411b42cf859e2e721e7c67b165e294455e89e915d10ebe6418ac100cd0e265ce83890ea509164f88d6482c3058412243a1973a2c944f58b03120e16da1cfcb95054a174c4ef85048713318431c438398f22cc4138436f93ea2a1a1b6c865150d09c63de8e28835f1da40d7424582a209c20f1c24506f623e41bb40cf819e078a1b5c0e512d6112a1b0cdf91b5238343738b93150a1b52162c2c505f907864ed891f03c10926127825904910d161f7834486a317d41c940679bf236a41ab8e011726019c229835086bf1a0c3fc8ca486a3340c5bb8df90efa340c53a80f4869b30cc5af83f31aa50d161e783cc8687104c3b343418e4a10ba106cdf9057638046de8b95172636ac112820c866f215c231432b86da3c6218dca9d194d05e67cb8178802b2e7400a8db6863320e43b38cc50cfa1bb2149cfbb052505e67d1883d1f4e3ef40bc84210aaa05da18ac2350f1106ee7cb81ba85cf2a74548404f841a0b9c588804f00cd0c06769834085eb06dc41e86191f450bbe2a785e518890b9e13b820c85cb0c341f542cf96ba1a2215ecb29159620e434184f7149108367068e151a0608343be42bb85f215ca14dcb9d16520a6a155cfbb1f2a3e9c149429b920e18e2149c1b71a9106fe56b8f951f4e3ef40bc842102ee1b0c7db81bf1cea370a13dc177084107b67e181ec83f307e41ab426d9f8611f2133cf911559099642b8a8084c72c3c61f41399b8604e434d425d8826249a125c38307122e9a11fc0a90a1908f63ba877712e108de3f688fe84672b1c7734227855a1f2210ec83915b107e659d8edc83e3056c210403382d62cec01941ed82e63eec214847d02b506ce7ca81b283cb3b4c395880083c320c456d41dd9d7e18d20e5c6c71e8a0cda0dfc8411f7106ee6368fac836f30a440e41b398523eb20d7cf331e910696798880883471cd43f8419f8fca1fc20c3c7350fcd060e7f687dc82f33fb42dd41779fda16a20b9cfef0fb9057e7f785ba82b73fbc2d4412d8a7e16bc63f409b813618ca06fc0df172904662f58c0c821b05ec0c140f1857a2e72075c013157d036629182aa8147))) (q (q (ReplayFast.packedGroup 6 0xd6c58e84ed012e082c2f2818f192e1c8c5b08bc51ced063e0c78037197a2bfa08bc117173a084601185ad1729045e08b8023172a2d844c684b8822f045c2938023172a1c8c4a28c22822f008c5ca8721022e2e3c1ec411784222e3c04b82910e3200dc08b42118f3e2e4208bcb8f018a246459487210522149c0408023172a0d6c70d8b1d13ba25142908425022d02fe3908b2905a1021e0628291017e0f64308408184222e745c788fb00462e54040827f07760ec4120832d0e3a19f443b8215010e0b42120c211173a23ec011808107760ec4120821107760c7418f8c1684832e6c13c8087122e0d2a108c081062e24641d18b8f07621e5c2b38b9b00462e5413f83bd10b60a441208b2908b61c8408bcb29122e246462287e90a6e2d7c3c18a730a32291c175867d179e122c17084f5064226ec4e088711572307435f8ba905161f32040c31700462e5412f8acb022e08440408c0f05da09d417086790805020608b87230bd20ef41d88b8f173a1274040887718e1045e2f483bd07760ec418f8b8f04c6097c2f38b91075a0ef40118b95062e1724031811710720bb4565885b16be2c9423e827d12320c741d8831f171e19d410a88771ae22f0213ec55b129a0af2131cb9d136223ec316893c84bf2e6c13a8023172a1fa45cd8b710bd2098c1de83b1171e26c43e0849310ee0cb412f8bce84eb0eec18e831f0e42305a131c3bb063a0c7c5af8c1684bf216c41883bb063a0c7c39e8c168483085445e41f588ee33aa09bc1f5052211cc315889304ea04da0fdc0c50bdd0656148818b0ca61e3205fc3d91ab1008e5b08022810f2cbc6488b5a8047008c5c780070522021c48e8903012e0f6405f8023010e240c5c789ab133e24745ce84c5104a06541ec8291018a025c5ce825b15360fd444c41959a3e2e6a05fcb911d2e13ec6258b8f017e1c8c37a40bf973a13b404b85270522325c05680c91109022614880c50f7e1592043c023173a149c05f8b8f0112021c12f84091536044462684b306e613e45b2825f171e313425980d9018a096c43584910522270c438809700c213b42748c1105062ec45e68a3f08e60ce2043cb9b010e08745c84111973a2e444ea87eb0bce308c1ad84ed0e46098a043c023173a0d6c011808908d22e3c62680c517362cbc5ce8527000e0a440c584c5012e0f640308c7109da22341bd85ef0226038c32d89d1128a28ac1c3808709d20544059807d03f6125c0ca408981122e3c3038b91189a182c30480cd00460a445ce825f0966102424885270316308c60b809d19fa23ec5de8e7714810226304860b1736230c5978b8f0c0e2e4462689b3134a03340118b9d052231241968e3f0d0212cc41c876b1536022459789b3134a26a4411897d116e07645c98c2a8113131404b83d9185620941fa8898810f23ec43b8089107212c2011cb8f12322d7c594872102222e440628023134a26cc304860b10a2300c30d83d91472249454d837c80472e3c00380bf12322d7c0888b91189a2dc404b8087018a1c84594829107b201841ad84ed0bde2d942748c11025612940a880b1050a02cc1208c1904fa008a043c0c50826135425d8e430c5a300c04383d90afe1762088cb5f0e421bd205fc0bf0e46085c5ce891916be2ca41c440bf971e0a44088885b061a0ec41d183bd017e001c04b83f5009a356454d8e40817f04441de83a3076202fc0038b8f173a2d7c1798b9b092205b41b341118222149c17981110a4e0ed41d283bf186602fc5c78007173612440b68367973a246414880970ca20134183857f06ce282c1ce8c6686cf2e74114885513a2243c24689fb0c161c9c21e42f39bfa2e72088c2f3173605b42488007031a21ac05f8b8f05222a6c088840908162e7448c80970ca20d9a088c2f3173605b42488007031a2d8405f89d1171e0a440c58af108f211c404b83d90caa24f42d68c4b0936319c440830714f62d442f9860d09f604445c8447192060664234436785220f646258a39009a126c2b58307141615fc1ce42f396c21e5205fcb8f000e00640108291003e02fc27784ed173a24645af89f10665095600c801f004202fa0b3c00705222e742938255192e18b40b34255973a02241b380c91362091c12a8470833326cc54d82f3134a32740cc89b50c121a1c2d088a71af516864d28609136632740cc868710462a6c4a387930cae2b7c4c28b0a83a31824305868717361024293855506e62cd44d989b5134a26a454e85a103a2096c65441d18c12182c4d989b51d1e337454e868717361024293855506e62cd44d48237156237ec5e78c770cb219842ac8a050d2e05bc0bd81d105321f443ec8b870c262fdc61c85c28b431a1c2938b9b0812251c2d08ae50d0e070c32c8a048b432994502459f88261892298cb9d13e214c22aacb0316521552155c2ab173500ce5c88d39164600ca0e2cb93197207122cac40503f226fa2bfccd501c624922bec0e315dd15e657e8b9c8a830fd444e44af895e2e445028c4513ba15021c8c91917390c160038df91a6e0a744c9830514122b041e041c58c56071204ac09507220dea1edcb9515962e442c987ef13ae0f6a2b9c5cf15dd15ae02180411c8115a61bd804d00e22dfa2aac7211631151e41887608a8317a42ef8603170114fe0218b888a6f2d4c5678b2d0ea90d7e0bd835e8a63) (ReplayFast.packedGroup 6 0x105420b89150826149c18683dd166a130c4168b99079a008c040811113ba2e4c2b783db184a162c18c40cf973a149c1ad8b9d09ba13b205fc9db0b2e1222058cb3512ed02be5c885db04221e0a001c00319e1028e41d837e81373c9439c8d9a810b02b440d407f815a32fa038c4f3146901465c887eb05fe39c456685891a21000e5c7809700a213b407b872100062e44594852700e2021407b800300fd021671883d906b60c5c066837b0e363a9c4ed8e9d084e232c0e7407f8e422ca448c81d880e301c40018b9101ee1fac3908b290bce276c61f8aeb0f8101d65c885db11a21e0a038c09700a213b40018b910a4e033462e860705ca336c5cd831d11f610241ec835b098a138c1bd803f078e13f407e83fd07fe0b6c169405180062e4407b87eb0e422ca448381d90bce3a9c5c7835b095631144ed89c7038e24ec4a08c3f019a154c44b8cda80072e3c70d8002807f15f41bd400387e2026c03f8527171e03141148275000e336c47d831d06b6098c1ec809709da2ca41bd8003012a0214038868f065a0a6407c86f305de0bfa001c07f06b62e3c1ec8275000e025c2768377018a336c47d803f00ea15a413a807f06b62e3c1ec809709da0ddc1bd80e3007e01d418380510006031466d88fb0a4e105c628811303220cb404d8b9304521e5c7248e3b01ee1c845948299052e0a34236849703fa028c0ae89210bca160c62282dd173617d412b8169017e29ea051c275065a0bfc2ba80a318ba2e6a051c70f15523aa201fc07f06b62e3c1ec8275000e025c276837706f6038c412809b1726149c06282e519b623ec3cb83f9165234f406785e918ba2e6c24880a300062e3c03f80c519b60d6c72483d90a4e0b9404d8b931a7a23ec0678e3b01fe00fc14c809709da0ddc1bd80e3063a139c5c4804305a62aa416b859b072a0d42051c307066a058c05789f70bea10b441d8972807f0d6c1ec8275000e025c276837706f6038c47d831d018a090c056803f01e5026e03f8275000e2e3c0628cdb11f60c74293835b04c60f6404b84ed052231c42f780ad010a0c1c1f88c9280ff274448c8b8f16be020408d891913a22ca403f8971107631143908b8f04ea001c5af80811bfa2e6c06284910812270c05186eb013624e4276835b06f60e2c20c80b11815028e5c78275000e2d7c07b808100462ca403f891718de0a544e88dfd1342270c48c89711076148462287210f821fb40628b9b09221024051816f085a307c26584c9096e02bc04b84e91276173208dc86b136d028e5c982bf16521dfc157823505d60bfc6748571154a0c84051804308b901fe5c78b5f0102274448c886b136e08045c7808104ea37f45cd8491081224640038b5f138609fc4d089c309de1c845c78275000e2d7c04087c10fc21fb43f48bd509fe03144e88963126e0b640da809706b6018c629837b023601fc07184a484ff2c2c41d829509de025c1ad894909d2314c1bd80e301631294058809883b32e4430381d884fb0d0465d427993ba274438d42758b5a2e52105c0c9041503de07b8c5d1735098e0078011063e054a12fc0ad0ad109061b18d3c84632e544ef82a50a09089e39087e90f81085624e8b8e842308c421c41d193ee27f20cccb8f001a004c0648a6883272e74049893c82232e74293819917361024088831f063a35aa088c08102222d842344111973a149c0c9808103322e6c2048373166a140442a81d118461c8c0ec80c50326001c5ce84c510aa06645cd83d909da025c1bd80e30812149c0e883730a022c745b08b9d0a4e308c391809709da0f64204808102220a543568ccd09e613a40268307020601fa0eccb911d4e0ba20e8cb9d0a4e02040118b93133e26b448184c507b2025c611882518de0a543918dd915421efc745832f1131066601189b91725064e5ce835a8103020439189af1366064c5ce85270c1631dc1ec835b18462e6c37b857283271c84040411f8aba2e72040c08116522cbc5ce8b9b0a4e10240854117851a168a085c4ed06b62c3a068c12717c9027e423872b089502064da89af0c12182c04089b3134a26a40118b9301a2045c4da80d100462e4c4d9811f0c0e2e444da89af0c12182c04080d1013e0c440c98abd06b62e6c20483dd0a4e26bc0118b93021635aa0c9c9b3136a008c4588b92823f2e5456382e6822f2a845eb8117135e066208bc3d906b613b404b84c506f620942d38a3b03b2196445385f512f5042e0e88a2481a318243058686813f26d44d786090c16020408b835515f6027c085835b0c12182c1aa8607172226bc4d28555098a20942d3802317261fdc5ca819301a20c4402185a4813f008c5c989af136626d44d283650aaa187c26288250596027c4728b0115fa08dc3c08ba8821726d44d786090c16020462e835515f613bc08b860717220d6c1598b9b06aa149c4d789b3136a26a406680231726155454b84e7098a13f41ec8097023e2c741a2882506f621b4071832d0cb20bf404289b1021603fc68384e90bea0a6414b828d011a000c22c8ba7060e07f40b18226822f26d44d786090c1602044d989a51352008c5c9830d063e0ec418e83bb08ce2a843438bd71ad61554262882511420764114848b0546229c32c8eb0810332245ce402380462e442f381168047045c2f4808100462e545c780c504222e74293829107b2)) (q (ReplayFast.packedGroup 6 0x1fac38240638436020c060808f09da00fc2ec4051971e04440c78b9300a231341ad82d3022501460c78b93171e04445c88051063a0c7c47d82fb171e001c148852707b213b400983bb057e082c72982bd02ce019448a8123078e050405240519722063c5c9810f03162e3c088852705f601440a28147029605642438473038a11bc0a7841502a501460cc8b8f07b220e40c78b9303e601442938b8f02222e4403182fb0e36277414883c30192033406a80d70c5a0a1459a8119139a0384213872317da3a9c0cb4199831e2e4c5c7852702222e4403182fb0e3627342938b8f07b2025c2768061057a11b41bd4197839e0dea08cc26f053d043e5c783df03e901460c78b93171e062c087887f068e2e4417d819702222a6c4f483a70a4e2e3c38d89dd00a2085c075405182a6000420a8c7702320a140ba8b3505ae0142087c18f17262e3c29381111722018c17d871b08aa0a1459a8b91171e27340878839079e16240e783d912dd043e5c8810f0475018e0c78b9117262e3c408888f00c619920c7c839171e04442938aa906d206643918219042e2fb410d8e3f165e063c1ec809706b628041e58cb306f62f4c0668b91084e3a9c0e7419986d22e3c08880ea831f20e40cc81970a4e2e3c41182a1139a0bfc5c88cf5018a277413c818f06ca269c43940eb8a4e2e3c07582be86e30dc45c742bf8a4e2e3c1ad84ed04c60afa1b4c199032e0c7c1b4801310ee0ca471f82fe86d323ec18f831d10b62aa441c8527171e205c22789ed109a27dc1b4898307b2025c2768013091e1e5c1bd82bf122a17d466389b086e303244d842d797221fac03a86010a2906665c781110a4e0c341ee819905ae0dc45c883c3019618b44e6819286e32e3c08882d717220da410e42d78a4e2e3c18882d6832f2e3c1b88b9102220d6c5c780c5064a149c68f819708e2280405b846706c50b5e5bc8d29087a033a169cb8f018a149c00982bd1402343c69e88fb13ba19fc6204113971e149c5bc80c508e20f6404b84ed00260af45008d0f048202dc01f837b07ee0eec16981130a0e0ecc16b4197957a2a6c5bc885915ce1c6c5e98c2507d2065c2c8443f93260b521b8c32505f618142c78b8f0222043a17dc3690439043e2938b8f1d3a0314687801319b6043c69e88fb06e1004e009835b09da149c10c82be84bf097c1bb42f785f60bdc3c043c5887e2e520c7c9bd0789060e14c876482bf2cd428087828007060c001815e8187030c0c7435595de0d5224acdbf0b2909167578245173906560ca8b92810f021c5c7413382662e3a09cc139171d04c60988b8e827b04f45c7448f9c7a133a246c8f3171d03460688b8e86bf025c2bf8b9c82ff05fc1af440389da100a245c4ed0a3e2e72244c4f3171d0fee27d8b8e875f10241fd404f875e013a067c0cf171d082e1058b8e83eb146c0fa447d9d5e14c223bce1b171d11c62628b8e846b08d42f6433d867a09ea22fc4d3171d11764888b8e88972e444ed8b450af510d62c586e4884b12ac257435387fe1092134c269086905ce1ad844a809f36f45ca8ba3009d056e6928049902605cc024815b06a5116e6c681ec88b30d6433a444b86d23abc298443d843212ca1b4c369156d10961658ecc880b36fc5ca80071a9905de6df8b95000e37e4202415b82ee000c0ad40cf8006033a070c00301c109f613e8b9c88331c845ce41678006059a0c9c003032504460018110844f089c5ce44178a2e2e72201cd0b17390ffe5948b9c87fb140c5ce43f9800612f21f8c48f173907b600181ec84db000c13641f1800607c20b9c00302e50dd6001837487db0fb45ce434d869a2e720f0c1e117390f6e2e38b9c86830d045ce43bd920e2e7200ac003002903c600180f08777000c60b43b58006214a114c22917390ec66c08b9c875b000c34943a59d6e2e721d1cbbf17390e7674f8b9c872b24945ce438b800634d21bfc0031bd90df62538b9c86e731a45ce43679ae22e721b1c0031ad50d566908b9c80bf017c5ce435180061442045c08b17390d160018c588673000c2b643198006308a179c003141d0bbe22f8b9c85db000c6a042eb800619ba174c6cd17390b9e001893c85cb34ec5ce42dd8006138216dc5ad17390b6666a8b9c85a31fdc5ce42cb901e2e7215fc003192d0af6001888c855f20a45ce42a396ea2e72004c00917390a2e3cd8b9c850b000c1b9427f8006136a13ac5831739095e2a78b9c848715245ce423f923e2e7211aca03173908464908b9c84032c845ce41fd8e522e720ecc9eb173907264f88b9c836b2c045ce419193f22e7208dcb49173903fe5a98b9c81fb000c26c40f7800614d2079c72717390296283823f014903865ce8527043a0da449e82630c59033e5ce835b01e62e4c0678b95173a149c0888199061a0f745bc83c307962e4406680cb13ba2eac3168193192e135c2778b3510462aa407b8aa910462cd45c88bab13ba038441c82a10a1d03de5cd8495084e179c3f587611d0a286c418832118ee01d2079cb9d019e2e5412d8b9b08f2062c55e82910082149c0888199017e20e42a28063112a18b40c987fd10ae208c4f08bc7111603dc07984b3039223b207bc25b1736062c02084790a4e21fc1a384b312a6335a079cb7909b2135c5c884ef166a16642ee8cb4819f2e74293893d019e2e742048b9b1596) (ReplayFast.packedGroup 6 0xeec01483c7012e13b41bd80d71c6e36fc6d4803116c6035403b810701ca1602018c07d01122e3c0558c331c623b4c71b8b95000e36fc0318da9174a37e40498e0d01ae14346e28b931a4e08941ab899305aa33fc788822d06b611c41ec83c3016e10140f283c700b6209404b84ed06f63d3c54e8b9107821814300868715162af45cd8fa306320eec187802d00523afc4fb8b6301d21cac5648077052e0a3411084071b4638840d787a9108e09c40f6845b0272050c01840e1957a236206acb8f00fa30cc1ec8f25172a001c0318b931b5236fc1128df91c6e0d5c0498e0d13260b541ad847101120f0c05b8e3100b62e9406b850d1b8a20947a78097080a3c445cd8fa306320eec00a8219005227dc5c1833f03e102ae5c78b95000e025c27683d906b60dec06b808900c62e4c69380ab05321ed40268765010a34b401f821b04322bdc0568b910c0a180434386f08157018c5c980d500c62e4c05586050c022cfc760871d0c8502ae5ca80071b7e018c6d48ba51bf2024c7068b8f00fa035c28684051c6e371422b8b931a4e08941ab899305aa04fc1ec8f4f01123c4469c8557161210ec25180e11c6e2e540038dbf00c636a45d28df9012638345c7807d01ae14346e28f11172608941ab899305aa10ec2518b23080a115c09f809709da0f641ad837b1e9e2a746948d1b1d7e216c19586e3139206bc2038fa31e4a09b47968c7904e202ac79d40e19da609ec24086f11b4a06bc7d18407191e09b423d8271108e03447c882b502b503565c886050c022cfc760871d0c8502b671b8b95000e36fc0318da9174a37e40498e0d171e01f406b850d1b8a3c445c9822506ae264c16a8dad0f5210ec251840508ae04fc7a78b2303363b4c13d84810de233dc6d281af1f4627cc3f9840704da34e429540ab96da26441b5407d90c2018c5c98b6101122e3c04b8a9d139236e4543836f19ba104c4f98bcf052a0f641ad80e9009a1d9403e803f89da025c1bd803f1acd01f65ca800709da025c05580b300fa02b421684330436086435684c703d62bbc0138e7e8127018c5c980890126026624086f11736104c1754093971e0eb45cd83d906b6016c55e88d8811301d40318b9316c221ac54e89b91736167c276835b01122d845c787231bb102261df80fc80eb2e3c0628b9100c62e4c3f5808710ae03345c780cb018a2e440448c3306b611c44128b8f012e13b41ec837b00c62e4c2098a7d05ce0b7403a8362811330cc1ad8471104a025c27683d906f603240318b93153a2a2c55e8b9b08ba0c641da83bb00eb064c39189f700e9021e5c880cd0de233dc0908643038101ae20989e90281018e42b810f028e2e540318b91010e30cc54d836f06b613b45c783d9012e0dec06b829100d6000465d87eb01120fec6bc406b821e2e3c1ec8147172a001c04b829118e224540354089800e30cc2768b8f012e3614042406b89da0d6c62582b304bd018e6c8810f028e018c0438c33171e035c5cd83d9172a0a4406280970bde1bbc04e8a4080c7043c0438c3315360dbc291851d06b6051c5ca800709da2e3c1ec809706f6035c2388291150e272454484ad08262e6c66e8089018a018c2f78ba1010a02d439184c10c1e1fcc21580990506074c0ea806b060d02260438c3315360dbc54384ad17221fcc38f81c0810f043c1ad8147172a001c238882509da2e3c1ec809706f6035c1488c711bf205dc6df8f91153638dc788814b172234e442b80c5010e018c2f78d97053a383409e8d2d010a07dc4c98ed307e6340c3958d91045a2e6c7d18f25085e054c044818901263afc2a08ac911d2368c21b8d8d067e0352044cb95000e0f641ad8063012e035c14884ed06f603142f7808508e220940ac80c5104a001c63880b716e60acc070808882b323bc1e68093011232dc51f8103020a17020a9c72b171e025c54d8f4f002a3afc2a08b3906e9052e0878147172a001c5c7814b06b611c42768291012e0f6406686071896097c66c80b70565052e3f5810f06b6051c5ca800709da2e3c1ec809706f611c46388d9113b62e6c1bf8723042e1f045b080bb016e01d45e9842681770a4404b83d90776245401b80e880eb276c1ad80b701760f2c5e9810b00ea3a9c4ab81ce828f051c066814b171e03145c880071afa367c4f98a710a71051e0a9810f029608540a38a9b06b62e3c1ec8cd913320f1c42d89dd1a1a2b1c5cd83e7050a2b1c39184b50fd2048a0a9c10f029608540a3835b171e0f640a98b8f019a03144a8415393320f1c4ee8ac705da1b4459a8ac707ce0e2c36d8ee70fd21c2c4aa414b828e043c1ad8b8f07b231c427684710296312c087835b171e0f642388147056602dc19b8b6119b22f4c066895082970b9c1bf841301762e6c3a2891500b637c20a3cc33066d05160038421172905061a88b9a82470b74587894f12aa3b9a087ceaf021d046619d8d1a821f215c17240e19386123206bc09709da0d6c1ec803e81ab113479688190091030654d8a86814b39e433a408f818a0f7414c80ed173e19142524083811e07241c88b6107de07f4079886b13a226dc4e089bb0bf609141d28ab11586008c5d48b930fa215d404187c4811f21ac4e88b61072226dc0e483ef071208044dd808f16c2008c1d1408f97261394458408397260dcc0e4868515622b0c1f7828080cb)))) (q (q (q (ReplayFast.packedGroup 6 0x11e41d80f6808b01145b0860b0c121a1c54d86a2808b2d8423480308043220c1624019808a2e4c1d880191b222e6a00fc375186601b200cc35b1e4a014c5b08f4f1866008471b8d911f4600c475f8b771f2201146d48ba517260cc400c801f008e085c70681a30ac201946fc80c71d86371454a8067003e014c5b08c33171e38c2033ced304ca1cac5b583571dc60dd2032c05316c230cc5c780631c61011e0298c330631007e0338723004201145c780c5172211740658bd1019a014c6198b93003e0064048828504322fb403282990f661f4c2f380d5069e05540ab80470162039a033c05318660c62029c053008a2e4c2568cf71756396a029c0211c6e3afc0228da9174a34e40b587df030e15840518f4f1b223e8c7c88b93166e2db4198803104ca0cdc3958b6b1a4e2e546df8053000e37140338f25152a2a0c0348c81009234946478a1719c21b8c04c836081a70cdc5ca40a3804200c4411804517262a745c7810f137a218415389cf06de034c02189d51722031414a88268043028c6198019171e0f74291851d01ae36340908b8f01220f740228b930662008400f8019019a045c22180ed056a1bc2090c04517262e3c378813513e6376463b886f0ae1035e5bb81311c1a01146d48ba51726028c61980851bf2031c76181a31c6e371422b8b8f07ba3e4459b80310de233dc24089f31f46349c1ab89931a0604fc06b8d391a6e32ec06282950911035e37387a902422e3c6198f4f02460efc14a80d6824310ec09c80a3186601145c986f113e633dc0908b8f07ba0314694810f026904865c88e5b1976048443781c082733b4c133813904ce2db47928a168273369464781b7101a056a09ac04517261bc44f98cf7171e024414a848907ea2e4409089348263028c61980451726026208bc69b0262045a051c031171e028c0228b9316c204d4305860913663b0209acb61171e0a5406b83190e463762051c01506b60c645c8821b0432179c76a840f00f6042c05141239e9e2d84087c0451726182c30489b31d81042675780310a760ffc15782cb0d2103de59a8760817b3a14753803a81771fac1ed40b1824a04d421c40ad8fd600c46fd8cbb1af101be0188eaf039232542944045808a2e4404e404580620114642853b07f901b667f80b0808b01b40038331172a179c3f58857078a323456384f50cfa0114418882b197606b405e406d89da00c46fd8a9b017630cc42b836f006230144118b8f0522043c04885e70fd636445cd8021003232ec091815d1b722d0c2cf8cdd0e4601b4123806f01ee02b41448b3517a21dfc073816f008606a40ce8109081a326a091ca9b017630cc42b836f19761fac63b87c0817700c44118a9b171e02445ee8291021e179c3f58d9117360cc41ad83190e46215c4ed80bb081e2c3c7538cb51d0a13d441d832100f6227404e81c6823b12cc1b882fc821f085c12a410d874200c207ece371bf20b5472d8a9281e33c9403440e199c206da06fc3ab02e61c6a06bcce3023a31f206ac7eb0bce057a058cac9000502b665b846481573cb41c140a58952026a049cce1086d018e0038b9500c60b6a034c423034a1ce41ea4063800e2e54034806318660cda031c007172a2b1c0528b9b07ce08541ad8b8f0fd21c2c0318e3b13ba048c2764063800e01a4049842900c502966c88069815602943858007172a1fa410a8527171e215c0348b911c76277435489e08157001c5ca8b9b081202ac38587e90a4e2e3c1ad83d90f2e048c27640ab800e2b1c5ca40a5800e2e545638007172a08545c780ab17360fe40628b910b261fbc052852706b60d1417981cd13ba037c2a240ab800e2e54055821506b62e3c2938263018a090400940ab92d22e42052c21506b62e3c293826307b2001c5ca80cd19b20fe41e3885b1736277420080a51722090400940a5800e0f945ca4093800e2e545c987d3105e2e4c0038b9507a22e3c0668093042a0f641ad80a5078e277411980ab012608545c78b93014a03341ad8cd908ce0c7413183628157043401840a5800e2e54293812c8127001c16d8b9481133c44792842e810b001c48d8b9480fb36a45c98357044a10fa03ac04d19e500fe10980a4806300c403183b1172500c601f8b6106b62e3c61980310fd20214391807d0f9611c403a8a6b06b60f645008e8b016e00a41594085807e0d6c5c783d9186600c40318b93153a0214066805b1a1a2e6c18c4085807e30cc018806317262a7404280310fd200fc5b0835b171e0f645a68b571866018c5c98a9d10b629dc53e8bd307962e444ee847106320ce44128b9b166a1a0c4c1817f1946152c2998aed0356259a042cd0d17360c6203ec03f16c20d6c5c783d9186600c40318b93153a03343dc8e311402016c1e386e11a1a27745638b9b0d420ebc4f989f519762e4404b84ed08e2086400a828506f6209405b80f113ee17d450383250162088c343403f866e00c60448b95000e13b45c7809707b20d6c06b837b006200fc0188e37172a001c6df806301262e3c03e835b08e20f640448097172630cc02d83c3016e03845cd831907761c8c0148e8b1d962e4469c8b231a4e0d8406a403f852a01343b280851a4e34b401f8723043608646c28af70fd602b45c84031971e01f41ec835b011202ac61983c3172a001c23880b700c62e4c02d80e11736) (ReplayFast.packedGroup 6 0x1141e3801b01322a840188265022a2eac7538425005224ac49788a0805f0bc4023802f007a16e415687830f0a177c01d825104a61ad2023c09701dd00de61a853d0abe117c6df8177115a22d44538df903f23b0c76983f3132637146818d151592038401ac8570e5600c4792809304da026c6d18c9d00da24ac2e1402d808603ba015caa10a7e25b2011c40f04ba30cc1dd40159c6e000c75f80211736004c04c8e0d1a6e365c0d1856117222eac5c7801b003a28cc6d88aa10062099442b872b1f4601147a78015008600f44b68da911c605ac61a87df187a371454a80290a7a157c22f8dbf116a349c6fc807d05760c047698a830892038422383eb0f8e0e0c136401597222eac00987eb171e025c276803107b20054066800f1af2008c639402980422e6c276801300620d6c6198b57169a0a14178800f01a9008e14c8ea0802b2e3c1ec8b6302762e3c04b83d91d16004c018882317222eac0108b9b01322a84276800f015a382c4fa8559049a042c4988064801f1c8c63b827f166a151a006cb8f0196004c022835b07b2003461983c3005218740098031001a30cc5c783d9008a008c39c8f25164600440078cdf00c637e476980cb06b60f0c01483c709da00845cd837f0006208c00a8e0d10ae1cac75f8fa3012e3d3c71b8b931b5227dc5d28d2717122e0c0638357020e368477181d71b3a0fcc69c8ac9083e345437380930f52029422d4023802601145c7800d18660d6c276802117360dfc39183d901960f0c016802900560f1c0188a9b064a025c00c8b910fd6312c0748b6317260a6414b828d02021c143008a2d0d0e33745638b95038619842ac86b702de0de40f48143040e08240ff824b18ae036c1c0400d80262a6c192885706de008c71b80031d7e004c19b84050ac200547068031012237e424a8dc5152a36fc54d885706de003c192800d0e5600847d180451e9e0d6c5c78b231da23b4c68a8035171e032c1ec80370c3900d65c98da903f2264c2568d2701fa396c5648d3919c203841b08847088e0fac04d826c80472e442568e5a802b004c42b802117360bac1d684130181000e0108b9b171e004c022835b000600545ca8023001a003c0088ed518660cda011c0211736000c00a8b950026008c61983368047004c0108b9b000600545ca8ac7008a0d6c5c783d907762f4c00085388007008c7c8802117360c2418783bb1866004c42d846302ee36fc5ca83b90a3a148c1598303171e025c276803106b60f646dc86ef06460c9c0608a9b07023c94209806b130e09fc59a800301f60374218816916e6047419485e9199e31142bb892b0a1222b44538cb480072c8c0318df91da6025c00c83d91c6e176403f8b9303f20a341f980d1171204cc0014023802600c46fd8b9100422e6c184830f077630cc42d8b8f004605d40ae8e5a804700c46fd81c1155e1bc438e84f7172500866c88013971e004c0888b95006a004c5c7802110aa025c2768111172a008c5c980810a4e0d6c1ec8477018a011c009802313722e4a023cb9b073610241bf810b0e4623ec1f187e909be019c249847f148e0b8427a8a6d179900d65c88593171e020449640138a4e0d6c5c783d904c6004c5e9831d07762e6c169811280272e441ad8527171e098c1ec84ed012e004c15e8b35006a149c1ad8b8f04c60af459a8051172a011c10b874301d5011e5ca8acb0a261a0c566834b000220cc1b183bb068500d65cd839b06fe1c8c10d88fb0fd6137c2f38ea7039a34f40668427015e0c84742882b032d00860108b9b00a225145ca4021971e0c3429384ed06b60dfc00a8723172a1fa4010808116c21f02010c30d171e378466d80cd12a100561ad8b8f002a0444293840904c6064c01a8362802b001c5c780970042011401884ed06b62e3c1ee8015171e30cc02380c5010d011e04c8f91000e014a00ac37f002a0f0c10c8b9108ba2454142804700f500865c98c71052200840658b7a80432e3c04b83dd0522010401080c901d1008612d8031171e01041488007012e13b41ad83dd076a0bf4010888300020b2403d8381153620ec26f898701462424498892f016202d443786430d0e31dc1268558816b02d433089f5143902d638c8aae8163096c0188dfb12122e3c1ee835b012e13b41c08041052204bc42b8045003200c45c783dd01622e3c1ee80c5090601fc32784c11b22058c059843281632e4455787eb0ec21c740748dd5161d00d601a84150616005c00883dd0a4e04442598bd305860a145c8883b166a1d82029ce371bf230cc17c80c716aa36a41ab8b8f07ba0d6c02283c913ba1bc44f9841319ee006401884ed1e4a014c5918c3101a23b4c1f98dc3000738dc6fc8d2705f2031c6d48357137e37142408fa30de227cc67b8e0d008a3d3c39583371b7e01f467f80031b4a0d8469c8bab1cb502661d6809881470bf4441890500f5024600380d280a72e443f58cbb0fe6014c1d4406d9e2217f44a0856480d32b2c21a403580d200d40348499082a1ff45c94069861601a42938111153a105405c8285166a0c2c13c80b5002e00445348b79031e033c0668b9117361c8c67284910ec2109c3f585e701aa09a453f882b1af23a541304069972611e42938d6900a22e6a033c2991bb901964ed8cef0bce1fac75385430b12112a029c7230e3e1c7413f8cd101ed)) (q (ReplayFast.packedGroup 6 0x4d41fa8bfd06aa0b7c4ee882510ae00244cd415382a62e3c05780cd07b2025c74586010c0a01f40918141010e02c4052832f06a9054e3f580ac829701f405d4141828605040574083958e0482040cb8f024602dc6bb8b8b184d01165c7808301020112084c4410876128c0d740038006042205dc003017501be001806e821b000c08640838006020a0a3c00304f9050e0018eae8283000c1a9413d80060b6a09dc00305d104e60018418826b000c294413380060d7a098c003055504be0018226825b000c20b412b800611f2094c0030a5d048e00183fe8243000c1f8411f80060fb208ec003059d046e00183888233000c0bc411780060e8208ac0030699044e00181e08223000c1a0410f80060ef2085c0030525040600181be81ff000c14d40fd8006087a07dc003126503de001822881e7000c58340f18006083a077c003076103b6001899481d7000c1ce40e180060e5206fc00306f9037600189f11739036e001886281b3000c1b340d7800608d206ac0030c6d034e00185b680bf000c02f40cf8006178c5ce40c180060cca045c003011502f600182ee8173000c16c40b780060b4205ac0030e2102c60018ab6815f000c15740ad80060a8a004c003001102ae001828a8153000c43e40a780063052052c0030d21028e00182748137000c12b40998006090a049c003023d0246001823e810f000c72f407f8006084203ec0030a7501ee00181fc80db000c642406b800615e2033c00303b1019600181c880bb000c0da405980060642029c003192901460018756809f000c3a940498006046a023c00301fd00ee0018c5b173900de0018638806b000c079402f820e1d92015ca95150603c2014c585171d008e3d7841d01550086147842f13a629bc5f88d02803f3b4c75f872b1592024a00ecb931102065200ccb9119763a7200ac04f1592114a009cb9119762542007cb4d0fb21f22006c0cd1199002e06680de800700845cd8857001a000c20783bb18662a6c2cf4003971e002c5c98291012e0f6400181fb17221fac00780cd0bce0fec21c400f971e0f6404b800b17260a4402680039e4a003c71b80031d7e002c6d58ba500422e6c1758e0d034615845c78b930522004c42b872b1f46025c0228f4f003200c41ec80151da6018c4008df9018e2a6c4118dc30a8223a46d08ec31b8a3e4400f80591a060c644c98c33066e0e6200ac00f171e004c022835b07b226646198b8f00162e4c14880130006215c04b803107b22a6c4118541116a36e2007c02117360bac71b80031d7e002c6d58ba51c1a068c2b08b8f018a34dc0b587df187a371454a8b91019a2e4c39580211f46004c0228f4f00323c944ed842712a236845ca8dbf000e2b0472e8df91b8636b413b87a915061b8c0788093191e11ec0248f911a49002e00680130006215c0108b9b09da00c404c802300162e443f58bab001e179c4ed80151baa033408580af01790056009803109da000c0058b91175600845cd8857001a008c00a800f04ca2e3c04b801d172a001c01480130042000c0068b9b10ae008c00a800b01321cac71b8ebf1c1a34dc6cb81a30ac200c41328da1003a05dc7618dc5152a2e3c6df8b951a4e0c147928fa3008a3d3c00c82b300562e6c009804500320d6c5c783d91332127c02e8313058e130472b402b9da6370c7c8801e80530c6413f8e0b01aa0a643d0824680172e3c1ec80130062006427680211736000c42b800d004600540628029025604a404c82651b423834550872b1d7e3e8c022835b1c6e00745ca8dbf02ee101400380d91d8615846e28a95005630cc28e84bf09420a0c34d800b17360acc260860f08660b8c740400b84fe2cd4017800b0232233c464831302d232d42f4811c805f3afc7698df91e4a01147a78e3703f2264c6818f91003d00ae0038df91e4a2e3c0628ebf008a3d3c018835b07b238dc1bf83c71332041c7698d391a2a0a740788ee31592024c22d809b0b0e106a00ec0211736004c04c82370006215c0068023154200c41328b8f012e13b4022835b07b22b1c69187e908c604b45a6837f078e042c39189dd003a25b402187bf1d1628e403386e11a26281200ec03111c60bc400e4029971e031459180211736004c04c80030062099400a8da110ae00340118e0d0e563afc7d1809709da01147a7835b07b238dc01588e3005230cc5ab8b4d06fe266414282f10e463b4c0318b3501aa37e469c819f1b2e158406388011d86371468a80f1005e36fc3f4801c805f018c7698f251d7e00c414e8ee31592024c22d809b0836211c6938b8506c100a65c783d9012e000c062802d002600c442b802b00422e6c04c8265002a36847068aa10e563afc7d180451e9e38dc29e855f08be36fc0bb8405115a22d44538df91d8615847698dc51002345407880351592340c0fc8992803b31943c285df0cee00ea00ac0211736004c0018857001a008c04c8e0d154200c4132872b1d7e3e8c5c78097008a3d3c1ec8e37002a0314093802b11c600b401b8b8f07b2025c00180211736004c42b800d004600540628127005a00c401588e3003a026455084ed008a00641ad8c3316ae2d341e1837f07760a141e980b70e46086c59a84f90702261c1c983970152029c01780211736004c0018857001a008c1ad8c33050a2cd4276837f0e462e3c1ec8015018a) (ReplayFast.packedGroup 6 0x102c5de8a310c6100fe5c78003018a375c01a807b172200c43ca8b9b031a047c5c94039971e000c01d809707ba375c59f8621053200e401f849b04bd01be091807d023501ae3f48123000a1a0c117831480d32e442c987e9000a1a0c11580ce80c737e401dc00700c500de7698007800e04f45ca400f808a003c06d4007971e001c5c980650286025c1ec803b006e2f5c07b88d315622b0c4678bab0126035459f806b00ba0a643e88ba900d203343b2864b037901a60a180af006d001e00380310286019454d805306da035403d80350385001e06e8143008a2e3c001800700c2062c18b809707b200dc408829100fa0354277805319a6053c0a8849b0a4a04cc05c806900062e3c04b83d9006e0a443a6804d0fde375a034c1e3060e01a403b8385170a32e406686f90d5a2d443ca8b9a80d32e3c001809707b213c422c864c80bf02bc30280f2809f01ec42f403b809e000c0a1806d007604345cd8065015201ec01a80ef0cda17c2027c031008a2e3c0018d3101620d641ae814300be01145c780031a6202c41ac835d02861c8c03d80350c86013c5c980a518f60e7c5cd405f823a2e6c0418230809f2e3c027823880b72e3c06284a516c60a44038403b822e2e6c09e803a806f01145c78b91018a00dc69880b1022a036a01bc0370061013e0018b8f031a04a45cd403b93fe000a01bc10f028604e4054401597d6000a002c07d000a005406681430f81005601d8015021a048c03e8067006e08745c8403b821a048c03e8067006e2e4402880fb01ae13bc01d8b931c7e1fca01dc003171e01f466980f900be1fca01bc045171e0c5c0628c31022a186a016c045171e031400883d910ee0bf406185b4803b000c5c783d9012e0dec5c98061012a0e3c1c3801d026e0c1a00cc0b10439001655e804500062e3c03383d9021a01f4091883900b62e3c0018839001a2e540318067021a12440b6800502fa00dc1eb8bc7003238fc02f8b9301f2062c148824918120de200ccb8f008a0f6403e8123009e30cc00c803b17a500165c78003172a05b4248883900ce0f6409188b715d21a043bc867b002e0c842fa8005005a0ae441c821d13b6295c04d81a1056100b65c885d300ae028464c80690f2e0d6424d83b7029205340164069857220e405182b10342237a02dce4d0b7e02f434087790032005c062805b0f2e256c30d80fd1866003c50a8a1900ea02fc42d84cd042603645c9405b971e0f645e384d100b6013a00cc0191721013e02781a70f8100ee05880f0806f2e3c1ec810d0f2e02c4078402d97960c1a006c003008a2e3c0168acb0d06019c0868123128a2ba441c800d116e01a42c58b930dbe06340ed81df1d22235c46d8c4d13ba216c39b402d95961a0c0338123145222dc574402199ba304a00dc0451e9d00565c78c3300762eda007cc3313ba05cc1e54003800604f46df400b8286100a001c143171e011401683d91e2238dc0018dab174a349c1ab87df187a371470681a308ae0894005801b027e01bc6fc899317260a447a7807d0246046c058800f172234e459180c519fa171404e8d311e4a3afc7698a8300421cac00a801f015a3cb46478d2d01ca072c23d84750376347c08c400f801600b45c7812301d605bc03e80bb0236024403f87eb012e0f640018b93052237643e08605028e00245ca800f0166079a019c1bb023100b603e805301fd006e6fc80031b560d5c5c98e37041a2b0413b400b80362e3c031804500fa048c00580c51a620454058811a801701f40918b91005a2e3c5c88063008a0c5c0038b950fd200cc6198bb700161634088809a806702445c88007172a01f40a386f8805b050c01b807d01761cc40a2401b816a00c2001c06f171e0f640018b91018a01f40918143012e03b408d80b1010e2aa40568065026a01ac02e80e1104a00b45c7814300fa048c08d80b1008a0f64032813501c220940428097017237e400180331c6e34e46cb80c7172234c41f980c500da3c4461e8dc5010e16740448ed31d7e34543958bfd13ba02440768e0d13263c945918f4f066a006c57b8bf11a062b2400f8da3191e3cb423d811317363e8c09e88571b7e1b4c4fb8da9067e349c63c86c1024900b6252802d03061f243f087ed0a9a2e1444e86b10cc22d02092cde50231044e55481231c7e20e417f8b410aea27dc0e885f518c502b65c7807d0246046c058813300ca04d2043cb8f028601f4091811b016201b41ec8087059a0d52043cb8f008a0f640a1808500062e44062807d0246046c03680b11f223d3c6fc80331c6e34e46cb80c71a620fcc61e8dc51e2238344c98087024e34b4681822d01123204186848317fa3b4c5918d2716aa36a437387a9067a36940848c8f015a02dc09781a7014902b65c78b91008a3c94796812501ca2c8c69c8f4f1c6e2e546df8301070604c4248846b00950296032831a810f2e3c0018b91028601f4091811b016203141ec8065026a0a1c0704033971e349c0194075971e0f643cb8e4f0fc5005e5c7897512e602c43cb4011971e004400b831d175900664ed85e70226028c2c780188007050c001400f971e01f4091811b014e02c409a837b167e04cc14c80748007054c0014009814e2e2a001c14b171e025c05786010c0a033402283d900061fac03e8123015a0504043812d001e2a843e880b1014a))) (q (q (ReplayFast.packedGroup 5 0x2e3c018800100fa048c0a180650c361214230846b006a2a741ec805102662ff404b85d3011e00745ca804b01a20c445b186270cea0d24603401397221fac02f832d0071003e5c7803b00fa025c00981430fd2023400a800f1b560d5a009cdbf03f1003e5c78001012e0f643e487b707c23a2a005c07d0246002a006c00d001e36a45c9807d0026050c3f480b700de1f040d380a4802736fc0a18b8f008a00041ec803100de02c400f802117f900365c889db001e00345cd807d17221fac0968b8f000600ec0188b9300fa048c000809707b203a400c8027004a03dc009852d04b2093c0058246800b000c3ba85df0009008614c8b8f0076000404b83d9005e160200fc03b00fa2cfc2c0401d80fa050c635401997222e4c5d58019008a00ec5c78031172603dc0098dbf15522e442f387eb1a6e36a40918001012e0f64196808b00b2198424d8af917fa349c36a8e6710560adc0e780b88033026c0954013816e004a007cb8f0076000c0068b9b00fa000404b83d90522003c0228b8f000600c40c682910002025c1ec85d3005a21dc619806f01622ff40618c9905fa2ef45c7800300760f640008291012e17bc313803105522c8c0308d2701d21d9402d81070506059469c8161030a1142007cd37189603a407b800f0286004c02c8080801f018c01b8007003600ec5c780031b2e031c0c380411d7e1584395803d00622e6c0c6849b1f220a447d180971e222e546df818b09220a7479289bf04ee371467f81dd0056007c7968c81191e003c63c89d30e9e0964509400f971e349403e81230002025c1ec8aad02860d5442b8a9b0216209459c8540801b01f441c8067001a003c09d8dab008600643f4806b000a177c04c4019808a2e3c00183d90062000441c803f17fa0fdc04b8123172a062c1528019171e20e401f809707b2177c04c8997088a0dea00cc0050eea1dc404c8021142611141bd837701c60072006c007171e019c41c807d02460f64018801902861fa4035800d0c36177c3cb8098803300ec6d48b931b7e00642c04043971e00ec03e8b911a6e01a43f58dbf000a2ccc285403f816200fa007c003171e019c09183d900621e5c058835d001e034c18f887708b2036201fc0030246291411e800480332e3c0228e3f1072048c000809707b200c43f58019000a2ff40c0817b039e02e408f807f01f900d65c78097149d00065c780c517221fac0a1803b00062e3c0628b911bae01ec01a803f122a000417f858f0196126c01880c910ee1c8c06680df012e0f6449a804301ce01c45c780cd007e24540008dd7006a03145c8807b0c860bfc2c780aa80e32e4c32887951736) (ReplayFast.packedGroup 4 0x25c1ec803100de02c45fe8009008a000c5c783d90062000403780b117fa374c6e88749172a080c03986ff0e0e2bdc6d880970ba639241fb800b173605b424880571932319c252830701420e345d382970ec900265c887eb015e013c302800906f60ddc0718b971056073a005cb8f00fa048c04b83d9006220e4002848b002e17d41bd4007802a018c01b801b171e001c0008f11001a002c00782771b4a09ec7928f2d1f2200645c78063006e001c00d809707b201f4091814300ca186c1bb882500a201741bd80310f2e03b47c882371e4a369478880131d7e211c00e806701ee2aa44c18112803b1cac09e812100461eec0bb8ab1137e13ac17b8dc50582015401587db013e32040194019972636ac1488ba5018e26fc1f98dc500aa04240448c8f19022d540038037171e006c0a18001012e0f647888ebf108e1cac3ca80230f763e8c0d982f5009a040200ac019028601145c780151b5601bc1ec8031000202c45fe8097003a000c01d8b8f01da01f4091800100be28e40b881b90012334a00ecb9100522e140d88dbf1b7a040c082801d128900666d4801f0286006200fcda91b7e089200ec00302da07ba00ac0150286006601d800300de1fa403e809101da1f0454986051976029c04040159b7e0892009c14300fa004c02280030076)) (q (ReplayFast.packedGroup 2 0x48c04b83d9000a374c6e887030e121bfc3838563082201e2002c00b00062e3c01d8dd31ba21d245ca820300e600c42f385df000a2e4407a8b9b04e602841c2838d00ae0aa45d386750409002e6228017016220e44158a9f04c62e6c5cb816d18ce282c64c826b0aa100265c780450dfe1c1c03e81230002) (ReplayFast.packedGroup 1 0x14300ca0004001806d0181000e02980019c6e001c0008ac1027a2e52000c007172600246198049008e01145c78003000200c40088749172a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8200080a000088004001000000000000010086000000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8200080a000088004001000000000000010086000000420000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8200080a000088004001000000000000010086000000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 85, 86, 91, 100, 156, 170, 183, 187, 205, 207, 215, 229, 235] 0x8200080a000088004001000000000000010086000000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
