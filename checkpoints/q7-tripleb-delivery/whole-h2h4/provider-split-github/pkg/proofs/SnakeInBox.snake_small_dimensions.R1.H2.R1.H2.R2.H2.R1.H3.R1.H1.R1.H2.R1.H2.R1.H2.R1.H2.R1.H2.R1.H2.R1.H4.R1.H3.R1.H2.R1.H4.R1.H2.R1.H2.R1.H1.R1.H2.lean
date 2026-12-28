import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b635c698c3)) (.fork (leaf 0xfe17c2d81f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x2023fc4087f)) (.fork (leaf 0x1b62744d88b) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da3945686d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x145e84286))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xdfdb836e)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ba3546689d)) (.fork (leaf 0xf21a433865) (leaf 0x13d84a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xc357f23c)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x4f01e)) (.fork (leaf 0x14624c41803) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xfb5ef25c)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1ca19431825) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xb255d2b8)) (leaf 0x17e27c4781f))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xfa1ec3985b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xeb5cf252)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1da3ac7186b)) (.fork (leaf 0xe21b43284d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xd259d338)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1422741081d)) (.fork (leaf 0x12e25449883) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x106605262)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 13 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 5 4 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 21 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(prev h 0 5 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 16 7 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 9 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 24 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xe619431823) (leaf 0x11762726c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ea3cc5a8b3)) (leaf 0x17a2844e81d))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1e638c59873)) (.fork (leaf 0xfa1d42a835) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1288a0)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d6394718a3)) (.fork (leaf 0x1d21a432829) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xca58d240)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x12222408809)) (.fork (leaf 0x19a2b44688b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x130830)) (leaf 0x10f1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f636c4d85b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x126645274))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xba56d236)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1021f43d86d) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xb615429813) (leaf 0x12c828)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xfe1bc3384f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xd9dac248)) (leaf 0x1de2bc5388f))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xba15426845)) (.fork (leaf 0x13e2644b893) (leaf 0x15687c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x10ce12266)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 7 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 23 0 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 2 7 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 11 7 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 26 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ea3646a895)) (.fork (leaf 0xd619c32863) (leaf 0x114621440))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x14227c4e89b)) (leaf 0x1b62ec4d88b))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ea3cc71873)) (.fork (leaf 0xea1cc32835) (leaf 0x148689510))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe2dbe24e)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be36c6b89f)) (.fork (leaf 0xf21a433829) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xc6d8623e)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x2402803004003004)) (.fork (leaf 0x1922a444809) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xfe5f525e)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ba36c6585b)) (.fork (leaf 0xda19422825) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xb6565234)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea3545a875)) (.fork (leaf 0xf61cc3585b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xc214426849) (leaf 0xeedd63aa)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1d638c658ab)) (.fork (leaf 0xe21bc35867) (leaf 0x13d673282))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd5da4346)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1aa2744a893) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x109e0c416)) (leaf 0x19a32c6284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 14 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 6 4 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 22 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 1 6 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 17 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 10 6 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 25 5 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xea1b432863) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1be36c6b8d3)) (leaf 0x3705e0a013a2684601c))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23d4798e5)) (.fork (leaf 0xfe1dc39837) (leaf 0x14685c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xe7dc8250)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ea39452865)) (.fork (leaf 0xe21b435865) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xce595242)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15e27c4788b) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x1035ff3fc)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xee19c23827) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xbf57723a)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x110a1f)) (.fork (leaf 0x2022043e841) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xb215429815) (leaf 0x12d8aa)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1e61ec3b873) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xdcdb2362)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xea1cc2a853)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x134838)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 15 7 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 8 5 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 23 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 4 3 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 12 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e635c69893)) (.fork (leaf 0x10aa13) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x17e2bc4f88f)) (leaf 0x17627c4d88b))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x2023c4778b1)) (.fork (leaf 0xf21d439865) (leaf 0x144858))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xe0dba372)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xe21a433849) (leaf 0x13065927a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xc4d82302)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x6b056)) (.fork (leaf 0x15224444809) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xfc5f13e0)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b235c4c859)) (.fork (leaf 0xea1a432845) (leaf 0x1398c2))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xb4561234)) (leaf 0x3785f0a013e2684b01e))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23d46a8b5)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x148860))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xed5d3254)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de3ac7186b)) (.fork (leaf 0xfa1b43284d) (leaf 0x13be70280))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xd45a1246)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x15a29416825)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x108e0a264)) (leaf 0x10f1cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 13 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 5 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 21 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 1 2 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 17 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 10 3 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 25 3 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ee35c63897)) (.fork (leaf 0xe619c31843) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1da3ac668cb)) (leaf 0x1ba2744681d))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xf21dc39867) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xe6dc6250)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1d61bc3584b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x121812)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15a2744680d) (leaf 0x150870))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1025fd3f8)) (leaf 0x1181c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1c23746d89d)) (.fork (leaf 0xde19c31827) (leaf 0x128649276))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xbd5732e4)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf4de2258)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xdbdb035e)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xa213c2684b)) (.fork (leaf 0x1ae27c4b817) (leaf 0x15787e))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x10de14266)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 15 5 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 23 4 (by decide))⟩,(bitC h 34 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 3 6 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 19 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 12 4 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xe61ac32863) (leaf 0x115623444))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1622bc568ab)) (leaf 0x17a2744d81d))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ee3cc71873)) (.fork (leaf 0xf21d432835) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe3dc037e)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023846e8a1)) (.fork (leaf 0xe21a432849) (leaf 0x133e604be))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xc8589310)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x11620c05803)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xff5f73ec)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b634c6585b)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x124e42274))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xb8569236)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023e47b8d9)) (.fork (leaf 0xf61ac2d83b) (leaf 0x159eac292))) (.fork (.fork (leaf 0xe214426811) (leaf 0xf0dda256)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xfe1bc35867) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xd7da8248)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x720dc1a833)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1558fa))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x10ae0e41a)) (leaf 0x19a32c4684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 78 [77, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 14 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(prev h 6 7 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 22 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 2 3 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 18 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 11 3 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 25 7 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xea19431825) (leaf 0x138840))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1f63cc758e3)) (leaf 0x13e26c4b81f))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe95cb252)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1d239464869)) (.fork (leaf 0xda1ac3282d) (leaf 0x1408d0))) (.fork (.fork (leaf 0xca13424845) (leaf 0x122894)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x13a2540e815)) (.fork (leaf 0x16224447889) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1318b2)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c23746a8cd)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12c651278))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xc157b2f4)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x85)) (.fork (leaf 0x20220430841) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xea15429845) (leaf 0xf8dea25a)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1e61cc31853) (leaf 0x144e82286))) (.fork (.fork (leaf 0xba14426845) (leaf 0xdedb624c)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0xee1cc33863)) (.fork (leaf 0x1b627c4e89b) (leaf 0x2b9))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x110619430)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 79 [77, 75, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 16 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 4 7 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 20 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 13 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b635c69893)) (.fork (leaf 0xfe17c2781f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ba3344e88d)) (leaf 0x17627c4d893))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e23bc758af)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x146685286))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xe05b9370)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ba3544e85d)) (.fork (leaf 0xd219c32829) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xc3d802fe)) (leaf 0x1171a7))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x6704e)) (.fork (leaf 0x18628c41803) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xfbdf025c)) (leaf 0x2023045c8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b235c64859)) (.fork (leaf 0xda1a432825) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xb355f2bc)) (leaf 0x3785f0a013e2584701e))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ea3cc5a875)) (.fork (leaf 0xfa1ec3585b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xc214427849) (leaf 0x12a8a4)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f63b47586b)) (.fork (leaf 0xe21b42682d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x123816)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x7a0d416825)) (.fork (leaf 0x16625c49883) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x107607262)) (leaf 0x1d636c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 13 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 5 5 (by decide))⟩,(bitC h 18 1 5 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 21 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(prev h 0 7 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 24 7 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1b235c63897)) (.fork (leaf 0xd619c31843) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ba354668c5)) (leaf 0x13a2544681d))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ea1d432855) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xe65c5250)) (leaf 0x17a2d459835)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e6394718a3)) (.fork (leaf 0x1d61b435863) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xcb58f240)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x15222414809)) (.fork (leaf 0x19a2b44888d) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x101dfc260)) (leaf 0x38c398670c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13b846))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xbc5712e0)) (leaf 0x1822844e821))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xe615429843) (leaf 0xf3de0258)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1de1bc3384f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xdb5af24a)) (leaf 0x1de2fc5788f))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xea1942a845)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x10d613266)) (leaf 0x1da3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 15 4 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 7 6 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 23 3 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 3 4 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 19 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 12 3 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 26 5 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xce19431843) (leaf 0x114e22442))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x17a2d4568a5)) (leaf 0x1ba2744d88d))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1f63dc79873)) (.fork (leaf 0xea1cc2a835) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe35bf24e)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1d21a433849) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xc758730c)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x19623445883) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xfedf63ea)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1be36c6585b)) (.fork (leaf 0x1ca1d432845) (leaf 0x13a844))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x11b806)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0xf61cc2d83b) (leaf 0x149862))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x12b8a6)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f63ac6586b)) (.fork (leaf 0xe21bc3384f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xb214424809) (leaf 0x124818)) (leaf 0x1de2c45788f))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1622b41882d)) (.fork (leaf 0x16a25449815) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x10a60d418)) (leaf 0x1ba3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 78 [77, 70, 110] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 14 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 6 5 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 22 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 25 6 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1ca1b432863) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1da3ac728e3)) (leaf 0x3705009d1342504601c))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ee1dc39837) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x129822)) (leaf 0x1ea2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfa1b435865) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xca15422843) (leaf 0xcf597242)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x7a0d40e815)) (.fork (leaf 0x12223c46889) (leaf 0x1518f2))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x103e003fe)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xc05792f0)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x2022043c841) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xba15429845) (leaf 0xf7de825a)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1e61ec39863) (leaf 0x1438d6))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x12681c)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x20238440861)) (.fork (leaf 0x13e2744d88b) (leaf 0x2b5))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x10fe18268)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 8 7 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 23 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 4 5 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 20 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021842c821) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ba3544e895)) (leaf 0x1b62ec4f89b))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f63d479873)) (.fork (leaf 0xfa1d439835) (leaf 0x147e88288))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12789e)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1d21c434867) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x11f88e)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x2102202402803004)) (.fork (leaf 0x15226444809) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xfcdf23e2)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23646a899)) (.fork (leaf 0x1ca1a432825) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xb5563234)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xe214427811) (leaf 0xee5d5254)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1f63bc7586b)) (.fork (leaf 0xda1942682d) (leaf 0x141852))) (.fork (.fork (leaf 0xb212423809) (leaf 0xd55a3246)) (leaf 0x1de2c4578a7))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xee19c1b827)) (.fork (leaf 0x1aa2644a893) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x10960b414)) (leaf 0x1ba344668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 21 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 1 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 17 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 10 5 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 25 4 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1c61cc33863) (leaf 0x1378be))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1b235c6a8d3)) (leaf 0x3705e0a013a2504601c))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xf21dc33837) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe75c7250)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea3b472865)) (.fork (leaf 0x1d61ac2582b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xcd593242)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x13a2340e80d)) (.fork (leaf 0x13e2444788b) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x102dfe3fa)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xce18c23827) (leaf 0x12964b276))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x11d80a)) (leaf 0x16629c51883))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x2022043f841) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xf5de4258)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1e61ec3a873) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xdc5b1360)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xbe16c2784b)) (.fork (leaf 0x1b22644b889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x10e615266)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 15 6 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 8 3 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 23 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 19 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 12 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 26 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xd619431823) (leaf 0x1368bc))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1da3ac568ab)) (leaf 0x1422744a81d))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f63cc59873)) (.fork (leaf 0xfa1d432855) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xe45c1380)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf21a432849) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x120890)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x14620c11803)) (.fork (leaf 0x15a2744688b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xffdf83ee)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f636c6585b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x125643484))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xb956b236)) (leaf 0x1822844f821))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xb615429843) (leaf 0xf1ddc256)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xde1ac3382f) (leaf 0x142854))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xd8daa248)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1aa2744a815) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1338b6)) (leaf 0x1da3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 14 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 22 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 2 5 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 18 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 11 5 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b235c6a899)) (.fork (leaf 0xca18c22825) (leaf 0x11de34270))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0xb155b2b4)) (leaf 0x1be27c4d81f))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1021e42c839) (leaf 0x14785e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xea5cd252)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1de3b47586b)) (.fork (leaf 0xfa1b43582d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd159b244)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16224446889) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x105e04262)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c23746689d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12d653278))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x11e88c)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x87)) (.fork (leaf 0x14622c41803) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x12e82c)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x145683286))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xdf5b736c)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x2023e440879)) (.fork (leaf 0x1b62744d893) (leaf 0x2bd))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x110e1a432)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(prev h 0 3 (by decide))⟩,(up h 79 [77, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 16 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 9 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 24 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 13 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1be17c2d81f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x17a2b44e88d)) (leaf 0x1b62ec4e89b))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x145e84506))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xe05b924c)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fa3746a89d)) (.fork (leaf 0xd219c32849) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xc357f2fc)) (leaf 0x34c3985b0a814e28843026))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x5b036)) (.fork (leaf 0x18624c41803) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xfb5ef3dc)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1c23646b859)) (.fork (leaf 0xea1b434865) (leaf 0x11f637270))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0xb2d5e2ba)) (leaf 0x3785f09f1342584701e))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xfa1ec3983b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12a824)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f63b4758cb)) (.fork (leaf 0xe21b43282d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xce12423843) (leaf 0xd2d9e33a)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x14227c1081f)) (.fork (leaf 0x13625449883) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x106e06262)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 13 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 5 4 (by decide))⟩,(low h 83 [84, 81, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 21 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(prev h 0 6 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 9 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 24 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xe61ac33863) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f63cc5d8b3)) (leaf 0x1ba2844e81d))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xea1942a835) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xe5dc4250)) (leaf 0x17a2d459895)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e6394718c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x10210418821) (leaf 0xcad8e240)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1322240c809)) (.fork (leaf 0x15a2744888d) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1308b0)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x126e46274))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xbbd702de)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1021f43683d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x12c8a8)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xde19c2782f) (leaf 0x14167b284))) (.fork (.fork (leaf 0xb613425843) (leaf 0x12581a)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xda19426845)) (.fork (leaf 0x1ae2644b893) (leaf 0x1568fc))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x10ce12422)) (leaf 0x1ba3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 15 3 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 7 5 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 3 3 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 26 4 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xe619c32863) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x17e2ec4f89b)) (leaf 0x13a26c4a81d))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1ea1d439865) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe2dbe37a)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1d21e434867) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc758723e)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x640a813024043084)) (.fork (leaf 0x11e23445883) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xfedf625e)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1ca1b432825) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xb6d66234)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f23dc798d7)) (.fork (leaf 0xf61cc3583b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe214426849) (leaf 0x12b826)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1d638c6586b)) (.fork (leaf 0xe21bc3584f) (leaf 0x13de74282))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd65a5348)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x10a60d264)) (leaf 0x1ba3346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 14 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 6 5 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 22 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 1 7 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 10 7 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 25 6 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xda19431825) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ee3cc6b8d3)) (leaf 0x3705e0a013a2684a01c))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23d4798d5)) (.fork (leaf 0xee1cc33837) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xe7dc838e)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ca31452865)) (.fork (leaf 0xe21b43584d) (leaf 0x13866927e))) (.fork (.fork (leaf 0xca13422843) (leaf 0xced96242)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xde13c1780f)) (.fork (leaf 0x15e27c4780f) (leaf 0x151872))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x103e00260)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13c848))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xbfd782ee)) (leaf 0x16a2a4528a3))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x2022043c861) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xf75e725a)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1e61dc39853) (leaf 0x143856))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xdd5b324a)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xf61cc2d853)) (.fork (leaf 0x13e2744d893) (leaf 0x2b3))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1348b8)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 15 7 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 8 6 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 23 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(prev h 4 4 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 20 3 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 12 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e635c69853)) (.fork (leaf 0x1021842f821) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x17a2d44e895)) (leaf 0x1b627c4d88b))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ee3d479873)) (.fork (leaf 0xfa1d439865) (leaf 0x1448d8))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x12781e)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1c237c6d89f)) (.fork (leaf 0xe21a433829) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x11f80e)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x79072)) (.fork (leaf 0x19224444809) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xfcdf225c)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c23646a899)) (.fork (leaf 0x1ca1d434865) (leaf 0x12163b272))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xb4d62234)) (leaf 0x3785009f1342584701e))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1488e0))) (.fork (.fork (leaf 0xc214427811) (leaf 0xeddd4254)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1f63bc758cb)) (.fork (leaf 0xfa1b43282d) (leaf 0x13be704de))) (.fork (.fork (leaf 0xa212423809) (leaf 0xd4da2246)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xea1941a825)) (.fork (leaf 0x16a2644a893) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x10960b264)) (leaf 0x1a2334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 21 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(inc h 1 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 17 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 10 4 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 25 4 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xe619c31823) (leaf 0x13783e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f63ac6d8cb)) (leaf 0x1ba2f44e81d))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xf21dc39837) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xe6dc638a)) (leaf 0x16a2cc4a835)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e63ac71863)) (.fork (leaf 0x1d61ac3182b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x121892)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xba1340e80d)) (.fork (leaf 0x19a2744680d) (leaf 0x1508f0))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x102dfe260)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xee19c31847) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0xbdd742e6)) (leaf 0x15629c51883))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x2022043f879) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf55e3258)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xee1d439853) (leaf 0x14267d284))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xdc5b124a)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xba16c2684b)) (.fork (leaf 0x1422644b889) (leaf 0x1578fe))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x10de14426)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 15 5 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 23 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(prev h 3 7 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 19 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 12 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 26 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xd619431843) (leaf 0x13683c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x17a2ec568ab)) (leaf 0x1ba2744d81d))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee3cc59873)) (.fork (leaf 0xf21d42a835) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xe45c124e)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xe21a432829) (leaf 0x13466127c))) (.fork (.fork (leaf 0x10a13f) (leaf 0x120810)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x12620c09803)) (.fork (leaf 0x15a2444688b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xffdf825e)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b634c4d85b)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x125643274))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xb8d6a236)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1f61ec3583b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xf15db256)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xde1ac3384f) (leaf 0x13f677282))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd85a9248)) (leaf 0x1de2bc5588f))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1aa2d44e895) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x133836)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 78 [77, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 14 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(pinD h 7 0 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 22 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 2 4 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 18 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 11 4 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ca1d432863) (leaf 0x1388c0))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xb0d5a2b2)) (leaf 0x17e27c4d81f))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1021e43a869) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe9dcc252)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1d239454869)) (.fork (leaf 0xfa1b43584d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xca15424845) (leaf 0xd0d9a244)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xea1541a815)) (.fork (leaf 0x14224446889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x105603262)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c23746a89d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x11e80c)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x7)) (.fork (leaf 0x12622c41803) (leaf 0x14c868))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xf95eb25a)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1e61cc29833) (leaf 0x144e82502))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xdf5b724c)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x2023c440871)) (.fork (leaf 0x1762744d893) (leaf 0x2bb))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x110e1a268)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(prev h 0 2 (by decide))⟩,(up h 79 [77, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 16 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 9 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 24 3 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 20 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 13 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e635c698c3)) (.fork (leaf 0x1be17c2781f) (leaf 0x1358ba))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1da3345688d)) (leaf 0x1b627c4d893))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x146685508))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xe0dba24c)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1fa3746689d)) (.fork (leaf 0x1d21a433865) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xc4581300)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x6a054)) (.fork (leaf 0x13224444809) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xb215422815) (leaf 0xfbdf03de)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f23646b859)) (.fork (leaf 0x1ca1b434865) (leaf 0x139842))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x11a804)) (leaf 0x3785f0a013e2684701e))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23d4728d5)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe214427849) (leaf 0xecdd2254)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1da1c43684d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x123896)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xda19416825)) (.fork (leaf 0x16626c49883) (leaf 0x153876))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x1328b4)) (leaf 0x394368670cc1963084504a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 13 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 5 6 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 21 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 17 3 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ee3646b897)) (.fork (leaf 0xd619c31823) (leaf 0x11862926c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ea3946a8c5)) (leaf 0x17a2744a81d))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ea1d432835) (leaf 0x14c691520))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xe65c5388)) (leaf 0x16a2cc52895)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1d61b43582b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xa611421803) (leaf 0xcbd9031e)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x19222424809)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1025fd260)) (leaf 0x1101c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c23746d8cd)) (.fork (leaf 0xee1a433847) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xbcd722e2)) (leaf 0x1c22844e821))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1f63cc758db)) (.fork (leaf 0x1021fc2f83f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xe615429813) (leaf 0xf45e1258)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e23b4758cd)) (.fork (leaf 0xfe1bc2782f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xdbdb024a)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xde19c27847)) (.fork (leaf 0x1ae27c4b893) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x10d613424)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(prev h 15 4 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 7 7 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 23 4 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 19 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 12 4 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 26 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xce19431823) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1da394568a5)) (leaf 0x13a26c4681d))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ee3cc718b3)) (.fork (leaf 0xf21d432855) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe35bf37c)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x2023846e8d9)) (.fork (leaf 0x1d21a433829) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xc7d8830e)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1962ac45883) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xff5f725e)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1ca19422825) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xb7d68236)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1f61ec3985b) (leaf 0x1498e2))) (.fork (.fork (leaf 0xc214426811) (leaf 0xf05d9256)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xe21bc3382f) (leaf 0x13e675282))) (.fork (.fork (leaf 0xd214424809) (leaf 0x124898)) (leaf 0x1de2c45782f))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1622bc1882f)) (.fork (leaf 0x1aa2744c895) (leaf 0x15587a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x10ae0e264)) (leaf 0x1da3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 78 [77, 70, 14] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 14 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 6 6 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 22 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 2 2 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 18 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 25 7 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1c23646b8d5)) (.fork (leaf 0xea19431845) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x104139) (leaf 0x1ea3cc728e3)) (leaf 0x2f05009d1342504601c))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0xfe1dc33837) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1298a2)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1f23a4728c9)) (.fork (leaf 0xda1ac3284d) (leaf 0x140850))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x122814)) (leaf 0x17a2c4568ab))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xba1540e815)) (.fork (leaf 0x14224447889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x131832)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fa3746d89d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12be50278))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xc0d7a2f2)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x5)) (.fork (leaf 0x20220438841) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xf85e925a)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1e61ec39853) (leaf 0x144681286))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x12689c)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xd219c32863)) (.fork (leaf 0x17627c4e89b) (leaf 0x2b7))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x110619268)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 4 6 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 20 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e636c69893)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x11462126a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1be35c4f897)) (leaf 0x1b62ec4d893))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3cc718b3)) (.fork (leaf 0xea1cc32855) (leaf 0x148689288))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe25bd24e)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xf21a433849) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xc658523e)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x610a212422843084)) (.fork (leaf 0x19226444809) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x12f82e)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be3746d85b)) (.fork (leaf 0x1ca1d436865) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xb5d64234)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xee5d53a8)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1da1b43284d) (leaf 0x1418d2))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd5da4246)) (leaf 0x17e2c45788f))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16a2744a893) (leaf 0x154878))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x109e0c264)) (leaf 0x1a23346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 14 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 6 3 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 1 5 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 17 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 10 6 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 25 5 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xd219431845) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ea3cc6a8d3)) (leaf 0x3705e09d1342504601c))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xfe1dc39867) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe75c738c)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1da39462865)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xca12422843) (leaf 0xcdd94242)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xda1341680d)) (.fork (leaf 0x15e27c4888f) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1035ff260)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xde19c23827) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x11d88a)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x2022043e879) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x12d82a)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1e61d439853) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xdcdb224a)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xba16c2a853)) (.fork (leaf 0x1b22644a889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x10e615428)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 15 6 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 8 4 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 23 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 12 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 26 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe619431843) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1de3ac578ab)) (leaf 0x1422744681d))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e638c698b3)) (.fork (leaf 0xfa1d432835) (leaf 0x1458da))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x128820)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d6394718c3)) (.fork (leaf 0x1d21a432849) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xc9d8c240)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x18620c21803)) (.fork (leaf 0x19a2744688b) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1005f93f0)) (leaf 0x388390660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b632c4d85b)) (.fork (leaf 0x390360680ca18822024) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xb9d6c236)) (leaf 0x1c22844f821))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x104a07) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xf25dd256)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xde1ac2782f) (leaf 0x1428d4))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd95ab248)) (leaf 0x1de2fc578a7))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x20230440841)) (.fork (leaf 0x1aa2d44a815) (leaf 0x185703604))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x10c611266)) (leaf 0x19a3144684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 7 3 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 22 7 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 2 6 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 18 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 11 6 (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 26 3 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ca19431845) (leaf 0x11e635270))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0xb1d5c2b6)) (leaf 0x17e27c4b81f))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1478de))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xeadce252)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1da3ac718cb)) (.fork (leaf 0xda1ac2682d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xd1d9c244)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x13e25c0f817)) (.fork (leaf 0x340580a012223846010) (leaf 0x152874))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x105e04406)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xe21a433865) (leaf 0x12de54278))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xc2d7e23c)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x4e01c)) (.fork (leaf 0x18622c41803) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xea15429815) (leaf 0xfadee25c)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1da394668ad)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x145683504))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xdfdb824c)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x2023f44087d)) (.fork (leaf 0x1762744d88b) (leaf 0x2bf))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x11161b268)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(prev h 0 4 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 16 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 9 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 24 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 5 3 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 21 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 13 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x72c12a414182821af22b8c807048d15be3178a110c5915b63b984e68ad71af450c86ba8acf254c4aa89968ac7117c4f284608aaf262c0dd85568ac307dc12845578a2214122a6c985066a279c1984335866a261229fc29d0a7d152e2d388f50d7914f617082db048114ee22d84630136120c12741d9905607644184535826611ca292c98b0e3613c64a0892489df1c2c388847089db099c0e0825a89d70a2c33b869f0cdd139e0da825c89b3257c49d890312e512ee3b2876b132d12a64bf808504ce030a250c63312fd127e29984fc893b22244478996893714d44c14471907211c2248c86d10ca265a247c3e7079a122e1b4836b0481103e207881908e320f412844698c6e25fa233c95112821412232c7f30fee091a21ec983041a273410443278bb60c9c21cc3e712fd103e40a81dd10311016202840d86c20d74120440b92fe0fc403d80be880f14cc4c1440585ca0c921b3c36706ca0902201c33b0682093a200cdf11c010c261848c5287ff0c2462843fb8612313a1f9c30918990f261848c4a85470a8c5b643c385462daa1ddc2a316d10ee61518b66876f0a8c5b242cb85962d7a1dac2cb16b90ea61658b5a873b0b2c5ac439b85962d5a166c2cd16810e661668b3e872f0b3459e438b859a2cea1c3c2cd16710dfe0058b3085ab0b5456f437d85aa2b721bac2d515b50dc616a8ad881e703cc55f42cf859e2aba1b7c2cf15590b461688aa085570b4454f42a795220a9c1558a8286c70a9c53f433992fa1e92194c9790f3d0c9e2ef85db06390c961ef83cc864718344b58750863b25fc01e80be86171bd433d86c2812302441204309988e0004624430780f601c217cc8a71152091a17bc30f00a60c5a17ac6c314061b0216bcab715721772169c5e913110b3659a828b166d0b2e5a98b55026b04d44c142af968627245a242a996de1a6c5b842a396c20a4c5b142a196422c7c57a89c115ed002e0058b1b1615002e16b82f505aa2b841618ad305a62b0c1678ab5059a0a8c15482af05960a840058dff1bfa2912005c00b14a50a861508a6085970b2c53542af855e29e2154c2a915110a8e1518a98859b0b3455342f595c62bca16bc2d5058603cc5838b0915ea2bdc5718aef15be2b4455f8ab713722ae2153c2a714da0a0c53742a7854e29c216acad505222b5a161c0f305a62b02079c2d505ae0b0c15582a715262a545468a81150629f453880f314dd0b5e1688aa285ab0b3c55842d385a60b441668aa485a70b3c55942d19536000c54e42cf95520a1c55542cd85460b0c54b42a385520a8c54342a9855e0aa453b42af85960abc53442cb85960b346fe8dfb14850b360058a5085970a8452f42c385460aac54242a385520a8c53a42a9855e0aa453342af855e0b0c6fd8df914810b0e0058a4e855f0a8452e42ab85460a9c53942a385520a8c53242a985520aac6fc8df7147d0aae0058a4c85530a8452d42a78546298c15382a91bea37cc51d42a980162922153c2a114ad0a8e15182a71bee37d451e42a78016292a151ca59054325ec52a400b92ee291a004c0091402002a14fc00913fe002a14ec00913fa002a14bc00913f6002a14ac00913ea002a003c00913be002a002c005134e001a149c005134a001a148c0051346001a001c0051342001a000c001133e000a145c001133a000a143c0011336000a141c0011332000a128c97d12f2264a127c97b12ee2642123c97912fa263a120c97712f626320fec959001507ee44c800a83f3225c00541f78f66001a0eec7b1000d076e3d7800683b31eb400341d38f56001a0d7c78d000506463c5800283031e24001417f8f0a002a0bbc691000d05c6347800682af1a34003414d8d16001a0a3c687000d05163368002828719ac00141418cd2000a09fc5ed000d04f62f580068277171c00141398b8a000a09bc5c30005049e2de8006821b16ec003410b8b6e001a084c5b5000d03de2cb800281eb165400140f38b26000a078c0070b220012077c0070b1e0012076c0070b1a0012075c0070b160012074c0070b120012073c0070b0e0012072c0030b0a0002071c0030b060002070c0030b02000206fc0030afe000206ec0030afa000206dc0030af6000206cc0090af2002a06bc0090aee002a06ac0090ae6002a069c0090ade002a068c0090ad6002a067c567001103362b18008819714f400440bd8a76002205cc2d7000902de16a8004816b0b4400240b3859e0012058c2cd000902be165800481570aac00040a985520002053c2a700010296151800881470a7c00440a1853a002204fc147000902760a28004813705040024099827e0012049c139000902460868000811f0424000408b81560012044c0a9000901be053800480db0294002406b81460012034c0a10009019e04f800480cb0274002406381360012030c0990009017e036800080bb01ac000405b80d2000202cc0650009015e031800480ab0184002405380be0012028c05d0009013e02d800480970164002404980ae0012022c055000900fe0298004805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xacc20a82ac825f0a2c0ac812f021d002600485768a6b0a1c2c444e992ae14d44c14299851e0a62273c26709cd122626a829709120d1c274446992fe18c450684688333095c4e8825a82930a4c242812b033204740a445058bb20a4439e884d0be114064c5850513e614020ecc1d9131102b614880ac91f714144c544fd89fa262a3c3c0070f0d1e3e000878e91ef0a744ad47b5800a1ed22b2c29f0ac9030e061897e8c5f18bc4bf462d8c5a25fa466c63112fd232614885f0906720cc4c44835906a262204ac2d312f60252457c001055916fe00185be91370a5444d48ad8516043a450c28700e1031e063897e817f02fc4bf40c1818225fa062c0c512fd00ae141802a85b3001416c48998526052244bc29709d119be145866e840f081c4c142098412260a102c20513050a9600382a48417082c4c1432f865e261244ac29f12e50cde19b8984865b0cb44c2483190622622415c82b131121a6493898a90cb24ac4c5485d9246262a42bc92d1315212e494898a909324944c544ff89fe262a324c6491301211614385c88c9b19344c046438c862602325c64b1301191632289808c8f191c4c04569801215a21cbc69911ea1b021bac6fb11f61b02168c39706ea2ca459582a116162c4457d8ae305a10dd61ba884510920dd457182d115fa2b941b8872905ae0dbc155874906c629ec4d68a7c90930dd457b8afb15c60b42422caf515f62b8c16846379a1218dc685482f87da21ac1e7482d97421bf45d1441d883a0902406c84b109a265a403c057049d1fbe46f8a2911ad1d263a48a8e8a27144c6e247eb8a26370a1bac375162d0b5e16b8aba8e531ca456447e985ba26123ebc1bf0e291f366cf84e51b411f2e0f489cb03d91ede27084d513291ece3ce881c8f6332dc1a18cb88e2b0a1c1b087148f5f342441f8d0a8f5b26244488980816b0c3c05a83108f5710341f183d28f531dec2d786f28f4b30b41478c2a8f3f30045ee8be48f1b262c46488cd124910e618b89ab06250c7621c831c8f17260c105820308f601943464789927624d44cb478587a227ac1e54783857a148c22d477f907620dc4cb477d8fea1fe424fc49f13151d2e15c848308bd1ace4bf80c71356030a354c9290fe91a7e4c1820f0415166634f86a5048d0a3e147898286ff09b412b434f82aa095a199c1230cc50b362d982cb86662612161c6b30d6a091a157c2830b310a8e35786a9048d03ce65b834f1971002e157874b05460b2c1678b51059a002c57180f315d60dfc1508afe80170dfc15082c316062c640058b328e970aa45bd42af971a2e2c3a582af16f91d2e1678b4d076a0f0c1ccc2a916f10b3e1cc874b06ea2c6416782c316091d2e5978375162a2c2a1bac2cf16022b8c168c2a715cd0b3e15380f315d90a9e1ba874b0efa0b3c1688749054d1df616b8abc8e971ca4565474993022a342d98a8a8e7f30e40038c3a8e7731cc0028c748e6f32041748c828e6b260469e85971a7d18ee6ca84cf1b2d144e31d8dc10a2636fa31dc63b13150df66f0829f1bc50b566f480091bd50b0e0798af105aa1ca41618ace81e70df439a82d701e51cd63948acc85af2adc16b897f010e2ae2399c98518ce0b2463242038406260a119cbf104662fca394cac505a62b1a38ac07d00e11c4e3cd881c8e23168c362470f90fe21e44cb470b80020b8c385470d92ba23cc46c470b85660ab2377c89d11de2372372c5f50b3a166236fc7ff0ba21722246cd7b091a35f21adc813145e206a1aac35b06aa093a36dc983025a19b236cc98b124628bc495420d841a260a369c8d9143e2382281c50313151b464c0860d0d9f1dec32146cb913e2284123413d9302191c09e86c98ca209420dcc1b70372090205cc31705ee118c22d80b90136093a31ac63512fd1ae64dd81ea8d6f084408d81ec8d4300dc06446918a3608540f4468f8262080a088c211036e04440f6468d89061214127468b930a0cdc2cb89808d131fac3f782508d0f1e7443587fb127a2052342c819144e206a09ec9810c8e04f4321468388060c422b0c989106a1584415466d8422082a335c213049d19a647a88f7057a0c3a333c705132d199647687b911b1198e0f389b503d51986242811d08bd1906242811d08c118fe3328667132d18f62fc88628c7736fc6e089428c731bc450486ee8c6f212442282508c671ee445388d88c2320bc4c4433186622612307cba7177918065f8821717e517f641a8a0f105d17be37a86930ce21b022f6c51903d5050e329870b0f0d05060a181408bd719e433745e98daa1b6c35f45c58fd217122eacda9052e36aa2b6c75f0ee615b42e3c9dd04ad158609f85608ae70a242b945c58caa226a2e1c2510f2e20722e0c927144624b22dec3cf13de0f2a2ddc69911b90b4e16989808b73336c67745b79a920a546a545ab9b9616aa2dac9f10a0915ee2bd8dd48b5715ec6e94597912a26222cac6cb0db21b122abc4130aad164e3248a090c9516463af86a30b1f1afc0ab86bc8b1b1a8c4b488de8b17261426d83328b1317cc2e445878a2a140a2abc98b0a66155a2c2c8dd1472236a2c1c6bf0b031bdc37d89968afb0a5c2be457f9af6121c6be457d896211fc26884e88af7373c14e8dd08aeb15d44c045798e421c7c1234571901215c22bbc96512e915d63218a110c8915be2b7897e8ae7) (ReplayFast.packedGroup 6 0x11de23b89e708f5294641e85e51061293e6b18d70921b244448688d8941328243604a4d87320f0a525c12103c929262888506948b229c5224a4791ea2362522c7930f1d09ce139826d11ea0c2a521c2f105d60902520c1c7039209020dfc1bd037e090251fcc55057e315a500c481140104fe41a813f105528f63ce88b48ce309c413189948cdf19c43374a3b909628e443445df8bbe176c05f40fd96422c7c07e8103049d28de3378246835306a444b4673848e19cc3374a319a02345a039c073114128be68b8d28944f057412a410d821a04243224a2387c60f32093c6bd024e1b0a50fc8e911e6265a50cc59911b128561cb8a09942a1afa502cd671ae63602500c47f132927fe1e889ed079927f65e78be493f7174c42249f583ee20ca4f8c5d9103d27be2d0824693d711fc26b847a939f09544e7825a8c8f193450786468b87103c23885d90b85279623882510f2e206a4efc9810c9e179432449db8a2a13fa4e4c79d129e20524e1c5e71089134e26984ae938325fc44085a712fe176c3b4862e937f098c140825a935b1d7c4d649bd80de01ac06249b9848e1a9c15749b78396247a4d8c759135b1a543a846ab92fe00d408180c0820b041c08289948b3f167c15746a78d561a9c12349ab8512097a4d3c5a1055d22ae20b8415048110b6455842d1315269618889e30629268e34e8576934325fc2eb864f094117762f085c8883b17744bf441b883610724cfc121099a0af43c189f708b126764bf827700f202fa4cdc033125925c62158429048124b615e84cd061d248e2878506923f0a24136814b04bd243e4c5893d113a2122484c6051089228e45188a5048d13664358814853f21cc14f876b09b1240604080c287e7356469a83f2909b343c69047a7873a33fa3d2cce319fd1d266718cf88e7f32f4669473d86de329a39dcc93194d1cde6498cac8e671cfc39b472997ee302a388cbf718210e6e1cd8be08dcb2f2c5f0463b97962f9a1c3c38717790aa61548b988bab2e045cc45cf85522e4a2e2cb8117250f261e489231a450f261e4891f1a210f261ce890f19f50e761ce890919c90e761ce890119a90e761ce87a5197d0e761b7873b19510dbe2e2836f073a0f2462e45c58e6632521b7c58906de21346114589876e1d2460643b7876e1cf45fc43b787361ca45f1439b87361c445e6439b870e1b945df438786ce0edc5d4436785520e6c5ca4307850e004c1b3830685530e1c1548b828abf21f414a85c482871d9c003814280e30a1c03d81c900e1102640485cf050e1c742f38588880325c43d340978812025a11bc55f046d0a9e153892c85af0a9c58882d70c762c9a1c3c2a7070e100458945138baa144a492c9250a2524a62ea89289333249449449939af2361a4c8cd771b0d263e6bc8d84931b35dc6c249879abe35b24becd5f1ad525ee69683fe92f3341c68e49779a0a34724bacd071a3525ce6828d1a92df336c678495f996633224adccb5199525661dd8c9e8613305c184495798320c224a8cbed180525265f78c04928b2f145eb400b80162ed24a1c00b176524b65888386854f24b41538ae8925b2b9457e42d59bb20b521e1cdd705a90ed66ec8ddc8733375c6ee42cf859e2e721b1c2cf1735002e167800b173d0b461b18b84859f24b41cc83c3076a0b441678b4e925b0d8c5c4492b86c62e1a16acddb05a915ee6e6857a8a2736f428949299b76144a3f5cdb90fd5249e6db87ea8bab364c2ea49259b22175236fcd8f0dbd1cd66c686de8d73362c35c43ff9a760ffa1fdcd3907f516de69b85b70e6a350a2dbc5b71a9d248e686891f99ee243e670890999a2240665d87a5994a1cee3998c908777318c1dd43b998c20ee21d4cc5f07511cde62d839c8e670f2439b873b18b21ccc634473b8e7631da39bc73719090c2661483088717309c1c54371984a0dc239fcc2106dd0f2642683c90e7e307c3d28c2e8e7f1cfc61e484d98121d265fa873d97be1ca65e4871197761b965d283b797220e6e1548b7e870f2c9416b42a98c760aa41db839b168e2c8c1c342a985522dca31dcb0f08032b9457c42ab94fa0aaa1beca7b05550b5620082d506fa379a16ac2d51bdd1006200863b06fa379231dc2d51bd917562ea8da70c7636722eac5d51b611b7e36f8da50c76366a36fc5d51b5d1ae635c8da30c76366235cc5d51b590ffe1ff87351a8d0ffe2db8d5287f70fec39a8d4487f716dc6a843f387e61cd46a043f38b6e35321ddc3bb07e61ccc63843f38e7631fa1ddc73719190ee61dc83bb0e6631ba1ddc73b18f90ee639b8c8a87530ea41dc873318d90ee639d8c7a87531cdc644439d873a0ea43998c6a87531cec63c439d8e6e321a184c309073a1e9461b439d8e7e31121c5c3ff07161e9461a438b8e7e310a1b8c3fb06e21e9461943718e7e31021b7c3f306de1e94618436f8e7e30fa1b1c36307760b445a583a886c70aa45bb42d785ae0ee41ce838b16910b5e1548b7485570dc439482d706de0aac1b187488b5316a401e897e8d6f34cc1f48d308b2f165c4c04667907620dc33384708d53144429386a88b9b099409081ea8b930a1c2e685c88cdb0a1c03c8070822f237c2728984821f0a2c20b8117021d18c637c87108be30a1c2f986de8237084408d86b90d6d17ae14186e48aef0a2c2f54129930604a433642ad8002))) (q (ReplayFast.packedGroup 6 0x1c740f4823b13fd14d64c487f71302179c29a84a89247262c2aa85028a6b174429a44219476262a09bc1b51305000621080010aaa260c0e585330826248a000c983036a26243f88001027604dc58389808003262c00082f90c162602000c9831316259c4c487f1000217e44c0400192fe2d8403880c51282149401e88570a7200c4000494d929a22525b1c6810cdd29c60e58a7096c3099c0f44421884221bc565442193121fc44318967131615740e08b60883f107c21082408003260c103898105460004098824096c3262c27f89f90a052d7e13281e896bb16a435e4b5b8d961b4a35bc6b712f92d664c487ae96af018403281e896ab25fc03f86b296a7344c5a8cafb1a4a16da5a7c06d011607a25a6c06900de07a25a5c97f0942280c31a4a6b8df229aa5a4c7c5062e2abc4c24b478042007c07e897f157a26025a2c94b112928be6808a2f07f5213642683f2968721bc4314b41890a04b423b49fb829e054c12049a9935225fa080c46513f503ee50080fb02021a3259fc5a70ee61af205bc0b7049d2cf60f2806b03d52cee5f28bfa956b169c55a41ef8a4602140f74a058e6a2be45024b39808a030259bc19d030929f64a08a7c80131e04004466b842219aa059c473016611ea59ac905120e1dfa599c98b0a6606ec280480190022014123436586ca2cc615882db14ed2cbe018830e94db12d45364691836a1a422c9c59313012cb6015824096571a5c2ce82ae8927124c4ca49e18d2e17aa189c31313c20c42591cb230a7d06ce25b8682836306c40d9899496532be46b34687810a1a1a45cc8b9164f04c423b441d8bae0942043c08708392c9645c8003049d2c8e41f89888d070b7c3414b1d8232079258dc795127a207205cc2bd01712c6613b81e4962f0d344ca4b158f8215e2589c27d03c92c4601b8310961f00f42b54b09806e093a583c60713852c164c585391312200c4254b03817e01a40604a698ef229a2269c4b109a51b2632786c88133079404c81e896030adc18b4aff8cfe23bc35e49b18ef626c254fc28f0c910b26164898494ff0a845854a5b8a2229c2506c40d1445221e2aa890e90fb21f4443899692f7250453f4925941a205a2e7c7cd171e25fc52d8af70b9e20b4307437d86fa249235bc6b712f50fce54f86b707e51ae61be86b88b6f1adc2db492b8f9a24aa399ca3f0e650dbe3e68a3f05560dbc65643a9947e0ea21dcca3f0771256651f895886c71f341b142d18f9a0b42154c2ab0f9a0aa2167c7cd059d0e761558a3f0f9a0e7467c473d85561f3451f873c87371f34155839a95fb0aac3e685ce8b131f341558588876f0aac3e683b718150e1e3e682ab070d0d9e3e682ab06cd0a863e682ab0541251600589448f4f1f3451f82ab0f4d26661be89988a270df4289492986fa24a236fc37d0dbd1cd61be8734930f2a7c4c3497d953e25f21fdc6b707f50ffe35b8d2f07fd2bee54f8d5a95f32a7c6ae45ff910e22522fdc5fb0bfe0be2579c13111592bc63ad8ad895df05640ad824095db25fc1f3804e95d7093c34682b908b92ba6099820a95cf17d435782ae95cb091c56a87931029167e2fa86af0b3d2b860b0816304812b7e3008bfe95bb2394475899695b7260407585af0279285e31885a30df2285a56cc77b0d5a1d424d4c0c51352030a56bc817144a206256ac7fd0ffe091a569c6c5142f285c35f4ad192fe0f9c567c031017d29f64378a7c959b00c44d24acb92fe099c3594ac9859220d2563c341006e0c52562c55d12d20662561c2e305ce0902560c26703312afe0a7837e957b2c8432b8b1e95771dec3794ab99146091c3ca88b4956f167455ac7690d792ace15587cd06ce20b43074ab1913a259c42b4aaf867a0cfc4ca4aad88060b1419b4aab810a021c40a49b592fe03044da80c494a329444c445ad8b5a166c1574aa980fe084c0f64aa7824200ec2668184839b1c644c181cd05120972552c9850f623312551c7b119812a6e2bd89270b562a6a550c5110382198a50cc8f514312a662ae85550db1250e13385550331002e3e6894315422e3c0d08a9900152a861b1800a834306845be4a9f9aaa10b46ab47cd9686048c5a2437d8f9a2612155c2ab0b520df254ec88512fd2a6e6ef82d495330b441674a9780c601840614a9582aa2a4e26d84ae934f182c2d889a69523136c2394a8f82a6282a1bbc38306ee02fa45dc043005a00aa45cc8bb11720942546c15d02be2362151c24705462a2e30585b1055d2a261f183d6950f181c3058246950b1be450ac69914292a0e0ee81d31069282e017802a82171924085864293eb076c4fa48cd94162332540c6530caa265a53fc2bf14fb176c40a4a0d941a2072020c02d008200aa53dc8ff0cfe15aa15ac2b514ed29e634c8a6e8ce7091c15186810ce529de16388ae94eb00cc0154a738a12141a1a4c349049d29c6299850694df1bd433d830b140e1b12039c08d00e529b62588994944f0a245134a6b8dea0942534c6f70dd9299e2bf8d8094cb0b9c1718a4094c735c46bf4a6189920b5a52fca010a2e14fa16bc51d0ac90a9e67e8d1285430a9c15082d6889b113423d4a5d807a169c05f4a5b86fa00f41554a599982295e64b8caa809f030c02780be83432e840d08ba294ab287c35f46678cce226c4cb467385f219ca2fec5fd1311294e29c85331475) (q (ReplayFast.packedGroup 6 0x16dc1b842ab8b6e0aaa399c5b70e650e2e2db838a92af16dc4ab43098b6e0c2239ec5b70e792e464a08814971b288442b4b8b92622a025c4c5f910ea218a5c3c8ab0d1a158a5c2c41b096e12ba5c1c861079909561448254970309944d544f193161fec2784b7f8eb61d425bdc11f090a11825bcc7af19e9125e29181e4892b18045fd4349892e1252079ccb7197203cc1a44a078d8a281c36149e581d603bc4f24b778eaa1d844cb4b7594d619fc17a4b7392d62c9638c89b0892b12545924b71969a2d525b7c21103d518be0f581e704fa021c3174b658136118a5b0c5e70c85107620e840e8bd720e42f54b5f8dea1b025aec215041e26525a7c0170022122a54cc5e30b91045e26d811694071c6c38e82468d1332dc3448cb88947139425188de934325fc54c8a03134116de60e827d18350b3e2db82cf13ae2e5a167c2cf175d275e5d08ba313ae2e3a5a4c8a3146d196632c865b04a1028e0f280a303cd2cae0db842715e52c1e0428277160b07940f1c9d903c52bee4bf82671605067e3028609048d066e0cf819b13292be644e8579125d2876127866b010602b65a68b4f16ae02b2470c8e1143a235a578c26d0b8f171c12c4ae987d220624d5c1b513552b6e2fb87509597344c68a87af19ea1d2255cc6f50cfa1b0a55bc8910b2e0f3a2d9c5b313012ac604281e49017202c4c445eb8f36249206fc0df0bd50f961f28994954f099c12b4a9992fe175c3278634937707ac4dd81ec8bd716642f5494992922f745f44a7790d61fec4314a618f86236251fc267130f070412f497d8a4e24f459947cd8c0a182417c412f823204ba1ffc7bb16910fce1ff83f287530ffc4be437186e20ea21b1c363175d16de1678bb087e72be44c343c995f235a21ddc5b71a1e349a155c3f3147e0aac3e683c887730ee451f83bb194129161dc8c9c94770ee464d45b78b6e2bea1fdcd2b07f51dce29c898289cb13944c2427d84fa1dcc4bf49e1927a2ae229ac0150a6904060708100936f17dc57849a78ab2099c0ae89aa92471fc42e98b06856b0bac1ae82b48013241c00448878aba221a480c533160923464c1853915d11a5e34b89a68fe72ac44c547c581d22b6a38bc277154d17563dc8a448b3f15544db44a98e2e174c484430792fe0f8c25442ed801a0c1a036c2ed00d910a63df859e86cb10a41b244938b622782246cd7b1afa123424943ef87de2982194c2bf06510f5649585d4870b24044bf40018002165c4c4838506e62604448898505ba0f4a1d7c795103d0e8e3dd824b16910e3638e871b07131f0c3e08246849713242608994847f2504425423b884a109c12042098e322122066c8af0481022e49e898a80db109453b4001930606d4044806d070a033411d80c300020ba44c1898907120e341d783a30756022c0338373114226045a7843d051a0a0411f898b0fea10243e2855d0a92092c4ca826b130a08244c28283048e1ee455784c1062d08263f9898b128226243fa898302620824103842d098908264c4898b0fea09ac4a0898315e604c409182070a72215c10488bf11a222741ea8ab68fe709044558a768f8b0ba41e6476d9a520fea262c53910ad09ae4c588a90a4908fe2aa83cc8477000406682e9070a022c0338373047610f411f83cc847708ec1e64209931211941238191106903364c1800113120e241c2838d075e0e8c1d5806d0116019c04483730fe228ac3e287c30f8226144c08209039614cc21e828d05021fcc13580cd0476179c2e98b070a06246c418426b84d6150c530426b8f7626542608b48819b1f0c3e082470f7626143e284c50eda166433b826b0eda09c4066897f10de176c5b6856e898b09bc262486982b620a6026802a898b1eec4ca84c51691131e1348261132909ae4ca8aaf16920c542638b5c841326244c187f107120e141c6898b1052262c4c4898313021fc443485390412179c4c042099246070c38e826b0411248e2f88aca90d3262441885e7130120a612382f90a4a06d421e87f3836a09ae146826a8a6b25c453b43d5898611fc2314137913a24f442b400186e60224033808b00da0eac1d183af071a0e141c48001131204dc29a882916ca26044c283d50fe60e342d8886906e60e144c189230b6217d4595492392fe030c51185550476262c10487f50a7228ea434cb6113c225fa3f9c7f304d72d844bf81e903ce2d7c134826b04c2048c4ca86990a962abc18a83170b52131c2b547f39306262454c898313121fcc491853913121fcc41a81af0a6621a44c5492392460be44a089ff0aaa15744244a99848e2dc45b78539153227fa5b8c9230fea0be45b885250aba27fa5b8c55513fd2dbe4548533131521a64a0886896db169c2d4830e87ab0ff42a783d496d71fd44c54b698b3a2bfa5b2c2dd130928ee4a08a3a8b3f16c42cf4ae78b622b9a414c13713060dcc1c68b6913120dcc0448067011601b41d7838d070a0eac1d18389000204dc29a843d051e260c4c0898505020a3445087f516d615542ae85590a9208ec4ca87b7169e030c4a0871b16ca229c42b86d30a72081c0988a4316da260416488290aea0cfc1664b6d948a133c5b34b6b86e60224033808b00da0e341c2800113fe26125b4c98b0a66248a5b3caaf062d2d9612385b113c114d64c189890fee26042f38831087a14e429a89851246) (ReplayFast.packedGroup 6 0x269e3068b7281bf036c06f410181b6040229ac0110a691f1e0da89a68edf0ba43e345418ede332213fc54104fd1a4e3498b628947133c25142b5882a0ad22eac7fd0ba90ce61648338976732fc4c147339766260a394c7290e6528166808a0485870b0c5d788da99372c8458f8c9b01f928be6798a2e999f0d7c1f189fe999b144427f4ccb9a2e33cc68042c1858222ba5a2c88316892e060a58b80876f0edc3994cc991062532661c20300ca082a660cbfb0e2132fe5ee8bb286a30d4433549c58cd6271265eccf319f932ee14984708c9b2604075864c99730d7c1924cb790f6265a5ccc265173132d66748cf319f932ce1f1840d13fd32b6448873c8fcb1f943ec8584919317944644a4b8a22292a40dc83d1035183e307863a8e530e6c30087288c7b259c3dd88910c79293639a86b9149930be43785f9185d32a62f38592854f0a9c1fd4c29998630a2653c68d08ed32962168413193d31de1f3831898cf0f7c1e948f18482290457945ff92ba23c43b785fe94eb2b0c53a4a5994b2319a4e3cb21163e31dc07e446388c6271c22e427f8996142c1f5827f0ac9328601d84cd07ce2b0c18c4c9f931625a41044c9d8aba155442489411315324e64987329937001432c422393f6095a10fcbf117e6087c1114495892a260a64ac3c91ae5324e63687288e17107c3854c91991e261465187b118a1323616e8984991732ac63d41079642041c58f4c89899e161207fc0ff01f5321e2678c029827304c1c54c8592e22cca0f5c12103d5320e01d8c4c97572eac5e04a3591b628d446b4c81829e043a580c33b160131fe08a8af298fb06b45574c7b998230a263cc98b12821c744244c77852619621a8c35116b931d62e2860e98e707cc0f64c7199ce33f216cc33b05b127664ec8204938b079c4e281e898df183c5e84c6d8c1e1b923f5c6b90b571fac2d54add95ba237a635cc99195531a66608c679852339a551caa3185130ce49e8c3298cb33f45a94c0f927a24ba1b8cc0f06e1318e127840305b131863078bd117c92a6e39a8a9a89e3262c50184f098bf147c4ca4c5d836a146410a85cc98b70b741f28aaf062922b616e88ac98b3296461449af862e26bc18a4a49883e29222c4c5890e65315e37a867d0d813156018802a8e7b21ac3dd88628953179c25445b78e7a1ec42db4c5387d61592628c73b0b6d313e41e8ad6989b0f9c1874c4b92ce13c2104c98b12820822592c969164929562c08a549893168c3288468988f169c47a858e988b1a644778ab89887136c4c246c58dea19ec3624c418d9211a2597c3e7165d30fe37c85a30d7d30de5c78c3694b3328c4c28c8f0f622962442c88510de0f3261bcafd186d30f623885d70d0930ee442886f079d30e6140825e9393176c4e442238446093a526c5130fd6293261bc82d0c1d2a8e6518985193232ac5514c35841e0832619c79d10291c262f5841c8e071c0c3848250965704545954c318f2a249229cc5390a66215a116cbf1045a2fca326c6c90f8a16bc507864c985f0e24616c89110c5276e4c5835f13b530ae0968898981b234c46a884897d722045724bd98e361c745724bc58a5629ca5dbc73d0b6d29362bd85ab1499249e49385aa95c7262c284852b11f52ace284850b13290aae5f58ae3176e0aaa2e7cae3176e173a39fcbb715c62aca2dbcbeb0e7d0dbe5db8ae30b6e0dba4b7cbeb12dd16e65f585b885532b8c154439d97d62b8c5db85b707391cf65718bb70e790e6e5718bb707352bf65718afc8b132b8c5db8588876f2b8c5db83b6870f2b8c5db838686cf2b8c1b342a195c60a82307cbb70c1d25165db894480172edc0058bc517b11e9e5f58bb715c616dc3d3457b981a15ea2d5cc0d0b5530a65f58cd697872edc5e14bc1976e2f02613cbeb19b12d9e29385111091272644089c8915b0f945b34125824a22b222fc96d0c061d4205ec45b017a117a54dcc0d12522a6a612c0071329308e0028a6a984323bc35188d88e231c441b84c1f899e236260ec119092d02de4b885068113022402b80b69837100c4d24c198b4a0942186c4cd0619305e4c587fb047d30460908496981b371c3b98dc897d733344c487f9199d1e7e5f5879e835f0b240d78338981704d43b98476981323d42c642318d4e1dec3a842238446260a116c231045a093a5dcc7f110de20625dbcbb703862ee256fc98317ba2fa456f4c0587ce0f32601c4631396117a600c66b0f952fe603f87ca97ef00e41a0831297eb00e43414bef8aba155442b4a059a2e28125f6cb291ae52f9e1f88b2e97bf0fc45ef4be382362f5a5f0c7290e6506ce127803703652f7e01b831897af19ac127808303d92f360a5826d039907ae28881ea97971fd44c44bc98ab2289a5dfcb21163e197c32e89969003091c400878e977b0db41e54bbb95c626045858abd06cd2ed6335820c94ff2b8c53f4bb397a22f9424a4bb1947632ba409c8810bb6204a502c76d14092ebe3dc87bf048d089e2018227155d1ef608f81e68d2f1ef434b4ba9810e021440b4ba788e22084413810a91bb237c51588dc974b15545534b9f87f20f741e74a7d857e0af453e474b85721d2c4e5846287cb0f6c1f24355996e0d5465c4b9d86e22fec6074b9b96a2358a5c6cb8d10b92e564378b94973306d412e4b958bb6207a5c9c5db1721043e098810e86e3)))) (q (q (ReplayFast.packedGroup 6 0xb445be89d51745059634d816493b707244ed4c2f910233825d9c7f1185d296e0dd8a5a870f0e1c5d94bd9802234f24f9c9f319a128ce3f88cac945b1c646a544b385be12ca142c28513050ed62fb83b4920728b44bf4865997e25fa2c3c587131516d60778bd889fb262c2da84fc9093262c4328a33109117062e0898a855b0b6c156422b920608aa322c645130123f63b888fc8bff24ec2ff4b339666262a254c7f70951354e1ef899a9aa3260c0dc8bb49a9f181c17c484b807a02fa3c4c78910950bae17582f114820bac52189fb021d246e47a86990b0902ae44e8ab0812302ac014809080970cdc025832c87f70fec68987ae8937070c24d891b09f92e2e541825095972b2c1fd4937926e2e2a4a5c67d05e9251e4a3894b132d345627288de936734544c54335930a0cd44d98336822b048c08a856a912b1dc444a4d4d92fe013c691484184fa1d7c12d455f908222342af4d4b92d226da340c6810cea1a9a2c8c47d139a11e2102c8f50b4e1642035c06b00c208121ecc3e107b228020a4c2110291078e090852303c63042367c9810d9209442f2864a81ff26042d886090d9d03ee2ac8a2281f303ec07f80f90d1905ee3b48afe82f305ec0bc80be8a8b15142b244b98822156417784b89a93020c0f34c778fe231da6a3cad10481308644e8c20942f1d7c34a8a16976b2ed44c14d4584822bbc02681969a870b4c21e49939b66264a156c2c70559291e3518a469a5b06d4132811a98eb34b44c44ab191da1b4a423cb8f16fa20b463a468b84ce14540e08ab08133070428a80988c2320c434586109087210c4238996964f14cc5934d418ed21b12694cd29049d0d4e12782b90a750d46108821306a20d4c1ac824e97eb12fc00c801b17e90d161a28b5c9a7f02cc127453d848214f469ecaef105112864bf85db10de128269dc5db1102207a1e8c59711220f4269cc2bd073d34de3468c2b849e19ac61543cb80be0f2a034ccbf00d228b25d9ca7f12562e5c5d58bb29a6b1a545374d338b4e23fc3634d3191de236227fc98b0a22104c27f4d2f95ee1ca24fcc88113f10ede5ee83b6963301e458c4a9d869a225a1f6c3ed153918f643a88030c790b5e26582d6873b2f1c4c18bdd0c020e724c9cd6f13252a5625f8a94897312e454a4d2d8b2e277a695ca630dbd34a634682c508f918b64bf88810b4e18b2693c11f090a1172616c98b127a30b2692c12302421b02691cced01590ed63bd89ac84f712d42a2827b07692c660908b1899ef169c35f434b869633da616c8a310912d963f88c2c88b72d9422d4d21874e0e7a033c0670a7d02be19880af0659347609989829a37212442b81c311a12d2e3648b4a9a2b15e44244bf392fe09dc65f4bf18a5a082a5a2c2c709d12c5e2dc897291fb23f45a244b389661d8619f8438844f0cec1a08226869701e41204275858a11d2119c66b06962d72114cbf117e608cc116822906962c5a115c76104e9089e11582268d170b24345496184fa2582688cb210cba2c7a687c6f90d81284e4a085c28b1f25fc2fb875f0b1e284a620c2c5049d2e6e6898b9b14c5284e4bf875f188102b633580ad049d19163258a130c892b6e3af8ada9a1b05742ac84ae962708445894c35808e0cc2589c21303650a161428c3484eb21fc13a423f93161c6411f496183c62c4a13ac9611272225209bc137131507a64ca8b5d04ea07a20f6c07903d91fb63f6877e9a0f08645574a639ade15fc5314d05889211f2117c05f048108ae117822b049d07160e2866c815b01fc05641a38346226267fc5ad048d33ee2f3882a99f316cc3214cf784fa1d7c05f4b3b979e2cec1b84cf187aa20b45d54cef859220aa095c12b090a11da676c211023e198a0d3c1a3034e093a675c7f513112fee5fd838a99cb10b446b42c392d2229c45482c299ab28ec66a4225844a2262516c03b07ce030244dc5971135204e51688128fcf33144b746898f3a1f9a079c0f305221a22671c3dd14013386670841c9917261465187b119151c1e23887070efd33863cb892498a722045c943b58a3e314a16ac3b505a9337e3dd896d11b5336e3ad845e98ef25b43068cac98e70e2c1dc4c4f807631da2ecc5d9189d1936074864c9733344c1fd4b2b85122e6251bca45195d27c641e89f08d4f1a9c51b481b8bae206a31fcb210c7e2c7a4fcc5d7107a207a0a8c15116550f0e293893d09fd0e661cc83c28e032c8432c8b1e8dff1bfc380899693b731cc450458793b627e42c34cd993f213fa66bc2a10b8933566578cd3998a2f02066c48b019933461b4836b04453326245849e8b0f0d7c2c34cbf80760f9c05f4c7f8a2a02140f441059642041458f4c4989160f5a34fc2810d3d309e55581e4982b340c68b4b33882614445994357907a20ca1a8cb5d06ae0d42113c227044a2aba5ecc0ed01ce10725c1c14f17050d266bd83491af92a6e1b2840b04811c0e5d087031745264e1e48d730afe36044c98a9a974b16bc376495783822e92097c417037a04ba1dcc95707710c2618483b892b3255c4ac457b861225621dac57b07690e662bd839892df309c4b74bc3984e33b25e0cc2719d50d8e1b18bc2859f0b3c5e1438b982a0e2a5d6cbad17812be64b48af8944328845ec42a387120a8a339ca030ce52e0e0db8c7e96e731244bf49e581e227925b1c55d1705) (q (ReplayFast.packedGroup 6 0x36aa6d6cb0b054224ac1678b7d19e215ec6d28da9193e301c1848d9718252c4647a875912d22c9452386050fb22c445d74dab859e327c64e8c0717d22bc4184814b182635b46cb4da993121fd26d3c26d13e615544ff4c7397ba24ac1678b7d19e215ec3e38c728f3f1e7c6bbc26d1aed1e7e603892b059e2df4678857b0612304c3cf8847051205742734da59302368c6038da516160a8449582cf17d20c246098d971ada052c5954da596160a8449582cf13022df4678857b1b46301c1848d971825368e3e68b2498e7211c5ea8adf0e6631ca6d0cc13061135ae6b583089b3f1a646cec8f51b31366e3cf8c129b33259c3dd88d89b2f2f5456f495193062f7430089509b2b0a84495479f97aa2f443cf491f925633c46b6891f16f907360e68a7f19e20b44167857b12b22f5456f4b5193062f743008b509b2702040644bff857210e20e6ca7f12560b3c00581cd1ada2f544a48adf12b12fa65ee8983001618044a849d585a6195c4ea457b80162f544a441cd930629fc2bd8d9312560b3c4c08b7d0c02167c0058be912d22df40a5826d039a26c43e68941109226225f4cbc717a625244ac8bff17ba2fa26c9c98b1306167c5be457b94fe24ac167800b16fa301c2bd898312922f546b6814b165536462088d688b83149c28885c091c70e244714d8f8fea26226c6c26d10c92c7e590865f163d362e0dd8cec8f0f2ebc52344f787a613dc1e744f589ea13e41e6409f813e198a0e4c7650f0d01de03b808d06c2072445045698a6e15a2682c0210032099c335807f036a1f2a614ca031245234e46984f097e700f401d86bc89fb13f44c541ef823e19ac0f748af930216c43bd86468e77341445746bb93160be4625464b836a260a24bc085092d0c96009800d081a0c9231acc2919461cea07aca6b01e904264bf86350212192a2a2c97f00f22fca290c6bb0d8109e6290827907c21512567c97f010a0fc41338ace89bf0b7c0ae84de995332a44c0410f9482043c1204d878e3e1dec56d48cd8ab22a9a31ac8cd0c69156e13e875904b514ee1cc855b05a9116e15e84b70822116c29d840317bd36164c587f5047d35f647782f49af71ab459a88de89fb108c27e4d79994626143d8895e8d1f260c299868e868f0d1c1a241ed844e07b2336c1bf0cd92a2e2d785be92131c8448446af8d5e1f0c5454d7782aa171a6b9c527103135b65c7882d179535ae56f8c129897312c4c5422384ca088a07bcaef04a903d607a80f70d81203e1f689fe8b97203c2e54c378af20ed23b1cc370dc91d5e3ab8763132d0e061c1838103c935a616284830b21359e1f183cc995f144420988fa92b7256c6518cae8b8b29fc2e24d27858a08b224ac49506e12d0e3f88b4297972e5c5d540df8f86037a340cbcb0a71037606e80e101ca1c7c340481d8a4633b21f4c81d07d2349a403c07b114102d606080b5100d1a1e04386869abb104c5384cf785020a344ca4ce387d6338a612c1b504ce096a610c74b0cd52a4e3f8881c90030b7c54947a38b461b1a3c8c7a30f2220025fac6f90b7d2d465f48bfe8f0323d467b47798ef21e044cb4ab18f762ac2588c6770ad52a961818c8e908725a46104753978e18042c44739962219aa35cc8ef0b1916ae3a98738833b011c0ce81968a27328c5228caf12b62a942dc8bc11a0225e435b898d1a2e1db45948d731b021cd428983990b561ae46bf8d711ac62d446898d5d19f9046e08d84bf17ea2c0412743a59a12342c1d28c25108530c6618824699f725a44c54805900a33ea27ec98b0a6613f2699c40d16613326664898a983f19f469944a5885a129460f4c35930a100c2718c351559232620182c50595175e2eb88c899f3165c67c4d5f975e02aa472c90511ca23726aecc971ab91c4633f86c687370e6c30087108c8f191c4c04d4b9a96262a6aecc8b19cd356e19d83411439310e21d844103c92dbe08f8b6e97471a8c56d4935926a254c2104ab591fe19fc55a4b37943e24142c64a93896e2a4a4e1c4cf096e237a404c809138515c645482f90ae2270a496c3f1007624b226fc4b709be12ba579c83b1771286e25b8c43095d2326327883d11911fe63fa87f917451dde01c8b368e731ddc1914125930604cc3c54113822604920b8c11915e5055e0ab81710e711aee50d86ba89a3134423f85909aaf048c090856a86ef0ddc01285c694230f8c52e462d92fe27043b485db142218b253dc5a714f5306660c8d5697b300c45ec49438382250a56ac08715aa2112278c7c10f8613c2403cb03100e26922b2c2710ac916ee26785ba9ab3054c5784d4b913a352a6abc69914d628226aac4bf05be2a4a04cc0850131352e49f88489a930be44c54d0d85ca343269ec2e51809349e40b8925010e02fa061c97f04ce030a670c2d3040d3366299841316812ab6556824e86ff27ec1bf457395de15ca668c8d110553336144898293b327641014503931633642814c0f8fea227460746899102169c47f8688930f09944c34b4b92d20be452345e1808209022e8c97f10de17445a545cb8b9617844224cbf8a463522656cb7b13c6349a470c4e509b623825d1cccd13152ba657482bf061d039e07380ed08e21fd440b4ba181de03b438089808b9b14440e085cc93ab26042fc88910b251aa628886a9131526e612385b113710d8e1b18ba1059e) (ReplayFast.packedGroup 6 0x36d44cc49d99b6a249a422c087108903460688a5e83df006c0f749ab801a29d21a2c83706891e460098a0c868f03c43c840e181c22a62119c347046520060088a2a8a8f104440043f58a8e0fd231dcc2113010bce1798c5e897b27644c141cf839e260a254c4a90c7509e625e82788b971c742e54171882e05c2170c00d05c124ae6848984895307844954231930226ac4c589690e3226243ac87f5041212a43e688a7046133be677847a80d701ac0644c4d84ce2842399c47b0e66118226ec41109ba34325d5ca91189923de2b388f6935715545d5836906d626ac4c14bab936e260a095c4e3025513fe0e084fe85530aa45d54ddd8b7225d26c8c4cd1b2133be3b98cef0b21376e0468bb498cf0b74633451d89862a721fac4b50a3a0fd42b24d0d896e34324a8c00b12a11d763ae89969a0f341c2014c4d97c22a8a5c6c44f086a140244fcaaf1349199644f866493db27b45c6450f85c6143a1a9c51116f60d4a287c03b099a0acc626444d8aaa143a220c4410899178652185e09bb332646454dd799ba334a5bdc51116f537564bf803b07ce047405a45ab8e3216aa1aac02300420d526e9c01900360d526e8c0a909d137362388dcc8a2f262c38c85168537025c14d4dcf8f360fa24f4cb03080524b65858728861b00ec1f882bd125a27a418646dd8dba1ba446f4dcd8ba61fdc56b4dcb94ea25c26e4c96d1765371e24589b68a1f104c2874dc592821fd440f421b84360a925cbc60f1b5918d631a8ce6960f2e5c583451792d2352a22cc51708b136be5ee8daf130531be16e8341198929c66378bd08a1f0d7c2878a709b8731ec5c64a138fea284a685c6a311ea25a446d412b825634a2684ca371b610eb668483ad1a15370664b8bc09b7f14c42474b9b99fa2e6a1cdc39b04a136be6378dae9b7b31bc3074dbb8e6e18d25e0cb11178133563d88cd4990b32144c548d1930619ac4684db9896e133c35188d88ffb148c69c43af8ffa24f41d748d789ca136c46b4c21979a30826dbcd8f125d30865c78b0b12fe2bd455e8afd18411ea637c87a89927260c5ee8601192536c63d88cd29677180459d4daf97ca36b63008b9c950b1694542452f8fe2170a294c52f0a5226526c8c2bd0631345e26d8d9092f332646518aa31956339c5c68d0312f20ea468b8d1919eb1ebc67a8cfc91af1ab446b4ad5992e2b526d5c8f5187d34d63ac8d349b5320b43944da799321cda6c6cd8d12fd274e12e89d304b504f64c085f7027936964408c329b431ec44c24d9b93da25ba6cbc24f080633126c3c4851b0d33161f38cc49b0f04b423a4be7857a0b9c5f34783848222ac08c87829af720b466b8c6c8f7b08443de4bc1978227b66518caa865f0b2c4f6832e96972ebc5a54d6b8cd62ed41698cd09aab0b841204bff86762ffa699c15504ca097a678c27d0eb2095a62fc163117530864168c6e975b084c3468c2093af146462f43d5857226ba0f0c3d517562eb44eb85c483bf077c0f080be93572bbc13389aa8c8319041a945318aaa0b9c24589b68a5714ac2988aae998f100c662c037134932c601b8d22942302145084caf8c1e2e741b88c738c0217b25fecd9516152fa64c08b0b157a2bf2583cbab03420a82445c88b10ce218a548cc6d03421b9251ec14b165523fe2918b06884b10941638a908e0f136c2c84357931217941ab468f91fe28f21a6c94f102d0d1641d86ff0e0d073e0e7868e846708cc1a6866a84670d14119480d901a29aa5ecca7f15bd29ee3b48a7a97ab171463645ed97b631b229fc99516ba17b210ec21d0a7d2f4e15c82d888c311844f1845c97a3260c5ee860117ca2fea150c2a117562eb44eb8cd6979b36546b64945905a31ba409c79d129e204c4e4459f928a167a5e1c73f14fe252456f8da0855336541544bc1998e2f025c6ccc7178525be663896e948b33145e1495b948a256a588ca45196128ee51d895a95ab28ec658438b97fa0e2a1b8cbfd06e10d8e1b18bd2955b0d8c5ea400b86c6002a167c2cf17a529fe1678bd48e7f0b3c005463b8e7e18ea372c73f0dc924ae39f8bd087ab29fc1ea479f94fe24aa150c2a107a91e46076879e88b70b7c22d439b8f22091a1c3c38707352a6606d8ad494b72ab44c2469d8d3a361a087c9fb021d28ae00b8d328ba3181c2e849b9833e26e23aac6950eea1d543a848d39456234a2e5c6070b9506de657898a82e306dc0b846b9913a1ae2278ca2b09e10b861708bd88b7712dc2dd49b78826296a452c7f7153122565c6898a81bb229406e487791e6258c43b8894900b262444888048fc31f8c3f086bc8caf195c064491f94d61c42423c4670b851e7e535867b0d8d1cce2938a528af7260c399857b039a323c6d28b0b054226046cf89a70f3d1cce2bd81cd191e36942ac8d9e8b9f177c5c8459f929235aa2bdcb0b05422f344c283e712560b3c6d58555039627fc48f8b4f06d615ec2cf85cf0b3e2c2c15081cd191e36944c08c731621173e60380f70612211c6cd459f96160a845e68dab0aaa2614667894112560b3c0e5891f0af60f9c4ff836b169e0b744c484f5039a323c6d28da911ea260401d826d0b3e369c4fd85df12d226dc1158ad717ba365c1dc8d55071635ec3998d110b9d2f3649582cf0e322fa460383091826365c6788d6d179a2df26d5cdad1b4a36a458582a11256))) (q (q (ReplayFast.packedGroup 6 0x28dc5f188bb180e20b45c78be91926326455189ed105a2f1c651897f130618045ee8985171e2bd46538ce719d233740f18b7d13022c2c55e85b6994f15fc68f8d8914bd00e601c8d90984325d45a986b718411a864c28bc714ca2f3c3cf82cf15be2f4439f83b912b6323c64b8b1117c622ec4c487af130a1ec46478c07105a36245e38b8f17d2324c39b8c7b13da32446748c1519e633f4350498799d2297a45dc97f11762d2c4c048bb931225fc45d8391130122ee4c28bc715ea29945e7879f059e2b7c5e8873f0772256c6478c9716222f8c4c1897f11762e3c5be857f105a2f746c48d1f18b227b452f8981161633a455e8753192122ee4bf898911760e444c048bb93121ebc2bf8bc714ca2f3c3cf82cf15be2f4439f83b912b6260c6c48d61130a347c6518d6f146e2f8c0f18cdd1b6225d46808cf314610e464b4869d076a1c846e4438184ca06d44f989b683c709940da81e285e309940da81210a22104c67f85cd0a662cf41788153130e22ec0f88ca683c704840f18381072227fa66fcce714bd2fa657a8be912fd267e291899e91cf1ab4473890519bd2f8e3d887e6974716e43f38cdd06aa374c5f14b4b8ef625a45d187210d3a10a45a54dd9885217541234c3d987a0942639c98116162af43b1438b97f631cc1c54dd18f5e2d4c4c94bd596fa20b45ea496b8c0625ac4d64d2b9bb2339a34fc983036a1a7a684c89d16a9341e0b081709843358c6104cff88262e0c6e346a19ac21a825cdcd610afe29d46b78bed1b0233cc5cd4cbf99ce2fb465dccfd16a627aa617c471185d02de28a853306be02da52fcd61131233cc3d78973146233f435b876d16a6297a109c213197d020e04187fc9437359465d49eb9ac215fc4f540b987be0b942ac8523096e104415e8a1b0172058c0b08001010610341cf4cbb9ade26446b88d8312520b54695892686932d1c1a44c9d905a31b262fcb53192a15fc5944c2195322f7e1e48c2096ab23bc34c88de8a7724a46bf853a869f09941a74b4586be26da595cd1f1a011a864ba83a917321a82546c55509fd29963cf8d6c891b35bc2468d0884632ab456f41258462260c092814b16551e26204842905f11a866b78d610afe317a092c78914ca0494216898b130a260c4c487f5112a04cc20889f709c625043408475059209ac63c86a110920b140e18983051231bc46846a18baa1a822b4c3fd0a9e15a20d1caaf1a0e068a532c23113060a242ae8c2494730d045ef4a09913a34c24f5cd631b02298c494853b8dbe249c29d49d19b122ca241ac97518f61adc4c68ce71332305441a421b8436262a400c077049d0496118812513060a24273400992aa00223d5c8f5175e1b4a350cbaf1431090e0ec8c188437259c4018894824b1e240ad898913162504121898509c61fd44c188010266259c135821b13a2057c1f382dd18de049429b86810a5a2404453871d1302224467f86a107820f1c1568aef00e61a3452d8cbb0f551a863c4898b0fea259c1358983046226fc0cc8271155e269401e82a284871e244c489830f5e262c3fa894119e6086c2bd8c8f046205746c4815b13a22df41688c071a3e26143d882dd18de328c4af8a09113a28e46b78d610afe138c40081250a6e27ac12185490d4233742dc89730d6e26344cc82d5124e1cd46c08bed0eda28c46698bb118262f641508b0a9413086c4c28c6f0f1226244c1898b0fea25040ad89d109c62004092877317de27ae11889d1184a260a3d5c47908f60b243d5438d913a352c1c68d30843723d40af821b02ba1e244c589671b3a22a431989891302263e5438a3292c72664518883585aa1db44c74807924e0b521e5cc13146d086e10d89850f721e244c587bf14060ba44c4815b13a225043fa842113061dcc2718801026613a410189eb08f60b1c2408aef050e2ebc17c826b193a2b145cf83cb07fa19c2400c98b038629045a284208f571dcc41a421b87ce1e244c588f50462057c0ae858509ca26240ad89d104ce25043fa89831412153c2a4855d151a29944c289810f560ef410d878913160a1c02e82f90326124c2a68305017d086e57780a9066e1644196804b067a03e4500868d0312086a3d5c8f502be1e244c582ad15de0a1c17c85a112c51a8609983e702b6056420687ab1002165c5778073100e01ec1698cef01f21a843464a6585ba2612504c98b0332070c5328a41084237441e649638dae2822285c50b0ac9253622b894c90db258c4364b09936a2d545844de19b121cd267fc38919fd0b6616282d88e770b1c39d4105820a0a5c5df4cff950e33fa0d5c1ab112d2536229843890db21b43b5894c97372e6c52643a785b20e861d083a71329377e3a483ba8f13250c1184641899a19022b3c5670f1134664ba8c1507523462684c98d1a2530864cc8d08855333f46d08c6883430a840d082a8965326446104a5f9ac60f2452f8a6713322ca24c7cbed131d281650289269b6b249c1cc4db38afe29d26bacd6314bd34664c6876d1a2726645f68d0985aa263e6c0898e9a0725cc5188d018d6e1db462fc98d17da30864cc8d8116530e644c7c735124d0eee68983ba87930f244c74a99879235d253acb29131d297e5948d749457340c68c49779a0225da4a4cd011a311cfe39f89488017002c4a449999b662662494cdb31251249e6d98926941b) (ReplayFast.packedGroup 6 0x1fd403e812f05ba138c28884130382245465682ff0b2e0fe41fe8af3033209841348a0103a2261403e812f05fe0ff41fc89690aba0b744b38cb919ba260457a879f178e0b3c603859f15be304c585897f157a183c67980a31b12347c3d7857f1ac22a640918513130a1fd42ae8969025e0bfc2cb83fd15e6260448a81c109c623d429481c108260bec1818c0309022c32294c32f059206642ea882b167e179c2cc4513991e35bc28941d188c2100c46481d103520cbc263852916462b22586c76703312bce097804d1b8e260a17fc98512ce157416e878509160134434854d05fe13da3b3c2610ecd2a660e084130a22118459e847f0902131a546c061176917864c18ddb049d06a623f84c103510b6e09785e08597261416382db05952a2e546898a94cf0bbc2ac85bc94c7323c1ec4a4d8aba259c59548c9930a232412743d992560f62502c1230a95267e4c282dd0f62334c5228cdd18b20f7c5ce8b01045924e649c88768c1f2f1c5be81e1179e0d9c307404182b60102307cbc7105a32ba2b9cb4f06d615ca26fc021003e00642918213143a048c59f4419978e183c1c540a38aa6106426f407d80fa028c2aa898a85e31ebc6b781e2814726244c280a30f62323c3cf8bc709fe0b3c5328adf12b2328c4af8bcf17a22ec43f38bdd17ca260c300857f140a347c03e85591b1215542ae8d610f5e35bc0f18c5919820bc44cf8cdd19a625d435b898d13320b5449387351b022fb43b68cf31461078e68f87b1148a25d435b898d03c528164c48d6f0afe01f42ac8d890aaa15744c280a3191e1e7c5e384ff059e299456f89590f62328c4af897f13022f3c6b083910f5e260c5ee8bd1180e18045f28bb1173a1f9c62c8a4512ea28144cf8cdd19ce30541d4898d13320b5449387351b022fb45cc8cf319f928163d88c8f0f3e2f1c27f82cf14ca2b7c4ac8ca312be2f3c5e88bb10fce2f745f289830c022e7462c8a4512ea15fc6b082f117c232446748c15075226344cc82d5124e1cd46c08bed173233cc67e49bb8ca21be454548bb94ea21f66b78d1289ff0b3c39f4317896e0b7c15c833b062d12d62d986f280730d0401c448988ea27dc23940a380fa25fc05189810912260c6c48bc714ca2f3c3cf82cf15be2e3c4168b4b180e35bc2cf8c131af212d44c482650242301c6518555036a18044bf84890aba18f43d78d1f17ba2f945ce8a371746301c2bf8d61178e2fa46498c99154627b468c8ce7133e337225acb7d1312261457a879f178e0b3c532897f014601f44c084891696301c2cf8adf182635e45e78983105a2e3c2e28b97194628dc5f1855d1ade15543008abd1b1215fc6b0863d0f5e347c5ee8c9319322a8c4f68d1919d216dc58544898aaa262a1eccc97146232ac3b68c7b18e230820f3c4891a6d078e4cc82d519e62812051c55900fb078c45d80b9117612d40f1898509b622ec20884ff05de23d425c82b512fe169c4c085230d3218fc4c181b51a0e16f42b6859707f20ff44c487811aae002437d81e702c6129c570840d0ac601f44ff80a307b112d64c581c10b0d079e6ab81b50a4625fc26984af096a2d740f389bb010e21f426344ff917625fc4c084ff0c7a262227fc98b06be13fa2b6c1b50a4615b23ebc5e50b2515b62b6884115c201f43eb81f303cd21f614e887d0add261e4bb8d010f5e28c245dc8bb0aae260a4bcc3f9079d22ee4c281e31176151c0b081631b8e260a488c76d197d22ee3cf8bc7059e299456f873f179e2f441dc8bdd17ca260c3008cdd03c626144bf898919e61ebc4c084b905e233044ad85b912e622ec31e89109177260445d49118f5e35bc2bf8cdd1ac2323c3d88dc1072228c46038ca318b20ea45f08c5119ce26343d2874917320eec5f689ea917726140f18d6f0afe35844c18cf313121ebc66e8bc715ea29945e7879f059e2b7c5e8873f077218045ee8be512fe12e41788cc112b616e44b98d1f0d6e26345be8abd105a2e3c585858919322f04518876d17da27ac5a98cfd1916339a0f3c1e70f9609f46ab476784d22aba0f1c98303c6155e2ab898a8d4324cc579463f8d321d9c37b87808b1b325c58889ed0afe347c4c341e3978e29945e78bdd17ca260c30081e319820812178cb8f17a9081657a8c7312fd078e4c4897f040a078c31e898083c725fc4c28d8913122f1c5328bcf0f3e0b3c56f8bd10e7e0ee40f1820505e2301c4c1857f191e325c5888c5913da1ebc4ad8be3105a35845c78be9168a324c6798cdd192225e45188ce70f4a1d245cc83bb14ea358c54c8a6714c62932178c391130108164c28bc714ca2f3c3cf82cf15be2f4439f83b912b6328c51b8be31a3e260c0f1882d131236246b08b8f0f5e2d146798cdd12e636c435b8a310eda22ec0f18d1f0d4226243d7898319e62d1466e8ca3130a2f1c57a8a65179e1e7c1678adf17a228dc6d88a310eda358439f83b912b62f8c4b986b70fea23d434c882d17ba36245c7897f0ebe08ac5a58b0d05e22e6c5be82051b561e046738c2f0df62a8c48889330ea618fc2c648bb980e2fa46498aa319ce2e6a31fc9070c7d1a865e38a65179e1e7c1678adf17a2323c0f18983168a3374679857f13121ebc39f83b91a3e36246b08d6f0a25078e4c4897f0d42078c31e898083c726145e38a65179e1e7c1678adf17a21cfc1dc895b1946)) (q (ReplayFast.packedGroup 6 0x1f44c28001058e1fd4162804b1302165c1648041065a260c144813300c208a4271831b03522f1c5be81e1179e1e7c1678adf17a22c2c1fe83f91a1a362416e869900ea347c1928cdd010508a657782da81071ebc5e3860103a213a203ac97f1082165c49c85f90c7a0ecc4d285a908d20e4400486550ca6066452a829d098d00065be8af5178e25fc4c2804b13022af458584a907fa0fe4679807d014601043d7879f059e2b7c3d88ca309fe0bf468f85130a920ef41d882ad065a14a419d822903a22fec51b83b91af21f9c03a8cdd0a4632b42018001010501d66b089730d6e1524113834109c634346c4812f0f6215fc49583d91462323c552876d060a0bec601853d091a1a3413080750f9514a64c2807d0096144c1de82ad065a138c097832f009a011c120898302660a24294456f85a61842294c9831ad2164424285e08a272df457a8bc712fe26140258981157a2c2c254879f059e2b7c2898341067608b45fd81d105fa347c03e84e307fa34346c480410f5e0bc415a8cdd09d1144e4c2807d025e0bf4271832f009a0bfc66e8d1f161626046868d8900821ebc3cf8bc7059e2df40f08adf179e260c5e8860103a213a217fc2dd05fd13a667989850f621e7c5e382cf15be13fc1dc8d79194628dc3f389730afe35844958a311ade340217ec07d130a138c274804b13020ff44bf80a300821fd409782dd10de17e431e83b316ca0efc1e089830f860ab40da82891082068c178c3410676260c14481b5026619ac5da820b0a5a1d9c3e5825f00b62bba0d1c985065e269402685a9048215bc143808705f2228442b82d310221842025ccf300fa26142718d0d1b1225fc05180410f5e04bc16e8af50f3e2f1c1678b7d15be1ec42bf8ca31ac213fc4c08abd00960b2416382c5011a08b40ec82fd0a9e1524181854d044e0cb458584a903a22fec51b83b91af21f9c178812f060a068c29e42f198b20bc2196c1b513050c0e68f897f157a362457a879f059e2df456f89850f62328c27f804d16160c0425481d119ba2fec51b892b077235e43f3897514621adc3b68a7510f90bf603e89850082260402582c9058a0b7404681d91a3e08b467984e31a1a36243d785bd19ba2c2c4bf8abd15ea1e7c5e382cf16fa2b7c4c287b10afe328c6b084ff095207445fd8a3712560ee46bc87e712ea28c46b78d0083b31fd44488983026606d41448060811b006400d8c3480c335ac4c1404b92fe01f4051804113022af4679898509c634346c487af025e0b7457a879f178e0b3c5be8adf0f6215fc6518d6109fe012c19b832d16160cec02684a9045a2fec1dc8d7903a228dc3f3897300c2023468f86b7060233744958a310eda22ea030c9850f622bd43cf8bc7059e2df456f84ff00fa138c16e804b066e0cec116897f014601044c08abd161612a45fd83b91af2328c0e88a370fce33cc6868d890f5e15fc6b082fd130a0b744bf8c3b00fa138c19b833b009613a44c087f50bf222444d08ccd130604cc0da85690cd62ed4420820b05a62dcc29681d90ece0944600829300c230d2180c40d18cd068e180830305f60f4c601805d09021d9c3e5408d8a92153c113833b025e0f1c6668983055a04cc0da8241176a082c2f0808d0a5a121408f81a285fb347c1e785bd0602337453141d196fa2bd44bf8abd095233045ee86e48083261409782dd09c6144420981c10aaa32b40208555130a04bc0268dc7130501064c181d11b8e010446441d1930604cc14485331985028e3d7898500fa0b7457a879f178e0b3c56f87b10afe328c6b0897f0aba259c4b48d1f180e167c609895f014626045858abd0c1e28dc3f38cf312e6074420a84111b1235bc4c18d01036a03dc51883251bad07464c2807d03a20ff43d88ca315ea1e7c5e382cf16fa25a4603859f12be2b7c609897f0146260455e8b0b0c1e28dc3f38bbb12ce347c2ae82dd09c615fc6868d890a2601f44c284e31a1a362409780a312ce157416e804d05fa0bfc66e45138a5226142718d0d1b121ec4651879f178e0b3c4b48c070b3e257c56f8c13146e1f9c4b38d1f0aba0b742bf8341067608b4289898506820cec11684e31a1a36244b48c0712ce347c2ae812f05ba15fc5e38301060a0c0c17d89ff10d2300c206848119ba1d9c6d88ac514be06d46738bdb1755144e6478c59192e16344f68c9114be2f8467386e519ba2f6c15a85128a530b2c4c18bdd0c0206d407b8a91064a2f8466e8aa31b62337a289c325036a03da17fc2b5064a090217ec9810f5e26143d88ca315ea1e7c5e382cf12d2301c2cf895f15be304c4bf8abd1616183c51b87e719e625cc2bf8d611b6228c46b78a4c83a326143d88ca315ea1e7c5e382cf12d2301c2cf895f15be304c4bf87af0146260455e8b0b0c1e28dc3f389670aba0b742bf8d6103a210446c485bd19e633744b98db1146235bc52641d1930a1ec46518af50f3e2f1c1678b7d12d2301c2cf895f15be304c4bf807d0146260455e8b0b0c1e28dc3f384a912ce347c2ae82dd09c615fc6868d8903a201f44c284e31a1a3624097855d12ce1e143d88ca315ea1e7c5e382cf12d2301c2cf895f15be304c4bf87af0146260455e8b0b0c1e28dc3f3857f1ac201342068cf319ba25cc6d88a311ade29320e8c54d06820f3c2de830105fa337462c899f19bd028e4c289690aba) (ReplayFast.packedGroup 6 0x2634236898b131233cc4bf84090fea09ac5d98d1f0afe1ebc6b784dd1b12266416a89270e6a36045f6876d1462322c4f6446d9ade11ac2bf8d6112fe262c4c4898108121fd41358bb31a3e1ebc6038af50f3e078c5be81e117862f64609862d191e28ec4c18bbb17ba2af4585894517ca36b464b8b1117c633cc4b986b7131a2e3c41687291b7627b4518876d17da360449482d5124e1cd405c8d88841733746e089750d6e26342368b8f105a1ca46dd873719ce082c60a8d890eda2fb46798cba88db15fc6b08d6f09ba3624679896283c7078c4c2422d95d2205a0f1c46b097236243d8898913161fd4135857f1ac21ebc6038d6f15ea1e7c4bf898116162af420481a117662f645e18c13045a1e246478a3b19462ec43f381e3147a260a0f1cb8f17d20f2462c81e2845b301c4c48af50f3e25fc4c08abd161606845ec8c1313161fd413584091766347c5e1846b097236243d889830afe35844a087af1ade212429c822d0386323c6408a3b08da33742dc8ca31762334c4ba86b7131a266416a89270e6a36045178bec88d711ac4bf85db1312262c3fa87690cfe23f4487813711de25544a9839114061a643188c450d8611c42c0887b075d0e463b4839088d726144c4898b0fea2504487889d0f62260c29c81c308d6347c4bf87af180e2bd43cf898116162af411681a1191e2f645e18c131476328c5d887e7190212e42368cdd19a625d44c5897f19ba362457a8b0b13022af40d0889d045a1ebc603882d08ea28f44c14475971e2fa46d78c5919ce30543b683f31ba233cc67e446d87be0b7422f82bd1aa626bc20683d3063e0c6c6c3446b92fe26244c587f504d6243c38e8bb3130111a645488a708120e240e8c40903a1117e26683df05ba0ad458080391002266c08742f18b5e0bc2158c981112228f434c88ef16aa34c436e86d70dce35f42ba86790bce0e22036c2b100d90f964bf87dd18a50f8637b86fb10190f665a9830287ab1ffc63c41a18342299216fc2df15290f264168dae87631be42d1871087231a945b4419b9102066a16dc57f05b50d3e1e4853a868f169c3b488f50d320d1a19bc98b12ce352a19ac89d04190cc657a897f13022c2c55e86e4865b1eec3018875131617fc38c875b12d2200c431888f1112239c356845f0eea159a182c931113a25a435687ef120e241447680df01561ee42bc89810bee1dec56c89370c9a1d5c323888d0abe1b844ef8ca90d4e094433a8d5e860715fc16d42fd930218f44c5426999e626245228986808309a4020406d86ba01b217dc93d0f650bc6328834317e90b6e3b683f3192a2ca42ae8bde85af112c23b426f8f5e33746738c1519e61db467e83f31ba109862ac834e8337066c128422d8852262c20485db110225043fa8849112a14945018dd90f26208c6e242299ade15fc4c689ea842b0ad4087420d92ce2ac2105ccd3106907766e08d028337176c238819a83a707740e985fc8407104c299877d108d07661f0826f05ad0746249824683472204509419b8f2e37120cbc5f7144d037e35a87bf11b1028e65e8a2a8107363c6d2407d8dea307a03ac97f13022af45858af5179e068431d4061930222444ef405f8aaa371a02dc5110aaa15cc6ae404d89de1dfa025c40d07be0f5a020cb5d17e2131a000c0011666260a000c07d000225fc09084cd04ca052c3bb8981130a192c25c82dd025e138c02083f907fa260c51e813302920a2462e8b810a920ef41d8819b055a2d2c0cb8d4506420f542f04041930a000409084cd00fa09940a587770c960b744c1813302920a2461a8021151a3002000c989130a01f43fa80a300820004216832d0096153c2a4804d044e260c0998289041a346c10585270a5a1d9c5b78b570805013602585490a9e2614051807d008200044c0832d0fea1e7c5e382cf16fa078456f8bcf0f62138c6518d6109fe017c68f80750b2e0fe4585898317a218040998289077235e40e88a370fce013416482c508d6018410581a916b901364c18133082227dc20a842d0f5e1fd44c282dd09c6328c197804d008e22ac041883f17a619ac6a885e11a36016c29387bc8107020c66e871505a620c43b98474810733cc4b986b71b1224ac518876d08ea12343b9856f050901d603e8985014601044c08001065a012c27182dd00be33cc09784110f5e15fc6b08bc7011a0cc419a8d270605017e3fa898505ba22441e08983011a0cd4099828905920b14030404b930a01f400084150096138c4c182f1051215a2025c98500fa000420a8981065a1fd416e84e300960b24162846d08d6020c2cb83f907fa260c34f82890d32080c1058061042a06a411483e500ea017c4ff40838002012c6b78985058a0b244bf807d09c60b746798981157a10446c4812f00821ebc57a879f178e0b3c5be8adf0f6215fc6518d6109fe0234198822d03b2013468f82ff1616337425481d117f628dc49583b91af21f9c681404b80fa261427182dd01460104000841513020cb42088d89025e27dc3cf8bc7059e2df40f08adf179e0cbc585804d1156012c4c284e3065e16cc19b897f0fea21bc31e83b3077e037c6668983108204cc0d1877308e9012e68f832519ba260c5e88082800301f43fa898509c6012c2cb83f907fa000416482c506360cb44c18133051201840d482610a922d746a18cd084c3))))) (q (q (q (ReplayFast.packedGroup 6 0x2f743d8855d1ade065c6798b8f14620dbc3b68c7b07e6339c67e8b53192a36041a78d711aca21343a48ca3176d01066c48041171e0dbc63d8ce7182a1db41f98c5f0f4a328c5db4041930606d42718289026609540cc856900820634260847f067e225a0f0cc0715ea2c2c4bf8981157a068403a8b7d17760f240f0412795ea25fc4c08abd161601d45be8c0703422eec1e4898b041a17d44c481e1024d01d64c487af180e2bd43cf8b0b12fe260455e81a117b2304c5e180391316259c68f8bdd130615746b782b119ba01d44c4898b12fe0ac44c0820d0be617d401c82dd12ca25744c1855d05b101d65e381b50c0228f41308075040a36245f2837117c2256c1378c990b7225d46798a310eda0fcc62f8cfd1916339a16dc2dd07b625e216cc7f5127a17ac47786990ed206d416c87951726249430a83e10e210b663b4867f0d3223bc40985db0fea24f42f5867304ca095c0ba8173045a0f843d184708563083401c898b12ce0b744c1855d07be0c945b1835d13f609942e3415785ba12fc16f8215084e00cc4d583210631049e47787f5127a17ac2ed87690cfe1a640bd86c3024e18545c9841d0f2a280c0ab420d8072262c4b38d1f17ba260c60389891ade2bd43cf897f13022c2c55e81a117b22f0c60987af041a2df44168bbb0792256c0f08cdd0b720ac45c7872919322f044ba82d913121ebc6038af50f3e2c2c4bf8981157a06845ec8c13178608345be8bbb0792256c0f08cdd0b722f744c1882d05622e3c3948c99178225d44c587f50afe1a64477803912ce347c4b2895d1ade23546798a310eda0fcc5518ce719fa2d4c64a8d81069e35c46b2884d0e923244440863f0b4e0bec3448c570fda11c216ccd891546339c60a82db16a633cc67e42b1980e2bd43cf8b0b12fe260455e81a117b2304c5e1820d16fa2eec1e4895b03c233742dc8989131620b43d7803912ce347c6b784dd19e636244b9826f14620b6c5a98cfd19ce2a8c62c8a7b178e324a137cca3125507866038af50f3e25fc55e81a117b2304c5e1895b105a2df44c487af0072262c4b382dd17ba260c2ae8d6f064a0ad467980f7171e1ca464c8b111b3625cc11d8d8903c22bd44168b7d12fe2af439487b11922328c53d8bc70c022eda0f0cc8b1a3e1ec45228cb51462078211dcae10a8d085611d82de841b26243d78c0715ea1e7c585897f13022af40d08bd918262f0c01c898b12ce347c5ee89830aba35bc25c800f1b1233741068989131625fc01c855d1306259c0078cdd097236243d78c0715ea1e7c5858981157a06845ec8c131786347c6b789c1036a323c51d85b904162e3c5f483c91b8225d462c8ce7182a1db41f98c5f19e633f2106cbc70c0228f45e7820517ca0dc45f08cf312b632642dc8bc112e628c43b683f318be33f46458ce68417052c12a40f7856a06d407b400f85ba0c941ef8215001e054c01989ab0b7a0c846c841e196a60b6a01cc98503c22bd43cf8bc7059e00044c4898b0fea2d4427f8c0718260ee44c1860117ba24f43d78d6f12fe26045858abd03422f3c5f28b9d12b600e45be833117c232645888d9b04de36241068cdd178225d4109820b1a3e32446458ce90f4a30541ec420d84de362460381e115ea1e7c5e382cf000226244c587f516a2304c4c1860117ba2c2c4bf8981157a06845e78be5173a00e45be833117c2326458884ff0772256c6cd88ef11fa04dc4a98955127a227429c864b05ba1ec43d7882d0d322d5436989051946322c54089ed12ea0b644c487af180e078457a879f178e0b3c000898b16a2304c4c1860117ba2c2c4bf8981157a06845e78be5173a0cc45f08c99162213fc1dc895b1b36322c4f689751946362444e863d0562323c6488b8f19d233cc60a87a7073a083216ccd1f19e628c43b683f31ba233f46748bb719222e3c44084df0c7e1f3c1448129186a2cd444d899684df301c0f08af50f3e2f1c16780011312262c3fa8b511826260c3008bdd161625fc4c08abd03422f3c5f28b9d00722df41988be119322c4427f83b912b6366c49e864b0f621ebc6b78559105a09bc0f080011312260c2ac803911de260416e897f07be01b415e84b71a0e151c5b6856d02c62b842b582ff050e19e45d9426f99ba2f044ba8a27171e322c6738c150426347c3b683f319e633f45a98c95143621343a48ca3176d084e4bf85eb0d3221bc2da8a6b1afa19f433c85d1176508361dd8b9907e6264a105cc8b041900e60f089890002192c1308d89180e2bd43cf8bc7059e2d4460989830c022f74585897f13022af40d08bcf17ca2e7451e820517c2326458884ff0772256c6cd87af04de07844c182650c960b741ef8d2d0242304415e803904262f5c1c7820a84df33745e089751916339c60a820d19221e945cc83f305b2264a106cd89131622741068d1f04dd0b661dd8cf30e91082e34682d883c725fc3b489410fea220453785c307ca30fa0f0c9850f62301c4c48af50f3e078c5be81e117b2304c5e18bdd1306262c3fa826b08d615fc6b087af1ade25fc4c08b0b17762af42048bb30c5a251468f8c8f17ca28ec6d68c9716222f8c1058c0715ea1e7c4c481e316fa07845e18bd9182626043168c8f1476260c4bf8bbb17ba25145f28dad192e2c445f1898b08121fd41358bb31a3e11ac2bf8d610f5e35bc67989730d6e) (q (ReplayFast.packedGroup 6 0x141465b41098066155416e8cb881072274000893f130225fc20485f91122259c40180831306113401940838bb621bc5d98bb90b6a1c6c0418db70ca2209c08440839006259c49f8b430f861f04339847104a21e6c5ca405b97da293c6bf82fc800300cc2aa89830aae00cc2aa808312fe2604000805b0fd21dec2fb864d006632e46c7893d06de17ac12880dd127a17ac4b486ad0bee1dec00488ef0d721d7c47e89ad14d619f448287210d8e167461b89e10f2a05dc49281430efd084e41d8837166a2b720ddc8ef0739020e000805b12fe26043bd89690d5a2274477896b1086298458a405b95ea1e7c4bf8981157a2c2c0d08a7f15be1cfc5ee8bc713fa260c3008bfb0772301c5ce895b006606ec0008d6f130a328c3d882dd146e016c5c7876317c231ac6e182131a3e32e466e87af1b1e24f46348215182a17ac3b683f30afe26346798cfd16a632541d2884d0e923244041879d13f2021c38181ef16fa099452542139306260401981bb0002259c401893d0a2211346ae821306d62d3c111405b9306016c01943179666260a17ec991062e0bf415882d4874b0c0c18b82b107320bf42bf8d7e874720e40e98924873b29ac4a5825087372fb467e830516a60ac452783991afe0bf21c7c2b105fa0e621c5c95d11f90df6679827886f7325418243799b7a0e2a1b7c0ed01de31d461d8c3c81a711446ea40d181aa034c06842f18b460bc200ac011002a1c2a1acc4e1051a15a21a7c00d0f210cc65e68d95160d0cbe6c18928862f360c6f043139b061b7a182cd811bc10c0e6b28d7085ff326458842fd9b121faa172cd8914190b666c48998856336241be427992de25da134c5b912ed09563f38972845b25bc4b9421592de25d2106cc7b19d1082e425897e840b0a3c0ca84b483df16dc4c241e18856372a05bc1bb016d07761d683a483b30c5c58941c795ae08b20d9c6630c5d06a601181ee833b0c5c0d941998a9207620cbc1c719010026449800882af0cbc4c2415591e621b2065c0cb074505464988953125d052e3f88bbc8253135c1ac81a8824f1da44378040807323bc4a780408067262c01c89690065046e4c5893112a6215a019c98b024e0004019893d131200e43fa897f0bd626043bd85f70d5a243c09b871f0e42046c4bf898b1312049c000803313021fd409b8039121e1c7c39081290fea220417d88231bb104a649e8cf31766347c0e18983113a14e43f48bdd178e2bd45858abd03422f3c5f285f70ef618043d78cdd130a05445a98cfd19ce3164660820509c604cc144814b033a04a466184bd14b623241698cf882a325fc4c48039024e0004019898b0fea243c38f872119e61ebc66e8af50f3e2f1c1678b511616260455e81a1179e2f4427f83b91af216e44b989850f62328c5d98d1f1ade323c0a884b9130905465d88d8919a628c4181411b8ebe23bc622858f174e167461840339316049c0008033113a362457a879f178e13fc1678039131235bc4bf898116162af42fb877b0342193456f8bcf130a328c3d88151191e046c4bf89890072049c0008033130a05444c18d2d08bd046e4ac8b7d12be1d7c41686b9076a1a745dd84a9188a106448289070e42260c5ee8c9d0c6e065c5d886011982347c3f38cf318b2325c4b989ed1462046c1818b5319fa33a4648813711fa1d4c4a98b8f15021ba4323415193021ab44c5889d0cca0c142148579109100ce01989848237262c3fa40339302156403682e50236049c000897f007200cc50b898913160ed4390869d0ef617dc3af889d188a065a08dc325047500ce4c0898302a206640e182e507be049c4c4897f0ab20554699828d050200cc17e8a67064a0f340ab837b056e0de44e240339a5a09942ac8279097e0b941ef8b010236287403b851b042a2abc019419980720ed44bf403380660c4a0a8c4bf05ca2fdc4bf898302a226242ac82f305fa10120cbc38900c2124c1cd41278072262c4bf8a2d130103de49a898a807300e44c240b98ed20ec2020c5db061630fc2074039980e2bd43cf8b0b12fe260455e81a117b2304c5e189890f5e00e44c5804112ce347c2bf80011ac215746b7862d191e28ec05c8cdd0b7203dc6c4812715ea301c4c580390aba260c5ee80411ac200044b38d1f13121ebc585897f13022af43cf81a117b2304c3168c8f017233745e18a3b0b7203dc6c481b50afe35bc105863b17ca33cc24a81dc824f2df45dd83c91b8225d46808cf3146103de6038af50f3e2c2c4bf8981157a06845e18bd9182628ec2dc8039131601044b38d1f0afe35845ee89831ade12e426e8cf316fa2e3c4b9882d070e36a435b8c971b8236ec4c68a31122102e66038af50f3e2c2c4bf8981157a06845e18bd91826262c02080010c5a323c51d803912ce0b7468f857f1ac22f744c187b10aba35bc05c8325001e362407b8b7d171e20b41c38da9192e36ec39b8b1112de09a203ac2b7074d01064c580390aba259c4bf82db1a3e2f744c187b1180e26246b78af50f3e26045858abd03422f645e18c130f5e01d45be882d17760f244ad8127178e18046498c991622366c0f08cdd178225d4020857f13121ebc6038af50f3e2c2c4bf8981157a06845ec8c1300ea2df45dd83c9105a049c5e38c9319322c445e1895b1b36078466e8bc112ea260c30081b51316083401c89671a3e) (ReplayFast.packedGroup 6 0x262c0928699071a15ec3d88ca312be323c6b08b7d05a235b45c7823117ba33cc4168b59168e26044d38469180e2bdc60985c5176236bc12a8a571b8628c41d484e9062e32444964127930a0f844c18989024e072c29984230a36149427e85010a4e119a093c9891316049c285898913161fd40e987730436090c4c041d3930614144c24127994626143d8898b0af6257c647896713121fd46b7812516fa0b446b68b8f04622f744c18cf30d3220b42778cdd0f5e250458b8d1718de087c0938983130a2624637841109de262c4a087f509b61a64477867f091a0cdc3f9877307f60f9c3928bf315f5049e6b0842b0ee614e44808d851182301c213812718262e7457b8a57055231a41d48cfd17322fb411483bb0e92324422889811072074c395881687c30d3469e836b06d212fa1a6c983036a2624092834d11ea2a1431b898513161fd41778b9f1a3e328c4c1835916fa0b446b68b8f046233cc0058699105a03ec66e8a130346250423883ed10fe21e44178af70bb22b5c2cb85c51b4230644c08b0b14e2001400484d7077235e460389bf162e0f2451b8db114621db41f9841107ea35bc5ee8983090a120450080fd14da1594394844b18d635841f043f58e0e2b244a98c0b0b0218e4482878d09761c9c36140fb85de2e7c1ac80fb069e0d74570841107ea134c1d589950a5a0d64500841101a211dc22c813105e610321d5c263187103464ca8221075603421a6cd1f130a26045858325191e328c0928b7d05a235b45c78231105a335c5388bb1131615ec4c287b112be26243fa8d6f17ba260c679869919ba1ebc4a084d7162e334c6038a3107921db452b83f318d233f45a98c95071608a442688ef0cfe02e43a48af719221ca438082670f3620e41a683e90e622fca192c2ef064a01b411d4525889a142a28dc983130a12a61f381cb09b60bbc25484bd097e151c1b582ad00e62b82289c9230d75142e4a08466848723d44c488910d2e0be42e585e70485141615a841109b60bbc15e84b7047628e403b83fa885735844c18c6f1a2e087c20889890f5e33cc65187b1131615ec4af8cdd162e323c4b38d6f024a2df41688d6d171e08c45ee882d168203f44c08891134e301c2138c13173a295c1548c69075233f45cc8bed04520eec3a48c9108562bdc27fc5f9168513be1f3898b0fea136c17782bd00da2b1c208823b06c201c403b82d30f5a0674346812d19dd09c613883ee84b309f43ac825889d335bc6b0857f09d1137e67e8c6909be295a274cbed13a1137e58583c889af135c4c544dd924e15fc1824215811e2e1a105cb0b17ba260c4168b7d171e2e843948af70416085226bc71912d226c43e68c9e898f11c41f443d587aa203c509448d8fe2253c33f8769091912fe2a9823a835f1e8420081ae897b14cc2098b41198e0fea25accf7198512a65a782b30a69128658b892b06fb1adc518876d028735bc2bf814285cb370c1be836705c90e364b3838c88b311dc383812d18810e160408385018a09f4587420b8ed2185c2b54185810e1894105411d91f21bec360409d857a3644201811d030a06b404e8459155d10ae5be8c07171e10aa24acc29048d077e57b8a65171e36bc1e48afd00762c845a386ab03be1902249cb0b15ee1ca45bd8c9a891b21bc318870887ef2df46bd436587ee13242a1850a85db0d944c0803b04da0fc40a7815313f62a6c03d82ed13aa032223ac6f9174911b613381a888d70ba45ff446791ea2a141ea445f899e2ffa1e4cbdd13060f246d64451980e2604380892c88572c2c39441278fe2049a213cbdd16160f2220ec67b16bd0aa666e8dc114ae337415489488833335c1b84405824615aa1fdcb411a510f8663483e087cb328c52b43e199fa2fb45a9822887bf1b3450343db888e16421ecc5a51a1d0f56435852e87932f345c78b7d105a335c63043b1982a33d451543ad940216421d3c71d11c50e6e51d882d14e10cbe57085c6862724ec43b430386062644197831305a90e2e4c88303065e0e64189c927062615fc6bf400b955a002a1b8cdbd1b5a17b41b8436794621eba18bc20d014633f41fd42fd94620b9209fc13f1715020e35b808285cb1adc3b68142842b260432787d683c70f544c541a19b4e18d20bfc21516f209e20a1cbed14ea050a0bbc67f1af901066b0804082870b641828806810728c44c6876d05b22fb4041410992ba23ac2a04083860a36d2020cd751b660b941cc89d90afe0c12019c94f0bd600ca01cc41308cd00ce34c89810ed219fc084817b007235f42f2864f0bae220c43d861502fe1bec28281770b2500060008033130615444c28d071b8e058c2a3400193121a644c18b3312fe00cc4c08983000228b42aa838115ea25fc4c08abd161606843cf8001145a301c5e18a7f15be304c6bc80330aaa260c041844d1282363c00485db0f5e33744c287b1194615fc6b08d6f16fa078c416876906ce323c6d78dc114ae37746348c1502860ea45cc898d17da0c141c78d7f149e2d4c68f85f910de128435080410caa194c50f42659a3e1db4679839a84470a3c3bd89ce8107020c18b41779126265a084c8ef0d322dd2041c00112fe261404181091b1e260405c8a2d006615541c08982828733cc67e40b9927e17ac00488ef0d321da433f838b01721b0c55c839d00721bdc37d86c90bca))) (q (q (ReplayFast.packedGroup 6 0x77445388a9040e2a1c24a84e516ca1abc2d8858514d200f44748491134a0a7455742079122104c1b282dd07ce0d6434c88a71152246454384950d5e16b401e8471134a2b2419e83ac83bb04945be82d11ada20b44d38c07171e17146d78c8f039a08c46098a3b162e1a644b38a091ac226143d88d6f17ba260c46c84cf19462ec46698a310752263452b8c6919fa2e645f68305071e35fc52783bb0e92324424941d39a3e0b6c4ff83cf1616335c5388a3b162e074c20982dd07ce1bbc42184e5137e2804593859109160c6c56641d39ac21adc4c68081145a066e6518af7070e0aa452b8c6904c902062bf8d6f1a3e323c0e6812516fa0b446b68b8f046220b45858cd714e228ec58b86b7131a1ec460383c91b8228c413283e518d101be44884fe80c7260c2268007824e04945be82d11ada2e3c1188cf31312002c416898b0fea001c68f808111ea2a1448d8637120a241c65181dd024e001c040898b024a246c272898911ea2a1468f89850fea1a641f189ff06c2018c2168417115623645218969173e16f44c08b0b180e165c6d0806f0036007402180fd033610d421f8a38833703141ab834103a501be4c181b5130626144df819b024a23d45428c0703920a445a380c480c7260c0da8007130a049c040898b123613944c180631302044c60389bf05ba01ba031c98505ba018a0eeccdd142625042ec85c5183229c41dc8d79162e077443c898b12821a6433f889d03b507766b086b709d21db4518892b1b5e301c089898083b71a3c3f088b70975074e16481568393260c1338aa70352009c464419b87c6260c1ac843b086a10fc2b2803106320cec19f831b155e14b46c380d1049d01be4c581250036260c4c28d6901fa26046e9898911ea2a1468f87f506b22e7c2de8b0b0b2e01bc4c28b9f13060d6434c8ab5057a28e4223824b0a5a11dc0988acf196501be0628357059209c41d64063824e001c040898b024a246c27288f5150a347c4c489850fea260c2de89811616044c60381c91306049c4c58081130a001c4c08113137e16f42cb8b9f07c6246c27288f5150a26243fa83590cfe24fc44e80630ee6066c1648591088e2804225856480c7049c00380811316246c2728983130a0fec47a8291183216f42cb898513020f8c54289890fea260c34c867f14122ad449f889d0f320e1445a806300de076c4fa88b9040e1e3c2b085e7196604d44898283169107260e987730392165c4c48ac908e107262c8848503921a320e9c98316820fec0e4c0f319360a44062419b8ac204fc45a41139b4625a452340c59ac22df41688d6d171e08c4005882d19ae29c41dc898b1af2328c4c4863717ba260c67983c9146e095435b84e90eda28c46e18c6b033634ba05ccb5319fa31a46358729161502060038d1f131226144c587f5024e260c1ac812516fa0b446b68b8f046233cc34c882d191e0f9c3d882dd0af60f3c4c08b0b0b2e002466b8a71147602e41a782bd04e2012c04088ab085a2f9c2dd870d086a12944828ca31ac225a40ee8bb1180e09541e486b714ae13a46e183670ed902060938989130a262c3fa80071a3e1ec416e83e7079e165c05c82bd158e09c44ff835d13060d640408a41159a00c418f831b0642164462a80f90d1a08f46c940819316001c4c2898107ce27fc16d82dd13121fd4093898306b21a641a782bd06ba09c402580810ee614b44ca89bf0e32368c4b4885c8173323c4c5857b024a2df41688d6d171e08c44168b0b19ae29c451d89811ade2f744c18cf3131233743d784d7162e301c1e48dc114621db41f984e911de19fc05c8af71946295c6348cfd16a632541c58991109a0b643a483991922249c105872906920c12040c27113060d6419b802101020864068813104c626fc5168d46809713043b040079312262c3fa81270d32259c00388f51b32246c3198905120e03144c0400793161a6409389671306261463783e705ba072415a800714820a0c0188be70cd2129446d86d309ca0be40e9868d07f616443b982c9100a2602003c2dd1312262c34c8c6f12ce260c15a82bd000e10b420b84a5043623845f384390ee60904025831b0642361c03b88c8800f26244c5827105ba31bc3fa898306b2001c006801306c201c403b804b13020b4c3d6868d07f2269c4df821f0a5a27343db8cee800f260c4c589890d320e3415e8271056a0b746378359000e133c5f38bff0872090419f833d026208643b9852d04362abc0e982150755001e4c1898b13121a641c682bd04e20ad416e83e718de259c3fa835911b61b4c2728905114e22a46b481d31b2e1a341fd812d0ee614b40038aaf022609c415a82dd07ce1fd41ac8aaf159a0c54120803d011e1ccc38e82a31301044e5668112839326244c2898b0f5e33742bd87b1191e049434c8127071a35845be82d11ada2e3c1188cf31946257c58b8981134e301c6098bb119a628c41d484e909be2e62062c9890a160f8c454829f11ea259c34c86970c7a2a1c1218a03111615c44a989970b021de425d80870d861afc397803d03921974062433796820b7463783fb1b2e13946448bfe843f31bc34682dd168211dc1fd8d9708de135403a421985ba260c5a084771b2e120425a411382260902003c983025a262c0038281137e086421e871905a603dc2108cef127612720e9c9831312) (ReplayFast.packedGroup 6 0x133c5ff8d971302135c6038c1314762c2c1e48ad51946095452b8dc314620ea42748b9919fa31a466e82b517ce01dc3c140d585ba0f9c33d86f505261a6420e830b05ea00f413e89e9134903464c287b10af60f9c64789890f5e1fd46798d6f024a2df41688d6d171e08c44c18007052603c407680e90d3220b40688cdd01ae26144c482dd07ce0494003867b0dea0a4c34c896711a603cc1478981096e151c0ce806f01aa08e445e88c116061bc43768c4b007a1c942ca40d79a3e260458584d719ae301c5388daf1476370458b8a310eda0fcc06c89dd1946295c6348cfd16a6325411488ef03763114133841d19e200f406b40d987ce25044c18125000e1bd4149869901b222f446288c10c72212434081350386330c0ce40f392ce136c4a08983024a001c37a869901b222f446081b50d0231bc208878b130204d431c40d987ce001c33d86f505261a6420e830b05ea00f413e825901af2c0c253868281ab0f9c33d86f505261a6420e830b05ea00f413e80b481a313bc19240c59316259c44e84f11411030e47a8a1480c7072c101403996a633f43d88c6880672b845c24007930626244c28007006623d454287bb0072001c01987bf0f721eec47a8a8505d2260c4c489850d321fd450180630a66333c509894108e20fb43e9887f10f2373456b84f505f22ebc4c084eb0cee002409a81410d820dd423b87650e5a160424388f680c7001c01987b90f7e280c4c487f511ea2a1434c80f70186001c01987bb069a1ee43df8a030d3226040318c070eb22c946d1819f181213ac33b83de80c7018c0038033024a1eec4c28b0b13020d344c487f51a3e23d454289830f621f443ea894113e2031405c8c9a8187284c4a087d310fe21e42108dcd12aa2ebc2c086770d8100e64c581cb0a66333c01c84711b9a2ebc145867708261df466485c3144a1f4c2b5827d19e200941f440b984ce06d40d44063800e00cc3dd82e91312260400485bd0b2e288c1f187b90f7e280c3fa80f711ea1a6433f8ab51a961f643e787d512ba2bfc08e86c10eca12ec1c186670cbe030a019c9830aae323c0e689850f62001c6b7812516fa0b446b68b8f04622f744c18cf3131220b42bf80630952113466c8cdd16b202e468f89811616326c66b8a7114762c5c0688989130626140318cd916b233cc2268cdd191e07340928b7d05a235b45c78231105a001c17483e701722c2c66b8a7114762c5c4c08c9b1a3e12a42bf87f50f6235bc5ee869911de19fc0198af719460e1c52b82a918d21db467e83f316a6263464a83a5109a1d246488da9180e1d6435c8bf309ca2bec25e40d19ac2020435b871912d20ed44c6819a8173260c4a08365082614cc0e587f505d20d644b387c30f82280c05c88a909d6034449781351816035c06c8483043103461b2841307ce0a2c45484eb125e302c2408a01155e0fe45668c4881731f0c3e084951301018e4c489850fea323c0e6800705d204945be82d11ada2e3c1188cf3105a018c6b080d113121fd400389670f861f04428885f140603cc4c181b50172269c4c040b99306301c4df80071946323c0928b7d05a235b45c7823118262ec44c28989130613bc17482bd009609c43fa87c10f86280c07b81cd0f62257c0318d6107ce0d646798981161600241e48a571b860d9c13c83a909d20c5c64880b901aa040426783fe82032f744c181250d3220b45be8b8f01aa0a540838c5b0e5200f457b87690626160a079c941182e1aec2e98101104e2062068cd1f13022c2c66b8a711476068c1f38b0b13020f3c5cf8d1f1ac226243fa8983069e0ad411d80d1191e07340928b7d05a235b45c78231105a335c5388a3b131200242bf87b11ade2f744c18cf30e3225a41da8da301ee212457b893b19462ec41728a57070e344409340d1836a260c1ac82bd009609c463783e7137e03cc4ca88ab0a5a2b34068831f0391068e66e87af09ae2c5c60386b707923704518876d069a13a2093cb1f166e2efa05cc2e9057a012c1ac80f3085a13c2031c9850afe262464781cd0f62001c1748d6f024a2df41688d6d171e08c44c18cf30d32145c0318c07071a304c68f8a3b16160f2456a812707ce0f3c6028b9f06b20af4138834f06ba012c05c80f3137e29045668be7063e0c6c1ed412799ba1ebc137825514621db41f9898d05b20e644938305192a2d4c67e8c691946295a079c9950a5a034410f40b9886a2f9c4554063927e227447789890fea001c34c8c0d11aa233c1a6871b074d001e4c185571312049403188f5150a18dc4c180070396049c6b78b7d05a235b45c7823117ba33cc4c2800b0d3220b43fa891b121a13944828907194611342bf8cd90406104c6b48cdd0a16068c2ec80f301fa347c57b8c190c0217145388c61077235e458b80b910f219fc44e81da8173358435b898d0172301c08989808173347c5ee8983173a24ac518876d17da0c141c78d7f0172293a031c98300c6155a0e9c5330826140457182dd07ce2abc5668cc9164e11fc22184491159018e00389830a66072c03189890f5e337464781cd130a0b743d883e7024e0d646b7812516fa0b446b68b8f04622f746798699105a15fc1b28413066e2d1c4c081d3024a26244c189850d32049c00380630396104c4c0800906ca15fc3fa87af19ba0b741f3835919e6259c4d389bf00de)) (q (ReplayFast.packedGroup 6 0x1ec42bd8b0b00f62f3468f8cb3079e08c466e8597182625043d785df1476269458b84031606328c2048bb119a628c43b683f30a1e13345208c83038e096c111897b106e20ec311861b11061bfc54f8647104e16c421082f90e36225446588c30c7205340a389e109d1016e1f3898b001e26244c287f51306016c04180a700e2001c13685c7052601744ff40a798a6102421487930ce501760a7826d00762194581805d080627ec0538ca080e3262c4b3807104d6263a041c989001e262c4c1805b1282001c6ac89850fea0a4c13683e700760b742ef89a508062c0c204806f079e165c28784cd1482320c0e3825b057e25ec31186290c362b9c54f867305f220943c7406f92ce01ba02dc05b0185003e4c4800f01ae2602007c981130626244c589850fea003c04187bb000e2bc46ac814f1966027206bc98b0fea135a054c92b007102763e8826d07ce00ec3ea85ce8107260c1f3800f05d2001c4c28989007601ec1e7859713fe262c3fa826d15e235640a78cb31282177c28784cd13f6290464181c700ba088c079407b93161f0c3e08a030a25003e007898280e321ac4c589410baa229c3c9821b10462a4a02dc98b130a001c13683e300f6262c4c289890fea001c4b384b900b61c6447380f700e2260203dc9ff06ba0d844fd85c70972044c4c040718e321ab44b380090ef616ac306832311161d7202dc2b5032e12e41ac819913120f8c1368af11ab21ac44fd840d1482260403b807100f6096c1e88b89040207cc4d4804f03fe02fc07c816f02d611dc44c8ce5049e139413a400f9312262c02d800f1282261416e8ceb000e09b41f3803b0bbe2b5c23880831316003c4a08ceb000e09b41f3803b0bbe2b5c28b8c3311da27246bb8af110fe1f6c3f189030d62260432d85850b5e16fc3828b34810702741e78981010625a4104823f0ef61f345d34083931625044c28ceb000e09b41f3803b0bbe2b5c23889810b5e165c001883f01062bc46ac80a9051e3092054c0a91302262c4a08ad7110210a42ba8a21104e1082054c4cd10ca2c0c02e868d13f622ac15980a90cc2318a04ec00704da0f9c01d800f0bbe262c4a08ceb12ce13641358793131e2602041c00704da0f9c01d85df131625044c28ceb13fe26044c4896709b228cc1358793150d003e4c282dd000e00ec1f3826d1312020c1ae836113f6171c28b8199099a12e41ac800f013a0cb45814083931626144c487f505ba001c01d83e704da27fc1eb898112ce165c1fe8b891606102c0418199099a0ad44fd809c8107262c00385171aee0cd202dc983000e00ec1f3898b130a09b404180d70d5a25a407d880b041208fc216805b0ee60b7c581833681af020c4c282dd000e00ec1f3898b04da2bc46ac814f01ae202c20689891282177c06c83cf0b2e143c26689fb1906071c02e80f281f7262c38c86ad130a0b74003803b07ce09b44ff83d71312336c3fa8b03134a31bc346831b063e32942c840f3857e11c46c688150c361f1206cc0071ab2035c4c4898b12ce09b44c0806f10ca143c02e810e81af001c4c282dd00760f9c4c5826d13fe0f5c4c0898912ce25040378b03134a1334637868d016a0c6c18f85911b0e10b434040c3930a0c34003408381061dec4c04083851e001c6ac89cf0a1e2902040c7410de1019e27d89f280b725a438c85fb16fd00e658b8082800f260c2ab80391306001c02d86f501861a6413989890fea0f9c3f187df030a11345c8405b8af6323c01c8d6f024a2df41688d6d171e08c45ee8983000e1bd41498699105a262467980d7089a33744a08d8f0f5e26143d882dd00ce2c2c66b8ca314e20e6c5d88b1719a628c42bf80d5099e23bc5ff8d611b2e03f41d480d9007a1b146a0875915ee301c04083870e52259c64881a10f4a1d245cc83bb00b5036616e8bff06ca104c4c1828106b20f9c29981cb061e269415f833f067a2abc559821914022f14110813502622c8c245820507d208e462a4067930a0b744c489830072035c22687af19ba33cc1f385330396001c14986990ab6311418586c51ac2133c01e841306ca26945ff833f067a08644c0813101b2260c4c2800705260f9c34c80390396156c362803d05ba26942018981067a0cfc18584cf061e0d941ac8d8f0a6629f44d380b5137a26fc338843d1566280403340d9810213dc2478a2d064202d41228c5481af260c01c84a9130903462048bb28073001c37a8699131203441398a7901861dac3b280390fea25043f287e30fbe0c9c59a881e807304945be82d11ada001c0688d35180e2f0c5c78231182620b41a38af70b8a36bc4ad86f5018616844c1869904e6171c53c89890f5e1fd467989411ade2f7414989851a2e03f401c816303862904529878d084a04d431c898080732604585872919460bfc635822d01ae347c07d8cdd1b6228c43b683f301b235845f68039045103664a0879d0fc60c9c40a40d78fea25043dd886b12ce2244431826b0c0e2a1c35d82f90baa1e4c391821b1046207a068c9890f5e1fd4679812516fa0b446b68b8f0462001c4168c8f0af626143d880d101ae347c4c08b0b09ae335c6038a711b5e28ec56a82551946295c6e18a310eda0fcc27488ef01a9035e068898505ba1ec42bd8c8f13121ebc3fa8cf3024a2df41688d6d171e08c44c1800705261a641c68d6101aa) (ReplayFast.packedGroup 6 0x1e4c08b0b00e2301c0178989000e1554092855d009a00d42ac8063085a01741368067105a0f9c0ef4071800e15544c589890fea135a017c125171e001c2ae85550ab201344c48cf3131600d40178a650fea01c468f823119ba1e7c3d780671ac22f0c609895b162e1adc0a1876d1462328c495406393161fd4135807a806b262c3fa826b1282102421487891bb2091c44a8181104634ea017c985000e15742aa8559009a262403382b507c6017413689830a9e1524041842d00c600d4017810f00ee1a3403940839312001c2aa855d0ab201344c587f504d601ea02ec125171e2624003855512a215744c587f504d61ebc2ac804d00ce35846798b7d105a1a6447a84d705a22f2c6518633180e08c44c78c130612347c6bc807b0f12020c4c181b5000e15544c58559024a01346518989171e2df4168882d179608c43fa84d7180e304c2e28daf146e15741358951061235e434c88f50c66263c68f80670afe358467989851ade1ec41728c6b00ba313420e40838b8a33746d784a080f7078c3d54073830605f42b1406b8f9a15c2033c98b0156352c3df87b91405018e05f80c1072a0e4c07c8462809b001c2aa898b009a1fd44c4404d8d3226044c180070aaa328c09284d700c635844c282dd009a13344c5894104da0f9c01d85df061a071c64182bf172207e44d2833d067e2ffc603854f0a92262467980e7107620e45358067085a229c03580070aaa262c453842d130a0b7402684cd128209b41f3803b0bbe0c340e3883919060afc0738a6b134a0d0c2ae826b09ca231c0e880691206034c1498485025a11c432c87330b5e280c2cd85be80d718e409a806b009a26141868cdd0f62001c2aa898b0af6257c3d78b17024a002464785590aba2e3c50185b114d2287c46d807b1a3e1adc0a1876d1462334c5d88c1304622f34585406b94a62d0423b821900b603e4124806a80cf01344c28983000e15742aa826b1946049426b830d19ba1ec44c5857b12be33cc4c487af162e0b74266894104da0f9c01d85df038e20ec0318d6119060afc5c881f9180e323c2ac8bef1042209c033890511d2237a033c98b00121ebc5c78b0b179a08c46098bb119a628c41d481430eda347c0aa80d110a612443bc89030cba1922031c98505ba013426680070aaa262c4a0826d07ce00ec2ef830d038e320c15f8b9103f231bc2ac855d113a3424477867f026e10fc34084e5120a241c45a81fd16820fec25d81f700d20a44314891e809b26244c089850afe323c0038555131615ec0928b8f16fa0b444168bcb0aba08c43fa84d7180e304c51d8cf30f621ebc34c8d6f0ab22c2c1e48ad504aa328c52b8dc31462018c3d789850f6204945c78b7d05a220b45e580070aba1554118898b0fea135c6038c13191e2c2c1e48ad51946295c6e18a310af628ec12a857f00121a646b78559009a261415a80070aaa262c15e87af0f6204945c78b7d05a220b45e5855d04621fd426b8c071826323c58583c915aa328c52b8dc3146215ec51d825505ba09ac4c1869907ce15641e3838d1ac20ea40a183171922019c267866917ce10e401e8a410d5e12540718bb304ce148c04281a9060e022469c4067800e15742aa898b0fea09ac34c855900ce001c2aa84e500e6231c278407396160494003855513161fd426b8c070aba2f744c1882d16fa15645c786d300de10b457b8d690e5202e407e406791be236c45387c30929013668f82e50eda35841f988871a1223bc4c681c3120a035416c82d5124e0c1464a8b5319fa0834648805d072205ec0bb85db0212280c314804d075d018e66e8c6919fa2e641f98143131a358416c80c505aa347c4938b5306f501765858bdd130604944168b7d171e2bdc394846d1935003e58b8cd306f9001e4c1800704da003c039836906d627ec0e5825f051a26041d5835f1312019c092805d0d5a2614299808318ee09fc20982eb021e2e7c5058a010b6611dc09a86eb157613942c8832b105e1ea437a80628107001c136800f00e60da41b589fb0396097c1468981075601744c2827f19b2074c516806880e7260c4db800e80d301a402d406780ba1dec4c0405d801e070402e800f000e09b44f98a8a80bb262402e80a7130501764c18989130a003c003826d00ce072c6ac8d7704b626fc4c0828d00ba250403983d50006020c04e89fe80e7001c4c2800f00ba250413681cb04b60a344df87f500ce0f9c01d82dd0bbe09fc2878c6f134a1334557837f067614ac64181c70a122f14039824f107e10bc10e40a78526003c003826d00ce26140e58d591aee017412d89bf13020a3406180a7001e1a644a08985000e09b44b3886b010628cc01a860b0c0e19cc17c841301ca17543f78ae5059213942ef8ce30b21029e05389fe8187143c02d807306fd029e1ee827f013a3574671850915661edc0d8851c813b0f7413f81cb0a66104c6718a730f6e0fec23e8073058e043a041c1cb0d321fd44b388910e7a182c30382f90a66357420987ef09ca0fec03982eb0e76043a02ecccf04da171c0e582ec801f003c4c0405b87ce00ec16e8c1a801f262c4c487f509ae262c4c48983130a1fd4003826d0b8e35640a7805b001e1eec659809c801f016c1748007024a003c4c58989130609b42e3814f0d6235646bb8c07001226143fa8cf305262e3c64783e70076)))) (q (q (ReplayFast.packedGroup 6 0xc141c78d7f149e0eec3a48c93192101364c28369055901066038b0b1b2a00040038bc7059e250c2cf8adf182635e4651898500c21444012801519ba15544ab80d3038201344c1801519ba301c5858d950002001c5e382cf1286167c56f8c131af233cc4c487af162e00944c080d308522204651898500c235840e085550d322e3c0478b7d0c7e20b447a841319ae1fe405c892b14620ea40378a0f1122347c3b6804101aa24342f885b505f22364386891501220e8c31380828083010403b8b5280df26242aa80010382023c20987f901a623d401285a7130210a444080150d3213b4147806f166616bc48d80d5121a30bc2f485ef0c4e18644048bea80df26042ba85e500fa27940378619010501be32686470d9e18841c08c46809b323c3d88bb119e6334c134804d01622df2026cd6119e61ec45e38b0b1b2a0b3c56f8c13191e2ec466989890f5e28c41d489810172295c6348cfd17321ebc6b08d6f0afe26345f680cb060a01bc158804c8163143c04b40a18106152c2eb80ed0665025628880870c4e292c50281e480ef324c03b409191ea246c4868b3515ad023e00080070a22155427689570382099c0a98b1903d627cc0fa8a48810729ac3c0407d8c2618743234065814207cc032809505360a62030c025002a000400381c10aaa1a64276828f04ce23bc4c4808f016201f4030836d0106186c314862b01ce15ac0dd88b10bd5020e1b68699010606ec078883901210186000898900fa1554276828f03821a6400a8025011e02c460289810bf21fc403081bb08260f0c2f5407d8aaa0004069800709da070434c8015004a262404780b112ae099c0b9817513e60394442898501760f9c1eb80cf01821fc43ce83350a06149c26c87090c4e01f2060c311044e173205dc5550002009400381c104ce27cc4c289ff0176292a058c2dd130902461b4836d06d60dfc38486850a4e021c3128627080a0792047c025000207042aa869909da0a3c4ab89810b46193437c89850c3217e456982dd157e054c24740299b1e0bea013cc8d156d0096013802906d6000400381c112ae099c28883e716e20094014836b06d200044ab82670122023c0ea8d468123000400381c104ce14440f280910002001c2aa84ed01420704133851116e20d94013802906d20dac1bf898906da005406989430d320a3c4ab898109f213cc49e889d13060a340f8835101620cd4060898509ca11ec16d8a0081630f9c477898912861a64276828f01fa1bbc23a810111661e6c44e83e711de1bbc68488dd05d224541e78cc5134a165c335803d14a229ac058410185d202cc08089a48123260c000836507ce1444013802906d61554276895703820a340fa835101210096550811f011e115c229848b1586009418c84031309024647d8b8d087e024420f802506310406238803d18ad03f6272898518de0fea060c79d000e099c23a80fd08e202cc06040fd8cfa1bd4347814d0c71009e01385550aae260a013c001000e00a40e0895704ce13e407e83c5077e009a07ec001000e07040148d1f1ac2005466e8cf313121ebc6038bc716163654167894315be304c2cf83690aaa0dac1bf8b7d0172256c58b86b7171e335c41680d3130a328c4958a311ade15fc4c68265192600ba07dc96701f9009e4c2851116e2022400c8026819735846b7857f04c9025e0038b1913f500a600080290196001c4ab81c104ce025c2888aa116e2047c0478a8b130a155400083e7079a034c4b386991302262407d80fd9b3a1a5c6a78a3281f7100c1f38d97159a0ae4120841f0581025e00080cb000e070413380790f9500a6065800107ce034c4a1895704ce00a417180f7012e00040038957011e2a8204bcac30a6205940e28169152e025c04a40f7807626744fd40cb8aaa00040e0851109da104c28381f5130502c63608397130a133c04cc2dd17fd005600080070aaa13b44a1895701a60704133835f0a2a1a2c1f18c7f010a026404780a1002a0004003855509da07041338c7f014202141f1835f130203dc2fc886f0b0e259c4c282dd13122a245b280cf07f20af43fe83ef0195005618380bf009e2d34012816f049e05940b38237056e0e7c69080b1002a351c07681c503e608d207bc0010aaa333c4c240d3930a03dc4c18001000e14440e082670aaa034a07bc16102c6017c4c140d382e2034c1798dc681672ea4293893d11f501ee4c18533016601ea079c10b021a1d1456940ef851e1dec27640ed842e260a073c36f18ea052a072c5550a1a03661f5856481af220435940d5923a248436940938d1a11dc09a80930de2139469440c193f623d434d81e50182048c01283d9098d0226044811f08c1009e2018aeb0a9a023c013848a81a7345c69140d1800e099c08f8497036a260a054cca31b2a0b3c56f859f182635e405c80a8818b001c00040c3991e1ec40e6895e818306fc58e824081730a845c7882d0831006600c8985080600dc1f38b390a99007e011801f034e089201acc9513220b6426e8034814f01e4027409f837a307204ecbc71b2a0b3c5e68adf171e2df44168cd706f1026e4b4890e8113026c04f408381da03bc61e407b8cd63382038cc6b00e101de0178cfc80e7328c49540718f62370a033c7b104a9018e5c783f680bb2c5c17e404d93b200d61cc855d05a900be63587b118d1) (q (ReplayFast.packedGroup 6 0x20e0da8aed175a1f2a03fc48301f22c2203ec7a5159501ee66e87af1bbd01de25c898480df048447f406980f23002030c15d02be2822029c05300ae032202fc9671315010e0c3818b08f100b62718d688057133c47a809880530aec1d0839e804f200c4c540258d361a5412b4015804e23bc4c4898100be1554000802507ce03bc00a802901d203ac2d7813d15f626d432c86470c121fa40418984805326144c4800107ce1554030802d004e26044c4802b0bca00a4128879b08e2017c4c1800104ce155449e8b4507d100b64c185550aad00a64c282dd052603c40138981131200ac2f280290002017c1f3869900de0a4c00080290d32262400a82671302010c01686090b6222bc157861f00d100b60218989130200ac2f38027002a034c5ad896d005901be1ce8afb08062692021c02b131226042f389830aaa009c00a802d071203742ab402d8052000402f83e70aaa0f3c6028369005a0c844d2402d80ee27ec02f8983165a07845c1402b804e23bc0148555130200044c4805f01de00ac0218989005620e441e89830a6601dc00a85551302000401280ff005a017c1f380d303821a64077802705ce01ec03f898500de1a64164882300fa1d343a78c0f036d01be41580830216190c324807d174e16cc1628293151e093c1ce81031369010e037807712e2260c2aa898100022624012869901de009c00a860d0e8a36fc5c18c45008501be4c282dd130200941f3810b0c9211c4037829300fe100c4d24083805200044c183e701a61a64013801513021d3c30286cb1a2a12f203ec07f01fe2604085864308e216cc1498a8f0806311416687430e8e21143658d148057260c299802900ee00542aa89810002262401280ff005a017c06981c101de009c419807d130a1a64173808f13020f9c03d8085010e1a1431189b50cba07ec03f80ff04ce00ac306874f0c0a2d6c36581910ede237c3e48907120a10044a38dcf067100ae32185b30056093436d8403159901f603b80150aaa26040008989004a03fc01688330592260c02f83e701de009c13380b712e225f41f482bf0f2a020c145819f0c9201bc043807c811f03fc4c085930c8a1d343a7860516b61b2c0c888df033e1b842bb407b87ce099c4c08ad100de17dc2c9405f80ee00044c185551302262401281c10d3203bc0138015007a23bc01d803118ae01ec043805f01fe00b4021883110661dcc164897101660afc3ca807d010714c4066407d81fe2604145824712122cca021c839008501ee02f8001000e00ec069802711de07042aa8699007a315c01b803100ee260c4c08989004a0f9c077801504ce03fc016807b0c1a1d3c3a286051b7e04543658111155234542998971026234fa03dc9891302042c3248471106220cc4c28773059225c403d848b026211cc27286b90aad01ee4ff849b093e25b41da8751113a00240a886b311ca197c5bb405f800200c44c1805f000200c403b8971130614cc1698037004e005406981c1002e04c40e7807b19c2093427288f10d72075c6424077930615544c08001131200941f380d30d3203bc0138015001a004c143807906d60714298848f05a6183436880ff0c921b2c03b80d3050e009c00a8555130200044c4802506d6071416980ff0d96260c0098531001a123c4b686990f8234c203bc24711de237436a806f007a00ec33c86c080df099c32b80be808720f42388a6b01e500b64c480010aaa0db43f88465180a0a2c56140299306005401489690aaa155a014c0270052227459989828053260400a80d31312009c00081c10aaa1a6463b8985199e00a420381b680532d54482890711da037c4c286651b1e24f4115857915f20544016819f0eaa084c3878028805b24f433c89a30d1e104c2438c0a804f00540698001000e155435189831a0a009c2ab8969130a00b438f89210f5601ba016c9810002001c13380d3002a15544c18d050aae26240e084130ff226144b48533004e14446c586a3005a01dc2aa89810002001c13381c101a600544c489831a0a14446c580270aae104c3fc802d130a25a429989b70d4623d4319804d051622a4349848b1a2a0fec0018043004a100c2388ac902ad01de637805b066e01bc01280ad15d622fc17c8a51000a048c07a404d975e0132016c55712d2261420987f9168a14cc4db86a31232242c03788f50c6628643d58d1505161a4c1fd848b000600b423887d107d101be299841318de03f44e1835280c30db43f889fe804f00041f38981004e005435185550002001c4c489850bce1fdc4c18d050382099c30280e301b603bc28884130aae14cc2bc85f101c2172402787cb1a9a308c049404d93de26e2020c9690c65009e2aa8001004e28fc0ac815b1b8e260a013c289130500961f38026802b26243d78cf3194600040038511002a33746038bc716163654167894315be304c4ab81c1009a009404b8a3116fa02e44954025931201044c28001000e144401280150382155434c895704ce26041f38027009a018404b88810f9e02543dd8a290fb21f444dd89ff06da279440d80a104a2186431085ef19522eba030c555000226244c287b1002a33746038b0b1b2a001c5e382cf1286167c6bc8cf30f5e2c5c0308d61075220b4651851101a607045c78957191e02c45be80b919ae295c6348cfd173215fc53a8d6f17da) (ReplayFast.packedGroup 6 0x1b643b9848900020b244c482dd0d460f9c0018c6f011a260447a87ef148e03a405e80df0b2e1dec36e86e30fa21f5413380650cde013c2388087010a02ea073c24f0cd6047c6768145113101de271813319f6025c36c877309120b14164898916d62d9c04d82dd000204fc0a08cad0256121c61a8d9700ee000c4c08597148e1a4c1ab87d10f9e094423887b4812f26245b5809b0266138c09f842d012e35a4073801b00ed039e346824f023e039a0a2c1b9031a00c44144077827e261420184e3130635a4127804702ae0b2416580010d460b746cb88f50082260461a859719f62dac1f380770bce013203bc82b0ee61dec56d807682831dcc68e847a80bb262467987af00b900ce00a8033130104fe0008103130504f63d78cca81df262467980ee80671834019413b810a0af451c8c00826f2ffc17b84390096348c19e89d6826b06540c9825c8263100c1138bf8825f09a45bc8ddc824f04bc6aa406580ca2602077c2550f5d03964c18bdd1675038e4c18bdd105a31b43008cc0819327f4071405381f62b7c1e5800e808b039404a80a7175d00fe13380530a9a011401f80c881c733044168c6c81b7117c46d40cd894a0b142c840818232118201ec8db146a339464340338002099c01e80cd006625b4523809711ea1a8c02089811312263a01ec03d130600044c280ef18de038c4c181b513962614000898301de00f4637866b05ba1f2c5548079049e1a34149812d024e021c04085230a4e028400086a3019a260c4b68773021224044c480b30122036c238840f1752213c541813f035e0ca2093c477115610dc2188b2e81c706d469140db8b5a2602066c0cd0f7603bc4c28001130600f46378267036a348a066c0010f761f0c3e0809112da2164174803d130626142938b67120210b45a081031b2d0206019896d01321a8c07288ef14c21f0442c89b3019900f635180ef12da2614040842d011e260c019800101b610542168021004600744c282dd07ce0ae419d8a5b17fe012c4d28acd07f20ff46dc8431099210cc01e81b916ba21440d940819312009c2418985058a00140108023130600cc000896d005a35a4272808f0132025c0598081130626146b484e500661eec071408180b60b741f3833b17a61d2c4d2883f099e00f446d87c310aa0e2404881271816229453580810d7d049e4c480050042008c00e86a910622bac2f1812314d61482019c007130a0004093898307ce31bc0ec8033096e104426d82ef02c61564257403384ce104426d82ef0002156407981b5058e1f2c03c8032824f26244b68a331301006600c897e824b0054172408f89b6023a041c08312fd047600389da81e703cc00040f781ee25fa08ac45b0001044e2998a53131502260448000822334244c5406780ce2612086c1b50755042e29986811315042629984c48193099c06440d98a92036204fc007013d041e003869080e301c44c24103800e3412080c00718b903fe0038bc7059e2ff207dc59f1af103d64eb8d2281e700bc2c840b996fa02e200cc01b003103c657088cc800f001c00040ef800e0002030c06113150106020898a81db03ec4c5409b8136262a035c06b131503ae504898a801300244c540e99696262a073c73313150396421898a81c7342c4c540e19b4a262a06ecd9f1315036e6ce898a81ab1ae44c540ab8156262a069c22b1315033e161898a819b24f44c540cb94ee262a060c7cd131502fe562898a817b17544c540bb86b6262a05bc633131502ce453898a816324cc4c540ad922e262a053c721131502863fd898a813322744c540979152262a04ac71f1315024e4c48cf30f5e3192047c00109ca235c25187ef08d5020e1f38b0880f70afc22b8c2680ef099c095812f014e3552036cb5d0f9501960cf8b61048d00be0038d050d1900a64c1898907ce020c0e189810c1a2f2403b800716162df41688d6d171e301c5e385f915ee1714416837104ce274c2ac89bf002a23340b1816100ca00a466e8ca31a0a09ec4c2828d10b6214c679807b010e01e4047841b17ba324c0178cfd00da067425b82b3023e12cc05e88ac80f7001c13381c3009e345c600406d8f5e001c04e8ca316fa2e3c2e282d11ada20b45e3837119ba24ac6798a3117322ab42cf895b1bba35841d489850c0227946b78d1717da271c11481ef00f500a613d828d04ce001c1f18085081a148c6a687cb0052126415d81f30962300c450841a80cb26144c0860d0106070c13389d3051a23340b08163000e2f240498085081a01b4047866d00ca1f2a049c083038626043068bc900ee001c585809d16fa0b446b68b8f155a301c5e3859f0bf22bdc2e2882d06e2256c65188610276182c00a885b192631ac51b898500e205fc5ee898b114624f442b826713a60a3c2ac8025119a180442f885319ba024c01783b1012a091c0a28097107a29ac37985af08e20a4c47784a707ce315c01e831d15f61a1c3414097802a262c49e809319ba35bc3d78ca3130a001c5e38267105a2df41f3868505f606146478c9119e61ec43d2807d00f60fcc64a88ef0606315c38082aa812b1e5458d88230f1d024e41c8712812315e44c5408f8ab2099c19740839302104400a898307ce216c430860d0c0e182c2fc800704ce156461285c7051a058c0b08c2d096e09ec041807904820acc601848500fd))) (q (q (ReplayFast.packedGroup 6 0x1c01f8c00802300040098982801b0034008401385120184273400d804e003434c80ea80231fa44c18001005200cc013800d036a004c1d983c11582260458586070c1605043698985099e00c45ff8010802700044c18027005200cc00d83c7184a260414685f90c0e182c0098018803700a400d80271302181c30580128063009c009401b80020f9c1eb854f003217e44c040199306000401980270d3202641f388530206028400680190a4e272c018800104ce006c00e8cc500ae020a018c68d006200f427280370002260c08181b504ce0a2409a84e7015e063469b40378002260c013869907ce040c006868d007a13944c28a5b0046004458540318002260c00381b504ce0afc15c8aab180100664c180010206001c0da826719da01fc00c89830002001c0da8ced04ce278c15c8cb10169006601e84e50032296a014c00d019602844318871130a1a64585800113060b746378103004e0034014868d00222ffc06d84e5019900464c18001191e07340198c07000e06d407f8adf182628ec1ac82dd18de0264081801119ba099c6cb8d23023e146469b8097025e00c401d81ad113d00c60138b8f1ac2004466e8033000e2f1c4168c0716fa02e466b8a5901460ea4056807d19263242014c001130600cc14484e7036a2b041e382dd18de040c00684e3055a1a34577807901b203345ff40279306000401981b504ce02844c089891122274c1468281001a001c4668029095a129c43180cb130a21c4637813700ca0acc03c80f0802300444c2401382820372008c0011306262401880370002260c4c4803105ba00cc1f88027010a00340da826701de02ac08d89d304c223340098559005226040b184ab156e218c004840d00222cc4091811d15c100de08185230d320454076898080630b74017c0011306001c0da808504ce1f2c107881d0206100c15e849707e2012c03d8ac7086611142648c0100ea35a2008c00104ce297443388730b020e5a006c00d004e2622006c9890002260c019811319ba04643dd8985006e13842718b8f05d2044426a8103000e06d413387af10a20f9c04c8c6f005e00340008983130a328c0618c07000e2f1c1b18b511826025c0978d61105a065c5be82d1179633cc03b80e50752296415380ac801b04c4006801100622b34044804f06760cf4119852713960a4c09688991802275c04380a5081e260417889b48263260c00089851946030c6038007178e0d8c5a88c13012e04bc6b081b5105a33cc03b83a9015a2e6467e8a5901ca2f2c1688b7d0242029a088c4e50221046601b84db1309044e0008983000e021401b82e9036a099c3dd898507e2148c24b881d0f960af46ad820f00962b1c21c8c010992111403ac9e709c201d2032c001130606d4133800700ca300203dc98300020fc45808738806f00044c187c3022605043dd898505d2001c0da826701ce00dc1f38000806f046401b807917fe35a4218843303c901a622a807a806f00044c18007036a099c4d28119006e01a2089c00107ce044c4c2813101cf00044c1833d06760cfc1a08007036a099c0818d230806149c28f851901ce33dc3b986da8263044c3dd82e9050e261408cc001130606d4133800702062b344d288ab006e35a469183fb0a4e0422089c001130a10b408c83e70002260c08189851ad21eec17481b504ce001c4d280371a4600bc1fd8527139a044c09c885519dd04664c1800102060d0407983fb05921dcc402898081b3260c0008007036a099c600803706820f9c4d240ad9ac2051c2ae8142813f00041338085013e1032044c001015a000408f80890cc622ac1138acc815b100c5668081848222ac04040a78002001c133850f07ce00ec04c82dd048207b44d24043858e105402140998002147c26480d8809f000400382670261005e0008267000e114c22781e4802700040098017037a03c2023c51f0ac9007e00a804f014e3524141898309c610b46b480990266070c01982dd00020f9c09f80470036047c242801f04222d046568c2b0b2214b429b851f034a0b1c4eb8aaf07f215341e98189031e05c4117843c808f04fc027898309c610b46b480a71a920a0c04c80ad13122dac09981c305ba000435183e7080630d46cb824f0b2e0ff41fc88f50b4200dc09480470596055c164882b05a60a144eb814f0246048408c834b0d79053e23084811402092c06c414d802a013a02ec01500b9035600a80d480a700540294045802a01120a5c01519f5017e00a805e816700540594111802a0442030c01500c103b600a80ec815300540544035802a00d204dc0150135003e00a800e80d700540354039802a00e20a1c0150285051e00a84e881d70054075411b802a046a004c015001103a600a80e881c3005407040dd802a03720a2c015136502ae00a80aa81a7005406940cf802a033a065c0150195030600a80c0817f005405f40b7802a02da048c0150121050600a8d48816300540584027802a009a09ec015014d04ae00a8b6a8143005405040ef802a0262045c0150115039e00a8856812b005404a40c994762b5407740bd99ba370403b40bb978e260c5ee86010191025e4c28ca3191e335203bc13d1311019625b8bfe809f260c16e84e3018a33ec09f8001026626245b580970db22d9c3b98489058a0b1c03b89f701ce138c0998cfb012e) (ReplayFast.packedGroup 6 0x2f1c56f859f182600246b080ef11de045c0728ca31af228dc0268b0b19ae324c03880770eda0fcc01a80931a5633740428c43002e35a409d40098032260c0028c0700222df41688d6d171e2ab40038bc715be304c2cf80030aba004c3008cf3131215fc6b78ca31af2002451b87b1024a31ac5f08bdd00c62c2a004cb7d05a235b407240058002000c2ae8011171e2df41688d6d00162ab400989890f5e04ac679813f000e2c2c66b809d15be0ee40028c8f1476005400c87b1191e328c5d880091ac2003c0178cdc802b365c5ff8033005e337405d8024801300044c1809b003e070c21d8cec800b00440098981000e2c2c074801b0032260c0008013002226040748af7171e2df41688d6d00162ab44c48007178e2b7c585809d077235e4651812b008a358447a8699000a0054020400581a60024416860119e615fc6b78355003a009451b8cdd024a02140028c6b085a037c5ee809904ce0d6408381450b1202c4082401b804200041f180850a46006a010ccdd005900765be8011171e335c1688d6d0175000e0088b8f16fa0b446b6800b155a004c4c4812b000e2b7c0138b0b19ae02741dc8037008a00ac00680010006120c16280210046007415d8d6706e6318a015ccdd01760092002c98300020aec2918989002604ac022814b130200ac24180050d3235a422e803109ca00fc06080cf04ce17745088a6b1a4900de000800d002226240098007004e2c2c04e800309062f1c0958bff07ce0cec5668033006e337429182b5069e020201bcb8f16fa0b446b6800b155a2b7c1dc882d1616335c6de80e3004900ce21a801e804f00344c180190002000c0088b7d05a235b45c78aad1312004c0038bc715be1ebc679857f1ade301c13381b506b2167c6098b0b173e26fc66b80b912b6009c00c8001180e004c01580051312001c5e38699105a1ebc6b78ca3146e0134019800d0002260c4c081b504ce0214511809f092e313401b83771a4a085c2eb8a6a8067337449580770eda0fcc01a8093192634aa013cbff0676026401784c119ba14fc0398039129a3582001c00d130600040088b7d05a235b45c78aad1312004c0038bc715be1a640958d6f000600044c1801116fa0b446b68b8f155a2624009800715be002c0958b0b19ae02741dc8267036a009c4c18001036a099c4c0813f07c6021429180d11a9a03a46cb402799ba00b46378d230176009421d801e8007301c13381b50b3e304c4c08b0b04b62e7c4df8009017200cc47a80271a46000c01e83e3010a125c6268d4d006e355c69288810c7e085c3b886270dea0d142eb82510abe1e5c2c080b1103d00f600c80b916fa0b446b68b8f155a2b7c609859f12b626243d78ca3146e013466b882d19ba24ac03b876d07e600d40498c931a5500ce4c1801900020d6408181b504ce004c6478c6f1b2e1ec404c802f017a348c08f80c90a7e1db402583f308aa02b2013c983000200644c48013000e2f1c00880b916fa0b446b68b8f155a2b7c609859f12b61ebc6518a37009a00241ac882d025633cc2bf8d6f0a4e148c28f89d719ba280414b80a91256358403b843b0f3a1db4013898303e207d423b402787e600dc01a808717522aac04980e1107621fc6958af7004d00b65c78b7d05a235b40058aad178e2b7c04e83b9105a335c6de89890256011407180258afe00f200fc0011306052c09f808b01aa03bc022810901f9006e00380011306099c0da8d4c802726240068983000204ac13d8d1705de001c13381b5097215641ac8b9f004a004c1a780790f96006c6008233052e2604637857d001223d402a80510dfa035c063863f05ea1e043b8877f024625843138d7280270034000898300260b1c1778559173e0d6468381b504ce001c2088d1704822b8417984d3021a03d2009c00d0002260c2ac826705de2e7c1ac827b09b610442c880f309a2120450080f916ba33dc15280590092162a008c00113061f1c0008983003e015c13381b5051209745608011085a00b400980011306153c04c81b504ce03141fc83bd055a049c03c8c010252006a009c9830002040c16e83e7186a004c046811f090a01e40218d368023006400680011306013c4c18001003e015c0628989025606d413380bf09c604cc077808b0f3a004408587d508822aac62182d70065013e6b0801f009e015c0628989025606d413380bf09c62b042a7828904ba056434c88f501320b8460387b10f5e33cc5e38b7d05a20b3c46c8ca30fb2039c58582a101ca014c66e80850602041c2918497006e0fe40f48d25041e280412581aa808b011404d401f8002138c16e80c504ce0b8402e80011306017c14481b504ce262409580c518de007c69188d10b81017e4c18001036a099c1448133018a097402f800105c2099c27182dd018a017202fc10318de1a341278c010cd6047c03c88990087010c093405d930600045ff8d69086222ac21980790065013e4c18a3d00ba015c027405d93061f1c00040578296053409e8095003e1e1a027c983000204fc0a4805a809b33cc033403f812a04f4059804c807b00646b08d6f0296256c02e8ca3125500ee00c807300b900de000898304ce06d43e54033960a260a018c983011e35a2014c00100de260a013cbbf076d006e03689828033347c006c05f001a26244488980802700044c181b504ce)) (q (ReplayFast.packedGroup 3 0x28042618a9d03cd002e0018013131226042ae8549000a002c60382530011002e4c18001000e2f1c0088b8f06c62c2c1988adf18261574001802919ba06d4009898904ee04ac2bf8d6f01f61a64072803b1ac2022c07780eb099a039c3ea8069189d002600089830d5a00141ac8101036a001c13b812b07ce133438b88f501d205e405b85451206021c02a80a5155e313c15c82b31a46043c2938283012201ac0a24005930600041ac8197020604040da812100b6029c1f38211090a04b444c8c7d1599000e16e8019130600040088b8f16fa0b446b68aad00261a6441689890f5e35bc001855d000a301c0038267036a) (ReplayFast.packedGroup 2 0x261416e800d1306000400181b500162e7c0078005000e003400080130296000c005800f131226041f38009079e00440008983099a105416382b3189e0d0418f80f2802303a407b400795e226fc0b68006801f00041f584cb008d001e000898306b2040c08081b5000e048413b87b70a7e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x840002040000040a00000000000000000a0084020000820000044000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x840002040000040a00000000000000000a0084020000820000044000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x840002040000040a00000000000000000a0084020000820000044000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 30, 53, 59, 77, 86, 91, 101, 103, 173, 175, 182, 206, 213, 230, 235] 0x840002040000040a00000000000000000a0084020000820000044000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j6.mp hpred)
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
