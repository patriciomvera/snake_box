import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xc21442784d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1d2394718c5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de3446784f)) (.fork (leaf 0xfe17c2d84f) (leaf 0x12c828))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x20238460881)) (.fork (leaf 0x1aa25449815) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1c631461883)) (.fork (leaf 0x1ae1642b817) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x2022043c841) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d61ec3584b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xbe15c27847)) (.fork (leaf 0x1d62ec558a3) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1762ac4d83b)) (.fork (leaf 0xb615c29813) (leaf 0x120810))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1021e434859) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1a233464851)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xde13c1780f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b6334658c3)) (.fork (leaf 0x1b617c2d84b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x108a0f) (leaf 0x13683c))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x16e2d4598a3) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 40 [39, 38, 48] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f22e45b839)) (.fork (leaf 0x1a21842884d) (leaf 0x11e80c))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d239454869)) (.fork (leaf 0xf21dc33857) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1c61ac33863) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x640a813024043084)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1b21642b855) (leaf 0x12689c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x13623445883) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x10a16d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023c440871)) (.fork (leaf 0x1da2b44682d) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1aa1742a845) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1da3946686d)) (.fork (leaf 0xf61cc2d83b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e6354698c3)) (.fork (leaf 0xda1ac3184b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x15a29416825)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xba16c2681d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x14224447889) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xf61dc39853) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb0d5a2b2)) (leaf 0x3642e85b0b416628849032))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 0 2 (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1722dc5a839)) (.fork (leaf 0x1a21842884f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfa1d439855) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1de33c6384f)) (.fork (leaf 0x10aa13) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x5d03a)) (.fork (leaf 0x117197) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ca334648c5)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ee3cc71873)) (.fork (leaf 0x18628c41803) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b235c6a859)) (.fork (leaf 0xda1ac2682d) (leaf 0x10e615266))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1a233c2884f)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1aa15429815) (leaf 0x121892))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1da3ac728cd)) (.fork (leaf 0xfa1ec3583b) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d21c434867) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xee15c1b817)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1b633c6588b)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1181f7)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf61dc3a873) (leaf 0x13783e))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1be36c678cb)) (leaf 0x1762dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 40 [39, 48, 104] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(filled h 28 (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1a615c2a853) (leaf 0x11f80e))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1de3ac7186b)) (.fork (leaf 0xfe1dc33837) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c2344678c9)) (.fork (leaf 0xd219c31827) (leaf 0x12f82e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1322240c809)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d232463889)) (.fork (leaf 0x1b21642a849) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19a2b44688b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfe1bc3582f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1622b454831) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1141bf)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1121ef)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1e636c69893)) (.fork (leaf 0x1d61ec3786b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x720dc1a833)) (.fork (leaf 0x1d22e454889) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1be344678c7)) (.fork (leaf 0xfa1742a81d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023f47c881)) (.fork (leaf 0x1a626c49883) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1e61ec39863) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb4d62234)) (leaf 0x1ee2fc5b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 1 3 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1822e45b8b5)) (.fork (leaf 0xc214427849) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de37c678c7)) (.fork (leaf 0xbe15c2781f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x87)) (.fork (leaf 0x1ae2644b893) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1aa334628c3)) (.fork (leaf 0xee15c23817) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x14622c41803) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1ae34c4b857)) (.fork (leaf 0xe21b43584d) (leaf 0x10d613266))) (.fork (.fork (leaf 0xa212422809) (leaf 0xba16c2684b)) (.fork (leaf 0x1121ab) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xe616c29843) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e23b4758e5)) (.fork (leaf 0xfa1ec3986b) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e234466851)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xc611421803) (leaf 0x13a2540e815)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d63346588b)) (.fork (leaf 0x1b616c2981b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x104139) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19e2444788b) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1021c436851) (leaf 0x11762744c))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x1be35c678c7)) (.fork (leaf 0x1762d459893) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 40 [39, 36, 48] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(bitC h 20 1 2 (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1722d454839)) (.fork (leaf 0xb615c2a853) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1de3b4758ab)) (.fork (leaf 0xee1cc33837) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1c2344678cd)) (.fork (leaf 0x1c619c31823) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x12620c09803)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0x1b21642b849) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15626c45883) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfe1bc35867) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd259d338))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x104a07) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1b635c69893)) (.fork (leaf 0x1d61ec3686b) (leaf 0x107607262))) (.fork (.fork (leaf 0x10c145) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1d22a453889) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xc21742681d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1a224446889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1181df)) (.fork (leaf 0x1e61dc39853) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb2d5e2ba)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 0 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xc214426849) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23a4728c9)) (.fork (leaf 0xf21d42a835) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1de33c4784f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x79072)) (.fork (leaf 0x1762744d88b) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xc21642b855) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e638c69873)) (.fork (leaf 0x15226444809) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b235c4c859)) (.fork (leaf 0x1da1b42682d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xf61cc2d853)) (.fork (leaf 0x1622b45288d) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xb215422815) (leaf 0xced96242))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1e23b4728ad)) (.fork (leaf 0xfe1ec3585b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b6354698c3)) (.fork (leaf 0x1d21a433849) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1111a5) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1d636c6584b)) (.fork (leaf 0xba16c2a84d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x11318f) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1be36c6b8d3)) (leaf 0x1e62dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 40 [38, 36, 48] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17e2ec5583b)) (.fork (leaf 0xe615429843) (leaf 0xc758723e))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1d638c5586b)) (.fork (leaf 0x1ee1dc33837) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e234467851)) (.fork (leaf 0xee19c31827) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xba1340e80d)) (.fork (leaf 0x15629c51883) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x19e334658c3)) (.fork (leaf 0x1b61742d84b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23d4728b5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c23746d8d5)) (.fork (leaf 0xde19c2782f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x1da3ac568ab)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x2023045e8b9)) (.fork (leaf 0x1ae17c2c857) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x2023c4778d1)) (.fork (leaf 0x1021fc3b85f) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3746a855)) (.fork (leaf 0x1d61ec35863) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xf61cc1d833)) (.fork (leaf 0x1762b45588b) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1de37c688cf)) (.fork (leaf 0xc217c2b81f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x2023e470881)) (.fork (leaf 0x16a2744a893) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e6394718a3)) (.fork (leaf 0x1e61cc31853) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xb6d66234)) (leaf 0x1ee2dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 1 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xa213c26811) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1da3a4728a5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1de33c6584f)) (.fork (leaf 0xfe17c2d81f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x85)) (.fork (leaf 0x1aa2d44e895) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ae17c2b847) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x20220430841) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be3646b857)) (.fork (leaf 0x1d61ac2582b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb212423809) (leaf 0xee19c2b847)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xe615c29843) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1021e42c839) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c234466851)) (.fork (leaf 0x398370680ce18823026) (leaf 0x130830))) (.fork (.fork (leaf 0x9611421803) (leaf 0x7a0d40e815)) (.fork (leaf 0x16a2b4528a3) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1d636c668cb)) (.fork (leaf 0x1b616c2984b) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x10e18d) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021c437851) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1da394668c5)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 40 [39, 38, 8] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1822e45a899)) (.fork (leaf 0x1a21c42884d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x10e1e9)) (.fork (leaf 0xfe1dc39857) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe619c31823) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x13a26c4681d) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x19e31c61847)) (.fork (leaf 0xc21642b819) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13623c45883) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1b634c6589b)) (.fork (leaf 0xe21bc3582f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023f44087d)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1aa1d42a845) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1b635c698c3)) (.fork (leaf 0xf61b43584b) (leaf 0x106605262))) (.fork (.fork (leaf 0x103145) (leaf 0xde19c17827)) (.fork (leaf 0x1131a7) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ba1742d81d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023fc778bf)) (.fork (leaf 0x1a224447889) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1141df)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb1d5c2b6)) (leaf 0x16a2cc52835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 40 [38, 56, 104] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 0 4 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822e45b899)) (.fork (leaf 0x1a21c42884f) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xea1cc2a835) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1de37c6784f)) (.fork (leaf 0x1021842e851) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x6704e)) (.fork (leaf 0x1762744d893) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ca33462845)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15224444809) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b235c64859)) (.fork (leaf 0xe21b42682d) (leaf 0x134838))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xea1cc2a853)) (.fork (leaf 0x15a2ac4682d) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1aa1742c855) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21a433829) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1d636c658c3)) (.fork (leaf 0xc21742d855) (leaf 0x129822))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x11018f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ba36c6a8d3)) (leaf 0x1e62ec5b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17e2ec5989b)) (.fork (leaf 0xe616c2a853) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1de3ac5586b)) (.fork (leaf 0xee19c2b837) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c234467891)) (.fork (leaf 0xee1bc33863) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x19222424809)) (.fork (leaf 0x15629451883) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d232462889)) (.fork (leaf 0x1b617c2e85b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ea3cc72875)) (.fork (leaf 0x19a2744888d) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1da394568a5)) (.fork (leaf 0x1622b448831) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x2023045f8bd)) (.fork (leaf 0xbe1642b847) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1161ef)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ba35462895)) (.fork (leaf 0xf61ac3184b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xea1cc1a833)) (.fork (leaf 0x1762b4558a3) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1a233c6388f)) (.fork (leaf 0xfa1742681d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2023f470881)) (.fork (leaf 0x13a2644a893) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1d6394718a3)) (.fork (leaf 0x1e61ec39853) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xb5d64234)) (leaf 0x1ee2fc5b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 1 5 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1722dc5a899)) (.fork (leaf 0x1a214427849) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xf21d439855) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1be33c6384f)) (.fork (leaf 0x1be17c2b81f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x5702e)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ca354628c3)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12589a))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1ea3cc59873)) (.fork (leaf 0x14624c41803) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be35c63857)) (.fork (leaf 0xfa1b43584d) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd212422809) (leaf 0xbe16c2784b)) (.fork (leaf 0x1622b45588d) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1aa15429845) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23b4758ad)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0xe21a433849) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d633c658c3)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021c434851) (leaf 0x11862926c))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ba36c668cb)) (leaf 0x1e62d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 40 [39, 36, 104] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1722d44c839)) (.fork (leaf 0xe615c2a853) (leaf 0xc4581300))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1da3ac6586b)) (.fork (leaf 0xee1cc2b837) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1a233c66891)) (.fork (leaf 0xe61ac31823) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x18620c21803)) (.fork (leaf 0x1ba2744681d) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x19231c62889)) (.fork (leaf 0x1b21642b819) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15a2744688b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xde1ac3382f) (leaf 0x1358ba))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1da3345688d)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x123816))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x10d1ef)) (.fork (leaf 0x1021f43d875) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1e635c69893)) (.fork (leaf 0xf61bc3584b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xae12423843) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1d22a452889) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xba1542681d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023fc70881)) (.fork (leaf 0x1a625c49883) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x2023846f8d9)) (.fork (leaf 0xf61cc31853) (leaf 0x139842))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x11a804)) (leaf 0x1ee2fc5c8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f22e45b899)) (.fork (leaf 0x1a214426849) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23a472869)) (.fork (leaf 0xf21dc39867) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xd619c31843) (leaf 0x12e82c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x610a212422843084)) (.fork (leaf 0x1b62744d81b) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x19e324638c3)) (.fork (leaf 0xf21642b855) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e634c59873)) (.fork (leaf 0x1922a444809) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba36c6989b)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x110619430))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xee1cc33863)) (.fork (leaf 0x17a2b44682d) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17a2ec5689d)) (.fork (leaf 0xea1642a815) (leaf 0x122814))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xf61cc3585b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b635469893)) (.fork (leaf 0xf61bc3686b) (leaf 0x1318b2))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1422741081d)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ba3446684d)) (.fork (leaf 0xba16c2a81d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x110a1f)) (.fork (leaf 0x11718f) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1e61d439863) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1da3ac728e3)) (leaf 0x1e62ec598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 40 [38, 36, 104] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(conC h 7 (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1762cc5583b)) (.fork (leaf 0xb615c29843) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x106a0b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1c2344668c9)) (.fork (leaf 0xee1bc33847) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1c62ac51883) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d633c668cb)) (.fork (leaf 0x1b61742d81b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x19a2b44680d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1c23746d89d)) (.fork (leaf 0xfe1bc2782f) (leaf 0x11562326a))) (.fork (.fork (leaf 0xa213425845) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1101b1) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x18e31461883)) (.fork (leaf 0x1ae1642b847) (leaf 0x124818))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023c4768e9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ea35462855)) (.fork (leaf 0x1d61ac3182b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x20230440841)) (.fork (leaf 0x1762b45582b) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1be3446784f)) (.fork (leaf 0xbe16c2b84f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023c470881)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1e61cc29833) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb7d68236)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 2 2 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xe21442784d) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1da3a4728c5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1de33c6588f)) (.fork (leaf 0xbe16c2781f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x5)) (.fork (leaf 0x16a2744c895) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x19631c61883)) (.fork (leaf 0xbe15c29847) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ee3d479873)) (.fork (leaf 0x20220438841) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b235c69897)) (.fork (leaf 0x1d61ec3582b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xa212423809) (leaf 0xde19c27847)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1a616c2b853) (leaf 0x120890))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1021e434839) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1c234466891)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x420740c815)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d6334658c3)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x128820))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021c43786d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x16e2d459893) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 40 [39, 38, 56] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 43 [41, 47, 35] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822e45a8a9)) (.fork (leaf 0xe214426811) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0xfe1dc39867) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe619c31843) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ae33c638c3)) (.fork (leaf 0xc21642b849) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15623445883) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be36c6589b)) (.fork (leaf 0xe21bc35867) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023e440879)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xea15422815) (leaf 0xd159b244))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1da3945686d)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e635469893)) (.fork (leaf 0x1d61b435863) (leaf 0x105e04406))) (.fork (.fork (leaf 0x102145) (leaf 0x7e0dc17827)) (.fork (leaf 0x1111a7) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfa1742d81d) (leaf 0x12a824))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023fc778df)) (.fork (leaf 0x16224447889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xf61dc39833) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb155b2b4)) (leaf 0x1141b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 42 [34, 58, 10] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 0 3 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1822e45b8a9)) (.fork (leaf 0xe214427811) (leaf 0x11d80a))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfa1d439835) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1de37c6788f)) (.fork (leaf 0x1021842f859) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x6604c)) (.fork (leaf 0x1722644b889) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ca354668c5)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x13224444809) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c23646b859)) (.fork (leaf 0x1da1b43584d) (leaf 0x10e615428))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb215c2a853)) (.fork (leaf 0x15a2ac5282d) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1822f45d89d)) (.fork (leaf 0xba1642a845) (leaf 0xcd593242))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1da3ac728ad)) (.fork (leaf 0xfe1ec3986b) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21a433849) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ca2b452825) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d633c6588b)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x10d18f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1fa3746689d)) (.fork (leaf 0xee1d439833) (leaf 0x1378be))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1de3ac678cb)) (leaf 0x1762dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 42 [44, 46, 34] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x17e2ec598ab)) (.fork (leaf 0xb615429843) (leaf 0x11f88e))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1de3ac6586b)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1a233c64851)) (.fork (leaf 0xde1a433847) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x15222414809)) (.fork (leaf 0x14e29451883) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1a232462889)) (.fork (leaf 0xf21642a819) (leaf 0x12789e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15a2744888d) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xde1ac2782f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1822c456831) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x118a2f)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x114a27)) (.fork (leaf 0x1021fc3d877) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1aa34c62855)) (.fork (leaf 0x1d61bc3582b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1de344678c7)) (.fork (leaf 0x1ba1742a81d) (leaf 0x12b826))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023f478881)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d6394718c3)) (.fork (leaf 0xf61cc29833) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xb5563234)) (leaf 0x17e2dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(conC h 11 (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 1 4 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xe214427849) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be33c6388f)) (.fork (leaf 0xfe17c2b81f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x5602c)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ca334628c3)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12581a))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ea3cc69873)) (.fork (leaf 0x18622c41803) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xe21b43582d) (leaf 0x10d613424))) (.fork (.fork (leaf 0xb212422809) (leaf 0xda1ac2684b)) (.fork (leaf 0x1622b4558a5) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xe616c29813) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e23b4758cd)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1a233448851)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xea1541a815)) (.fork (leaf 0x16a2b4548a5) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b633c658c3)) (.fork (leaf 0xf616c2581b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1021c436831) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1a233c668cb)) (leaf 0x1e62ec5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 40 [39, 36, 56] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1f22e45a899)) (.fork (leaf 0xae15429843) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1621c418811) (leaf 0x1de3b47586b)) (.fork (leaf 0x1ee1dc39867) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e2344678cd)) (.fork (leaf 0xe61ac31843) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x14620c11803)) (.fork (leaf 0x17a2744681d) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1111c7)) (.fork (leaf 0xf21642b819) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b632c4d85b)) (.fork (leaf 0xde1ac3384f) (leaf 0x13583a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x10817b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d61b43584b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622a452889) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1742a84d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023fc78881)) (.fork (leaf 0x1a22c448889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x2023846f8dd)) (.fork (leaf 0x1e61dc39833) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xb355f2bc)) (leaf 0x17e2e45b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 24 [8, 56, 88] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 0 7 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1722dc54839)) (.fork (leaf 0xe214426849) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f23a4728a9)) (.fork (leaf 0xfa1d42a835) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe61ac33863) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2102202402803004)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x10f1c5)) (.fork (leaf 0xb215c2a849) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e638c59873)) (.fork (leaf 0x19226444809) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1be3746d89b)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0x110619268))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x20238440861)) (.fork (leaf 0x1da2c45688d) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1aa1642a845) (leaf 0xcf597242))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xfe1ec3583b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d21a433829) (leaf 0x131832))) (.fork (.fork (leaf 0x18a15422843) (leaf 0xf616c1d81b)) (.fork (leaf 0x1131a5) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ba3446688d)) (.fork (leaf 0xfa1742d855) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x10ea1b)) (.fork (leaf 0x11518f) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xea1cc31833) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1ee3cc6b8d3)) (leaf 0x1e62dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 40 [38, 36, 56] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(conC h 6 (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xe615429813) (leaf 0xc758730c))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1d632c5586b)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1a233c48851)) (.fork (leaf 0xce18c23827) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xda1341680d)) (.fork (leaf 0x1662ac51883) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b633c668cb)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x19a2744680d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1de1bc3382f) (leaf 0x114e22442))) (.fork (.fork (leaf 0x10114b) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x10e1b1) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xb215c23817) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023c4778b1)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ba3544a855)) (.fork (leaf 0x1d61ac3184b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d62ec568ab) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1be3446788f)) (.fork (leaf 0xc217c2781f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x2023e460881)) (.fork (leaf 0x1aa2744a893) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1e61cc31833) (leaf 0x13a844))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11b806)) (leaf 0x1ee2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1a21442784d) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x19e32c4784f)) (.fork (leaf 0xfe17c2b84f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x7)) (.fork (leaf 0x16e2644b893) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ae17c2b817) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ea3cc71873)) (.fork (leaf 0x12622c41803) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ee35c69857)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xd212423809) (leaf 0xa213c2684b)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xe615c29813) (leaf 0xca58d240))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e234466891)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1308b0))) (.fork (.fork (leaf 0xa611421803) (leaf 0xba1540e815)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1b63346588b)) (.fork (leaf 0x1b61ec2d853) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x10f18d) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021c436869) (leaf 0x11762726c))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1762d4598a3) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 40 [39, 38, 104] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1a214426811) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1101e9)) (.fork (leaf 0xee1cc33857) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1a233c668c9)) (.fork (leaf 0x1c61cc33863) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x11620c05803)) (.fork (leaf 0x13a2544681d) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ae31c61847)) (.fork (leaf 0xf21642b849) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15623c45883) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b634c6585b)) (.fork (leaf 0xe21bc3382f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023fc4087f)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17a2d45689d)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1e23bc758cf)) (.fork (leaf 0x102a03) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf61b43582b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x109145) (leaf 0x620bc1682b)) (.fork (leaf 0x1622a453889) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xc21742a81d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x16224446889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x116a2b)) (.fork (leaf 0xee1cc29833) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb255d2b8)) (leaf 0x17a2e45a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 40 [38, 8, 104] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1822e45b839)) (.fork (leaf 0x1a214427811) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1e23a472869)) (.fork (leaf 0x1ea1d439835) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1be33c4784f)) (.fork (leaf 0x1021842c851) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x73066)) (.fork (leaf 0x1b62744d893) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ca35462845)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e638c698b3)) (.fork (leaf 0x19224444809) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23646b859)) (.fork (leaf 0xfa1b42682d) (leaf 0x1348b8))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xee1cc2b853)) (.fork (leaf 0x17a2c4568a5) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xea1642a845) (leaf 0xce595242))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1da3ac668ad)) (.fork (leaf 0xfe1ec3983b) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ae35469893)) (.fork (leaf 0x1d21e434867) (leaf 0x103e00260))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x10f1a5) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1d636c6588b)) (.fork (leaf 0xc21742d81d) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x11218f) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf61d439853) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1ea3cc6a8d3)) (leaf 0x1762dc59833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 40 [39, 8, 104] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17e2ec5589b)) (.fork (leaf 0xb615429813) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c234467851)) (.fork (leaf 0xde19c31847) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1c629451883) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d234464889)) (.fork (leaf 0x1b61742d853) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x19a2b44888d) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1bc3382f) (leaf 0x114621440))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1e22c456831) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x2023045f8b1)) (.fork (leaf 0xee17c2c857) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x2023c4778e9)) (.fork (leaf 0x1021fc3d85f) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba35462855)) (.fork (leaf 0xf61ac3182b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1a233c6384f)) (.fork (leaf 0xc217c2b84f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023e478881)) (.fork (leaf 0x1aa2644a893) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61ec39833) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xb6565234)) (leaf 0x1ee2fc5b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 1 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xc214427811) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xf21d439835) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1de33c6388f)) (.fork (leaf 0xfe17c2781f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x5b036)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1aa334648c5)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x18624c41803) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfa1b43582d) (leaf 0x10de14426))) (.fork (.fork (leaf 0xb214424809) (leaf 0xde1ac2784b)) (.fork (leaf 0x15a2ac5288d) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1aa1d42a853) (leaf 0x121812))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1101d1)) (.fork (leaf 0xe21a433829) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1d636c678cb)) (.fork (leaf 0x1b616c2581b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x112a23)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021c434831) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1da3ac668cb)) (leaf 0x1e62d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 40 [39, 48, 8] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x17e2f45d89b)) (.fork (leaf 0xae15429813) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1de3ac718ab)) (.fork (leaf 0xfe1dc33857) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1a233c66851)) (.fork (leaf 0xde1a433863) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x10413f) (leaf 0x12222408809)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a232463889)) (.fork (leaf 0xc21642a849) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x19a2744688b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x123896))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1101ef)) (.fork (leaf 0x1021f43d86d) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1e636c698c3)) (.fork (leaf 0xf61bc3582b) (leaf 0x10960b264))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1622b41882d)) (.fork (leaf 0x1d22c454889) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1a233c6588f)) (.fork (leaf 0x1ba1742a84d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2023fc60881)) (.fork (leaf 0x16626c49883) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x2023846f8d1)) (.fork (leaf 0xf61cc31833) (leaf 0x1398c2))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xb4561234)) (leaf 0x1ee2e45b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 1 2 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1722dc4c839)) (.fork (leaf 0xc214426811) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1d239464869)) (.fork (leaf 0xf21dc39857) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xd619c31823) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2402803004003004)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ae324638c3)) (.fork (leaf 0xb215c2a819) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x11e23445883) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ba36c6985b)) (.fork (leaf 0x10716d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb613425843) (leaf 0xf61cc35863)) (.fork (leaf 0x1da2f45682d) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1aa1d42c855) (leaf 0x122894))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1da394668ad)) (.fork (leaf 0xf61cc3583b) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b635469853)) (.fork (leaf 0x1d61bc3686b) (leaf 0x105603262))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x7a0d416825)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1a23344684d)) (.fork (leaf 0xfa1742d84d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x12223c46889) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1e61d439853) (leaf 0x138840))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ea3cc728e3)) (leaf 0x1e62ec59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 40 [38, 48, 8] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1762cc4d83b)) (.fork (leaf 0xe616c2b853) (leaf 0xc8589310))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1021e43b839) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e2344668c9)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xbe13c0f80f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x19e3346588b)) (.fork (leaf 0x1b617c2d853) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1de1bc2782f) (leaf 0x115623444))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1a631461883)) (.fork (leaf 0xee1642b817) (leaf 0x124898))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x2022043f861) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1aa3144a855)) (.fork (leaf 0xf61ac2582b) (leaf 0x133836))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xba15426845)) (.fork (leaf 0x1d62b45588b) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1de3446788f)) (.fork (leaf 0xbe16c2b81f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x2023c460881)) (.fork (leaf 0x16a25449815) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e63ac71863)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x124e42274))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb8569236)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 2 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb8e1718b1084132c341048b6506190d9619b88e486c716945914361863a04ba1adc77506ab1d1c39f41ed9ee207b47b9435196ee0b8a1a7ceaf09423ac21a6ce851d2d07ae77b81eb1df10d1e7c9834686972c4438d884886931c6c45d89b083df07bc7ce434783de3e6a172c8c511c50b8658882e516e60b821a2c77b14850946589889504a10d0e5868209061a2d9458b43419626238c5e588e083df3e5c0f78f98867f23144d8433d958e2c9219dc7db0fb20722104c20916190ce6587880717861ffa19bc92912562c92105c1850b5a082a19acb110ef6212a199c2e516210b861708b10866315145c28546865f25bc0e4432d87f22c52194c7d516310bae588831d05d50c9e1758b10864b0e741cb81c486372c340c285ad04750bf61d382fc862b2adc5504313845a0baa188c49f0936072a186c20316190c2e5528b18861324b449381cc860727044dc8b2485fb0e840e242fb826604d40e542f787fe10140e542f59f723f22125c24b1bf10b761258df685b3092c6fa42d7849637ca169c24b1be1054e0a98d0c859b054c68542cb82a63422164c1531a0d0b1e0a98d0483f707ec67f42c583f633f215dc1fb19f50ace0fd8cf8855f07ec67b421f843e3382148c21f19bd0a3e10f8cdc8517087c66d4289843e3362143c00b19a109e61208c8684e7090464242718482320a137c241190109a61128c64845708ac62a42678456314a119c233188d091e1198c4483fb30dc12381fd185109961238c2484c32c143aa425b96121b3212ccb050d7d09465818360849f26bc5e889b2849b1424092407980f20712125cded000237ba11dc1ff161908a609280290255089e215849b06da124a048cc5d0122317a10fccd503a6335a0fdccf319ea061e5868187162d07e66718b6119c907de6878d1103eb06fc58641539a02075c681411b998a330c5ae8ca08017002c6598cc08017092c08d8241191208fc63d823b18d608ac62d815303ee07e40fd821f03ea002c7e38fc517d5002e0058bf883eb07d4603421f844e30420fdc21f183d07e60fd8c2e83ef07dc61f41538452313208dc241047e08941158233193a327c6458c8d190e31dc63c8c6d18ce3154623811b03fa07e46138c291846305c0a98c14823730dc08d8c308497090411f8225195e32c465082491932321c63c8c6518ba2d2462f42499942322c5ab8c8c848f091c60981cf1829091e0fc8c16848331f40ea8c7e847f089411d8c68844b08fc120822503fa07e461c8c3b1866309c6148c23182e054460a42418466312211fc22b18ad08ee11d82330452312a11dc22b18b108ce6208003188508ae62781d118a108a60fb8225187907de0fd81f7185907ee10f81fb1839087e113821f181d089e11382291f8a3f0c5f4422980162fda113c1f5180908960fb81fd185507de0fd81f7183507ee10f81fb1819087e10f82251f863f045f3422580162fd210fc1f5180507f60fb81f9183107de0fd81f7181507ee0fd81fd1f823efc5f241fd80162fca0fdc1f5180107e60fb8c0903f207ec7de8fbb17c107ee0058bee83f307d45fe41f783ee07e47df8fbd17c507e60058bf083ef2ffc0facb0717f5002e5818bec801300245d3800a83e700245d2800a83df00245d1800a83db00245d0800a83d700245cd800a800f00245be800a800b001459a800683af0014599800683ab0014598800680070014597800680030004596800283a70004595800283a300045948002839f00045938002839b2c245828b2083972c1c5818b1e83932c145848b1c838b2c0c5838b1a8387002c57f8008833f002c5798008833b002c577800883372b8c005419995a6002a0cbca790015065653b800a832727bc0054191916e001a0c7c8b1000d06364418002831721f4001418990f2002a0bec76d000d05d63b4800682e71cec00141718e6a000a0b7c733000505b6389800682d71bc400141658dde000a0b0c6e9000d056e36f800682b31aa400141578d4e000a0aac6a30005054e350800282a31a7c001414f80061a44000414d80061a3c000414780061a34000414180061a2c000413f80061a24000413d80061a1c000413180121a140054123801219fc00541218cf6002208cc6790011045e33b8008822b19cc00441138cda0022087c6430011043631f800881f7173c00440f98726001207bc391000903d61c7800481e70e3400240f187160012077c389000903b61c3800481d70e1400240e987060012072c3810009038e1a8800081bf0d3c00040dd8692000206dc343000102e619f8008816f0cf400440b5866a0022059c19f000902c60ce8004815f066c00240ad83320012055c197000902a60ca8004814f064c002409d8322001204bc18f000901f60c6800480f3056c000407782aa000203ac0b9000901ce05b800480df02d4002406d81660012035c0b1000901a6057800480cf02b4002406581560012031c0a900090186053800480bf01dc000405d80de0012023c06d000901160358004805f01a4002402d80ca0012015c063000900a602f8004804f00bc000402580560002011c027000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x109c6ff837f1c1d109e2138e1c884b1094715424b9b9e092a145cdcd051509be6e5826e85a7371c133400789be0b4c0038dc508863752003c0071bc5137e6d784d79b3213466c184cb9ada13266af842d9a920b1e69a82af83ee3482144ccc9048d07de21081f7058e0abc6738cc7051107de0fb8d12884332d420ecc8f19450246611809085eb3084048427985ea09e420e8fae84f309e47db42f585ea108420e8fac884309e47da41ed83da3dbc2108f6483db07b47bc43f987f23db42108f6287f307b47bb42dd85ba108c77a42dd83d63c0a16cc2d908463bca16cc1eb1e010b5e16b84231ddd0b5e0f58efc85970b2c16b837f1c2d0b5e2138e248597109471942c985920b2c1bf8e148597109c71142c9884a38c215dc2bb05920dfc70942c9884e388215dc4251c5d0ace15982bb06fe384215dc4271c3d0ace2128e2c8497092c15984431bb90ace0038dea85170b7414584431bb50a2e0038de884df0b6413784431bb109be0038de684cf0b5c13384431bad099e0038de484cb0994165823319d60aea132c1f71a2d091e12382c905660a2c674424783ee3452048c26f07f20244133824704ca10b2262c521162d0fa64fc87490f9a12020f9c1f315bd0f4e0e8808300f50f2600083e886ab0a9c0b383d3079108c60e98354831b0744118418b831a062a260cb1105e20c4a25fc491170a124a043c0d303a2027c2178239010d12f624a8b4f091d0b9e58882e316d20b9a25dc1e116be078a05dc1d5017512de29f8b168963201458744af90022c3a256c7ff161d12ae0008884895307cc33844a790922c42252c84516210d4e0008352894723ac58944a191d22c4a0aec1d302b9125e0e8807a8063073c0184205840a2c321cac0050729121e2a08b16890b152458b44838a8e2c5a0ebc545162d06860eb81a0840308045864071800601c2240c1d30e7d0a6e14d8b0e85330a64587429f853e2c3a1f9c3f316290f861f08b1288ff238c589447d83e62b7a23dc8e716250fee1fd8b1487e30fc458a4479954a2c6223bca9f163111d64258b1088e72a9c58c446595462c62230caa116310ba61748b1088bf0744379445b908e2c4222cc84316210026004867c851f15342a98b2284670a3c1198ccd198a04ec6614233996608ca22bc22d06320bb206cc3ad0766071206ac0d901aa071222ac9ad179a26ca229c32300a60492228c0090cb619f2105c05d0056082a216c42d186908ce1198cba883f107c7c6444f883e3e2a048c09118c10fe61fc8c70852f2c3c0518323052d11364728b128897293452a833c880f39842038e62889336544088d96888f365440b8d96888b23a402143df96260f7c07783e08887374c1248dd0887f368c6d28d951b2e36245bd8d80887b39844978e6288771ff45874439963228c455043e387c62c4a21bc0ff16a603f221ac51f0a5210ce52983e6849f1374279832f049d081e1038b0c87ef092458685b900b208ea1edc18116190cae0838b3902050a4658881b305de0ba2143c5b30352161a139c6b111c509a63bb877f039109261958b0c84832c4417982e2847f05a417f81de844b0fdc58a421f8f021e0c0e441fb8a862c5a0fcc5b907b5054e0e786aa825f04a45a7812e8217127424c8b2281c3398420b8e62801707e4148815303f608ac678821f04e609a40058225047e09046688cd30492042c6458cc301c23172085cc6518f20a1c6458cc3021631b2143cc8718ea321464d8cab196632f2134c269192a0a1c08d8ca684e70a1c08d8273195632fc0058cd2852307dc68d41f99a5e34b414881f91a3d0a461158ced058a0b34138c1f71a3108ae1488271046632fc1158273195909c66678233196632ea119c22b1952329c12481fd192108ae0fe8269192d07f61388433086a08ac119842d03f910d60488c6288670fe4639442d9862016c61940079bbe001c6f044279c32001470d44259c4e236471444239dd61434774442188423d7c5308f5c88432c4c7ae85991ebd107e7c483d51f0d10767d481f31f5509e67d880091f6509ce1348c9b04f20fe411f8c7684d309cc20e809104d110761fc8c7483ef343c0fb8b110f0a34421bfce0d162e0dfc7054297852e2c3a20dc32f0392232c4d64419961a16b42088311082b05ec106820688232c34108804d06190ffe58c833b065e2a7a1fccc6d014a31ba043c08700f50fd658988c7138e1abc471420396322a94553896f067507fe58681ff012e080a1f7cb130d72271c1a043ed96322acc3e28aa487d30ddc1d6835287cf290c5e98a3e87cb109c20e81ca853b2c3c14e809b03950a861508b0e87bb122c075849087b70df429f43d793e627d40e441f583ea1df458843d5956a2c621e9cb4b05050f460d483cb82ce08340f243c9854e059c14243c585f6072c01e8108846308c403d405b80b62c321dfc0c7019607121ddc58b0b1e2c8a1dcc9411296073214ec297053a02741d4c2a903950e9604780fe873f15245b28542872f27644ef8b24872725c438f89ac8723025c0e5432f92e20cba1c7cac9162e0c6c587438d918207221c5c96f118226ba1c4c71712e226ba1b4c5ab06d1062e58988f30316239a1c3cb6304090e1640e8b2487070c2447343819186238a1b9c3f516290dbe6a58d6086d736541568d9686d30df41fe433d95860cf21a4c9c70691)) (q (ReplayFast.packedGroup 6 0x39f21bfc0910bae0dfa2e3c0910bae13246d842af8bae024415742898bae0244144411b8bae024408d42c78bae02441638d8a89d7002c27544e18b8e13820f6c5c703d90fe62e383f88847171c21145298c3e14a2293c61f0a4d0b662ea82d885bb175476b82dc8cdb187c787466b8c3e3c42334c7150e320722333c9d308f9199609a803b020d060e0c1815c8cc32c4418c84c0837706dc0dd81c48cbf2c441748b5b064d19761b58da28cb329245278b248caf20b441481cc8cab0bcc0d981de820b041459b81028ca716b40c0823a8c9b36541618d968c971f5419a464996321f5456484768b4f169c31a86478faa2c3a123ce87069e091a14ccb0f0c6a061414c4645862e0ba2321cf491e523cc2320c0910bae34cc157463f85fe03fa31ec40108062c8a31dc9db136d18e64df89ae8c6302241548284874b010427683a48c5b2c3418b862b830a081a314c4070c4f395471a8e3e8c4b07bc22783470c39188e2ad8b168b7f16cc2df88c509d32944522400b8bae13a40058d310429002e132800a8c3f3c142c48f068baf338c0b48ce48b8f2c5c2e38b0c8b97172c2eb8b128c3b3e9c13c46179622030418e85d88c2b032c179803501fd16ae58b837d0b5612da025c1b10c0100ce0258033006107e60fc8b168c27288450f81cc8b7716ec2d68a408c23139c2788b22837f06f40df8a3e8b17162c2ed460f8b7616b4522460d86ea126c25e413b998a04ec661460b9626224425181911411182626e84d28c0f222c50540d181a2033c4d7460586fa13f424a405580aa1802301c9f11551180601a80308bff2b2431b8494809300cc02480308bfb16b42c345fb962206f418e82e086f30de41a944ef93aa13bc5894039807200c22fcc4b709060dd405881ca8bef2c4c18481cd1122128a206c40d0395088e6a282231a8d17d66ca881b1b2d091e74781fd9d463ae208dc1fd0236091a2f9c08b0ab90bd618881cb011611ba048c2f5008602422f8ce3f1ca917be79e8a211e7d00b6081802d01fd08566a282151a8d17b678e8f308bd7207c0e645e99ad635ca2f3c31d0665174e13485d28bcb365440f8d96829305240e545e394ae28fa2f0c0350bb5177e1bd84b68bbb16ec586424587620eac0e24243848609140e245db846e08e40e245d996220bcc0d283328baf37ec44a8dfc8bab3b642798eda8ba71d0424045d18076072a2e7c481039117367538ebc8b9737ec1af8dfc8adb015c2b645c984d228fa2e3cf670b763da22e2c28f0395170e18f8b228b8335cc6c4445f8df2117a0beca0b02fa284a0b0c47f02c2128a2dbcb130d72297c23f4297961e18d40c282968b6b24e449b8b248b5f21542c9884c8b53299c5248a448b4f18dc23b4549861220642a445a388b22edc253459f961e0a9c0bc829e8b3713fc06184d28b2f0c5c17645938ef21dd40e4458d8d62054a2c5c035074916264ff8b188b0b058c064c18102b9020e22080c901050a6e58782a901360a6a255c88b0955160e10b821d06211316262857f95661182150c211007e12ea14fcb0f053e2d441504387961a0e1c186457787aa11822b9c77b14a6291a1d2c2ff074915be1ac83528adb00d406681a70061159e1bd83528acb0834108831083bb07745b381de8ac3079c2aec20d0422072a1cfc31705e60694176418d873e2c5a041c0a101060632219c77b0865155e17f816303bd154e58c8ab113e211820e0c037038200c22a8c3b5076e07122a6cbab0086151c04780fe8a9727dc4fc81c88a930cdc40983088a8f13bc4e48b128203041c5a381008a8b022c08145439e323cca29fcf191e590b5e7858edf05ad14f675a8ec88a6f3a2c74f45339cce39f2288ce3b1ca1109671d8e5685a70b4c21244df9b3636c226bcd9b1b6d13461638d84899735bc6c244439ade362a157c2af1ac107de0fb8d3c884f348c69e437f83ee34da159cd231a6d099e00384431cd1001e00384271ca5001e1bf82670566001c701437f86fe38f2133c4cb04ce137c6e444cb8992135c6d944c9885a13446ce442d858e132c6c342c7858e13246b842c7855e10b46b142af85120b1c6a6428983ee0abc69c41f7851207dc692407b83a2031c042824500f50d6e0e989f90fba0d6a272ca730eb510865678758883f2b74513441d95ba1b521b3c51106cd07f60fe84e4848f07f465b82470842332a144c1fd0512107465c41ed83da107a270c4e1083d14c679d8f4c8a5f3ce47a6452d9e763d2a295cf391e9514a67898f268a4f3c4c79245259daa0b72291ceab1d8514867568ec08a373aac76045199d0a3a6228bce5d1ce5145672f8e728a27397c73a450f8596391a125cdbd049514166df824a8a03364c6d344fb9b22369a27acd931b5113ae6b48d7a8017002c6ac44e98016355a272ccb7051107f627281fd192513966478ca484f33e8413c42cd9f3e09e2162cfa11f4909c67cf8fa4845708ac6a04265845634fa005c22b0016350a119c2651a4d08ae2728271059a0b14119822b19dd13961328d2a89c7099469442799f4609e20f7cf9503dd107e7c1841e889f3dfc22741ed9eb607b2270cf5903d90fe67ab83f888473d541fc42dd9dce0b7216ccee505b107ae77181eb08463bc20f5c1eb1dfd110e727842786fe38e2165ce0905950b2670382c88577381415d44259c020aca1bfc007084a) (ReplayFast.packedGroup 6 0x36d23a9c42b03891d3e2458b9309190c4e58882ef0625128602184a08e1b0c4430684910132072a32fc22d0cbd09be386826e85a71c34169428b8e1a0a2a282c70d0a09092e386824a800f1c3400342678e1a099a3a6c1cb06220d7423745998c6a026c247436d94c21664589435388560db41a9474b812e01f40f245f388e211b41ae85f2852b00ec0804293852a0a4c11d4067892a019c24547458c6e11e23a0c4d90852134a2cbc2ef0b2d0c5658c895b06291cfe58c896708ed1cf602086548bd3368c21f84490bd11cee02c812e8e730f54559827c8e6f1aac31181ca8e6b398449d8e628e670dac6cf46998c461a62070ce611cc60384206473190a2217c59246998d561a62396c08902111cae05384848e5327e411846b3962e0614359472785560a9459143b99cc20ee47314725962a16e402c83f089031c5c2404723918a18e2173c21f16222c3417782e68e3b1c7c10f47198bba157c5214717830e2c3458b85b9096d1c562dc8b148e2710c423b4711961a0c5c0de831a8e1f2c644f882208e1b370c1838dc0845708ac6998d3a8e1739e42188e768bbb177458b45cf8a96173a0b9c3d5156211b20b2c16502e60722117c3d508f1060e117851f03051c2604782ff04fa2dc413d454d962611ec2a684a28e0f27c42bb469f89ba1a7a075c0e501d611ba382c9bf0a8e1aa4078846880ab06d402a470389da010421b4701941a2f145084503962a016428183f08dff084c1078b2280db072c1d4808d00d301a4036806101751bf65228bb914791bee33181bd05d90d4658880cf05e62c441a883328df32c4417785db05c5165e11685968def023c13e46f596220bc406782e285070a0c5a582848443256c2e442198432088418843d185de0f42379c46f169611c2335c61b0951172655882dc8a03294c2e444f58a0213d46ca8d971b1a36045bd8d7e8b972acc505452991ae28fa16ecb1908c22f0c23942bb85ba14a2137c26f057509961328d52845708ac6aa45298cd614a2165c66b1e450b2616485cb05963922378c2c91c891bbe1648e4285b33b4c16c45f98bf22c5a35dc66305e2033c0de85968d430f54350468987aa1aea329c31d0d11192e3258b1080ab02fc02a46018372194a2c2c1a30b0907061d381c0888b11145894379875a0de22d1c0530c0115be1d0851d0add12ae4b784aa8193147c064404b8196012a2a0c5b1063e114207bc5a3162103a658b80e901ee1502376c7c70e8a1dd424044278992109a375c8d711aa0722374cac908c91b9e28e851f03891b963e5846086f314741bc46e39da20b62018c05700611b863a4848086c3014c1b040d781a6035c0e2452782562cf409644e389c6149a30ec8c51625180605f81a70c01018603080650501150e78a85431e9207b40f7861d068e113c1fc8f451e5214fa336ceb903d719b476681ea8dbf217436e406f942e3cfa036c06d00ea0a02034c06900de0a02321cf151e3a3cdc29884e103de18741a3844f0c86108a36ec45b1782129236dce4d122a392a36ccb15087a2c4a29ece611722398a16bc53d05ad1b5e284805902590e36463838c8d7f2c340de86be8dab2c444358853094d1b4e0f38b3b03c91b465888459176211d207ac0f503951b3e5878d7f08921b366c48d9e83af2c5c2d681d7170a1aba20ac41516191ab64da8bb313590ea615383a881db12dc076848287ef0f6c1fb44479b2a365c223882116490a3e09b8139051e0bea21fcda5087e35fc6c44373962a08945c083728c73256c31c45678a3a159a0a9c6ad02a517d62fa85e503991b2e0b181e88d93034c36446579b2a195c6cb43e385e607821f0cb1307c62dfc1f040fd805e011c07e46c9813e125a05ec0bd017e0712362c37107291b0e3358f208d830df425e46bf8b6608ea35ec08f0d511aee55886a08d6b2dfc23646b3962e16b425b46af962e16b424146ab8ab22c5a093c7210e3e0722092c12516a6049a064c1b901911aa62a389bf08d91a5e58887210d2d1a9e0b48a088d4b12445c0848e86bf0d7c44a8b128d4711c45a3846a8d4313b4047846c8d2f050409e869716211a7e2a389ae8d3b028c248469b8b22077a34cc6130006072a34bc8550b26129234aca0d176a284a0efc04103bd1a4e0c084b6895727dc2554691961a081459e82068d1f058c17f827c8d1b1c6c4e389ae89572304255468b94ae291a344cb1104920c8c32385a28c0f07242a586068d0f151c4df84688d0b0c8c11d468390aa216c0f0434b869609241864129811a11b2031c12900c604921eec721065d08a633e822907ba072a340ce4b162a39ac736843d1c6e144233fc4f305e2023c084467d82660264095467b8852033c27e86088cf3077c05481e08cef22ec33ac9c7136119ce13e80ab050119c609b8139164515be215837b0add187e07c81ca8baf01bc034827a836306c40ef446788ce2e4c23445d58a8e143425a89b48b8b2c340bd820d0409149658b84b7090a025c2e242338bae34cc5868d1f042a08cc69d8d4e89c7175429242d78c3e175416b41eb8baa07aa264c5d709c50b4e2e582d28577172c15d40918bae02442648db68593172c164450f8b96143a132c5d704c919be2eb823283ef02442eb81f68457175c11540078bae172c048800689a3175c04884d0885b175c048842c84cf02442eb85cb04ce))) (q (q (ReplayFast.packedGroup 6 0x2c5c0c286ae8437086c0e5414b94a627c45054145828a052c0e542739626231c1394831815a09ea417ca4d148d029e05380b10d2120b60c3823a857b0b0415e81ca82f305e4151482b842a1f3a3d9c05906461eca257c73110d611d2256c4ad095e2f04587406f80de3cf2414c089020d1d8e0bd820081cb0394077822480d3022403444a590aa1d8c25246cd9ae61b3424b42878b220a1a413c7471415209607280ef07e51ece28487b289a701442028372843b13f42694217842e08740e5482390ae1c6c25241658f820592410cd9f05151f8637787e0903f0adc0d047438eba1d0c2e7481d843e1fa237dc5db0df50a266508288903339bc28c44e9917a13a2409c2d309a2204a40bc43d1c6d204e22480a090230bfc34d480f93521162406cb151c9610f429943b981c207541dc480b962a393420387e490130dd41ca48078bea000c15f4279813e12fa0f7c1ef04f104b604c812c8cbf0a2c16442ed81820bb21a8cb11062e197a166cb1103660d420d7c6f11cb105760d7815c830706bc0c1427184e20b32402c6cf092d0bb617981a505d9200e08d82b28fc3396439ace6f0f41191658881a50c89195e3e387af0e6a144432b80a08fbb3c5429f47a99c6a1ea23d6c04f00e1149e6b58d7308861f7213bc2ff04ee1a6a229c0a30a4d035606a84528f5310943e387af087a393428842d39ad610b405087a705a51a6679e86991e7d190e56486028be70b2c321450589da17ca164c5050591092e12582c88a1f141428742c58496143a0f7c1ef058909c60f782708a331ea428c47ab8f523a523d0c7a91d25099613287ac845708ac3d6428b9b760a2a399cd510f5518de31b8b168d671acc58b47138e262c62110c22116311aee11686ba8e3308d43f0435386ae0d4a300c36d0e310cc61988b168b8f1804586425b80b6096a130c16904c109be13787a081f301d407c41658e661e820acc15902c9155e01d81350422013403841a3860e0bcc25240938346155a03fc09300fd165e0d28596834f069c0d181c485a7171c1694801811a02ea3f9cd9f09ad09be3f9873281230244137465f96220bbc32f42d986de110a0fec1fd05b11ffe14a831083c7079459b81e2846708cc3d547af9cda1eba3f9c7f31b3d001e5868d33042a001a3e8c7d109291ff646284e993e213a23fac9b913b226d2176c31d05d90b4616884588f1304d41088070884310843c447f3889236023f7c1e702d2282a3f5c0a3064604923f4c8cf0f991f9e1658f348f83347c340cb0d1a6608543e0424196220efc120453d8f5e14f434047e59caa1f1a3f1c5db05d91f763d0836b1b3d1c562ee89f109d222f438a428189fe0a02189c31706251f5e6dc828a8fa73cf439b8f3e8e2b1c5458647d180ce017407a47cf9a9e1eaa3e6ca4117ba28f23e4c5db02b9172658c89f10b911f1e73587ae8f8701041f147c185660dba330c06500ea1a9223fc043008211fa245cb1101821982140c09f091509fe13f8b5f05011ef61b78d7489970dbc26547bb9cd61ebc74747b985de069436947a19aea35fc3678d890f411ede751866c892f36d4137407f80fe125a30fc49500ce187a3dac095092d184e108802f0975070679e86131e7d052604c8526817f014c05f81c08287050c0a447b3814604923d8c127135d115e06082f108ad1da62038e348a67144429946e596322adc372459f918a291a14ec59f053916d673085b51cc51a2e45e868a85c708d43ea82e305de2c4232ec21f0cb91c2e1fc86248cbb294445e8a468a870e5c4db418382c6060a15fcd95057e365a0aec16302b9113e04c855c868f113c1a3443f887e150a321c43f0c85190632e87690c8114ce385853281231da432e80908a331c2c28c434d8e160d320fbc76903ed13463b4865d09a110b63b4865d08590dfe3b4837e8b8f1da432e85c6855f1da432e82ae82371da408d436f8cba0dba163c65d0ed20b1a275c65d09d5002e32e800b1ad235f20f7c43f03dd0d1e21f83468f5f1c2c74047ad8cba359a3d5c65d1ac91ea63858e8285f30be410781e484cf2c3410681e8800f19743858769000e14cc2c182668c4b10fc0f686248f4f0dac6bf46138e6e075430947a587aa023c23347a382d228345ee86a68f4336846b584ca8e73023c39c479f94a61dec51f41df94a22c4c1b68a5303bd1e6e39b84868aa72c644ad85528d6718d43594799919e26c23cbc65d0ed20dfc1b782148f23188431786fe89af135c137478f96322acc372478d8862256c237478b94a227c451f471388ca2f7c389478586f6123a07cc0f90166072a022c029008a0822004c507001105de05880ad03cd057e0bb815f02b9160e725853d1c9910fe58b8f8f0c6e3e42161cd8f087d08662c1821902150afe16182bf03951df60d58b0c8cbb356c11a8d5c847b2c3c6c08d8d0cb908d611e8b110fae08d458747738d863cd23b7c8cb11a20722272c4e50fc5137e1aa876e8143137c169407b814210bc03d47718a6e0b5a3b7c3a903960234142476d89262d4424a408181021b223b5c31716210a263b48cb302760a223b0c7610ed3322c0628c8c8e6735d46c487328ecf1bbc72c4765918623240e447638f8e1f240e447619966046a3afc169141506c601a81b0852b04d414a475b893e026425f43e59cc20f94731475981461d3a3aac26f1b3e) (ReplayFast.packedGroup 6 0x2c5a176c13d071a163201bc0cb006e00c2118c96f12e20cbc1348528841707d43bd8b0d0ed60c9a09cc9f1027105b60d4881082d701a458641399566228a03cc04d025d01b61db85a280d301b42188b170b5a03140d9831d00d21c6c17982951632259c1ee860d03a6021c4398133093e1d0c1c84069962e2c64310862f0c6e0c74218816b00d22c3c2d6883f107621040d987210e3620e44b7899d07ba26942a585f90e8a08bc179808f0e0610640b984f11626023c179831d02e61a8c273835f0dfe170c18681870876016445284b1046205b458a81e706121282036c069161e2c5c2d680c500da0b3c328865b05aa0b6c58c86490e3e1c8438d854b0b4e1e3c16e83d5011e121404386730ffe1d0c0e283910b460bec147857500f101b60368b1881c7142c228406d80da01a4587864905da08dc11c80c50e360bcc14a8b170e3e1c842a585a7063a23642d681b30af6106420a8743038a0e442c58053026604e409b82fb09e2175418683750a821492038c2ef0fc501b60348b0f0c922c5c0d9871f0e42152c18e85a705da168c2ed84190e8501a611681b3162e0c5c071871b00e21c8438f82cf00d22c6441f80c51082152c036871f16321c842a58ab30f1e0c2c1ee86e10ff20a5a036c35500da2c6458b8637052e082c051863506ea22ba105c7ff159212f2036c73f115a01b431a860c81c703141cf40718422013409a803b041601c2034cb1908622c5c2d6883f018a165c167871f0e421c6c2a5878f08c20d541ea8485052a01a4453857501c6168c21781c48b2f03142cb45a58b4a16c4591487790ee11b241ccb1912b620e2458c12b16450f7e589859100820f7a457c3a910e122b61ea84788e4b2c54284837d0e4922ae214888c8caf1f1c32b89331cc122a658882f10bb60c9a22dc249063a116a2c6c7790b19200604d880087db2c644f883ec8877061c0c2843a820b0bec08281ca914f2c5c0c2863501d922960a7814702d2173a315cb0d0b5a18aa40ac32f163117f60d485fc8c6308b41788630891b0df424646a5803a005c21883110d4917961b585e5161d1e9e27f874084cb09946a2822b0cde347c5b78d468f0f2c340d587868b3b2c4c530859c84b3010c12c46fb819e1bea259c147096500c60088030855f256c3d3426f855e09ba36ec6dd1621190e4b38642833b067440a44d789ae2c32411c8231621134e2698b1491472c6423c8bdb08c1116e22d8b108177022c05d456d876215b202ac3b300a9023604686b4891b18d4246462d961a069431648a186ba126c379448587aa2acc047868e81bf0c443b6407986ea1212013c0df004e01e2015c3fb00560fc2421c9f10f1d1ea63d48b128c3b210c58c432d962a0cb45a083fa850f228446c82870c3922864678b14913f0d7c1a0470b9e863dec38542cd9622198c166466b8b1e19aa44ec08f08d2226e4f8872a91330d7c234489786be1d7a44ac7cb156611e2449c35908d11d76028830c8c9f2c3418e84108ba70d7c23d44a98c9e12a22a2c1330a8912ce3ae85d28253186425981288df70bc437d488f86b20de222dc45b177a1162100cb67040122360468889893e11b2324c6491631221e528804116251b2604286c8910b031438d83a487af2c542dc805907ae1c92441c5910f85220628684fd08a9211e58a805101fa211a3cfc9f10f3d129658887cb0d2e1292374cb1912ce19263748bdf0c9121fe2a58b1890fb10c44ad86f290f713b401e874c8bc71dec2f1472b87aa11e21aac22d05de0d52323c50d09fe26c227cc249063a0c8c58886470da112de39584b686df3ca41658f3506dd04ae09c84f9025521e61a981c489230d7c235426f84de125a153c50d13b612420bcc2a702f121de0168310872302f40e28053025d017602e83908e4f2c340e5855d013a1a42204c4090e4d21d658681a90b5a183420888728def0bfc37b4873961a15740e5817b0d2121c60c283230545041604581048a0b159428243f587ea172c3a4832e825b04cc096486f810a0412434c2490831219e4ec89b086972c443e588570695209e17f803b086d18fe38d80c50c7d0f5e5c383f285cb2c4c52882e48377235c37583d7104d00c60dd803090cb23144d8808b0d51170e58681a50b851ad635a846a905713245868d331a7620aa430cd73047a363c2f44675918a19d242dc01d002e0264188849080d701d4035846a86c715041b1474388560dec25e40bb893e026409980ba8bf304fc3a142c78bf21a42137c761099234ec3e78d75058e09bc0484859962e0dec28e86b28c4b108c31246dd843e1b72425ca53147d2126108803b0fdd05960b2828a829304cc0a4437f996604ec1bf4815902a1522406ce351019211e58a83f3171e0cb2111cb19065e118210dcd451a8e2c34111821a908b01f4054869090871f5423b47a78862126c351452786221a8a26bc21100a20e1a21fc08f05fe1c0a216cca1196604ec169436f9e3e10fa048c761099234ec3e782b306de149c6b5842d01221e9c26b42719e523c7c7988f4903da09c41a387dd87f21f747a2483996322ac42a58460881b105c2064365962622f41b2482d849220b22e4c7b3161e2c644ad85c8906f0d3428d45c38dfe081a207c3a9081e1c9a187c30f0b8520d658c87cb062901a61d48069039520ce1918b0e8dd32c643ea86e88d5f)) (q (ReplayFast.packedGroup 6 0xc5c4628a4701820aa4559843882cb04e4586812b1c6e0aac2c881a90e7a09b40b4806902ca09dc13a86bb0b961c8c1af84ed08cd04e609c828d047a04ac71b877b13e205e2146c2ab01820e9211ecb110ec220ac69982651af236b446d824b0fae0bc4470822d11d61f040958e370182082c2cb4139961a04e43e58b11047a069209cc1390256165c71b423d8f961f142458b0e82cb34cc13282331af2236c6bf88e10ec205941644139847a2c340958e37035609b43c08783051a0aac55989f102722254230863708622c5c27f860d0e2a216c29c42ab9a66099411988db1b56092c3eb84a111d50a3646285f284db34cc13282331af2236c6d6824b0fae122c470423d847a07d43bd826b9b5a2c44699826519660c6408d824b10561f5c6bc848b11c108f60958e37118a04ac3c58e3682ff13d40bf42278fae092a0bfc685049505e652b88c5147d04de6bc823c825704ac09b850f1a3e19bc115823311d61d8434041378256347c337822b0466236a095c12b1a660992095c00b11ee2374474850f0bd235ac47482c51b5a2394468822d11da2c3418b80c1017e0cac28689db0146114c09588a702f204dc17d826b02fd04de09b80a305e208b418b8b1901820aa40de84570ca202fc0bc82fb02fe0aac146826d06c6089c372858901d90cae6b588e505e223a41628dad045a23b4468850f161a0c5c58c80c10552239c475885506561aec58c813b19661efc42087750ef2106c1978d330f2e328422f87fb15661192195c1bd08ae194432d80c105e208b43df832b15662c62195c2dd08ca2c5c2c486370fee028c357884d10e20a3c38d826b065517a66bf88f10bd1237646e850f11c635e4659811b105523de6bb84f50a1e21843b0882a91eb046c26448f18ec220aa113c4ed06ba119a0bfc0a3062e08b4151817f044d0aa64ad843109da023c05188a1114e05e41e282a9017523ae6bc88ea91db23a41628dad11a210cc58c48eb9aea0b0a219c9f1086523a646d8cb3023620aa473c761105523966d582c511b61d8441548e3961e36041b5888891c32c3c6bf84491111237e099808b021123464688b0c91bb3604587800b06d613ea46dc00b1af213d2468c761099208ac46d8b0f1afe2344287882b0bd335e46c685e891b71ecc58a48d585f6042218cc0c111a20c6426048d384ca35ac0058d7709e923466bf8b0f001613ec27a84491ad635da406c635162d0c26184815508f513ce4068b12897b392c72a8b15097a14f471a410389e6040a466c08f090a232c0e248c791b20c942f18b128b9729442e5468f811e1a3a343cb1308f611341af868690b310a44504201961a16e40c288c706460164100484f8b12088241dce9b048d17ee58880c10bf5202e3df884f1075200610a8b0c8a7b202c29e87c688170aa424f880083072c5c42c818287f72c5420583fa8f5f2c3437f81a90d2114463e387af0b061442465c4ed1125231e58680590b7216c2388cb110ef61b7a254c711161d01c618e8070812b025424743018c360c0426d84a8918706a4010801d003216b443946df96221c6c36f44a59622129437683dc8deb198c37a45ab962e1b9c2d5467b8cc619ea460c0c5018211623d8c9fd13f628dc3d848a58622072c45284949037206c1568b0e8d7f2c3402c86be917f17742d687cc8477080411d47699c9a2c5428985170ed21bba018c239046e0efc0e280d9006a00c245cc40b081122de09a803b021122d62ed83d28df70c7437d4863834a0baa429c9f107cd1cb6099872c8e2710c424f8492844f089c04381c487e32c541bb83ad07e11a1643087d68703294444583808713271c1c4408d862202340e545618e261d3a28ac85310c62c92289c5130a2a160c72c454985fe0afc01d8560870b0d5c29342b38ec20aca0cec92b125206741c28548831b0bec1478375031916c658681850d09149e010801b0a4d11162d884448ac3365432682530ac122ce69d87ce915f042c35148a78c6a2c5a389c63708621c4a452c375162d0ba611a87d505d1228e27687a483f70dec0fd418383060712444cd8d1b4520fe58a8e4b087a1f9229cc64f10e514d629a853904751e9655887a4907721ac426422f845e11b2408c4310e251d9610f87650f151fe646b82228fc7236446787248ccf218c33347b98faa11e23d1c3d5011e11a23b5c2f707f90d1652983448d4f141c591459f94a2167a14fc1690d4e2f7c50741e1853e0aa4587403f807e08440f040ab815602bc0f2475d830a016c338831b0f991a563d1869514260db40ee46e18dc22c3239fcb0d00b22c340c086e18b7208ea35ac021003a059c2ae87b887970db452983ca883b1ee4108425b883a096a23eca4f10c6272c556847c8ce3016c2ee823a8cd726c45ec89ae871b271c1c6465782722c62117c637045d192618886b48be70cbc34645df872e26f44d84555961a08443ae454f8dc607ac15d85f2851f0a3c2a785550ce10ade15e85df057a0adc2d245df8b4a0ae40e545d18e8a1c322e1c08b11110f8e0e5855d00760f8a2d8cbc50899169e17f83cb0ba20f8a2cbc8c50f15163628281e08b17177c58b457b91b21c92252c96f12e22c442c984a48a4b0c443c644bd8f8e195c73144a18ec21f021c6c38d13611146278866a836b030c06289ac807306d41d3803888770bbc0ee439f8e4a) (ReplayFast.packedGroup 6 0x1f2c2a9451193e22c5c58a85350a2210a427f875b119e150a288cb0f0a222c5429e4543834a1f2c559823d0e8a25bc4b8860d043e22fc29c453d919e1c6c23e85a9047a0fb44b7897115862b1c10f83e7101614ee2ef86588a6b144458a8b0f15661f2c41187830f021c6c467847d065e1b542d4860315860cf44de85428a232c5421f8b130f962acc4f8839d0f021e0c11144ef9c82395429e44db885213fc38641e183c216641bd824289b301042c644d584920c7440744d18042007c0704019802e006407043e984920fa225ec735102e0aa225cc6e916322c5c04a8b1306fa142455987cb047a27c44b789710e8a087c3a78597013e015420981810b5512d658c87cb0cad0fa618e864a86df0d3c7438e9b027632cc5878d7f1942204c2688e41097a20ec0f583e906dd120621f8b1288e33a1c1a7877088c71a0c23a445f84022c521fac4050f110fa616b8537087e13ca1edc32f135d0f5e2888e8e873f34ec2f9439d917a1e2a1c7c7c708bd0c6e3bd882e85db2acc32142d9835e125a154ce3f026d0a9e02481ca84b71ef416c40ef81de0cb209bc4510cf901fe5338a4d1481018e2a98063086208f2031c06304b6136458984b900fe2c6438d8137073d01fe031825b09b6135425a807f054e2c5a12dc2a9118a018c277807f0aca1c6c4d8825b161e1434335820d04222c5c386863707d9096e38d88a704b50aa603184ed16250a9e10682110f221c3212dc66b1362143434e415194be12ca046c8ef11f626c203fc24900b60e741048b1680c7018c0a8808d16262c6412d807f0b2d096e02d806302a2023458982a705521594106821107aa056c38d8249162e0c6c58781570dd218dc43a86c10e1a026458a84ff04b50aa60ad824904122c5a153cb19011a2c4c153856508e20d7c528823d13e20fd2153c05b0492056c1048b1684c7143433a425b854e19da12ccb151176191a0adc1ab05d90236031815b02a2023413185dd163208f415487fd12de25c412c881d04b61b1a131c3d716ce018c0a8805b105a2c6411e896f12e20cbc10f83e8811b2c6458b824900b60f5c5b38ab300c605440ab838f0c6e159410682110b8e16b42b7860d10e6023437980bd08c6098c37743d78492016c1ce8209162d0e763be82ed834a208a03fc78100fd055e58c82ed08ca25c42a54095962a0df428483d680c7018c58c89670479018e03181570f022c6403fc32f0479018e124805b10462c5c37286f3073a016c1248823034a2c5c10486e50de60d641ae855d00fe162429a80c100c6171c2d680390476071429d809480c72c6417687e300c50e7658989c706be0b9203fc05b0492208c0d282090dca1bcc1ae855d06b21ae41ce805b04920694104835d0aba0d642e380d7007201fc0e2439d963227c43a282ed00c6233c3fc8b150e920df4240406388fa27c438d824900b61f341ce8a3f0ce22c3c52483db10d60cf406b8063137a191a377c0390f6a0712372cb0d034a159410446298a8e13744da413792ce04da24bc7350c52125a36fc36b0ea918ee6b5863a8db304cc41446cf8f0228fa364c8d90a8e12e44d746bf91c235ac43046bb863a1cea0c6c18d162d1ae65598b18826f271c09b44259c821092352c1810d3710bc3a9467b816620c22f3cb110182179a2bfc57f163101fe069823900fd0a860d4859105410f9679e8a1d1e7d038607083e50db1115e40c867b08ad1a1658687d5046a0a5c58b468186fa18d428487588cfb1cd424b867b8b063952112c225171a0fca01bc0370389071e0e380328cbf17745868323030a013411d4079826a01e2320c9051202128a14ccb0f01460a5c5b8829885a308d412482d0874b0e943998d33056508ee11d8b0c8c770b643aa84390bf30dac26441ff961a016418e81fe8be71f3c10a45e9899608521fdcb1506e20fea1a8c1a506a1146644180a90d35104e58a80d90e49103e586831d0d7d102628c8b108753102420983a88813102420745cb8566132a28cc5930dbd093602c824c8a270864103830d02f6013418844c99afe132a259cb130d72271c226411b82361ccc699880289431ef4400417f89d605fa113c41b084e13d4470822683ef23d40fb44979ce21e8222fce710f55115e738851888a71bc428944518de2396a222c6ef0a25110e3778e5a8517368414544399b42125a132c2651aed002e132800a845708ac6bb4427845635e220dc22b00150f8e3208442875f19046ba43a58ec2109a1d1c7610991046e08d8426873b1d745864071834a01c21c0c1a507c50d8e3ec85f8868b259c389432b875e19ea190c6f516210c664318b10860b111458942ed912a2c62155cab10f450aa64f8834481c70c84071428d860a114201bc39d006d09de09f82ec84eb053c259426d885e1b22135c9670d4908f64218b1882cb0e04589413991862c3209bc8bb0c7504ae4f88165025607d43bd826a825704e4586812b162206f4135412b82ca34cc1328b0d0ec220ac46d823d026e04ac71b813902ca1d84415823d1a66295c58681bd04da231452385dd106a13b4659813b01820c743cb8ca10e3619d4346850d086219f44508539162d04de6d5824b19661f5c09d81370f2e1c44650426d8272198c06783a30f4d08f63e5812b1c6e059452b81391a66099458688db11d635d4164865f0d9e1f5c6d5822d05e2)))) (q (q (q (ReplayFast.packedGroup 6 0x4141f1412d8b1e0c0208dc72104ed043e16c815a820b0e941d740fb8cd209ba076c1f70f9d035e1a68520816f2c4c71a834a814738fc41f8e8e8103095c05d4039807212d2038c4ed0e99018e01a8176807300e40968b17020a01c40968039162e147c082851d01ae0c740a988bb16321f2c26284310b12018c559874500d20bcc0ab887480e32c4c05f80870dcd018e038812d00722c5c28f81050a3a035c18e815316321f2c55985ad0b1206f4185871b098a25c44b780630b5e1bb43f8882d161e04dc14b4071825a00e458b851f020a147406b8b190f962acc2c481bd0e8a1314218860d05e6028c08282f3025a00e458b851f0a3a035c18e8b190f961314218806902a622ec03881570101028e58984ed017e010428c86e705f602140844071825a00e458b8b190f96028c26284310a3e041428e80d7063a054c1a480710a1a1d6a051c4ff162e10a43ad8071820a04b401c8b17063a2c643e58ab30b121d1443a4039820a03040968105037a2c5c2d68039014616442c383a7074201c2051c0a3086208f2051c12d020a2c5c060803905e62c6414380690146055c04040a3825a041401c8b1916262c5c060828700d2271c3238149010304144f88542807300e4051812d020a203416f86510cb60b6c16a81bd162e1abc3158871021e03ec05b88b080732c3c01c863707d900e60768b13025a041416f803905b60b5458b856f0b0a020201cc0530071020634d81c5010221d2076c12d020a0b7c16d82d5162e03b4359863506ea1abc0c2863501460a8c0598079023503b609681050cc62c6410488bb161e01a458b85ad05be194432d82db05aa0b3c0de826d01da18dc1f640ed962e03b425b817b02be0dec198828f072103b603c8b17062206343a1812f0722014c0e980ed0396055c0a483890a1a0e32104c12d020a0b7c328865b05aa2c5458b85ad02a61aec0c0828f066107ae32784da80c725c43b7806282a72c5408f841280c71c6c3e5897112de0cbc2d780630ef2054a0abc1490486151208fc09f0499046e17d840b0395041608d8b170c6a2c6411e84310c1a25bc4b88323156604b40d481850b5a1f2c4f8821f0b6204e4208869110461744109811f020904963c187810445046e08d8b0f16321f2c34b8ab3024a055a076c60d0d4a03b2092c8550f960cd44f8823d0fe2129208ece3516262c54725843d0fc1046e58c8ab30f962c5c08d812d13e21d14092858d0c1a1e3c4b7897109da15bc05f821f104604e417d811d0a3e1b9c05e886e823b04b41138591162e17f408e8480824b2c643e589f10629047627683c70782155c09c82f482373dec1fe834f1d3636ac10a8d1f1966046c58c87cb07ea0ad43de88050cde109c16187d71c6a3a1c1548ea71d7a2c3c2248d7f083613ec16284531c7e110c22b82091d8a1b8c15d8ab302762c4c1138f29025a06a458b85ad118a27c422d87450b1a32843068d330272204c3d4824703d60b2c79a853104e20b5c29b84f306fa142402c874f0ba2049417f811d0529118e05d81ca88b7215c38d89c707120e2c36e444f86221d0a1fec3f51626089c0968b0f16321f2c42782870c721c7c390883887eb10a426e8227162e166c58c8ab3025a06a43e5856b13e204e43a284db0c26155a113cb190f96089c11e897112de087c411843e86df027c3a7422787ea0d3c74d8dab042a347c659811b16321f2c15a87bd100a19bc21388e10fae38d474382a91d4e3af411384451c7e114422b8209025a3dec79481a9162e16b42c085690af2113c76286e305763c5455989f1047a1b0c3a2858d12e225bc69981391e6a183410f853110460dbc1be80590a1207e436083fd00ce174402e88690076118a227c12d16321f2c26184c70eb62acc4f8823d0e8a25c44b789a910ea087c22d43f58e1e2c3a1f2c39901410f0e71b85f087330dfc2f4439786be16da1a5ce3f107d0496186844f02490ad66598d33100501be03783e5072d0ac638d8646853320cc14c426f8392164c0a942438a8e191a096c12d163108a627e83990e81082674d834f0a35078603783e51649035605184ff01a9068e4de8798809b0134104415b9c962c540d784bc80930f0c024412d82b604b43408b1682b7078411e8429162e04b405184ff097e15940d18323030a2c543e5815b0f021e0c197415b8452056c10342298bba1fa20f0c1a3025a0c8c58b8635030a2c543e588cf02b608f4218896f12e2183410f882313e21f3445f865f0476105429c80530622078429e41a3847a2c544b78971043e0e7421f8b12820b0c8c03c80a3039608a408280bb05620ad42858610820b01e4082413780a6090a096c12d162e10cc2bd879e825b144458b812d0f96056c55989f10b1a1d142dc80590a121d6c306855d069614243ad8538825b04b42888b0f097104b64f8851100b2142409b80c1025a233c58b87cb156616342a14137826e144402c89f10f962c5c5598745085218142dc823d018615944b8896f1352087c0d184d50ec61ffa09bc9f10f962c5c55987451e2a347c3378ca1074a109c4708dab0fae089c288837d1e5208546bf8b0f1e9e3a6c7628cb31a660164284813b102609bc720845308a2115c29a8e87069e1d3c09b851b01323a9c2718ebd0dc61b0c79a85311ef6153c31282471e8e1ea43e9804107e9163621884608a6b) (ReplayFast.packedGroup 6 0x29c1534411821e160c39a4405917626ec43343b3847a07ba16dc83705b5002e0058b0c874f08f41d982ce85fb0fd42f64085874e13b446f82fd010a042409a869b0e9900f609a803d080a1eb21fecf290bd90fe604c85610eb50fd674d834f0f6d0fb606086ba87c7023c457861902150f5e1548755074a17021b1c74303890a1e1b1852f03da0a1c0f743c5919e11f4524853a87673c542f64287847a0ecc78a8286849b099412643c39afe0d421e0c25b077b1b7c26484388773134400c82be86d73604587836b04d90b6e2e682da871f0f0c1c742db89c61b8c13b42d7884a0f5a13bc77304ee0b5a0bbce4b02ed0b5e12183a905ad0b4e3dd881707ad06ee1af81ba83ef096c0f541b7961a34cc10a82d2835b2c340db82da802b00540d681f685470e8c1518b0c873f2c3447a839e83db3d240f642cf9e920b3a1d9cf4907f10ebe7a381ec87533d1c16743639e3e3cc21a6ce4108a1090e7a7824284df0d3413742c38f7a0b0a025c04b161903b60768362844b089458a40d5801e03520abc14702ad03b607684a0852f1f5c0bf8296807f00fc58640fb8ede03ea18aca53062903b60768b0c8737142402c839b0ed50bce4f8859714a223144e382f30f020f6a0aec51f030208dc0ae43a18a262c321a8cb0d1a660d420a8cb13117605421c6ce9b069e17321b1c63b04290ad643082b486a308542e5434b9d3611c218fcb19063e11da1a4cb1913e211da0a8c15116250d1e4f8865c86472ab452d8666863f2f7c2324279885e09e218bcb1706fa16e424342f593ea1b3a01fc1a5007d07f674d834f03f90bce3c188c9147d0bbe40d85ea853b2c34108805104090a6e00b8b0f003e0a6c5b1829c85bf08b4177841d09bd0a3e480844c85172c4c4628a570965097e17781a503cd047e08f8b1083e72abc0f9424180ae176a0ffce3f1d1e0ee43f2417994ae0bd40bc411f85de0c62069c31d01a6047a0f8c735092e134400c82bf0ea907ae41085f9051505de16f8e8e82570b7458740399e3e00e2026cf47009900e6794852f1e623d240f681ef0fba08f2005c0391622030401c8b11034a002c18b84c0816f0ddc1df4081838a1a6c3c2400b962e002c2dc803916220694040801b03fd02060058b1913e22c3c0bb8b170f8a2acc3a2857f0862020418886c081032c5c2dc80391622069401081fe809b09dc385400b961e1c3c58784491afe002c68f866f04da3ca458b8e4b162a2c6410a80391b5a2c4474388cf1e2a27c40bb8e9b069e0134762808109da2c6458789f10f8a15fc218800b00722c4417986b51142030404784ed00820bec0844081962638d421e8a51074a0b1428b860f084e0d3469988e10a360acc3eb84e30f7a047440285cd016e1b8c74787731d4614bc3368f1d1e623d240f681ef047a0fe47a18f3d1e7e1564060803916220bcc0d28319010214e2026cb19161e05dc4f887c5162e2acc3a28b15119e00e4588804d16262944307804a809b002c02084dd00722c4406782f30d6a023c42c82fb021100fe108803e8097069418e841503d5002e58a88cf16322c5c0058b0f0f8a00e458882f3034a2acc4f8857f0ea20c7c0a5843112e225bc1af82690ace01342bc8563086a0efc12085d90df2097c01a812b0095013658a8b19161e002c3e288cf063e1d44559814b06be27c42bf8b170862159c01c8b11009a032c1df85db0b0901360058b19161e1f1458a88cf063e1d44559814b06be27c42bf8b170862159c01c804c825707c40f4404d9622069418e85a3115100fe18e804c80172c3c3878e87064616047a78f2911b2392c58a8b19161e1f142248d7f042a00e46d68f150cae3a6c1a7803f162638d421e8d3300160b1428b834d0a3604ac266832282573b141d1831f09c622cc68f842711c21f5c08e85cd0dc61dcc297824303de08f42118f491e620d1c78e403f962e00e458882f3008213b401f84cd064500fe762803f1e7a3cfc3118559011e030439683c4807f392c01c8dad16322c3c3e288d90646160418f8d1f0cde195c119842711c21f5c5888b17156627c42bf8431007e38dc3b38e8702560a5c1a684ed1e2a3d3c794828f0e6a1ad473080e1077a022a01fc4ed00820bcc0d283cd07820f1c01f87c309b20774045845d02d2157438086ab10110d1e3368ea31d1e02dc40282b30f790a3e74d834f051d0c7e18f8b18864700e430b431f93e20c7a01fc3cd078e00fc33c874d0117022c24f846e863f212c3bf8b191566212c3bb8222862b09a41f3430184d21a2a0ffc1ff01820bec35d42f58eee08c2176c4ff02910416659813b02090b7e27780b685b70c7439f428f8a360a3a16ccb1702f6156c19842d7847a07ba004c5bd063e0022085c10b0c2211ba16ac0c105d50b3e7a78422851f138c14742cb84920c7423a42b58fae0472151c215116503b610a80ec851f173414742719e3a09c214bce4b162a145c40b844481472c4c71a80a2851f14ac37182430ee607bc7a3842304790a1e29f8f4484ef1b0c29642718d863cda137cea70a4509b620d84fa8017002c27d4257883613d2126c00b09e9091e27584f484873dec27041ed9ef607b211ecf7b068d089e1ea8ab11199082631b879a83ef003c3e441c781b2231a06ac01101a905de3e282ec82bf22e41d44157829e0d8a09bc3b3038d04be1a88b10820b)) (q (ReplayFast.packedGroup 6 0x85417884290d363b1401a815d1966200c0f584cb0592276453f801f0036233c0318ac91d363ca45638bc30e1e16a43e98aad1d0e047c2238e350fe611141548f1505b503fe4f8858d0c1902be4678bc315923a6c0038063161a347c337800b1ad608ac12b821505e23ca458b8f1513e21c3c69982331d0e21841a7808f015e006c00f837509361f4c08f8b131c6a1ff428781af15021214060812508521a6c76282b3006a096c0f5815d088a245407f41af97862b244f88b170c6e163430640af800e0304057412595022c5c0b985d50bfd047e276835d11421e942c640af800e018c564863717862c3458b81a505e2021c18e80af005a0f2c0b182fb024902be18e8087023e27c446781a505e20f9c30782f500fe21043c18539082a0cbc242869f015e237a0b5c2611446107c3ab40ff823a0b6a071c03b0422097a059cf29012f007c00d8f150fa609da042c4dd08cd01be3dd83f480c7001c03780e30166018c00382f10e1e023c0428ac9012e038c46780b300c6001c0d982f1162e18dc04380af01fe10c430682fb161a00fc080867f0bce0ac438640ff811e233c0d982f102ba143407f868d0bf62c3207fc6650db203fc08081cb0d3e0dd40b5874f02220b82042cb13008213b40848b1309da010404283df05f50576356862901fd038e06080068167001c58b815d161902be01d803506220d8a055c00b046e1a3a04bc00700c62b2431b8b0d0ca2038a031c00702ce06cc1788b17035e08e403185630dce00d4133406380c605ec5864063800e002c0b3808f05e218dc58b81af0472025c13d83d50366077c4f88063178602ac2ad8a110e8e02bc58b85ad161902be2c585db039e088a055c1d71619025e0b381b305e22c5c04e80af0166025c0f480350dce02aa0d7cb17000e002c0b381b305e20a0c04e80af0166025c0f480350156021c37340ab83ae2c3204bc5630abe0cc2031c0070016059c0d982f10c6e02ac141816703660bc458b80630e96025c2b1855f03ce12dc01a81a280c708e40b381b305e22c5c0d781b305e2158c2af858b0906018c2ed41af8362079437385db016207ea0d1c37b0bb502ae055809d0166158c2af8482833f02bc13d418d8ca20a32071c0c1063a01e458b85ad01c6057404383110e8607141c885a30aea0632092c39100f2113a076cb170b5a147c34940e9900607da037c42909ba198c2cd83b7076a1bec586402d85fe03a2003cdab161a002c6b58d3304ca00b411988610fae05fc10a82ff1a3e2c445648e9b1e522f0c31b80ed1d8a0494743834f119e27c465988030782114c41b806f162638d452882a9071a1b8c15d8007018a1c6c38f8295085a0b5c1fa87e7050e0d2c27981b505ea29143b289110955001e0928e8715923a6c1a78b0d001635ac6d58d3304ca00b4119817f10c21f5c10a8d1f178603b465988030782114c41b806f1c6a0aa41c68ec50dc60aec09d808f16223ca458b8637000e03b4588806f162610144678bc308fa1b544e38389067a0e2c5338346800f328421682d707ea1f9c143852f069613cc1be85090d020fe46bf80071b2e17943f6869908b20ebc3c1878103de093c11e8827036a0ea2037c1251d0e2b2474d834f161a002c6b58dab1a660994016823302fe21843eb82151a3e2f0c0768cb310060f04229883713e2233c7628b111e522c5c5638ac30c6e221478a843f08fa1b541e285b50c1e06e43fb87ed1afe365c26580a1033e01bc0d181e0833f0d3439a84e3071a1b8c3b98277009a067c0d741b996221b4425387830f021cbc1ed41b5962e04e4188837d0a12015436083f9037104965e1855281db2c3401682ff15922c5c31b808f09ba10a406184ff116e18343ad84db0272059c3f189f101321df442980e986da221c0ee4099961a0bfc58b887303be183a03fc9f1024900b65e1802d0aa63a1a016cbc30aa618dc5e18ac9005a3b14588871100fe0e343718b0d001635ac6d58d3304ca0a8c0bf88610fae04ec6508cb306fe03b42298e9b04de0aec21f8b1314ae10f40e18b170fc63ca45638ac313e215cc53380e90276002c659837f01da35ac32681330132102c6bf839901420b5c1fa87e7050e0d2c29984f30db61b5c13581b481d307cc5648b17161a00b45e18b110fc627c42b984330ef6295c2dd863706fa142402c8915123224443a78393023612ac04f81c903a60d6c0e381870fe21c5c1b483170b5623042be80e9054d07ce72585f10f760fd43f38287069614cc163833510a2217c39889bb06ca1e720e1ce35087d06e60dc869a835f05dc17e419f817e2c5c1be85090e9e0fe404f839b02f616aa03fc13b0e223284586800b1b5632cc699837f01da35ac13282a310c21f5c1818b11005a04ec3888ca1161a002c6d58cb31a660dfc0768b170fc61dec6b58265054621843eb8ac71586256c3fa81f30386067c03f8a670b6a172418d8e4b0f6206bc4df838e86073a1c1548e35087d07ce588877b158e2b0c5e181f2805b2c44016843283e71cc4213833d08960c0c0f942c7801635ac3fb87ed1afe365c1f2402d961a2b240618b170c6e13740478711005a136c09c402d80f200b418383e883732c3458b85ad0a3e06040dc82c684db09b412b84491ad608aa21acb230dfe165425d4427895e2c42211c77d0f15106e45b887281a3151c06882ea854f) (ReplayFast.packedGroup 6 0x1d403284be8293009419d8478826300b44294125842a2c32091c17301e20aaa087c10f163104862a58202821f08d41168101063d04365558b18820704cc1f64101800e2c3a07cc967163103d625181910c16283c5428b1881db2c643ea8081102205ca074c811045d038617882d481bb13dc35340bb963211cc23082350c6e001c14d40b58262048c1f140b38776078a058c7d50c05008e6b58022815b0ab41778b0e815302d408681211645027658c80070c3902060408b18812f2c644b887df08ed025643082968103001c3dc407d96321f54003895b063d01de1ea830a80cf08d41ea830a809f013c586405f813a01f413d404f809e16e458b404f809e023c17f805d041a0164348823b035613e43818b13118a108a02ec17b162d013e58b8138803302a40cf4007962e001c00c8725161900be01780470201009600c8b17000e1c9458640098012045c2a0401980322c32011c21503d5006656480070c6e2c5458b837d003203b406c850906dd00664f888d9000e39345e18019086215fc6b58b0d1a66019c71a8cb3004e017c3b38769159227c40278221069e3a6c743883700ce38d45898007162a2c5c58685b91a662f0c00c84310afe35ac46c8ec506fa3934794863700ba347c1198423042a02040338b1311b20174211823313e22f0c00c84310afe0bfc02785971c6a001c58a8b17161a16e46998d6b1592163404783d5085e10ac762837d1c9a18dc03b80ab038a009401185c502ba14343a782931afe170404a8dad0d1a21043648614812b088468f866f069e3a6c74388371e5207c41c686e30576012c05983f51e2a0b6c2f780bb03fd02066d585090e9e0acc12d83bd03e217c41c686e30576012c1fa82d70f7639841dc83eb01420a4c1e1405d959227c40278221069e3a6c743883711b22f0c00c84310afe019c58982ff0b2e001c58a8b17161a16e46998d6b0b1a10ac762837d1c9a3ca431b85e303ea2c446d682a300ee02046bf85c103e20e3428483f900b20c7437183f30dc20d0c15d809700b901de58b80cb077e176c0c0873900ee07e2033cb0d000e025458b401991b2001c00c88d9161a34cc0058d6b1966009a00cc01900be1da200ccf15000e2c54284801880bf34cc0058d6b04ca093412582c91b5a21843cf8232804f09941cf88610fae36b43cf8d1f042a03a200ccb0d0c6e2b2458b8007162a0df403385ff13e2013c110874f069e3a1c46c8ec51c9a3a6c7948bc30b72023c07a801913e2013c005808f000e2c5458b85b90c6e2b241be80670bfe126c10d88d917861f4c028813b07e62e1c20b8b130b2e29440818cb30121006616d8019080e2e1c276873507e61d9c0288e370622165c1e383cf079a05ec23488a3062e1c1c03f80ad01ba10ec588401980162c5c2dc837d1c6a0bfc3b387351cc2006407083eb096e05ec18b80f9015a02c4141820500be009a081cb131a3e1e540bc87070d0d0246699839f1ad6200c04883c1194236b438d82f281eb0d3c74d883709c6393458a810f071a0b6c37187d30096006402883f507e61eec5c38626814f0cb401580f4809f18dc5648007014e049458a8b1706fa040c1228b0d0b7201642148181090e013c0fc80270409013e58a84fd0c3e1f440278224824b001c58b87251619029e31b8007162e2b2458a837d02062c5458b8b0d0b7205ec28184b7090e009c053410388820a0207fc9c7020503764b88a8f12de1402057c15b071a1b8c0bb80ae81773cf479f8801143e22cc40386cc815f0fd415d804a810308b410540638042007410b881e80971f9c2978243074e07ba003cbc30e1e001c057870713e20b74040806314a60f9c3ca8793161a02ec003808114a627c45868ac9162e18dc02540bb919e030437e80bb06be1e9445186290a8e23e422640bb962e183c055808f05e2283c05d860f034a0bc428688f90292153408f8538817705743568629006a1a6c43b87a500160bc433982d901ba176a057c08100c6294c4f883e70eee08c2025c8cf0c1e012a040c007015e233c5648b0d0c6e03fc09283d514fe030404082530176001c31b8ac9161a233c05780ff024a0f5453f80c10102059c58b803f0395020600582370472023c0d282f1162e077c07180810c1e15740e5825f02f619ec01a81a3090d0206005808f05e209ec24f85d700ca0d840404125800e002c6b58d1f015e08b46bf8b0d034a03fc2a48ac91786018c10a8f290c6e27c4387823305ba3a1c2e081551e2a04920aac1a513e216340d888cf1e522c5c0aa800b1ad6085468f822d1afe06942a48e870466170478a812513e2163404788cf035e127c2b285a706da183c29c41af93e20bc43c6846d06be037412e85db03be073c1f38a0b02e2088a0aac08f162e0f9c30781af036a0754045835f02fa282c0b8832f039e05542ed835907062c4a0dacb170aba072c0b3817b04be162c2f041b186da2944016888709762c4c12e8504835f069417880e31092097444c41258cde08ac444825710420b24699834f119e3a6c26e84ed1d8a2c4c71a878b0566111403f84cb106e36b43f984e301420f5c16b838d03fa0fd43b985ed0a5e0b3c0f683b281ff2b245e18b170c6e03fc24d8b1706ea023c4678125000e002c6b580af045a35fc11985c11a3e19bc11588611a662c3454080c1011e0d3c11b88cf04ae))) (q (q (ReplayFast.packedGroup 6 0x2a40038479016a05cc16e4135826a0c420ddc905051d06e6699800b11a506d6699800b1ad60992016c02d163100960128b188367256c58c400980122c62015c02b163104c60988b188363013c58c409181222c62013c027163106be44d8b188357013c58c414982922c62003c0071631068e2118b18823f047c58c407f80fe2c620bcc1791631067e4298b1883331a1458c419588662c620c8c2271631060e1a28b1882ff0a7c58c41778b2e2c620b9c231163105ae27c8b1882bf227458c415b855e2c620abc157163105662748b1882ab1ff458c414b8e722c6209bc173163104b63918b18822b173c58c41018d122c6207ec3dd163103ce2558b1881e3181c58c40e58ca62c6206ec35b1631033e19c8b1881930cec58c40bf92de2c6205cc971163102de5498b18816b1f6458c40b38fb62c62058c95b163102a64f88b1881132ab458c4047808e0892042c69502fa06540cc873702d5020e2ae825e80f70694070407991960104038c0bd11a901b65898a5f0d6e0d02031c6e905322c5a02fc05f00c610c458881b3064208dc11c85510cc613742cd406380be2c440d98b19059a2c3c0038663019e0b8c4f8847680bf2c3458c805f161e01b4041818280bf01c43ea80070852030c176889b00160bfc04784dd018622dc09681a9010a11b4078849d09320c440b3867b00be018c13d85a50e4d01c64ad807080ef2c644f8809c80e32ac400380b080cf2c644f888a30101015e04784ed112602fc2ed4037818201e2016c0c1004b034c0128a97046a25c44b780090862233c01681bf00ae019c58b888f019200da033c3e7043e038202bc96f0012009454b8971119e00b40df823505e210c4589806700ae0d7c2a68901068e038202bcb17046a03241bc81c5039e015c19d84a880cf2c4c016800900ce233c54b897112de0bc402784e90b2e0c5448a890102b2038c2a689b106220d7c2a3887c804b25c44b7895b011e0bc40048431119e27c40168077045a08dc5878025113602a458980b30862256c03b8237045a2c3c012889b01520c74218895b001225bc4b8802d045a2c3c012889b0112233c4f881bf05e20ccc328865b0af215a403d80b506be01c41e485da816b2c4c172864100860c0432a40b3809e13a418a890101c6153418884908153023c465803681132c4c46782f1009e0d1c48083ed0a9a0bec1af852680ef27c4005808f05e209f403b80070f662c3a03dc2f1011e2c4c2d981bd0a8e271c354887704320174103407192e2256c04782f1001610c40e781370a961cac157827b00d6072c027406780ce198c4ad808f086225bc4b38971134e022402789f10a0201ec20e807080f72c4c0338663009e269c4cf897112de137400484e913e2140407780e30c820c441af887c80cf13740678009086225bc4b8832b043a08a41d583b11626176c173839c8013259c0048b15009d0026005808f05e20374004895b005625c421880a912b6038c188818d162a16cc0de808f086208dc11c8255006203642368377070a019c27382bd0572019403d8344815302a40648b1681530bc4005808f04fa18640718311162a02dc05480b907d902a658a80e303960dc4178800b011e09f430c8739062206342d981bd01661db424a8b0f0c6e048407283ad06a60d5c1fd8589016a0f8c04080a90cb60a42072cb15039e034c0e240dd850a09ec11a822d161e009444d40b7831a06f415c8065016612fc58b40b389ee01ee28386ff0165019e0478b150622072c235838504820392004c00b011e0bc44f880670012235c0168b1505e2256c047802b13e210c403d87b3162901ee587807b161e073c0de82f1075a176c39c808101c101ee05b807b004a06f417884ed05ee100c200888d02520ae430d889b0c7a0c3c32d82e880f72c4c358807b0206103205bcb150b6601641b94067850a09ec116810100cd01ee145844d08f6151c1af80fd0a490026016800b162a0bc44b8802b13e225bc13485b3065e074c3a380b707aa186c0a4814b14222c3c1af822d0c6201ec14180d90012057c1b980510622072c39b86c4816f023c178800b04fa08d43948187081d00263198008805727c44ad8b15009e25c44b7800b011e10c401588d9118a235c3758b1309da228401680b71626023c58a849f062221ec17b841d09a60f843bb8600816f1a240aa814905be2c3a015c97112de03bc4b8896f0016256c58a8431147e06fc134821f1a6608cc0158631161e0094070849f037e023c178800b046a08dc39585c304f611ac2a384f109ce0ae416080650cc20d7c23f825f04261bfc06e830f022a124c05b82e0805700ac4b8896f043e36b40058d6b04ca05fc43087d70ed209a40718ec512b60d3c74d8e4d162a3a1c21880e1046a08b45878d7f004a013c2e084790e560c440e586a10a4e38d40798f150ece3cf40f88f2905b505564628b1312e210c434481bb0f1900b6529802c81df140401640e99e52012a015c95b05e22c5421880cf0656269c0448b170b720df44f881a503be28fc0778b1513e213f426e808f046a08b411b8239161e0914012804f0056029c07488a481df03bc4b78971099a0b9a077cb1509fa033c218860900562c5427e84dd099a013c0e5831106e203bc43e408992b613f421884dd00160bc4318888d161e0f5401289f108f208d458b8089050a) (ReplayFast.packedGroup 6 0x8d403d40278152002c04781d7161e001c013821f006a06bc11a807a806b01ac13d4027828e04f40f24021800e2314054850102f202cc23b401d8bba193c0e5400f961a05dc054801d004207240418b0f02f21dfc00380c9063d00360098035161a014c09d803d069e3a6c0058d6b042a06e40da8d3302aa177446281a302ee3b140548011001e073c006808f00923a1c659839f004e2184164805103be0f5458b85c500c620540bc87811a3e2c44048803f063a114c32483911c6a04cc15487d31e2a3ca416d4063800e01dc18f823500f5014614c8b16807b2c340aa85dd118a068c01e80f905fe001c374831f162208d40658318807b2c3c02985b1162d00d65868063002615b458a80a914a20f9c005808f039e0124028814f029a222c01e801300a2222c0a6814f015229442b68b1507ce004400681a7006a073c17f856500e6023c17f84dd019a001c005803502120f5405f831f046a19cc09a40738fde1e4c078403d89ba04dc01e80f10f261e1c21081c280c703545874051800e004c2b68b15162e05642ee80a9002200340d3808f019a0bfc26e81cf009203243958479111a048c20d4049802610c402482ff00a208d40398b0f00ee018c1758b0c80e701440cc80490026018c0338b0c80c71df40bb40518092004c5868051161e10c400580a90aee1c240b184290d36231417f808f086200d40ae805300c5019e1898b1080c714343f540518862001c1a4404981822c44062804680272c34009843100a2018c588810f01c1004e028801300c6122a019c145028610d2009cb1305fe023c2768041006604240618b130082023c27682ff006604240628013046a2c3c00380a9004a2c44395823711960efa019c013046a2c3c0038b13015200cc58a806700a2023c2768063119e0d24185872b02be2c4405f80b90246040405588cb077e140403985db161a1d34024838080272c3c0098b1309da023c00781cf05fe02a403381df07aa048c03c4013961e0bfc0478b1309da0104044808b161e0224009805100c62c4406381ef022222a2045c109018e03140238b1081130bfc5898051015206440408089064e02a40408b11063a2c32044c08101822c42038c431011500ce028803300c603845864033806608e40318b10806708d45898071046e08b41928b0f000e0d24038822d161e001c11b8051046a02a4033808f162610c439588cb0c92176c1df803280e3018c5884067809e2c4c58a807100ce2c3a038c1c9162206540388b0c80cf2c54586816700a20bfc589820d0da6294c0338195162202a452983e7021e1ddc0b94067829602d2028c0511619018e5898885008d01460d28b1116262214023c067162a2c5c1008b0f00fa2c345878067162a013c0128329000e2c5c0d7808f05fe2c542dc84dd09fa0df421488ab08da0c44053803b00a2133c023810880b30c440e58137017500f600380ec804b019c58a8b0d004a0ca43d98b0e804b2c340338b150f660092017c08f051a044c278846c804b018c05f80b9043e10c401e8b13025a23145868067162a2c3c00381af015229442cf8081021a022401781d50b86127c2a388650d46066c1af84a302c2065c0c98b2510d62134460845903120094258816902fe05d407a81cc805f2c3403180bf0172087c01e8b13161e05dc0d480a900ce2c542df81b108620bfc049816902c600bc586803d1626018c5878067162a02a42df8007035e10c4047815b0e0a0cfc2868059104900be0e58051012e04540e7809b018200bc04f81ee8137019c58a845904921552017cb1501b207141b983f104c600ba04bc1870539024e0548081000e06bc0338b15036202fc05c821f05fe052c168855500b214240e5882502b5018e586803d1626019c22a850d0126025c58a80630136127c2468b16812f01dc5874093807a2c4c22a850d025a231434f868d161a019c0498b1506521ecc58740938016023c17f88c5162a0784233835f00ee2c3c384816901520c7c2df8a51141e2c5c58a837d030a0824423821100a2068c1c3403d961a019c054808f09da2c5401e80670f662c5201ecb0f000e013c0768565007a0c42033cb0d00ce2c5c05480b1013901c617f8167041a1b4c3be813080cf2c3458b829900ce025c589808f015213b4003832910221cac076811f161a164417f8041011e06a42b286cb03d2059c03c4067812e023c05488cf162613b458682ff00ce04f40a081cf0f0614a4077816702c61a6c4508071000e0ca4395807880e32c3414c8b1680cf2c3458b80a9119e019c1b686cf102a0272033c097032a0bfc5898041161a023c58b84ed03ba024c0b3819f0862228414c807106b2019a0cfcb0d0152027204bc8cf0152294417f808f033e017c096840503e2001c1948077010220440d78097017e0434044821f03da299c5348b17164a04e4435884d08b21454060870310ee1ffc2a386a3067e0d7c47c854c83e32c3414c8b16833f2c34528819f05322c5a0cfc0070152067c03b8097017e087a04ec09d053107be0638013116903460688b1080f701ec58841ed868e2c62090c00702422c620f2c00707fd048e0478123163107863838b1883bf001c10141bf886206fa070c0e11621013e0278b188047002c01141d7801618c20e4c00b06a9071e136836a8387282c0be8260837f0d7c4b986f2816b)) (q (ReplayFast.packedGroup 6 0x940588001004e15c42bc8581003a00a40b181bd01a6040c02a88790a7100a605480b1003a00040b680051626038c013865b031a06f42188b0f000e15a41e8865503c60be4188804304260f8c1af82e50d7a22b411a80e0804f02c400080050bf50096279834b0071008e02f81b30001008605183f4803b0014588401790fe1caa00ac3fd00990036000856f162d0016586800505322c5a002cb17000a0ca4003831f017202fc2c986e9086200845898a5f002e017c0d4800d0e36102442e89c7003a05ac012884d027200dc20c875b10da21ac38681cb097e122431a80a5002a05441f7892f033a023419b835f072a12b408d80fb02de2c6452f854b15562874508401581822c540d68152801b005c0d486e90652001c18f8005002a005c0d482ff0b5a00141948007063e02e405f85930dd201f421880211626297c04788bb0046008458988bb002e06a402f82ff14be023c390811b0d62039402d830d03b210dc2a3800c804721fc40a872b01ba055c0c3869103b2159421b802f0d461aa4273835f00da0d042fb879d03aa0b2c43a862f0c421eba00acb150046074c0c0851f07ee03f400a80f680472c5439283ad017a009a006c08d0899001600b8047018a1c6c03e86e90652001c18f8d1f0e3e328465980691b5604ec1448215074a002c6b583c11d0e008471a866f0456091c16282c3020a008c22282a9000a0e343908431133a2c5c78a800d0dc60aec43f872b134a0bfc14a8b1314a23ca43b98139036e1ffc16b86a307ea0d7c2f6816103820132013c2ff162a104c0d887ff0a1209e2012c50904b100860238884803f13b421880b1114100761918b1880371a8c236835f0a8e09ca00bc0010332154a009c2a901ad003e1df808f09da0422006c05f1d890016743834f01ad000e18e80368003000458882ff0026294400280010026000c5884005804a23140aa8177018a1c74442888b01e602fc2a6807711e62c5c22f8b0e80071374528808f118a011c17a863f024e2684442804302c9000604780490026000c01d8a510152000426e8005001a127c24d8311009e2c5445e81a301310036024800109ba004c00180410086023c09b86f306be02a40bb82e5161a00a44cf812f025500160b38311026e225c3794001800a0d3c74d8003008238d40058d6b024a004c7438ec502ee34cc0da81b9005236b4162800103b63c5468f823310c21f5c222883709c6003c00980030002076c1198d1f000a00ec0b3831102d205dc0148b0d118a068c76280a914a201040058d6b024a023c024800d002e0ddc1888043003e0d5c1c2846f07aa151c38083050e6e10341ca4017857e005c78a834f1d363a1c00981b9008238d46d682c5036a21843eb8445106e138c6998b0d02aa2944021854701ce06ec0338e4d1afe0acc1a887670782028420882d7071a0fd479486e30095005e00e8058801b004c0bb8029161a23140d1800d0bb60382007cb151c96047421e82b3071a0f0437185f100de03a2000c01302ee00a458681550bba23140d180a9000a0d3c74d8003008200ec021800d05fe023c024802b07aa3c540108b0d02ee23141a78e9b0002009c04781ab005a005c188810f001e006a013cf29004d00862ed8035035600b400b800f05ba03ac587802100ce0314440403582aa294458a8f29004e062c079402b802605dc0148dad036a34cc5868ec5015200141a78e9b000600ec0058d6b024a00340248e870dee1c242ed810f1afe0e140bc802d057e347c11982b31112170404a8f2903d60f042658837014202ba013c1b91c6a05dc0148dad058a06d46998ec5001635ac0928e87162a392c21e83a300562c340bb88c514a21f4c0e08027125a174a015c51711660ad416d4017815206ac016810f001e0162002c01301820bfc0bb80f9161a00a408783188007004c528800d009223140aa817703461774002816702c6000c00b802b04ba094c1c2864f08c500ae009817700522c3403d40299082011a010c4d701bd007609b81bf0ebd006e1ab86f2802f2c340bb85db038a074410f807a8007058c0b38169161a177400582ff011e053c0a681410002222c07980bf01e2176c0e283bf02fe063c1ea827f07a62c5c0528061001e048c084855d039600a43168003008a08140568249030e033a007c0d110821a7a002c01302ee02a4528800b001a0bfc00785db0296005c005800d001e176c37b861b05fe052c0098b0d118a068c0bb8155015229441af8a0b02e21e4c11f80e303ce0f64109859d0b420d9c128801f000a02140d7883d00f5005e00d814f029a050444581df01e2088c0be8793107a1c642728260801f004c58688c5034605dc0aa80a914a20bfc0248001001e006c1af835906ae036c00e81d503ae2c3c01081e70426083c00b83d502fa0b740a480f9061200aa00bc01700160bfc047827b0dee0af403a8065021e11b40c180f90c220464247401b8026003c58688c5034605dc0aa800b05fe0124013801d007a004c462815502ee068c007804905fe2c34013801d003602a4005808f07aa186430d8035161e08b414282a5007e014431b8013161a02a417f808f009203e405b8179114a01fc0f386450426045c08540518aee20f40608066807f00d45878013118a068c0bb81af107a122a01ec6f702b6043a01ac3d5161a02a40038081035e) (q (ReplayFast.packedGroup 5 0x2c44586822d00f50006000870f161d000600e80090002000c002823516da0384586400380062c3c003831e8013000400285fb1619000e5868003003a02c400081bd000a038411a8b0f000e06ba001c0b1001a003c5898a5f003a00040de800b011e10c41788011086202c400e80c1001200040de8005063a22a41c282f10bce194432d80030016023c24c83110432017433d80130d220adc0d040118036205458b80110b5a05ec00c86908023007400180b1062200040de800501c208dc11a80c100120c744548087001e00345898a5f011e02e42188b0f000e04fc58b801708260e1435486a311760e5c0084013837a15c44224011800216b458981bd011e001417880c1063a179c17d865b0ca203fc08383a10086227c351400d8162003400e80b1000206f400280090bb60382004c01d000a02c40008009037a0382004c00f161e008c0e781b9036a34cc00380b90162007400580bf0192005c09080cb1e2a03e41a780011d0e3a6c0028dad1d8a10c46b582f1024a35fc02b8b131c6a297c162800904a6365444487d7088a20dc2718011162a04740098f1500463b1407c8e9b01623a1c1a780051b5a003c5878815037238d416281b51afe22243eb8445106e138c5898d33017221fc05f80c9003a002c6b58125162a04741d18927125a0e3445986e30b821d5405183f504e209d479481cd0bda075402680030fa5004e45d83a3071a153445986e3140e170479f875501460fd413880148013008c0028dad161e06e471a82c5162606d469980b1003a002c78a80f9069e3a1c74d8ec51ad604946bf802d0012392c21e83a30a2e22cc41b86bf0b82138c3eb811d071a1b8c79487730026249c49685f50eaa028c1fa85ed009a000c0e040139e2a008c76280b101f23a1c00e802d000a36b40078b0f039e06d40928d33162600241d188b30d7e1f5c08e838d0dc63ca43b98e9b069e06e471a82c5087a392c28b883709c635fc0058d6b0b8222ec52f8007017202fc06480170242032c047843105e215343438891140e1adc79f85f500260132008c001002200c2009c755004217b2007c0b100020074013865b0052059c0b1800f0026347c014801d016200040de80051b5a002c6b58d7f074a17043aa8d9504a60382007c0b1000206340de808f08620bc4276801f054201043a6807102520d64019800e802702c400080270b02004c3928b16802702c4000801d000a004c0de80291b2a094c070401380463b1405880f91c6a3a1c0028dad001635ac68f866f04560e9435f87d705520e343718f151afe071c1628445069e004c27181251a660acc26580a1084a0b4c1fa8b1704e2) (ReplayFast.packedGroup 0 0x1000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008600800000000004000400000000004001000a0000000202000a0000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008600800000000004000400000000004001000a0000000202000a0000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008600800000000004000400000000004001000a0000000202000a0000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 31, 45, 53, 85, 87, 100, 114, 158, 174, 219, 229, 230, 235, 250] 0x40008600800000000004000400000000004001000a0000000202000a0000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j5.mp hpred)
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j11.mp hpred)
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
    exact (j7.mp hpred)
