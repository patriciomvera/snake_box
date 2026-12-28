import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xd619431843) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x108133) (leaf 0x1ea3545a895)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1e634c59873)) (.fork (leaf 0xfa1d439855) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xdfdb824c)) (leaf 0x17e2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e6394718a3)) (.fork (leaf 0xf61b43584b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xc3d802fe)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x610a212422843084)) (.fork (leaf 0x1962ac45883) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xb215422815) (leaf 0x12e82c)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1ce1dc33827) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xb355f2bc)) (leaf 0x3785f09f1342584701e))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ee39c5b877)) (.fork (leaf 0xfa1ec3986b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xea5cd252)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e23a4738e5)) (.fork (leaf 0xee1d439853) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xd2d9e33a)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xea1941a825)) (.fork (leaf 0x1aa25449815) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1318b2)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 13 5 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 5 5 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 0 7 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 16 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ca1a432825) (leaf 0x13683c))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ea3946a8c5)) (leaf 0x3705e09d1342504601c))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xfe1dc39867) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xe45c1380)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1da1b435865) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xcb58f240)) (leaf 0x1622b4558a5))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xda1341680d)) (.fork (leaf 0x10d18f) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xff5f73ec)) (leaf 0x3943a8670cc1963084504a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf21a433849) (leaf 0x13a844))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xbc5712e0)) (leaf 0x1c629451883))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x2023c470881)) (.fork (leaf 0x18622c41803) (leaf 0x14a864))) (.fork (.fork (leaf 0xe214426849) (leaf 0xf1ddc256)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1e61ec39853) (leaf 0x13d673282))) (.fork (.fork (leaf 0xd216424809) (leaf 0x12581a)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15587a))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x10ae0e41a)) (leaf 0x1ea3746c8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 14 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 7 6 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 22 5 (by decide))⟩,(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 3 4 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 18 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xe619c31823) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ea3945a8a5)) (leaf 0x1b62ec4d88b))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1f23d4798e5)) (.fork (leaf 0xfa1d432835) (leaf 0x146685508))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xe25bd24e)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ca38c62865)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x13d84a))) (.fork (.fork (leaf 0xa611421803) (leaf 0xc758730c)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x18620c21803)) (.fork (leaf 0x15a2744680d) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xfcdf225c)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c23746d8d5)) (.fork (leaf 0xe21a433865) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x11b806)) (leaf 0x1822844e899))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x10ea1b)) (.fork (leaf 0x1021f43d85d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe214427849) (leaf 0xee5d5254)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1d239c54869)) (.fork (leaf 0xf61dc39833) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xa212423809) (leaf 0xd65a5348)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xee1cc1b833)) (.fork (leaf 0x10e195) (leaf 0x153876))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x108e0a264)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 14 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 6 5 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 21 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 17 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1be3746d89b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x118629450))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1d239c728e3)) (leaf 0x1be2fc5089f))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x10e1f5)) (.fork (leaf 0x1021e43b869) (leaf 0x14685c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe75c7250)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d239c53867)) (.fork (leaf 0x108a0f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xcf597242)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x13e25c0f817)) (.fork (leaf 0x16228448889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1025fd3f8)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf21a432849) (leaf 0x126e46274))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc05792f0)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x5702e)) (.fork (leaf 0x1922a444809) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xf5de4258)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2023c4748b1)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1428d4))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xdcdb2362)) (leaf 0x1ee2e45b8b3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xf61cc35863)) (.fork (leaf 0x1b22e44c889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x10de14426)) (leaf 0x1ba35462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 15 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 8 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 4 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(inc h 19 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 12 6 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 26 6 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xd619c31843) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17627c4d88b) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ea1d439865) (leaf 0x145683504))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xe0dba24c)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1d2394718a5)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x11f88e)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x19a2b44688b) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xfb5ef3dc)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x398370680ce18823026) (leaf 0x11de34270))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xb5563234)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x2023e47a8d9)) (.fork (leaf 0xf61cc3585b) (leaf 0x148860))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12a8a4)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1d239c72869)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1408d0))) (.fork (.fork (leaf 0x104147) (leaf 0xd4da2246)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xda1ac1682b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x152874))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x106605262)) (leaf 0x1b635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 13 7 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 21 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 1 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1b23544c859)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11762744c))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ba36c6a8d3)) (leaf 0x2f05009d1342504601c))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe65c5250)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1da1b43584d) (leaf 0x133e604be))) (.fork (.fork (leaf 0xca13424845) (leaf 0xcd593242)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0xba1540e815)) (.fork (leaf 0x14224447889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0x130830)) (leaf 0x1da3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1d21a433829) (leaf 0x125643484))) (.fork (.fork (leaf 0x10213d) (leaf 0x11d80a)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x87)) (.fork (leaf 0x15224444809) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xe615429843) (leaf 0xf3de0258)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1da3945686d)) (.fork (leaf 0x1e61cc29833) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xdbdb035e)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xd219c32863)) (.fork (leaf 0x1b22644b889) (leaf 0x185703604))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x10ce12422)) (leaf 0x1b235462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 15 4 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 8 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(pinD h 4 0 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 19 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 12 4 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xea19431845) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x17a2ec5a8b3)) (leaf 0x1ba2744a88d))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ea1d432835) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xe35bf37c)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1da39462865)) (.fork (leaf 0xe21b43582d) (leaf 0x13065927a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x120890)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x19222424809)) (.fork (leaf 0x11218d) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xfe5f525e)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1d21a433865) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xb956b236)) (leaf 0x1c22844e891))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1021fc3b83f) (leaf 0x159eac292))) (.fork (.fork (leaf 0xe214427811) (leaf 0x12b8a6)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1f23a472869)) (.fork (leaf 0x1e61dc39833) (leaf 0x13be70280))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd85a9248)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xda19426845)) (.fork (leaf 0x16e27c4c897) (leaf 0x154878))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x109e0c416)) (leaf 0x1ea3746a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 78 [74, 70, 110] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 14 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 22 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 2 5 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 25 5 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1be36c6589b)) (.fork (leaf 0x1ce1a433847) (leaf 0x1378be))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xb155b2b4)) (leaf 0x17e27c4b81f))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1021e434859) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x129822)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1021c434831) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x107145) (leaf 0xd159b244)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1422741081d)) (.fork (leaf 0x1aa2644a893) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1035ff3fc)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ce394718c3)) (.fork (leaf 0x1d21a432829) (leaf 0x128649276))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x11e88c)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x73066)) (.fork (leaf 0x19623445883) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xf7de825a)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ea3cc59873)) (.fork (leaf 0xf21d439865) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12689c)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762744d893) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1348b8)) (leaf 0x1ea35462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(prev h 0 3 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 9 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 20 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1c61ac32863) (leaf 0x11161b268))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17627c4d893) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xea1cc32855) (leaf 0x144e82286))) (.fork (.fork (leaf 0xba14426845) (leaf 0xe05b924c)) (leaf 0x1ee2fc5b897)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e639c718a3)) (.fork (leaf 0xf61ac2582b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xc4d82302)) (leaf 0x1ce2dc53827))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x640a813024043084)) (.fork (leaf 0x15a2744688b) (leaf 0x14c868))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xfadee25c)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x138840))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xb4561234)) (leaf 0x3785f0a013e2684b01e))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x112a23)) (.fork (leaf 0xfe1ec3986b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xeb5cf252)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d239c728c9)) (.fork (leaf 0xf61d439853) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x123896)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0xee19c1b827)) (.fork (leaf 0x1aa2744c895) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x105e04262)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 13 6 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 5 7 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 21 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 1 2 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 16 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1b235c64859)) (.fork (leaf 0x1ca1b432825) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1ba36c668cb)) (leaf 0x3705e0a013a2684a01c))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f23d4728d5)) (.fork (leaf 0xfe1dc33837) (leaf 0x14585a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1288a0)) (leaf 0x17e2f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfa1b43582d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xca15422843) (leaf 0x121812)) (leaf 0x15a2ac5288d))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x11518f) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xffdf83ee)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ba3546689d)) (.fork (leaf 0x1d21e434867) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xbd5732e4)) (leaf 0x1c629c51883))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x85)) (.fork (leaf 0x18628c41803) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x12c828)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1e61cc31853) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xdb5af24a)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xf61cc2d853)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x10c611266)) (leaf 0x1ba3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 22 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 3 6 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 12 3 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xe61ac31823) (leaf 0x11462126a))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x17a2ec568ab)) (leaf 0x1422744d895))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23d4798b5)) (.fork (leaf 0xea1942a835) (leaf 0x1448d8))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xe2dbe37a)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1da3a472865)) (.fork (leaf 0xe21b435865) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xc8589310)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1322240c809)) (.fork (leaf 0x10e18d) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12f82e)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xd219c32849) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xb8569236)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x2023f47a8dd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x149862))) (.fork (.fork (leaf 0xc214427811) (leaf 0xeedd63aa)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1e23a472869)) (.fork (leaf 0x1e61dc39863) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xd212423809) (leaf 0x124898)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x20230440841)) (.fork (leaf 0x16e2644b893) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x10960b414)) (leaf 0x1ba3646a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 14 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 6 7 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 2 3 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 17 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 25 4 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ee3cc738e3)) (leaf 0x13e26c4b88f))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1021e43b839) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xe7dc8250)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ce38c63867)) (.fork (leaf 0x1021c436831) (leaf 0x13666527e))) (.fork (.fork (leaf 0x102145) (leaf 0x122894)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x102dfe3fa)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x116a2b)) (.fork (leaf 0x1d21e434865) (leaf 0x13b846))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xc157b2f4)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x6a054)) (.fork (leaf 0x13623445883) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x108153) (leaf 0x12d8aa)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xdd5b3364)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x2023e440879)) (.fork (leaf 0x17627c4e89b) (leaf 0x1578fe))) (.fork (.fork (leaf 0x10218428821) (leaf 0x10e615428)) (leaf 0x1ea3746a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 15 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(pinD h 9 1 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 4 7 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(pinD h 20 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 12 7 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 26 7 (by decide))⟩,(up h 106 [110, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ee3646b897)) (.fork (leaf 0x1c61ac33863) (leaf 0x13583a))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x17e2ec4f89b)) (leaf 0x1b627c4d81b))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ea1d439835) (leaf 0x145e84506))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x12781e)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1da39471865)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xc6d8623e)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x12620c09803)) (.fork (leaf 0x19a2b44888d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xfbdf03de)) (leaf 0x1ae31c61847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xb6565234)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x2023e46c8b9)) (.fork (leaf 0x104a07) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xed5d3254)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f23a473869)) (.fork (leaf 0x1e61d439833) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x10c147) (leaf 0xd5da4246)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x720dc1a833)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x107607262)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 6 4 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 21 5 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 1 6 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 17 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x10e1d9)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1be36c6b8d3)) (leaf 0x14227c4d897))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x10c177) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe6dc6250)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1de3a4738c7)) (.fork (leaf 0xda1942682d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xca15426845) (leaf 0xce595242)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xea1541a815)) (.fork (leaf 0x14224446889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x104159) (leaf 0x101dfc260)) (leaf 0x1ba3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1be36c6b89f)) (.fork (leaf 0xe21a432829) (leaf 0x125e44486))) (.fork (.fork (leaf 0x10813d) (leaf 0xbf57723a)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x4f01e)) (.fork (leaf 0x15226444809) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf4de2258)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xdc5b1360)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0xea1cc32863)) (.fork (leaf 0x1b22644a889) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x10d613424)) (leaf 0x1ea3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 15 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 8 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(inc h 23 3 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(inc h 4 3 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 19 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 12 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 26 5 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xda1a432845) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x17e2ec5b8b3)) (leaf 0x1ba2744681d))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xf21dc39837) (leaf 0x14968b288))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xe3dc037e)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xda1ac3284d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xca58d240)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xba1340e80d)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xfedf63ea)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xe21a433829) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xba56d236)) (leaf 0x1c22844e821))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x2023fc78881)) (.fork (leaf 0x12622c41803) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xf0dda256)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d239454869)) (.fork (leaf 0x1e61ec39863) (leaf 0x141852))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd95ab248)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xa213c2684b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x10a60d418)) (leaf 0x1ea35469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 14 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 7 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 22 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 2 7 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 18 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 25 6 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1ce19c31827) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xb255d2b8)) (leaf 0x17e27c4781f))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1021e42c839) (leaf 0x14785e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xe95cb252)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xd1d9c336)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x7a0d416825)) (.fork (leaf 0x1aa2744a893) (leaf 0x151872))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x103e003fe)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ce39471863)) (.fork (leaf 0x107169) (leaf 0x12964b276))) (.fork (.fork (leaf 0x10ca17) (leaf 0xc357f23c)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x79072)) (.fork (leaf 0x19623c45883) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xf8dea25a)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1e638c69873)) (.fork (leaf 0xf21d439835) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xdf5b724c)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1da3345688d)) (.fork (leaf 0x1762744d88b) (leaf 0x2b3))) (.fork (.fork (leaf 0xce19431843) (leaf 0x110619268)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 0 5 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 5 4 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(filled h 56 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 20 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 13 4 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 27 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xd619431823) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1be35c4f897)) (.fork (leaf 0x1762744d81b) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xfa1d439835) (leaf 0x143856))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xdfdb836e)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e639c718c3)) (.fork (leaf 0xf61b43582b) (leaf 0x13c848))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xc4581300)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2402803004003004)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x12e8ac)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1ce19c23827) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x11a804)) (leaf 0x3785f0a013e2584701e))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ee35c5b877)) (.fork (leaf 0xfa1ec3585b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xeadce252)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13866927e))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x123816)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x7e0dc17827)) (.fork (leaf 0x16a2744c895) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x105603262)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(prev h 13 5 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 5 6 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 16 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b235c6a859)) (.fork (leaf 0xda19422825) (leaf 0x1368bc))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ee39c6b8c7)) (leaf 0x3705e0a013a2684601c))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xee1cc33837) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x128820)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfa1b43584d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xca13422843) (leaf 0xcbd9031e)) (leaf 0x1622b45588d))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x11018f) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xffdf825e)) (leaf 0x10f1cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xf21a433829) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xbcd722e2)) (leaf 0x15629c51883))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x5)) (.fork (leaf 0x18624c41803) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xb615429843) (leaf 0xf25dd256)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1e61ec39833) (leaf 0x13de74282))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x12589a)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1558fa))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x133836)) (leaf 0x1ba3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 7 7 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 22 6 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 3 5 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 18 7 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xe61ac31843) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ee39c5b8a7)) (leaf 0x1b62ec4d81b))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f23d4798d5)) (.fork (leaf 0xfa1d42a835) (leaf 0x144858))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xe2dbe24e)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ca38c52865)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc611421803) (leaf 0xc7d8830e)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x12222408809)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xfcdf23e2)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1c23746d89d)) (.fork (leaf 0xf21a433865) (leaf 0x139842))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xb7d68236)) (leaf 0x1c22844e899))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x110a1f)) (.fork (leaf 0x1021f43d83d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xee5d53a8)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1e61ec3b873) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xb212423809) (leaf 0x124818)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1722dc1c837)) (.fork (leaf 0x111195) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x10960b264)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 14 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 6 6 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 21 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 2 2 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 17 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1be3746d85b)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1ea3cc728e3)) (leaf 0x1be2844f81f))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1021e43b859) (leaf 0x1468dc))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xe75c738c)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee39c71867)) (.fork (leaf 0x1021c436851) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x122814)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x4207c0e81b)) (.fork (leaf 0x12e25449883) (leaf 0x150870))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x102dfe260)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1be35c4f85f)) (.fork (leaf 0xf21a432829) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xc0d7a2f2)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x5d03a)) (.fork (leaf 0x11e23445883) (leaf 0x14b866))) (.fork (.fork (leaf 0x101153) (leaf 0x12d82a)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1ee3d479873)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x14167b284))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xdd5b324a)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2023c440871)) (.fork (leaf 0x13e2744d893) (leaf 0x15787e))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x10e615266)) (leaf 0x1ba35462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 15 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 4 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(pinD h 20 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 12 7 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 26 7 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xd619c31823) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xea1cc2a835) (leaf 0x145e84286))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xe0dba372)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d239471865)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xc658523e)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x11620c05803)) (.fork (leaf 0x15a2744888d) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xfbdf025c)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xb5d64234)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x2023e4748b9)) (.fork (leaf 0x102a03) (leaf 0x1488e0))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xecdd2254)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e23a473869)) (.fork (leaf 0x1e61d439863) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x107147) (leaf 0xd55a3246)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1622b41882d)) (.fork (leaf 0x1aa2744a815) (leaf 0x1528f4))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x106e06262)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 13 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 6 3 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 21 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 1 5 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 17 3 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1ea3cc6a8d3)) (leaf 0x3705e0a013a2684a08c))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x108177) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe65c5388)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d239c718c7)) (.fork (leaf 0xe21b43284d) (leaf 0x13466127c))) (.fork (.fork (leaf 0xca15424845) (leaf 0xcdd94242)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x13a2540e815)) (.fork (leaf 0x16224447889) (leaf 0x14f86e))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x1308b0)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xe21a432849) (leaf 0x125e44274))) (.fork (.fork (leaf 0x10313d) (leaf 0x11d88a)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x4e01c)) (.fork (leaf 0x19224444809) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xe615429813) (leaf 0xf45e1258)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13f677282))) (.fork (.fork (leaf 0xd613425843) (leaf 0xdc5b124a)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0xda1ac32863)) (.fork (leaf 0x1422644a889) (leaf 0x15687c))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x10d613266)) (leaf 0x1ea3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 15 4 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 8 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 1 (by decide)),(pinD h 4 1 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 19 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 12 5 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 26 5 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1c23646b8d5)) (.fork (leaf 0xca18c22825) (leaf 0x114e22442))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ea3cc5a8b3)) (leaf 0x17a2744a81d))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xf21dc39867) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xe3dc024e)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ea39462865)) (.fork (leaf 0xfa1b435865) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc9d8c240)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x7a0b40e80d)) (.fork (leaf 0x13e2444788b) (leaf 0x168eca592))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xfedf625e)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xe21a433849) (leaf 0x12263d272))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xb9d6c236)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xf05d9256)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1d239464869)) (.fork (leaf 0xf61cc31853) (leaf 0x13be704de))) (.fork (.fork (leaf 0xd212422809) (leaf 0xd8daa248)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xea1942a845)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1548f8))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x10a60d264)) (leaf 0x1aa34c62895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 14 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 7 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 22 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 2 6 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 18 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 25 6 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1be36c6585b)) (.fork (leaf 0xce18c23827) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xb1d5c2b6)) (leaf 0x1be2fc4f88f))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1021e434839) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1298a2)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1021c428831) (leaf 0x13766727e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xd1d9c244)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x14227c1081f)) (.fork (leaf 0x16a2744a893) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x103e00260)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ce394718a3)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x10413f) (leaf 0xc2d7e23c)) (leaf 0x1ca2b452825))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x7506a)) (.fork (leaf 0x15623c45883) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xf85e925a)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ee3cc71873)) (.fork (leaf 0xf21d439855) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xdedb624c)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1b62744d893) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x10fe18268)) (leaf 0x1ea3544a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 0 4 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(inc h 5 3 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 20 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 13 3 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 27 3 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe61ac33863) (leaf 0x11161b434))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x14227c4e89b)) (.fork (leaf 0x1b627c4d893) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xea1cc32835) (leaf 0x145683286))) (.fork (.fork (leaf 0xda14426845) (leaf 0xe05b9370)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d2394718c5)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x11f80e)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x19a2744688b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xfb5ef25c)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1388c0))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xb4d62234)) (leaf 0x3785009f1342584701e))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023e47b8d9)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12a824)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d239c728a9)) (.fork (leaf 0xf61d439833) (leaf 0x140850))) (.fork (.fork (leaf 0x101147) (leaf 0xd45a1246)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x620bc1682b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x105e04406)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 13 6 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 21 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 1 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b235c4c859)) (.fork (leaf 0x1ca19422825) (leaf 0x11762726c))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1b235c6a8d3)) (leaf 0x3705009d1342504601c))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe5dc4250)) (leaf 0x17e2f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xda1ac2682d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x121892)) (leaf 0x1da2b45588d))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x7a0d40e815)) (.fork (leaf 0x12223c46889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1005f93f0)) (leaf 0x19a32c6284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1d21a433849) (leaf 0x125643274))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0xbdd742e6)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x7)) (.fork (leaf 0x13224444809) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xb615429813) (leaf 0x12c8a8)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1da394668ad)) (.fork (leaf 0x1e61cc31833) (leaf 0x13e675282))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xdbdb024a)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x20238440861)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x10ce12266)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 15 3 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 22 7 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(prev h 3 7 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 12 4 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xd219431845) (leaf 0x114621440))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1722dc5a8b3)) (leaf 0x1ba2844e81d))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ea1d432855) (leaf 0x148689288))) (.fork (.fork (leaf 0xda17426845) (leaf 0xe35bf24e)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xe21b43584d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x120810)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x15222414809)) (.fork (leaf 0x10f18d) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12f8ae)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xd219c32829) (leaf 0x12163b272))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xb8d6a236)) (leaf 0x1822844e891))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1021fc3b85f) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x12b826)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1e61dc39853) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd7da8248)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xba15426845)) (.fork (leaf 0x1ae2644b893) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x109e0c264)) (leaf 0x1ba354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 14 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 2 4 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 25 5 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ba36c6585b)) (.fork (leaf 0xd219c23827) (leaf 0x13783e))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xb0d5a2b2)) (leaf 0x1be2fc4f897))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1021e43a859) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xe7dc838e)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ce38c53867)) (.fork (leaf 0x1021c434851) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x103145) (leaf 0xd0d9a244)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16a2644a893) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x1035ff260)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e639c728e3)) (.fork (leaf 0x1d21a432849) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x11e80c)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x72064)) (.fork (leaf 0x15623445883) (leaf 0x160eba296))) (.fork (.fork (leaf 0xb215429845) (leaf 0xf75e725a)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x12681c)) (leaf 0x17e2dc59897))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023f44087d)) (.fork (leaf 0x1b627c4e89b) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x134838)) (leaf 0x1ea3746a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(prev h 0 2 (by decide))⟩,(up h 79 [75, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(prev h 15 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 9 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 20 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xe619c31843) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1da394568a5)) (leaf 0x1b62ec4d893))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xf21d42a835) (leaf 0x146685286))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x12789e)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ea39471865)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x12de54278))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xc758723e)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x14620c11803)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xfc5f13e0)) (leaf 0x1ce35c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xb6d66234)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1021f43d875) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xc214427849) (leaf 0xeddd4254)) (leaf 0x17a2ec4e83d)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1d239c64869)) (.fork (leaf 0xf61dc39853) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd5da4346)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xea1cc1a833)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1328b4)) (leaf 0x1e635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 6 5 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 21 6 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 1 7 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 17 5 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1be3746d8cb)) (.fork (leaf 0x390360680ca18822024) (leaf 0x11862926c))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ee3cc6b8d3)) (leaf 0x17e2844f897))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3e83f07c0f51e43505a074)) (.fork (leaf 0x1021e43b875) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe6dc638a)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d239c63867)) (.fork (leaf 0x1da1b42682d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xced96242)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16224446889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1025fd260)) (leaf 0x19a3144684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1d21c434865) (leaf 0x126645274))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xbfd782ee)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x5602c)) (.fork (leaf 0x19226444809) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf55e3258)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1161ef)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x142854))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xdcdb224a)) (leaf 0x1722dc59897))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0xee1cc33863)) (.fork (leaf 0x1b22844c889) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x10de14266)) (leaf 0x1b23544a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 122 [121, 124, 126, 106, 90, 58] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 15 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 8 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 23 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 4 4 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 19 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 12 6 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 26 6 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f23646b8d5)) (.fork (leaf 0xd219422825) (leaf 0x115623444))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ee3cc5b8b3)) (leaf 0x1ba2f44e81d))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3cc72875)) (.fork (leaf 0xf21dc33837) (leaf 0x14968b514))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xe45c124e)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xda1ac3282d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xcad8e240)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x13a2340e80d)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xff5f725e)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1d21c434867) (leaf 0x12363f272))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xbbd702de)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x2023e478881)) (.fork (leaf 0x14622c41803) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xc214426849) (leaf 0xf15db256)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1e23b4728ad)) (.fork (leaf 0xf61cc29833) (leaf 0x1418d2))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd9dac248)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xda1ac2684b)) (.fork (leaf 0x16e27c4b893) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x10ae0e264)) (leaf 0x1ba3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 14 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 7 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 22 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(prev h 3 3 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 18 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1ce1dc33847) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xb2d5e2ba)) (leaf 0x1be2fc4f81f))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1478de))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xe9dcc252)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xee1d439863) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xd259d338)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x15a29416825)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x131832)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e6394718c3)) (.fork (leaf 0xda1ac3182b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xc357f2fc)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2102202402803004)) (.fork (leaf 0x19626c45883) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xf95eb25a)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1e638c59873)) (.fork (leaf 0xfa1d439865) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xdf5b736c)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1ba3544e895)) (.fork (leaf 0x1b62744d88b) (leaf 0x2b5))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x110619430)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 0 6 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 16 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(prev h 5 4 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 20 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 13 4 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 27 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x21644b5423797ee09545fc42339586179c56241398272037a118c97711462884452422d8092011410a422b844625da114c4f112f9089634f89728447247c286897c83e707c40f980da84431d2c12f896e843f125c2518986843b26b410c41b992de065c4b7815703aa06e2108c23f02ae086a107c4150826036a106c34110e625b2103c9750f0221543dd891b040d082e17d897a8413058c19442078ffe25d2102c89f12ed080612080de83ff36144648d8683fb08544d3821883f733bc3f28cf083db1afc35d898883d31b5436981e58f3a03720f1c9730eb61b5c39a41e1904e209407341cf9386073a0eecbaf1789076e5fb824517f1074e4bd8407039107464038974839b20645028816839719bc33341c9890e25ea07ccdb301f236d20e3c86d02f107166758cfe8387352407b8d4a837f37540df41c193c613ca07dc0fb1bbd06fe07d8ddc836313d44e784ea817b02f44b741a98be616d205ec0bf017a1aa20cec50b09e103ee6ec80fb1bb5064e0c9896c83331b7c36e80dc82ff1f140bf893b019e1c4405b80e6832719045038642832325ac3a385f50c410486090818f8f1e25e20c6c0b301cd062e06a80e683131e0448d889e81a7034c4ba418781f614fa0c2c67b12ed060e277897c83030ba417180da819f203c067881482ff24ec385417d82ee11120bdc78b101d05e640b8a23102905ce0e6897082e318944b5416f8a4613aa0b5c81d02d505b61b6836f01b5034e069880302d7208407341698c5225aa0b3c7b30f6e0372069c9750ffe034c401416586d60da406d4163868a0d2c06f41619bf6382a087c10f18bd05760878c5c82b7043c62d4159821e316207fc0ff16e1055607f8b6e82a703fc5b6415181fe2daa0a6c0ff16d1040e0818b628297040c5b0414982062d7a0a2c10316b9050e0818b5a820b04145a24141820a2d0a09fc105168104de0828b3e826b041459e413380162cd2098c11715b904be08b8ada825b045c56c412b822e2b5a094c0a3157504460888aaa824f0444554411382262a7208dc1131535041e546811b020e29fa092c11b14f5048e4b4859e8243259c162411f92c60aca08cc78312ed045663a878f18ed043e629800118a904360e4897082132acc55a80978b96025c4ba4105967203c459d410396ae2d644b881790d0a25e2080cb47137e2d2207fcb6501ea2d9a053cb2516462bdc4dc8af88017002c58f8b0c8017047c053811715be042c568811515820444558810302020414084810d01fe002c7048e071481002e0058a4e81ff03fc52e410d821a299a084c10914e904160828a848203040454a4103821e2a8a053c1170216028c088811315e62bd45718add159a2b3c5628abd15562a7408c8107020629f453f8a7914da029c5354119951a2a2408c411f822e042c0518b0916162bdc57c811d15de2b745678abb156626ac55a411d95f22bdc57089b515c5046e08d8a6901d629aa08dc10314d9046631a896c822f2b4c0798ad48217028c08a8abe8147045c08c810b020e040c5478a91151229f453f8a7914da028c535411982262a7a08bc1111559045608a8113021e2a8208ac111155d044e54b80031531044655280ed154d043e080810b15250406082810115050416084810514e50426086810914c90436086810f1c0e381451f410f80162932086c0ff14b5042e080810715010406082810114e10416084810514c50426084810b1c0a380c51e410b8016292a084c0ff14b1041e080810314dd0406082810114c1041608281071c06380451d410780162922082c0ff14ad040e0808a5f020604146ff8dfd146d04160058a44820703fc52941018202040c7008dff1471040e0058a468203295407fc96714a1002e4b18a42801300244fc800a81fb00244fb800a81f700244fa800a81f300244f9800a81ef00244f3800a800f00244ea800a800b00144cc800681eb00144cb800681e700144ca8006800700144c98006800300044c8800281e300044c7800281db00044c6800281d700044c5800281cf25a44b2898481bf259c4b1898281bb25944b4898081b7258c4b3897e81b3255400540d7928e002a06ac799000d034e3ca800681a31e4c00340cf8f22001a065c76f000503263b5800281871da400140c18d2e001a05fc695000d02f6348800681731a2c00340b78d12001a05ac5f1000d02ce2f78006816316bc00340af8b5a001a056c5a9000d02ae2be8002815315ec00140a78aea000a051c5730005027e003857100090276003856d00090266003856700090256001856300010236001855d0001021e2ac80088107154c00440818a6a002203dc533001101e625b800880ef12cc004407587ea0022039c3f1001101c6170800480df0b7c002406b85ba0012034c2db0009019e16c800480cb0b5c002406385a60012030c2d10009017e167800480bb0a4c000405b8522000202cc28f00010156143800880a30a04004404f84fe0022025c1890009012605c8004808f02d4002404581660012018c0b1000900b60578004805702b4002402981560012013c0a9000900960538004804701ec000402180d2001200fc05f000900760028023000d006e0028021000d0066002801f000d005e002801d000d0056002801b000d004e0028019000d004600080170005003e00080130005003600080110005) (ReplayFast.packedGroup 6 0x30646738cf9033e05146558cbf19aa33a467d82f31a1a052468e82fd1a560c0408a82451aba03ec6b581411afa04c46c681bf02a2091a187cccd19c50c366518cb6824f328c65e410f824e043a085c12702150c2e5fe8c1086132f4c5f3430597a62fb20a6c14d178904d609a8ba0856b2e1c5d0427d826a2e6a0aecb87173505360a6815d1761053609a814d173904d60a181351711088e4a8893083df2544416415b92a21742052c27d0149056625881ee8297152c15a4107820e052a08dc1071626046c0ad8b2a8287041c0a18159162903e607c8222848b091411143039b06364a180cd811b210bfe6af8d7085fb357c6b741499a5a052217dcd0f1a450bce6888d2085df343c69042eb99d63402174cced1a010b966618cd885c3331466d42df800a32ba121c2431961001e60e800685bb307c0034233983e08ca16dcbf518110b665f98c0885af2fd4605426b979a2f7a005c00b177905560058bba82972c4c0a141078296041c574414b95ca2bfa098cde3026105066f18de6822304445d2412582222e8a005c11100162e9a089c12517150446135814102aa052c089811116a509ae0928b8e849b04945c641319bca04c207dcdd701f5088e6e28222848f370413540f99b3e03e2122cd9d01f105466cc8150829334ec0a441159a7204520e1cd37038609146a141c38386353a002cc710009090e6398004828b31bc0a2410f98da043a11ecc6b021d042e633810a800f30cc0034233986a001a09bcc31026d067e6178136825730b40954161985604aa093cc27024d05765cc814d826a2e120a1cb29023504d60ad815d029a050c5a58b27026905760cf8b7682b72c440accae515f5042653c810882a729dc084413182a604c411e8df0826304c46fc415382c2054c11e8dee82a704c46fb40f981f236c41218da881f303e46dd415182a236bc1218da682a303e46dc4149829209146a341498386354a08ac115048a351208ac1c31aa100160a48005022a3202002c005191d05261238c9c828b05140a4811518fd05260028c8c828b091c64d410f821e051408a8c7c828b0014645410f848e3262085c10b021e045463d410f800a3222085c247192d001e08780070216310a003c00718a104de0ae81370216310209bc007189d04ae0ad812b021630fa095c0071899049e0ac8127021630f2093c00718950496092815302262d3c0a44125833e2dea08dc11b02a2051409b8b4c8237067c5bc4109825608cc08481270236049412640418b2201044b542d5881a25e443e897685a734cc69882d31a620f4c69942d390b625d210ec87312d901f6076808500f9072e11f8157043a0842078c0f1039506a607681a8836f04a44bd400980120f7c2a3855a82d325ac31189ff02d106d64b781b5137a06da05dc0f301750b46279897c859f13ac4be42cd89ea25f2165c44512f10b261c68974858b22844bb40fd81fa1552074c0e912d50aee310896a85731cd44b942b78e6225ca14dc80112e902862f3896701410006000829a828f03c40a342b3871625d2158c38f12e90ab61c8897485570e544ba42a981ee0fda152c39312e903ae076807c81c7038c4b540e581ca25aa017c0eb005d0a8e2238978853f11344bc429d889225e20ddc1bb12dd01b6001806c853312344bd4297891625ea14ac49112f50a4e451897685231aa44b7428f8d6225ba146c6ab12dd0a2e45389768513240c4be4287913a25da142c90d12f90a0e484897c850313b44be427f8c8a25b213dc0ed0b6909e6320896c84ef1ce44b9413f8e6625ca096c72f12e5044e09f812d165a2cbc053896d161a2c4c57e811315c21834571412d825a2c3213acc2304423082138cd1303c234520d9c1b312dd09be4218a25109104be4bd848f091a27840974189831225da126c24d151504b60968b168447088c6e7426b84463732084c109156d08ce1198ac684d3331c1a68cc884c32fdc38f8bf884ab344c4118d14836321b44b64185864e0194194416f84160bd4422410b9872042c61b415f980a2fdc4e98bf88267182c397412f8416210a094c48f13be121a08ec16f12f9045e0cb8492821725cc3b0896c820b17943204103836225f2080c3a1104625d207fc15f030a25ba066ccc706ba3322051c8471452210a005c10104aa03fc081811116aa041409781290016028c0858117166a2cdc08e813315c62b845928b2315662ad4066861512d504ce55d8acf02662b8c5928ac50c5a25b2099cadd15962b6c5788b05161a2c6a094c12915d604cc0538b00825f04cc053812f160a2c740058b3684ab067c5bf410197262e4412a8b8102022e0a12ac11116a2052c0aa8141833e2df2088c14104aa04b458e8111025e2c1a12acb33025a2c5c586412d82222c0c580811d0227041c5734111820e04a45764107825a0954130811102260934083426182122ae212ac233159109364b88a8900ae2a1a003cc45000e311a002cc83000a3212123cc910416324a122cd3f10de34f2121c24312ee36844748da2848725bc6d084af1b45088e4bb8dcb0446372211ecdeb01fa37b2098cdf3001237d2097c12915e204c4119810b159904a6097823d021204a211ec23315950426559810912d6024c55a419f96e6067c5b989730d3e2dd20cfc96f16ea067c4bd411598ee31d408a82c312f108ee047808b12ea)) (q (ReplayFast.packedGroup 6 0x3cc3e482e7068e25dc1cb825d067e0c7410f821d031e03dc19483ad12da1f943ad85e505660aa40568279101e046406581231266168411181ef1056034406c828a821305bc1a383aa815f1f244ba823f12f632cc0b8885910aa2be464f8975045a08841e48225009e061c1e48225009e36545e78bbf026a2b8c591810f056a046c5e48bd717d60b4c5e58bdb19de25d46068275045a344c1c680f304d6337c6e88d25041602bc424823b04d208544bb8d6104a20d1c19f896d161a17940c7875b029a02b41bf8349127e04220c3c0a3108a0874095823b042a0944173825c82e308fc4bd8845015e21220acc02d0779036606c892e815f0f241058397044a013c110822d01e6087441783cf067a0c7c0658977068e0c74128818703fa08540498171057602bc3528379046101de1e18257006225bc26284df0036006400989e50f92136c100821903fa0854041896b012608ec3aa82bb108a2124105821d079a0894351833d072e013c01a807704ce07ac0ac826c87870f0c436896c821335d408443c992e608841cc43c384ae25cc4b8805707861d6c4b643c392da179413c4399827e287415b42a992e60ae409f86d5063d09764b983c90552287424b8397027d095e4b9860b12d9069e68c8d031a0d00c626284df034e0f2c018821304b60e620d3c9e50f92131426f825710920f4c26f84c513ca095c3e4826f10920f0c4ba83290416136c01882510492084c12e897b0a8a0d1c253832b034e04ba1e9c23b04290f2e0fe839992d618044b943298f92210a12bc9e509b628b412b823b108a082c1e5425789be1314109825b042a097c4b5897304a2095c12e89e509b60f2436986d507320ca426d820b07950ca6422812b12f615141738328879f25cc36a83c8879b25cc09f8a1d056d0e661cc81e58f3e07921e5c38312e10ca61a3897b094e0ca40d38298879325cc15c875b12d90f0e095885904760ec41dec04704290eee03580de847f084c0188218840308fc10043b192d600fc12d80e2875b2064502881686e725dc33a8204816f02b405b818c86d31f0c3e380dc85c70da415082e30001057e603815f17c62faa161c37306b6039a0c7c2c3031d0cae19589d706510eae424821d06790ea60ba8d6a840f024410343a58b8a039a1d0c467119225e21cfc6110c1e0372158c6d71276243a155c975055626a415842c58eb61c2a04bc2c512ed024e0498096836725bc25381b2873b0de400180de858b0b14507828a87371b5c49c890e836700fc0d9420985ce08221ccc60110be21121cbc22505310d661ac8986872b1d2c3a380e3007625aa039c07300ee261a1c9c877126e243a044c2ad0556022415080da86e318344b6432f92fa0d5c3e28282863b129c18e404b8426012c10b42df854e0cba14dc8e905ce0a5a0e8c0a71619015628582c8809f01540278172822725d40e8829a8087010c5cb897112de2e0c0ec8113173e2eca169c04306e10526169814883870b4c0e1424d80860932085c2c1021508f6160823c828b0b040a2427d85820b7a092c043024904d602181128083010402181348223010c08841438082010c13e410f808601040a140a780860104053410982120b046d582d3021d09ae005826a848b36ac12240f99b5603e20a8cdab02a10bfe08482fe85fb042417e411585a604521c8c1091ab505d60848d5c828f05d40a342a9868e0aa44c3438f92f6068c0e4438d97ee094c5fc438b92fa1b5c49d828887132c943278b2283c725cc36b897303c61d6c50a872e870b36346c781ff1aea35e21a4cd8506f2361a0a6c04100862e5c0a64347868e0d244c3438392f6129c0cb82988437022c120821a870309a466a437f901e1f544084155919211a44bc40e98e8e02444b5400b808605541bf8b9502a603a4005437f824a002a0a9c1d9170104264bd8d5505aa355a021cb4701fe2d22020c043021201040a9404392de054c021810886f737a409840e982260442013c027004a03a21bcc8dd11b6039a1a9c3c507810cde49d8943059902b613f80ad04f10346068833683a327fc0e841a98bbe06a2000c2bf0001064e4b685e50325026e1a980de80ff026c03f43758bca203a0f3cba903ce2eaa1b9cbf70e422fe208dcbb5020f2e5c0ae40a7820e029c08d4371972e04944b88bb7177207645cf8b8102250d8e6538cba86c3361446e8d8683b32ea40ec8baa86bf20842ed881486bb2f3c5eb435b97ee1c8c5fc40b78e2202dc3854357926e149c4bc40b58bba205405a8710869b2c94591813b827604f406f43439a16347203fc07f01d50b06630811918c500be029802e851b0b0400040b1851a02c414741018202037a19dcbd717d50cde06a8816831b25b42f28815019e063413f433592da192c2ed827e8667142c14042af8bc209ea063c0c5018e036a08cc119055e25d2192c4a7007e0c9a191c19703910c860968a1505710c7e34e869b01b90c76474896e81e31a6c07843198c1625ac42c85c50c961d1c0b8431590f221ec06e41cf918a231c0734097812e25aa0cac96f03ae00f40da403592e2073c0b9403385da031c01a402f8066031c0ca802e837706ec0eac1d503ae037a189c44d12f100d601a81a3005d04ae42d83d312e9043e18482d918060c2c0038c150256042c16f8bef021e32a418682e5180a049c669830f038a) (q (ReplayFast.packedGroup 6 0x8fe5fb823f17f108f64be8365066508be2f2893f005906fe12381be81cf1ec443680e6809f0924027414d847a08bc0a6424384860baa0e2c243038901061178040828708bc0a140a7845e029a0eec23d03b9098611e826a801708f40058bcd17c103ee12480fa837f09240df425f8486339a12ec23d1795096611e8bc884af090c674425392fa0b344e8828082ab0f1c19240f382aa03cc1bc4251923602444ba424f8496261a124cdd11286374a121ccdd0f92337a11fc253049e037a11ecbbf178208ee36c8972841300f41044235875235f2119c4a9052d08c617a833883a30744117cae106e22b8a116c4a7052d08860b5880b101a02b210fc1a1034605b210cc675046106b60a28c01182905160d68144833f06b40cf4213835a0b72003c1ad000d03f628080fc83d31e7c0f4410d846a08bc086420592fa1f1414441fd980a057c130835c83e308ac48e821282ab0e840aa80de83870b544bd40cd83e228c406640bf82aa070a058c0b1017e0a3a0f8c7eb0fce0a1a066c7eb0fce081204dccc71992033404d41ef92360e4a0f6c73d0e9226220f5c12b10aa0c92069c0d312e9070e1d0839c81a70e94069411392ea207408941af82c60cfa0d6cc23025a3082088c111172e2e7a0d3c287146208120c3c22b12360ab20a3c1f10816051a0c0c5e5015901c602f8063054901a60388069054905f64bc852302f905d64be8165066505c6203829482df181430480dc808b16f413d402d901e289c4084025805a011401280ba82271dfc089416197ee093c5fc415985b60b5c5fb8bf917de274c5f1414990aa1eec427414582c208f2092c125176d04460888bb8800b05141608005196104de0a28cac825f0514655412d84be25bc131875512d5049e291832e823f0c8c4bd411b845624ba08ac40f05c5043e190897280c325e4030806f088d042e04989650b99042608c811e81ef093415a40e790b217dc42440e1926e0a1206cc93b0505035e204840b01b5034648d897c815f101c4bc40739a56045201bc14905f900c64b889e50f9200c4422820b00e625bc26d83828063137c262803100e625bc4de802d025608ec1d884df098a00c4039896f137a08ec10b824904a2053c42f885912ea0dac0b28181006e25ec2a28541094e0d1c1954057815e09544ba402980ae25c2012c0250052085a05ec3911a52070a03bc747073101ce039803113ca131426f896d00ee26f40d687c9005a25cc3ad813f0e8e25ac04580e3025621b4424407793ca137c26284cf00e613846df8b81196603dc6068bcf177e2b8c58680a705a62f2c5ed824d056a046c5e48bd717e2057c60c819f071a09ac16d8007028a090c4b6897300ee1f2466f8dd11a4a0f243ad813f025a1d1c4b58af9011605340738217060a344c1208c0117c630541848161061608f40858cad195232fc65d82e1070233a417480bd10da210a05ecd610f92337c0688d610f92337c3cf80bc81a3020c3ce80bd9b2a327c134830d19a20c3c6738cf919fa34341798d1d029234ac17e811502ea35ac02783910386069c694407392da25cc4b8897b142a089460689770062136c05e875b064203444b987c912da285405e875b0642089460689770062136c10e812f035e23a45c089e5043a0ca4061803101fe032c14980c912ee03cc3e484cf09b61794039880f015a24fc06b40d190da03442f28481035e23a413c8b8100ae01cc19c40d786f20c4a039c03101fe27943e4886d0bca063c1948849102e203c06580c30dfe08145f187e100e625d206ac8d51b0d011e327896c808b01140248216805b00b4023821681a31f24436812e817b03644b940838daa1b4c06e40739b2a137c26289e501ee034457c8af7015e1f241378c9f065200c469284e11b7e133c26d80bd15f22bdc4f2832904161f24137823b0256131426f804907460ddc10b808304b20384196832712f6151403940bd8256216411d82b3023233c430e861f10c2214c07f8dd1177e35846818bcf04d60e3416c80f7000e09f409a8ae319be043c4bb8973041603cc2f2875b055204fc06580c9044a25ec40b880f12e2035c49e8383025e0c74149829101aa02f4084410f961e029c16982b502362f2c5e48bdb17ae2fbc0af8beb183230040cf8c15028a0584655823d194e330417081c505de052417e810e81cf25cc024821704420f3205fc0bf01cd043e6b08cb3070209a465d8ce919a233ec6738d0b19ee34746838d2b1a3204546948175038635ac1c8804e821307b407340f784ea25ca068c9e50f9209bc64f8bcf09be2efc5718077021e0b4c5e58bdb17de04d415a811b17922f5c0af8c19071a2fac6008c15026e0514655826b05b208cc13e8161047a329c66082e1015e340c66f84cf1ba234942708dbf161a0534184830b0216049c66b8ce905d20bbc0a480d081b31d6c15440d1993e32cc134830d19a20c3c6738cf919fa34346838d1d1a3234ac6948115038605d41c882ff1ada013a057cd13074e345203bc01b00320d344b5838912d9013e4bb8d611ace35fc181824501f60dec0df8247070a0542018c97309be13140ac823f010601dc1e182570062133c26d89e509c2013c2a2897a809f2f8c4b78b81047e0f244bd82250f9236fc02780af011e08541288109045a08fc11083c9044a013c047821504a204ac4bd808f0d3a) (ReplayFast.packedGroup 6 0x327c0e8824d0222002c011860b0f6221b442481eb1702041c5ee8159181a050413480a30eb6043c65982e50d8a2f3c5eb8bf102be0a440978cbf19aa090c17780370da636540f18dbf0bca35d44288977027e00cc40f81fb04ba342c68e8073075235f4181824501f606fc0a88d8d00b607b449e8361015900ce2f28817019203740558104804f1d6c075400192ee152400081c3080e25e43d8860b10da009c112829b00b1009e000840712f2104c20a87b1006605b410780c700a621b430583c70bce1d6c49f822f041a02b416e80f502c60f2409f8747004d0006019854912ee008c04280ed011a02542f08001029e21b404c8011059902660b680db02060a34154400181da15244bc8001059902164bb80850f62066c042854912ee0b540e4821f10da182c3d889770eb6179402c81050132071c18a80ab0fbe213a042c60b03c621b43058979004600042a482d3078e05c40e482cd043e0314042805301b2179c0c7875b041a0cfc09f831101c902b6056818c82431054166411397ee2fe411b823f04960d541ac41098f6202c2075c6d5021d01664b6875b00b1036608181a900a5025e4b587470bea07bc4bb81670b0a05a432581cf01b2025c3ed87d7032103663ee87d90321035604182b4804b080401280de81a725f436b80d8819b077c06f40c18c1621b40f281488013149413980088047008c4be87b50dae24ec141891b12ed02e606383c7078102c6436860b04dd017e0d182ba80bb36540a84023804625b202dc0d51b09014e0fc807c8047008c02980e712d5014e2a489770162087c14d836f05ea0df43df805b00a602c42a4821f05ea074a029c9790172070c107805d00a6087402f40b985ea0b3205bc9770cea231c149405f80be08c4090810902960b1a058c02312d60b9c058854901cd02c601182c310da1ec44b5885912ee17d43a381ef02321d6c2f28113016225dc08c840705aa040c05c89430a460a0416280b701a502c64bc80b102f203c449f816b02f619d406e858503221fac066809703860b5205cc0b9044a072205bc0b712ed02e611d8276816f19d405c828681331794056893f12ee0d7c0c681cf0cea0a1c11582c504a608ec05b405d927e25dc07885e50eb605ec0b780598bca02b449f897706be0162012c08b004901660e782190319008e0118977080e25e420a805900ba031c0e1854905ea182c08c83c70066083c0b680ed03f2021407583c10bce08743d881c701321d6c078893f020a02b40bd81cf01ba025c05587e1109d008e305886d0bca1d6c10687b100b2152401140b98172030438642218bc2203a011c2e7036e089401140598f620164436840712f2182c051875b0bca24fc087817b010602ac082420d805209e204fc19704590166173860b0232083402c8a150d3a0e5c254875b0572020c183833d067e08740c780a3109207342f280cb0fc200b41b9822080b3083443682d680470a5418d8307062e179425481c9032e1d6c1618119067e063c02c81cd101e0b344a181f9010a040c16880230456039404f822081cb04b43a380e485af1d6c692860b058636fc09f80a3109209bc606813305b61d0464f8bcf03a209a46598261049a36541c1811117022f6c083815917ae05045f8815f05ca0a440978cbf19aa090c16b81330dfe1bf440780c9010602ac16c42d797c62fac68182550bca0b7c027824f194e05146008bf902c20e3437882d7035d0b7e67781fb070e0df440a894303050b760c7833e85030e1c1be828085b708ec3ad810e841b00a4305886d0209017e02f80650419045e2538116820f03dc083825885b3182c3ad81330dfa09e2082c75b02090b0e161896c85af063c40742d591d20a52169c22503910b361c782bb03910b0e30581e2816325ac3008747063207bc0e7409f92ee027404f867501620a1a15dc1a101b500ce0298032833f30040cf4265825e0aea12fccd5048506ce4b7825b0365013e6b0825d1a160bec01b804e849f32cc134825e80030bc400041318586000c11f40fb81f604c209bc137197d06d601c81b481fb099407e419b9236093a0a3c19b028d05561768154858b08ac48d828080eb01d44c342c1814e057215dccbf04fb335412e411d82da04720cec3650339085e2858091042d093e43b839a808b17e4022421397ee2fe411b824e817f361405f8d86809f33dc027400186da0002002c2130009001e003800484af084c13e4141800e09f207dc0fb0281090e12b824284bb095c67d4125824a0972088c11104b9067e60d819e84b32ed412c4133826625ca0f7c1ef12d50336066897682e305c44bd428f851e25ca078c6d310f61a0c07841238052048a15ac5e505890aa64a1802c809f3474683804e8353250c0d441999a06341a0a7c199029d07760ee83048133027404c404380860962147c5f50eb60a3a099c75b0265097e65d825e854b03d406f42919832067a147c6c50e860ae213acbb304b102f61a282de809f01cc68c83a9017a013a12fccd104bd09b60fb81f901b5044e36a8112842b08544de821684d707745ec426783ba0c22131ccd104be33da124cbeb035a329a0a2cc15028903ce6c280f31b0d026604c816b0bb6071a0f7c58b0c9a05a20d4c5e70059011636a85e30089053e3da81ee822716f40d440d38226034a0a3c14f028d091e1ab85230509)))) (q (q (ReplayFast.packedGroup 6 0x5d203bc23500b901b603681bb0289008e01181f912f602544b6897902520654099402392f207e4056811512e225ec2038077024a033401140ad92f601dc4bc81f912e225d405d89728147340c0a9407792da25ac0fc897b051e25cc2fa875b0a920b9c4bc840712e201dc0fc82e712f2101c1c1407792de01dc0a68001032a1a74051886d0382064c07b87c3024605c442185a110c2030c06580c9044606740e68933023602b2099c13312e5029e0c580a712e1069e4b881a7038d03e66c680f880bb363402e41b59b2a07aa0cdcd9503d9060612f81ee82a706d40f7414d8bee060207bc0f712d9050e0f38972808301045cb8143033625c40ee8153029902ee20380ba83f325dc0728972808301044b841f792fa07dc144412192fa24dc43b891b0f6a04820fbca33050506660cc81f683bf089c5f141c192da21b419a4181804e0702099c6d7026500f61a5803d009903de4368180814f029c07b40758f8601d2052c0a50a59057e0ef8976814f054c0af4041814e054c02041f79a1a347a0f7cd0b05f507b66de8244837f36f40df41eb9b7e091207ccdbf01f107166df81be8127024c13d4023804625f202ac05512e905ce3e2817281fb150407e41a9838a25e20a6c14d01ee06a2020c04104e9040e3e2810281330d1404c41df83be021407241e78c161d6c08741df92de077a051c0a30531079637986f5101d077e4b686c50eb6025a07ec4a501f907665fc872117ed06364ba81f702ca06320e3cb9f038d04764be84070a9204720e7c137039d075e13581dc83a309a4132412992f6101c09441cf84d209f2036c1db035901560488054809b075c026806c825f329c09741cb8a92210a0d2c96d10da182c3ad8180832b06944b8415d92de065c2538194811f0904047403b8076037a07bc0f704b22e5c0ae407180d201c415141c784ea054c05341c588120afc16541c1838225ca0d8c1b10419064629181f50321070618f807683772f8c13340a7814e09645cb82c0833706a4135819b1701001e13080068083069c02041b599ae090a097c12f19810516601814483672fbc603411182222f6a0a6c14d060906a60a68bd881ef074407b418b83a20932053c0a701ed05d610e818a82e705cc4be40e181c225f2029c05312f902f648d80bc82df05bc4be414b90da052a0acc3690161001e0ac8175000d069e053824c801704445e7800b17b605620d0c60b12d9055608c878102a9049e093897c833b1794436880e833707644b841918a1605bc04a840709ed012e048804a81d703ac4ba418d92ea03ac136418b8bca2042068c36706de03444ba407792e6180403b418584b60842093c407024d060e659826905c903ae1e880ea823f070c08f417b807e129c1e382ed030905d602d829082e71ec43e489750a1605ba0b8c549109105be11489f1030502164bd809f13e202120b5c1c3128613540904169846625ea0b3c96f04b608fc01c816682bb07440ae416792de2fdc1c682030375057e5cf827480a721dc02941518126081a0a7c1a712ed027e04f897a817b08ac12882c8813f0b9c04f40158396129c00a80bd01bd00ce4b6875b0bca00ca082c86d0209052e3e38220824f25f42918126823b04744be40eb92ea024428580ea813732cc04d82e48273211c516884481cf25c40eb80e681b325dc0fa89730f8a036209ac1c30919025e4b9860b021d01d62f2893f012d0086010806f027201d203cc96d0bca21b43ad860b04fd01d603c8074800709c400180ec822f25bc0cb81b28177000408b896e808f011c05d412592f60be41c741038a46040a088c1251752044409a8b831702272c5d5414992f225042944103820625f2007c00f12f5009e0138972813f027c4bd411785ce045a07ec3d501f905060ce897c824f25f40e082ce824324344be4085810a25ea084c39912e500be17b802e81db03b46894017802e004c02c4107803a006402c401f8682007c19c40eb81d625d2070c87701c1041649f837482070d5c0938a33051104064bc829f138a0a72076cd1500ae0402075c2a10591039e026817281b303644be40e592fa1f1406cc0d314660e2a066c97b034210540db40ad86e6062c145408f811e0852051c8e912ed025604a896f12e625b430581e281330a9c198409790da05ea04ac9f1010a25c200ac4a700260054104408d836a037a042c2e7070500d64b881970069016e5eb8bf103f901665d48bab12e2079c066405392fa24dc102403583ae013401a404f8476043a000c2e700010116109834f022500ce43680ac800325dc000897d12361ed4069402d838a0bba000c00112d600b42a480e712d900b6016875b12d900b601681c30002101c4bc896b0c0225b4436893f12ee03c44b587470bca025c022817b063e04fa016c00112d618043a382d3005a287415b402d8e8e0b4c09f400f801e00440904001800225b2011c26d02e9000630580270002008c305886d014625dc305886d0f6203c42f2893f02f6037405581048047182c01380010212327c0e8824d0222002c011860b0f6221b442481eb1702041c5ee8159181a05040518d2504aa340c134875b0bca078c0878dbf0d8a2f3c6598d9517ae0b945f8815f052204bc65f8cd5048600cc18f80c9039a00b40fd86ff0de2013c5f18bf90492093a019cd610002349412a8d030212) (ReplayFast.packedGroup 6 0x1e4b9875b0012030c305804f003600044ba850b029a018400c896b015604b409c804b042e04ac1568063009200ea002c96d000601d40078001029a00344b5400392e6000c305896c800700140118001018625d41e88091001e006c4b9896d00f21d6c02780130012030c000897912e625ec203800f12da000c5e78035172e2c340d3805b033e21b403c80051aea33c46b08977032a1a7434d81b702b20da40308c0d0396327c0d68007019204bc65981cd004202cc05f40138792012c06f813b072a0422002c979000200244ba897312f635d40018cf11ac2002c01a89771a4a004c02b8d03196600144b9801f0c1625b200fc97b00460004061800d12e225d41b5805f05ce25e42038031039100160c88be3181a06cc0d6819f039e04dc0028183034a03cc03f400f92e202144b74003803600044ba850b12e625ec4b88bf703b20e3411f805300d6003c00489730186006c11f897103b2014c000802f001600d40ed8be30366001401f806b181a340c6ba838d00b225dc1ad80bf02c2000c6788d61172e2f3c6928cb3013600f40168b81006e0c04015805d046a01cc1a181cf00da0b04586400f92de007c0cb80fd007212640b3804d01ce0d540228051001e05cc20380bb12f100fe03285e30f8e006c098893f007e033a032c97303b201943e180ba80cb25dc4b980f1073e0c7c4b9801b047e014c000897500d602441e883950211014e01f897312d625ec4b8801b047e05743a38977004603c40988789127e18045fc81090d3a0da40f2880f0dde043a01fc86d12d900be01a81db17c606cc6068290803725cc4b6860b0eb6179400d81b1005d00764b9875b0012182c04b81e9108d006e4b68971003602144b7401b92e625ac3a38023127e17943ad860b003600744bd816305ce06c416e807502960c7c09f402f800225d4048801b003a142c4bd83d1054e0b9c01f81ae800325cc4b8897b000202144b74027993e074200fc96f03aa007a012c9730012182c058802707921f0c18f4021801234941b1826900e1003e2a2808700c900264bd854912e603dc4b8806f12ea0f141b2850b0122014c156811905ea003c4b6875b004225c40d180088043074c0e48169052e25e40e18413018e008401781a510da0d4c01285e512de083405b80ad060e0b72004c06f12ea0d9400480f680df25c44b98021000225ba012c549127e02bc0124009831a0022025c50b009501ae09e8078802335cc4bc89771ac207fc00840638276185c07140618106050a008c30100ee00aa006c00d002202f2015c02b00de066a00fc01f12dd006600c897280ab0e9c035405380aa03da003c007030500ae01580fa80172e5c4b880f9001500d65cb897101f22f3c088402b837e014c0e2400980a625f42a482ed078e25cc004896f006a101c2098415041e02e4063807d07be25c400089750a1605040448239005601ec031403592fa00242a48061006901fe02980cc80e3014c051406f80a606d2034c053024d019e029816e80cb014c168406382920294050406192e625bc0008970801300244b9405392f602544b981a112e225b40f1809f12dd00561e8825b002900fe03182b2806b25f44ba818d047900be4b9860b12d900962858365066d00864b98009801225c200ac08f0029007e12d81970372023200cc109057202a40414009801202144be400980121b5c49d896d034a21b43ad8080801325dc00481f512fa1f1411d80d900a607dc4bc894302ee00bc0d481f28013036407c825b005e00fc4bc8147023a1f1400f80130032006c045821b004a08ac00480d901f2004c00d825b003200941158979028e00bc08e817705ea0ee41db83b5023e01fc12380b4801303044bc800902ee051c06c802f05ea096c0cb80db01ae06a415f851f048e04041a08135023e06ac25283bf0766008200fc0d9007e25e40a3802f023a00d406c896d007e25e40a3802f023a1f140bb82f5032e05ec4bb815100d2070c06b801f00c203fc06c803f12f2051c017811d12ee05ec0a882bd0f8a0bd412d81f100ca1f140e182b080cb05f40708101023e01bc1db834080c325e41db83b5075e05a40338189048e01c200fc979057a00741a0801f00ca01840b5822b123603441554035806a03e406c80df030a055c04c89768183031403f816d01a5008601080ee816b06a406d406992f20af40bb82f505960404081806f0dba1b7c1a080c1076a0ebc034409982a2032a01fc03f016a25da01fc0d901f2096c4bb80eb01b200fc1e384a705ea096c089809912ea02140904113832e07540de8157006a037a05ac22b016a08ac06c85490a1625d40aa8001022e0bd40cb80ff02d2053a05ac0b512f903ae00980190036009206cc97701ee03944b940cb807e05ec065825b094e065c0de81d5043607d406c897c817b25d40b280ea80cf061c03380bc81c325f449d8284816b1f1407040818f8a179405a405180a202040438986808b01141a88112803f0d0400f83ba80ab25d41e2805481f3057c4b940f792e202144b6896f004625ac03a814c814709f413180a2818725cc0af89708147028c0cc80c2819b0d0c039823500ba071407d80f9060200dc1348180819725cc0af8970818700dc0398301046a06d402e81c501f502ee49f803280d701ac15281e0806725b43058032816b02d40bf40ad83c2)) (q (ReplayFast.packedGroup 3 0x44ba897b0186000c5e7800706762f8c0fa850b0122001400489730f9202c2002c00500ce077c0128216800f2e5c05340058006030c00089750a1625ec5e7896f00860cec5f181f500ce077c10a4003800a00244b9896d0c1621b42f2875b04f200a40018075034a01e44bb800f01e224fc00d800112ea25ec4b880c3000e1f241b58329006605e4082805f041602ac04e80f50d02063c16e80dd0106048c06a81af0696015415780930b42080408680470019001e4b9896d0eb6003c305886d0bca09e40018075000225d400380e90031001e4b9896d0eb6003c305886d0bca09e40018075000e01e2006c15b0215) (q (ReplayFast.packedGroup 2 0x25cc4bd80c300062f3c5cb8b0d034e0cec5f18d0303ea09a4659800b000a327c01a805b04ae0b944b6860b05ce006c2858cf11ac2349400a8b810582075c00b810700b203b4606802d052200dc013834300e6004403480310321001e4b58af707120102002c96d000a25ac42f886d12e20074042896e800b) (ReplayFast.packedGroup 0 0x25cc4bb80e501862f3c001896d161a001c00089750012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000400088040000080400000000000000040100040a0000420000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000400088040000080400000000000000040100040a0000420000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000400088040000080400000000000000040100040a0000420000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 53, 58, 77, 79, 86, 100, 110, 174, 183, 206, 215, 219, 234, 250] 0x4000400088040000080400000000000000040100040a0000420000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 55 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 54) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 54 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
