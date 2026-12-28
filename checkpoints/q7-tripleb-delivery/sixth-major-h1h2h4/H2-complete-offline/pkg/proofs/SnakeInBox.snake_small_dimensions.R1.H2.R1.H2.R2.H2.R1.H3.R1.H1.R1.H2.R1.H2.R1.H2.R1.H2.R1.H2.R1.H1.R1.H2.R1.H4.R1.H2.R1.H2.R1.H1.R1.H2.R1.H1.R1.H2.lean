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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11ae434886b1311115e40e845688b30db41b782b085330a64401845790420b3a22ac62912d5114e17582b088a3048c09282cc888f1ecc3db82ba853325d43ff8299100510d61b58369056110ce1f083e708631ec4424442f868a0d2c166442d9bf6382a1e4c3c918bd10ae1e48c5c88530f2462d442787923162212c3c918ad0bf617e8b7088470bf45b7442185fa2db220fc2fd16d5107617e8b68866f0cdc5b1441b866e2d8220cc33716bd105e19b8b5c880b0cdc5ad435f86be2d12201c35f168510061af8b4087ff0d7c59f43fd86be2cf21fdc00b16690fe61da8adc87eb0ed456d43f3876a2b621f8c3b515ad0fbe1068aba87130e2455543ed87122aa21d7c3af15390ee61d78a9a869f2a341dc834f14fd0fae1dc8a7a87d325a42cf42c592ce0b12159c9630565058e4b1816287c71e0c4bb43df85ce12421edc96b008203921eccc750f1e31da1e4cc53000231521dfc1c912e105ee4b3817902f50ece043807c80630c9c018832e86cf2acc55a83638b96025c4ba435f96720b5459d433796ae2d640bcc97102f21a144bc4303968e26fc5a442fd96ca0b645b342f18c0625ca081cb2516462bdc4dc8af881eb03d4587400b80162c7c587821d00160d841da8b1f02062b3456e8aef00160ed41068b1f02062c845828b0715ee2be45758adb077e2b2a10ecae1136e2b8a081cb0f158626c4562400b8792040c1da8adf06c22b441d98ac107122ac410e82fd06060cdc1af82f1001638247038a408017002c52742f185e229721afc36314cd0cde1af8a7486070cdc54242fd85fa2a5210ec3671545040e1da8361041a0e241d78af315ea2b845718add159a2b3c5618abd15562a74081834f060629f453f8a7914da08745354103951a2a1c08143c9876a0d841068b0916162bdc57c83bb15de2b7456783bf95762acc4d58ab487772be457b8ae1136a2b8a1dcc3b914d20b4453543b9860629b21dacad305ae2b521b0c20d07662afa106c3b507720d841a78303151e2a445448a7d14fe29e4536820d14d50ee61d78a9e876b0e2455643b387660ebc1b38aa087670e2455743af952e000c54c4389954a0b4c553436785fa0d8454942fd866e0bf4541433786be0cdc539435f86c60d7c532436386c60d9c7038e05147d0d9e0058a4c86c70bc452d436185fa0d3c54042fd866e0bf4538433786be0cdc531435f86be0d847028e0314790d860058a4a86bf0bc452c434f85fa0c0c53742fd866e0bf45304337866e0d3c7018e0114750d3e0058a48866f0bc452b430385fa297c18183371bfe37f451b433780162912181c2f114a50bf617e83031c0237fc51c43038016291a17eca5505e3259c528400b92c6290a004c00913f2002a170c00913ee002a16fc00913ea002a16ec00913e6002a16dc00913ce002a003c00913aa002a002c0051332001a16cc005132e001a16bc005132a001a001c0051326001a000c0011322000a16ac001131e000a169c001131a000a168c0011316000a167c96912ca2612166c96712c6260a15dc96512d22602158c96312ce25fa156c95900150aae4a6800a8553252c00542a59292002a151c94700150a7e3cc800685331e5400342978f22001a14ac76f00050a4e3b6800285231dac001428f8ed2000a145c76700150a263b1800a850f1a5c00342858d2a001a141c693000d0a06348800684ff1a3c003427d8d1a001a13dc68b000d09e62f8800684e717ac003426b8bd2001a132c5b1000d08e62d78006846f16b400342338b56001a118c5a9000d08b62d380068457160400142298afe000a112c57d0005088e2bd8002844315e4001421f8aee000a10ec575000508362b980028417001c2b880048413001c2b78004840b001c2b680048407001c2b580048403001c2b4800483ff001c2b380048387000c2b280008363000c2b180008357000c2b080008327000c2af80008323000c2ae8000831f155c004418d8aa600220c5c551001106262a78008830f14f400441858a7600220c1c5390011060629b800882ff14cc0044175897600220b7c4b500110586259800882bb0fcc004415b87e200220acc3ed001105561f5800882a30b84002414d85ba00120a2c2db0009050e16c800482830b5c002413f85aa001209ec2d3000904ee168800482730b3c002413185320002097c2970001048614a8000821f0a4c00040ff8522000207bc28f0001036e145800881ab0a2400440d3850e0022068c2850011033e1418008817309fc00440b78322001205ac18f000902ce0c680048163062c00240af83120012056c187000902ae0c280048153060c00240a783020012052c17f0009028e0a280008143050c000409b8282000203dc13f000101e605c800480ef02dc0024075816a0012039c0b3000901c6058800480df02bc002406b815a0012034c0ab0009019e053800480cb01ec000406380f20002030c0770001017e039800080bb01c4000405b80de000202cc06b0009011e0348004808b019c002403180ca0012016c063000900ae02e800480530164002402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x25aa322c2d1005d073e0e78970889b11344bc444b889625e2224c44912f112f616e84bc8397072c4b841bb837625ba036c00300d9190e0db896e837306e44b7448d891a25ea245c48b12f50a3616a8666800f001c1464491892225ea320c8a312ed18fe45289768c731abc4b746378d5225ba31ac6b112dd18ce355896e8c63229c4bb462f85c2255a316c90b12f90026004895a8c53240c4be46278e6e25ca312c89d12ed186e486897c8c2f24244be45ff920a25f2276c4ed12f9156e16985b488c31ce44b9445b8e6625ca200c72f12e50fce004855a875f116c2308986843b100410e8b2d164a2c8c1f9821d165a040c5918b25165e193c5878b1315fa0ebc57082f115c50fce4b5812a843b17fc1f98b0f043a186c2ff8617075e2bfc57283f10b5a0d9c1f683b90ba20fac53b899f14f1186e2ff896b15f22bf430b83ae843b2bdc57e821d075d185e57080c315c51856611858d1841183668985371a2906ce0d9896e8c130bcc17c82b08193032c06482b08c0f1b0422b460592e206840b883be893b210c5128848891f25ec247848d13c212722e8c5d115150fce1f98b1683e707cc6e7460383e637322ffc3f316310d9e1b38ab68b5b16b456345f3858615da2f8ccc7069a33222f7cbf70e3e2fe22f6cd13104634522f5c27710de18fc08b45e9864e050419445db85f60bd442245d9987209dc61b45d5980a2fdc4e98bf88ba725ac07289b301c5160e305872e89f31d04398449d85f6210a243c17708950fee197899d06550fd604d807b077d0fbe4bd840b074107460e88970877709dc4b88055077d0ed60b989708743123c4ef848686c3207c40d898886bf25ac076899d01d10d760cb849284ef09dc4b8433789f225f2181c15f0abd0bf61d0882312e90836168858282bf057c24e896e81eb1ef43dc82ba81e3331c1ae8cc8819b211c514884280170c0c2e982fd066e0e245aa835f07ea0fbc005820d06c20ed459a8b23166e2b841dd80f115c62b845928b2315662ad4066861512d503c655d8acf01ea2b845918ac301e103d656e8acb15b62bc458280f516350fbe1f78aeb07f6040c58043f587f6040c1fa8b05163a002c59b45d3833e2dfa181cb931722174c5c083031705174e1c48b510836108c201c19f16f90e2620185d307e62c741c483f5160d174e59983f3162e2c3c5988b2513762c8a1f9c38916062c041dd83af869e2b9a1c4c34f07de2bb21a7c3f30ba617541c483af0ba20d3a2eac3671571174e2d68ac88ba325c45448057150d173e6228007188d173664180051909172e64882fb1925171e69f886f1a7912be25789771b4223a46d144af92de36842578da283e725dc6e581f31b9116e66f582e11bd90fe66f980091be90fd61f78af107f216b41b08acc87df0fd42dc836707dd16e62d68aca86cf2acc1b3896b01262ad20cfcb73033e2dcc4b9869f16e9067e4b78b75033e25ea1eccc7718ea0f6416189788b67023c045897510b225aa2d8c04908e516be5fb825517f116b656185e7158916ae5918b250cb6195416741cd8b0a18820e4c9710392029c0e645a98f8216f42da45a79b0a117c6c345a192ee228c51088a48b3f12bc018459d80ce01a410a459b80f201cc10a43df87be25ea2ccc1f312ed13c6278897c8b2f10bc166804b06791656356896e8b27014419c450d8d3e25ca0f9c91f0a1a25f20f8c1f103e60ac22c6c74b04be25ba2c3c4970946261a2c0c62712d515fe07480ef0e8e00fc4b7457d88a20b3401d80ee8af7187c13180e88af3105420982b08aef0cfc1a089a48aeb25d43c088550f76246c2b642fb85f625ea2b9c97510062884402457192f202a405b84488adf10bc194456d8ffe25d22b5c89f12ed09ae40c826b101d15a612082cc8acf024407245658cae19644c44563918e230c46088c5059e194432989888ac336144648d868abf08544d382188abb0bec246455992ea0e444bb891f0a16242a2abccef0fca33c22a9c6bf0d7626222a8c6bd0d8626222a7c971067a11cc19c81c90276029c16644a18fa612822a3c6d50da6150e3ce82ba8a7f1f443ce88448a7b17ec3e988448a7725cc3ad86d70e6914e63a387308a6f209c41282ce8a6b270c0e74533975e2f12122cbf7048a2fe2298c97b080e1462297c80712e914b64bd84070a31149e40c8a05102d0a0e141896e8a4b1a6c28fc66f0ccd1466243897a895736cc16e8db484d709ac25545179b0a361c46788d1059d1456138811e8a2721b423a451199d633fa284cd4905b6352a280cdd50a01141e4f184f2859712c4165450592e6180439a44b98972377a280c4b91bb913fe46188c1131113e627a89cf09d50a06140896e85070a0c13f86a889df17cc2da4281850a0a04354417d896205f225dc601109112e66ec82df1bb512de36f86dd057512ce3e684b2896b25ac3a385f50c4112ce3e582ba858b0b14256c78f12f112ae14f82ce892b25ac3a3849485330a644ba44a58fa61b6c2fd85b489431f4415d449f85be14fa24ec67b12ed11f636b847c893713bc4be449985be0e9429f449592d6217c300862085d30ba417182b0891325c40bb83be88a70bbc2294297901e0a5c40a447d92761c2a23dc177088911e635a86bb08ad11de3c5880e88eb205c511881488e707344b84471921625f2237c883110a0aea236c62512d5) (ReplayFast.packedGroup 6 0x3632211c2fd0599100e37585c709721a2c201850108451eb61d782cc8f531c6c16747a797ae2faa3d2c6c10c6d1e6e2dd855a8f33142c27640c792ee129c4b7867911d218fa062c0c5018e0ac2157c3e3055e25d23cbc85310c213fa3cac4a7007e0c9a3c9c1970a311e462008a150ca91e3e4b585630ed2162c0db478392ee262427f88df0c811df634e869b05751dee0b983f68b3f00c42cf877591d225ba28fc69b0a3d1dc6305896b10b21714325874708d91dbe43c887b05751db63bb86648ed7065c4b787410a1a11820f8c2b103e2051a3b4c8c50ecf231c1674765832e25bc2868538812b02541b1c36312d51d8e4b781d7007a06d229ac9710a6a11ca3b0c2ed018e1cc22b3c96b04b6159a3afc93912f11d66150829a8ea700cc06381950c891d3e4be850b03f213c239cc9750a1602241c641fb83fa07ec158473792d6096c04280e48823104420782b08e6b07540eb82cc8e6725bc12d814f03651cc601a81a30c891cae43f888105751ca642d83d312e91c9e42d885510b225ac253803f06511c966b28d7a8e2f35946bb44279ab234d421347159a2e349a348ccf31a111a1e6798d048cff3334671467b87b232da339cca3196d173e6518cbc8b97173c2e5466b97fa3042334cbfd182d17462928be68b732f4c5f345a597a62fb220ec41d1789067e0cf8ba08b472e1c5d04425833e2e6a20bcb8717350fb61ec868719710f661ec83ed082e109463443d987b232921f6c5a307da19fc61445a38a9a19ec609454d8a9619cc5ff454b8a4a19ac5f445258a4a19a45ea4525883a17445e3441d880a10745d844f9817e041c05e810d05620bcc19e4405833e10145ce43b385a6004c21a83b2833f0ff40cf8b88805f25cc0cb81a509f225ba007c00f001a0b4402882e9005d12c616a88810dba1492257c8750b4912ae4a985a2857312c415c41ef896207ba0b2c4b102c90eb62a683ac8593153416442b58a960ad2134c54b04d107b62a581ec869f0d3c34843b9869e2c4c1dc85b916550ff61a783fd095e2c520f9c4ab03e51a2634481f28d1b12ac34646eb8d121a32373cd831b251b966c08d928dc7360c6c846e19b02364236fcd5f1ae11b6e6af8d6e8d9734b421546c79a22348a361cd0f1a451afe6888d208d77343c69046b799d6340235acced1a011ace6768cfe8d63330c66c46af998a3362356ccc519b51aae2108cae8b9b173465843c9983a0f22354cc1f07911a1660f86848d3f2fd4604469997e6302234bcbf518151a565e68bde8017002c5de469380162eea348cb1307f90d3e348834f15d11a465728afe87f3378c1fc44239bc20fe220dcde31bcd100e6f08de6843b08745d243eb843a2e8a005c21d00162e9a1c4c3eb1715087634884030846106c10e838916a51a461f58b8e8d1f0fac5c643f99bca0fe225ccdd7097107ce6e381f28d1b37140f946039b86180a345cdc10c0512ae6cf84aa8d13367425545c19b3617022e3cd990b8116b66cb85ac885734ec21544299a7210a2284cd370a12171c6a145098a12353a343c3d91941108663884208b9b31cc210441f98de107a20ccc6b0831172e633841687b310942e585cd18ca0f6463c45cd8b9a321a2e5c5cb19290f2661983c88d0b30d41e443ff98620ffa2eccc2f07fd0fc661583f08b9f309c1f644258cfe10942e78c250bb230ea2e7c5cf189119fe607867b97f619ce5f2866b97a219a65e185d1975a10765cc8405833e2e121fecb290771067e2dc819f083a10145a58b2707f9067e0cf8b768b732c44257cae515f50d9e53c8366885b29dc1b343f9885a0fe42dc8df087f30fe46fc442d885a12bc2dc8dee895f0fe46fb44ab895636c42578da8895712ac6dd45c18b8236bc2578da68b8312ac6dc45ad8b5a36b42578da48b5b12ac6db442b8856171c6a3442b8a12354a214c4290b8e3512214c5091aa1109e21385c71a81109e2848d4c8843108421383d91901109e2e68c8e8843172c64e441f883e10841ec8c7e88431734646441f8b96326a20cc419083e0f6463e441f8b9a322a20cc5cb1931105e20b841907b231ea20cc5cd1911105e2e58c9687930f2420b85d91885105e2e78c5087ff10ac1ff85d918810ffe2e78c4e87e310a41f885d9187d0fc62e78c4c87db109c1f685d918790fb62e78c4a87d70fac210821d169e10621f5c19f16f50ee61dc841f082e0ffc5a643b9833e2de21b3c3f10b5a0d9c1f683b907d617422c8c591008225aa206c40d12f221f44bb41719a6634c40b88d3107a634ca0b8c85b12e9051e16a81a102e2051a2dac2d30b8216d203ec2d3010a01f22d4c2d3017a027c03e456585a616a228fc2d50a3d158e46088c30aca158a277c2d309dd129616984a48c470e844bd41b792d6188c4ff8454836b25bc0da89bd036d02ee16b80ba89e713cc4be44eb89d625f227ac4f512f9111622289788ccf1acc4b7438d871a25d2332c0010ee1198e45089768cc322ec4bc465f917a25e232cc0050f35155645c897885c30b842aa40e981d225aa310c62112d5195e311896a8cab1cd44b946538e6225ca328c80112e90a6e000829a87ef0b540a3438b871625d21c7c38f12e90e461c88974872b0e544ba42db85b60fda1c9c39312e9192616c86988c8f0b4c03e40e381c625aa076c0ed12d50396072896a81cf039c4b540eb81d6))) (q (q (ReplayFast.packedGroup 6 0x1ca441485730b8a10bc4a5896a830725d448d87bb129a0eb40a58975104625d442a885912d61ca448d80170896057c0a88183059a15ac01d87750b3e0ca4159815b07560ada4a6c3f7034225c24a5c03b065514be49a8549012a25d43dd84dd09a6052c222813d059a14bc3948859112625aa297c84907ce165a1d6c975104614ba1d5c3ad075525263318a0f0c61251e36b8939121d25161da83f6836700fc0d9456f85ce15ba49ac09512e6184430789750f7625dc395891b0dae24ec4874931828605341fd492f8f1619921ccc91d121d025604a84dd073124ae300861311e21e321ccc2e707310f563c583d4924725c40e789a303a1247e0a7825b04252466300885f1089243602a854e8fa70abc3bc838c8edb1e743b6478d92d600ec1e880ea87ab1e34222439992e20684246437f8a1a1232069c359130d025604a85410a8a132426e84d309c61384241848106fe0fdc253896f12e6052c06986010c261844307839912e618044b58613024e09641af439985aa25ac0af897711d20f541e8890d071a0e7c18d87d281a70fdc3e2814b12de0e64069897687330fdc4b7891503a20fd401582cd073e0e642c340d392e61b5c3c883f7029624ec0698877120d034e4b9890f0f22247413b81d101b6034c10b4029805a00a40e7416182b605844c3491592e609dc36b879086ff01ec48a837f12ed245610a8213030e02a4068858702b605541cc82cd12e2012419e490192e62404250869d0ca5244e3c5878d089924364b584970b0e0f4445e839901d6242e01d82cc92131ca442a838c8ebf059c4b8455d82e61d7a1bfc91d12e61b443e2893b121e21dc4bc817312e102562ae84a70aba1204241837f070225cc26e84e312de1a4c484897312de02540488494921302444b588d912121b5c4b9490992e224244b8804911c20164016832492130b3409e814d00aa0cfa483c97104ee25e41da889f03a21114015813d05992416024890384e20efa2d8c9730f2209dc4b881e10b61237619f83411349157604a854912e6137446e890312e6066c048896b0c02217c3e2855d1089240e4b78091092b25ac2c7849491fb21dc49b890e91e31804092896a91d700ac0e848dd89ba138c17388dc91c3141413b847291bb0dfc1c0832f0062053416688d9012225aa46cc9730c021b5c4b988d112de1d1c329850d12e2235e0a5816707ed23460cd814907ee059c4b848cf811e0e42466c6110941232e49b84b3121d1dd625387749187084c0578216917f0a9c19748bd824e04a44c34169829605a41fb48bb91d20b9c24544f592fa13d420a88bb0af113d64be850b09e613d40fb8434917710d43a7482587fa0372192c32513be0cb23d6c50b07191b2e6c685c70d1502e606980b908e519464bc8445089a029c3d645df8e561db2201c9750bbe19421c4c9771b5635fc373888f08050d9e1b38b9712e225bc5c1880307122e7c5d9468f86ce2092344cdab080510b66d5868882e305c43654427885a05c421345ad9b5616b2284c1710a11172e1b3868e87b31edc2e5404386ce1edc02183d9197910663db84188a9b0d9c021854d182d107e3db841e8d571edc35543eb86ce0faa45cc3670711067e0218367033d08761b3821c87db0d9c3db804307d919ee02183670f6e19ea2e8c367008617422a5c3670086152a212c04306ce1092455c04306ce1534608441d86ce010c20e440586ce010c20243fd86ce010c1fe410386ce010c081452586ce010c2928bec8d2b002c34a46eb9b561baa0f9cdab03e51a366d5868c8b8336ac2e045c79b56171a36fc42d0dbd1b6e21686da885305c4214442b82e234bc21548a9885a356a453c42d1ab922962fc85fd0575228e4b58125007203b2450c87d05b6261a44fc173077d22764b78667141e165244dc97b0346146244ccbf704a62fe244ac2c31031224e1a5803b065922464be86d7127618a2397c5dd1025193e592864f164514ee4b986d712e614ec3ad8a150e5d0f5639583d50575223e6c68d8f0ac235d46bc488d92de16143a8c7510c65222e6c28d8711aa2364235488580860d9c5cb841c91071ca41e3884a90fb0d1c1a489868adb0244049856c81cf25ac07389a701d521d64bd84a7032e12322b3c96b007e0f442b348738be23352437c5f119a1219625c88638d16140441f485b8e1a285c3854851919211a44bc46938e8e02444b545f38aee17cc25643d592ee246c3bc856a80170d9c3498851172a213c1ea800a90a30fac005484f90062e02216c97b1aaa10346ab4367968e057c5a4404380860d9c2c8842c808725bc216804306cd20fe6f483f887ab0e2410e43cb91ba236c167412b87960f544c340dd964a04ac59140d981ba03641c6405180a200ce01986448bbf27fc29744ef8bbe13ba41ec2bf05350d4e1a982cc90672ea40f38baa8e432fdc3908bf8905b2ed4415cb97082d0ee60b6844a869f2ecc5da88031702105a081c34f02060ee2412cb9707d625c45db8bb910062e7c5c08388901b3344405cca71975201e5d486b9175520166c288dd1b0d200e5d481d9175520066b38d788fff179c03e47fd979e2f5a391cbf70e462fe23eac09d01751f4e22880ea8fa314344b747cf99f61f066858d1c80ff01fc32347b798c20abc631475380a61d4a160c2c1053508e631982390c691ece6b587af9afa) (ReplayFast.packedGroup 6 0x14bc1fb817905aa10044b881470aba1c4c48782a909421dec115884682a7194c0a984a10f76087c4ba862101260e444eb838e8f2f1d1c4148901121d1e064b986010a5e23dc3c0891b12ea25cc300852f0e520e5446c83ad128a1e443cb89788f03211417d81530e8e25bc253848c8ef7165c4bc88c108d50ab64b984bb076a0ab44bc886909fd054e4b98601108a0bec25d83e70a5e19544b8827702a6153c02a436392e625ac300852f00f60d8c32a82770ef623dc48d814b11961e044bc879702a5232e13b897112d6180416688cd097621141f382fb0a9e01523bdc6630ef623444b9896b0c020d8c32a827700f614bc16a878112f223ac48088ca91d724dc48748d182960b323cbc7570eba1e5a0a9c601097621141f38152919b25d439482a70729232e0a7896e8f0325c4475889e8ef701ec3af844b0f8a24dc487475f88ce23244bc466392e625ac30088ff0cc614bc03d83630caa25dc4b8827710ee25e444f844b03a2119c058802b0599198e4bb852f10ee198c4bc47338c22183c15d4663876a0fda321c1151366045a2f9c5e7101d165e0d0877a8acb25cc308859e890b057c3124031806223fc26e84d3090a15664b985590c22183c39589768ab3156443b89768ab301ec04d897308961114058813f059a15643c8827711d60fd22acc14f12dd121624281a112e1121601884dd09c625144bc887712ed00c64b9803105aa2334300896b09c213244b980950dae24ec4878905123625da053c6d7012f24ec4874031812a152426484dd09c613842cb803112d6025c157852f0cc617ca04bc03112d60b542a485970942025426484dd09c61384053803112d60b542a485970942025426484dd09c61384242855912e625ac1b1814911f21e4432989771236245c488815f0c82237c35380970722024c310845510a60a2c3ae89888ab3053c4b744858c8614bc4b9874707ee2514414897907ee05e416a84a112e6197c3c584b7057625c40b385e30ab6159404985590e5221242ed84848c8725cc321896f11a225dc48d83ad12e9190e36b893b121d029e297873310b2211442485f305aa12844b588590bb625cc1b18643014e25ca399c97305aa12844b583950e52211442485db0be60d8c05386428cc725cc4b5836305aa1284157897705ce1ccc4b5897310b21de442486628e670e54394884510920a3c331c4b70c85029e47c84b7014e24344b7464387ce141413b83e28be724ec1fb89730dae05e416a84a1076a25e432f878b0576178c2ad856501260e3a242c3e702f2141413b83b502a2197c16681410be50eb64b7819b094e0a9c166876312e100c64838031075a0abc053896f02910eb6483859709ba138c1d681a112e10eb616a897307ee25140bc848512f1054e17d8150814f054c3314031920e0b542a48597094202544b984c909ba134c27184e10062138426480951262241c16a85490b2e1284053807b0136241c2cb809512e6132427088f512ee05243bc84b707761e42053c96f02a625dc3318781094e0eb439482e70f2900c605386430ebe00c41fb894502f225e4242c93b1196197c3c584b680630284241848500622674217832a8c8725cc16a84a11262215429f84b71276243a053c93105aa12844b9896f0e66066c42283f705f6029c29f84b71276243a053c96f007e129c1958643014e10ba498c975072a26a41c7490d851e0522018c3f709060cbc01882cd0276251c222475f92e6132426e84d309c61b5c3af890f121a1d040a586530a1a0fda486c14b0abe24e405480b70895241e04a84c909c2241448d89768b2f025426484dd09c2165c47c89070b2e246c4bb4907920a25ac0d581910a7225bc253852f05ce1232482c97507a202441c8453992e61df429c45978b2e1b5c4b943ad908a0bec1d648f592ea0f441ca459f835606442cf89728b2f1f142cb48878eb61c2a2cbc93b121d0f4e02a833c812f25d41e989d70c42025c1c74149929225da04ac9730dae138c26e8095029225d43dd89770b2e06844b84597923625cc4a2897910ee251a297c1a112e10f8e4b88183921a05464b8804d067a01642394149830624d404a89750a92137426981510e52216442a814912d625d44bb891b0a5e23d40a5897512ee246c29789730f22026c166888707c6252443b8906829325bc4b58149094e00fc2b7415192ee25d448d807b0f76054443b8937121d054642483e7108a0bec22581510162165a47ac2e71261221e17380308a5f25cc3c8897702be026c474863f10ee052c48343ad829200fc217832a86c71d1c0a7896e830702544ba87bb030623d44bb83ad012a060c27184dd06c614bc0c18973126a23fc27184d309ba0d8c4bb887701361e440a589068a5f25bc253852f028625d442a885912d61ca40a582cd007615ba297c09512ea21544bb818310ee138c26e836300f60b9c29743ad910e0eb21b1c363034225c21b1c94512f228c44bb418385ce02544ba87bb03060d8c36b897286c724144b8409381260d8a0d9c96f094e06ca399c96f033621644b5803f094e1cca4a5c3cb00060b32482c55d121e246c4bb48298aba25c20c1c183012a25cc4ba87bb12ee246c4a3459f8e821df432943ab920a25c20c1c97712f202544ba87bb09ba134c271818307c61e0429783f709061114225813d08d20b3400180310796)) (q (ReplayFast.packedGroup 6 0x16341ea850d01721c541ea850d017225d42cd82fb06fe184c42485b310b208544b5825110fa0ab238ac0cd108a0f9c39485b3042a094417380a08c5f01bc39f461387aa0bec1bf850d017216342ce859b05ae0f9c4178935067a1df414a897710fa1dd4128849f0abe0854049846d0c4208dc35283cb0b41109e4b8805487db249c31743d592e616341adc45b143a194a1abc9730caa116c36a877c814325cc48388a1143a125c1bf845a804b131426f835709be131403a859d12e6182c309802507ce046c08e89a312e1009626284df0b3a01d44f289730c16184c5e788990b36069c0388251049209045f18213031a18542c680250c022be44b586110c1e1f244268729014203aa1abc55f12d618044b9432f9a32340c683425d998e0d6c664425799920d5c66340a193ca1f2466f89730c2a30341208be3179e137c5df8ae1161e040c3478bcb17b62fbc0d38b8112de01d459188b9033e20b45e48bd70baa30642ec841f11322fac6008c1507e2106465688850b7219ac1ec8ca9198213142cd8071109a1c942e78cd719d21a5434c83c90b9a1ab4109858d031a09241288d130b3a133c6e88d2509c236fc26d897b1b2a151412e832f1a06095c4bd82490f9233c42ab87f70fe61e04149878b006a05244bc8435080e0b9c050840705ce133c290851b10521242050c3d5122602842328531091a151418882ac84af144435d8cfb02e2342c68e8d2b0852229c36f8256865f1f244268c0d17c62efc5708b0f1646337c6e88d2512ea33bc42a8c9f065e0fb408f4257996619cc6698ce719ee341c68c8d290a1222a46b68257084e1c54343867f198e33241ab835b130d1c963948c9f10aa0c7c1c543ed9a26040c3478bcb17b62fbc5c088b9033e20b45e48bd70baa30642ec841f17d6300460a83f1083232b434a86990792173444285b90cd60f646548cc10d5a14442e78cd719d233ec35f81711b2a25ec17385f110fa33441568d0319ce342c67b848d1a3a341c6958d19085234a445385090dbe22a46b68257084e1c54343867f12e22e5c0df8ba907d90dee38a8426865f01544b8425d92de25cc15d877d0da6189c4b8827700aa047a012c9730c0225ac30586130c22183c4b7897b0a8a1c946778cf106fa0dec075802505f61e7443e82ad065d009615d877d05aa1b4c21a8627004a0972392cd13181a137c5df89e512e6184c570860b161e040c3478bcb17b62fbc5c0896f0c022be459188b9033e20b45e48bd70baa30642ec841f17d6300460a83f1083232b434a86990792173444285b90cd60f646548cc10d5a1f2466f8511099e374469284e11b7e25ec6ca872519521b4c399879d196621cc64f85f10ce632ec6748cd30cfe33ec67386bf19ee05c468686911a3a34646958d290852142445388a90dbe35b412b84270e2a340c343472592e2151417d84db00aa047408f83dd04ee261c313849706fd097613b811e84af35a46bf86e71ac21bac39284b91b1e218a0d3c4c509be069c4a480710426096c4a241a793ca1f2426284df04ae21244a684df098a279412b87c9093a212447b897506520bec26d807104a20924109825d12f6151443e84a70a5e069c247494d8b6608524a4c55f128b25ac300897286531f24421425793ca136c51682570b66211417d890c84af137c262821304b6085403a825f12d625cc128825704ba0f9c2ce89e509b6241c36986d5122e0ca426d82fb12190ca6422872912f61514173832892731eac64f493592e61b5448348638b8e218a48cc97308b6287432949179232150e3cf8542921b21d44b8432990fa25ec2538329034e1232483c9730caa09dc482c75b12e2015408b490180aa25c247bc72910b216cc3cb873f80ea08521a7c5cb172e2e7c1a78970837725cc3ab873f0ca906e64b781bb134206e247ac6c90bc61e6a2fdc5fb0b761b243a648eb829a0b32471c21300e2086246ccbe30bde2fac600475192de163c3a8482592d62be441248d18d56306435885d90a22107c35d8cab02e232fc36d8cd50dc233a43758cfb0972342c41f8d1d0a022336695868b0852171c3d9c8a70f651b2e6be86ca9197229c2148d2b1a3a342c67d887319d11f564268a0b108515a622887d4847f08fc2b4482990fa0ab23cbc96b007e096c07147819032281440b413f888a04fc225477b8f861f1c15d474d8f8e178c2ad4745876a0eea331c36905c70a84171883c875f049c09483af08a1175660385d517c62faa2bac3e70f8a12722aec585041915663908723059d14fe2328986895b1ca442f832485870b0c256452f8656275c19444dd90920f9c19e42a9890611ca0a3c823093d025605e80bf056100c64bb87c509a61374018809511fe156204ac4e1099225cc04a814705521b5c49d890e896f016416644a18e5221221e6c8a71ad500c627084c9012a051c018897309c613744b882a90b2e25e451889470f7625d41e8809107210eb63a288e30c5d0d8e29f88450f3e12da16dc0910ae90ab624b8587117a0f341ee82da8553246c482414789ba13242a4803109c2138c2698095028e1b5c4b9421f93ae0e420a9c5c5059d051e4bb897312d61804297866305aa0d8c1fb8781028e1ca442c839512ea23643cb83ac828f25cc4b5860105aa054c4b583630f0225cc29783f70cc61cfc3a681470f8a0ab20a3c9730c02) (ReplayFast.packedGroup 6 0x2f6c5f885d51832176420f8cad196632fc43986950d3e0f242e686ad19d21ad435d81710db625ec5cb84171b2a28544bb84dd05ce18542f8833d06fe21f4186831311d20b7c1c58c9f194e32ec6688ce719fa342c68e8d2b0852229c6b580a1115214246948d191a0e33e433f867307b219ac2dc88850a662be45d48bab10b20fb42a841ef9a260ffc6068bcf09be2efc3478bcb17b62b8c081834f17922f5c5f885d51832176420f889917d6300460a83f1083232b434a869f079217346ca8d6113ca1f2466f84cf1ba234942708dbf093a21240708c9f19de329c66086ad0a221aec0b886db0ad1069e0d38251049225ec2a0854512e214343e484db00aa07bc4bd83e707ba161c24741ef83de120443e833c83df0b9c24641a787fe30345e784df177e25cc3478bcb17b62b8c5878103069e2f245eb8bf10baa30642ec841f1132279426d84c5099e00944bd85450a8201bc06a8be317d6300460a83f1083232b434a869f079217344b8869d0f9213846df8055034e0f9c1938117023a09bc1f3897312f628544bb815f05ae37440f78093011e022c2d9807308da18844ba88450bb608dc3538295067a168443e83cb093d07be1ff8c0d11322f3c5df897315c6040c1a78bc917ae2fac6008c1507e210643478bcb17b62fc42ea8c190bb2107c6568cb3197e21cc34a869f079217343568cdf19d21ad44bd8d95142a085c05d81a903de0e6c1d182e70b0e0dfa0f7cb811a0601940008c0d1ac22b8c26e889907fe2f3c66f8d2512ea33bc1b885ed06e61aec134817104ce1b6c06b8af9110a16e433583d9195215a20d3cd950a1a30346b0802513ca1f2466f84cf1ba234942708dbf09b61274424848f193e06bc2f88ca717021abc66080e112ea33bc68185ed0a221aec0b886db0ad105be46a8d8682cb2ea42a88baa82c72ea40f48baa81ab25c40108019047e0274138823b00f605dc4bc80d5000225c4138809d0042006411f823b02ee25e43e480550a2a045c04a83e712d60ca44248859052216cc4ba81a70175035604e8021003208fc4b9897112f61a7450a850d0f921df41ab810705a61c1c2ad8093042e02ec3048055120e0dfc2f580b90a6a05540b784750752261a037c97312e225ec4f287c909b6137c26280250a8201bc424807503522e0406a8a15181a057c010801f08a201544b5826710b209b44ba816501c2058c5f1827107e901be037807500ee25c44bd8021003e0f9c0f7872908a225ac42c838b00aa0b9c30a41ef82be1f2442282fb06fe048c06a81a912e625ec50a850d003e0064133812d04da195c0b281ef0d46058c24b81eb00f6248a30ac37f060e0cf2303c07300f2085a2c0c79f0f3a0c9a03ac06f00ea085a2a9c74712310dde4b5846d13f61602193c973020e1e4413b8904854724042f541618746058214fc74d0fc611d2140cba91756201c303418d8c5e25ca083c6d50da60aea070cd9509be13144f283ff020e2be457b859d0f92127464f8329004a34942708dbf099e136c1408af915ee279419482fb0f9212742d98729098a137c03c83a306ee085c0c6825901c20cb4193897b0a8a0582140c72910b216cc1c582af19e2187430f886110a6057c6e88bbf1ac2340c5e7869511321a641ff83c90d5622e45718cdf0c2a25dc4b982fb05ae17943ad835708b60a54148850d12f6205c4078971054624f443a848f0eea190431b829f0502154a30acb0f02061a3c2d1882d17962f245ed8bd717de17545f58c191802176460a841f07e232ac20c8ca719821ab428886bb02e21b6c2b4458d92e601e42c6461392e601d42c6c2170b1a2462142c285059d15a66b08cb310e617c465d8ce919a233ec6738d0b19ee34746838d2b1a3210a469488a70a1235ac45480a08aa7154c16744278042007c00c856887ff18544b9410793ca1f2424e8c9f179e137c5df8ae309ba0ff43478bcb17b62fbc45c85a3105a2f245eb85d5183222645f58c01182a0ffc20f8cab0d2a1a6434286ab0b3a340c19485b30042007c66f84cf1ba234942708dbf07e2109c20c8cf10aae329c42c8cc112d61ab4228878105220b0c6598873197633a435a86bb02e2184c1ec866b0b7222140838b0e8ad308fc2b4410792e60bec394875b06ae15ec083810d067118be3ad83568c27327c65985f10ce6334433f8ce719f233f46868d071a3a34646958d290852142445388a90dbe35b4050459d9a260e9c68a44dd964a2c8c09644279a0627943e4849d193e22e45718899179e337c26f8bbf1a4a0ff434785a3105a2f2c5e48bdb17ae2fbc2ea8beb183230042ec8c15083e0fc46558419194e33044658cb313ca34943e4849d09be133c2708dbf0be2327c44c8bcf177e22e457183fd0b4620b45e48bd717d6300460a83f10832329c65d8d0319be1a3c5e58bdb17de175460c85d9083e32ac34a869907921aac66086ad0a221aec0b886df1ba233446738cf71a0e34646948509115235b405041a7874e24fc40c40a192ee35846b38d7f0dce1bac25c883f0a021a2c44785c6804b25cc26f84c50c5e238c0c68427004a069c26784db13ca02842a2897a814325bc47183d512f614343e480b90c26023c10a825109ba166c2ce88e30b1a0f5428680b9011e0854128872912f60b9c1bf80a10b0e0f7226ec5db10fa1372309c7c911c625ec4ba859d0b36)))) (q (q (ReplayFast.packedGroup 6 0x1d7c42882cc881b10344bd4715927e178c2df46618e2a28c4330473197521b045d547259ac2359a38ec4a90c491a8e42886a2850b08e4142863485c3140c17047158fd61f9c31246618fd61f9c2b5455592f21554518866086a7331c66480f106a51b7e48d88fc8dbb25ec0ce89c90a610d8e1b186dd0e65199e33389fd0c691b6e39e874913111b2639488550f2904be097897082a7054c4ba46b584422272353c005059d1a8e3af894a8a5b022c07744b1888a02ac226442788ae16042ee847482a7054c14c44038116109a0e2c975103a100a097c97b09ae13841b48975024204bc0988001092207143e484b110ee25da258c4b1123625da258c94712e507164bc84450a5a10c40bc816d038a25cc4b786d708da25dc25887330eca194c4b5825f067e090c34fc311061a048c04580e2848710bc19f423d848608f44c34697813a01a21a0c341134a0cfa347c055067103564b5812301a919c6338828c8d0b1a0c146467182f21a0c222466d8e3a1c3a331cc2304be308210ec21d172e2e7a32bc6250c5f28c42b5461f8b32246c1c840d18426034410a447b92f2148c23d461592fa10d43cc419d880e1242028c19d00a1184e4b583d1007e174a2efc0950765173602a83e1067117062de855a8b7f203c51388108b6701d430380670175169e67d8d8d1a1635f468e82690799168e5c1834f12de2ecc5da8803172a105a2cec7cb08ed165e2f68d188b1b024410944038efe100a2c0c457059e1e2440c457b8ed21a0432f45699b121702284c7bb0a11154e5fb824f17f1153e4ba8393135a0e52284c91b0a1114fe34f869717ee2fe45f789d317c509ce32b82730c4114264be85ff143e186a215c0c30ca51066215850887e30fc420c43eb87d62eda10ec21d1771142645386de8843229c6b6441f883e1edc2108cb089b7107c6564263883e32aa12fc25f12de098c3aa896a898b05442a741a9802a06a2252c96b024a025407544878362177a028c0bf00a112060d0889e88db143429644318f2625ea177c2ef0e6110a64bc8523090d0ece00683b28067013c019440f881e198a205cd851b0e169c29f43ff8816165a1d4c79112e50d5e366866d0d360a32159c2af05650d3e2e585a2865f178c252432b90b217dc424418d8d920632193c9210c2d0bc649d861685d324dc4bc42ad926e11c2134cd2b0851097622382bb0522206212bc0530c8906a6208883c834f19c4146419592f223143c4865e831b16fc3a6418b87c20f020b8c8590861030e06182f112d501be0b886da804b25c44f287c9004a211417d806f12de136c43a4033817e0654019411b84ae09744c3402589be1314012806f12de26f403a87290b661e5c26f84c5004a01bc4b789bd0b66085c1248251029e217c42c897506d610d4174803712f615142a084a710fa14ba070c59d0bda25d202bc05712e101a608d89a5023d019e0338069042d03564b5808b06bd01be57184dd11320ffc26f8bbf179e1a544f287c919be133c6e88d2509c236fc2628973181a01bc0c68d130352062c3098b8111721a3c5e58bdb0d3e0f240d687470e962be40d3821707fa2f8c03485a317de20b46028bc918322f5c2ec8beb083e30042e68c1507e2106465680e10802035426284df00de063401281a912e606b43a3874b0e5225ac309857b017e019410b824904a2136c4bd85450a8225ec43e82e7055a15dc246812104d10356422884919660f9c2c08cbf193e1ab44398ca719d232ec35a80d507b219ac2dc888510da2c3a134c09b056108de68c81af915234a428440e187fe303444c8bcf09be2efc0c58b810d1e2f2c5ed84c5099e01bc4b981ad0e96069c5f18bef180a30642ec841f15c613743a38af907fa22e42d1882d17922f5c5f58c01182a0fc420c8cad0eb62c3c44285b90cd60f646548cc113ca06340d487c90c26085c0348971035e1ca42e987250b9e335c34a869f079217343568cdf19d21ad46898d611ba234942708dbf00aa17ac68180e10d7633bc0b885f119f61b6c6688d0b19ce347467b8d2b1a0e10a468c88a71a5235ac28488a91b2a02820d7c84900aa17aa0d6c97308b62874329418b89be009403781a912e613140a789bd035e06b403a821700d2094412481ef13ca1f244b585d301da1ca40c58095108a212409780ff07ce1604195897b0a8a21f20f7c74706b506a64b9808b0aa625aa0d3c9730042006411f82171232022c3a3896a831b01cc2c640d59ac21f2466f818d1ac21f2466f879f01a90636083879d01ab365464f85f10ce6334433f8ce719f233f468686bf1a3a05c469586db0852229c6b580a1115214241978d2880df01bc4b98a150a1a30344bb802502be27943e484db031a1d6c3c880d507ce0ca4424848f052a0a3c14881af11d217942b58817101e2e043f086ff034d03564b9897100aa25ec50a806f0eb61e440c68c0d12ee136c173887506720dfc5c088e901a9069e4ba8be301c10356012815f13ca1f2443685e505860ca44248817101e0a5414786ff0ad62f8c3f080e112e901be26f8bbf15c62c3c037897b0a8215144b8850d004a27943e48cdf099e374469284e11b7e131426d80d517c6069c035806700d2340c10b81a9170207bc1f3886b10d2015405c8d611a260ffc6068899179e25cc081834f17922f5c5f58c01182a0fc420c868f1796) (q (ReplayFast.packedGroup 6 0x25a4d5c8d9129126a64f784ec934f0b940c549a58206105a4d1ccbf13433354482499f9a061a1a1c4ccbf19aa1adc35d83888e2f142c048821689e713f445e44878a3613ca1c4ccbb120a25a4685838883e735a46bc8d8f0b8e07cc20d83f90c0616b46c58d610e2d0d8e2de83630f3a1e2c243499d90ee251a4b0c04b00d917e65e78bd70b4a262a1eccd0d1a39002649e800884932f3c2a5882511ee0f62123c249048e21f22e0c5f90b81232e5fb8bf90b5e232a49accf712c1108621080a08f53262c4a446a9886a24d22efc013002a177a20fc6a9083d1e563ca841e8d571aa435544b98f2a1aaa20dc4b908351ade3d486b693371ea467e49058f5233ea1f5c3eb1209087610e89048f2f306c3cb4901976a2402392c00b0e4920a625188288aff097c2bf4981930225ca2c1c58312e51936326896a93330f9c02a833c8cc319844bb419d833a25ea0d4c01103511426284897c8aeb0f842ba44878356121a133c25f04cd1e8617d87a0831306244b943d7817e0f5a240c48112e1265e369887b0d06147a1f4c05707d119ee45e867b130d259660c8c150f2e25924b6c1f9010a084a4a2c0850b51221e2f288869157114408c4867813225121f6c86707d90f6645583d892c33474683896c926b340c4b0488580de347449a486f928621ba39dc6c50e7519666818d068a9b115c3b48659059d0fc62a683f08cd719ac0d783d91a32263c44249958d76342c0378d1d04d21ebe6b9897912ee35842b087ae932714cc2d245a7925a169a32cc7890efe19623e7c7a90f9e09a21b3c3671201168e2d18900920f334c48341898bea1d6c4c041818bde300209bc1890302261a099cb2502662c8a09acb23026a04da490c6e11241160e3ad8582932310846be498f993e32cc2f88912931b32ec4b4498b92a609146004985917a039a1c4cd1d19ee09a46838419046e0e224c1cc190f2d1cfe6c2873f1b0d260636287430ca923ae02c88ea92ff2ecc48048bf868a22fa4b6c2691a320f340d780a092d333444834967811610ba365c1f703f20ac21dbc3e7076e2132280cd0b0972347420d826907f20f34365850092cb098c1f886b292c730541f88ca6838b1b540e2496199de1aca4afc215137a085a4aec53317b1256e29985b88c07180c2804959995232ea4abccd1120e33da2b4c569120d23363d484b919f6106c68583f91a3a23342804955914e00142ac495397b2238a4a8c0050b55253e1e68dbf124125361f88bd9182a238e5f188d917d6238a4a5cbeb0bb2329a4a4cc1507e125160408646926b09a437083cd124335f46c685c710c904de09b8986901b203448347af8dc20f343d7867e879736141e58d869233013c05f82ee8cf709bc08c43d7806a003a170c26107ae0b82331c67b0be2198a279c4fd09e5244e339866290e32fdc38f8bf88c9b162c32681b690df179c2df472f90421cba2e0c6d50b8109f64bb82cf0ed209f42d0480d9966327c2f8880c8b83178c2e046df80ee0b322dec7b50dbd15a66598ca9197621ba004c871001113be68382691a320f340d78d7d1ace36346bc856910c907162de84ee82a707140a941b984be1d1c0dc48a797ee093c5fc48a1829e0fda3ccc97d06ca1e62447c2d7059d221667c8d068f6f179449f85be8d171a2c28047818f6221b419546b39142229c35947259142229c3c04389914e10841c487248793228445383c88143229c0504689911e1edc442467f914e1a22331c8a10cfd010e44787b70cc6010a2a6c7b7111e153235bc8a10d6d14464508510833f1edc0cf467b8f6e223c33d45d18f6e223c2e8454b8f6e223c2a544258f6e1092455c7b7111e22aa20ec7b7111e1072202c7b70809040e3db81028a67223c2994525911e1edc2924695911e1a52005c88f00162f345f044b9914e12e2280c8a70a01241e4508ce6920b223c5e54901911e2f223d4c8a119d11c6638c87a890cb229c346886491ef09145f141b992de055c0dc80b304310f2e39f82d70795238e6018bcf0b71235648d809112e9234644787b7084a14cc427841c9197092c4c346698cd20fc2454c15f07fd011e03b804711d5229e6e889431ba5228666e87c919bd227e5f885d4849f094c12782cc911f2efc5e086d98db225ca431ccc7069a33222b6cd190ad9212e01e834b0a5d20fe1e68d7c905f0824101876912ed20b64bb88c50c61209633583d89027212c1108620902325dc46281489013204c51688108ffb12a4245466585761dec33247e785ce0ce23e5c2f506710ff63db83fd10491ede57080c315c51b361318cbe8c9f1b3436782ba849310bc124887c87fb0ff4081864f161d1ece253848a8f3f06840d184588bb30fc46008c148adb06bc6b340ed92d6039c07687290ad9169e42c85a680e70e3403983948b4f172440443f18cc60fc21e4c6630a7e2fc41e48c050d56306435885d90a22098c35d8cbf00de33543708ce90b4e1a221ecc66307b11e5e33185d88d53198c35447958cc60f2233dc6630cf5186e2cc861a8f270f444ba40cb8196013c322479192f6101c24645478f3e151a3c0c66317ba14fc5f783c90e96234204bc7c5012d08d63e2890e845f08d411783be8d67329c66087750d5a33a43598cfb0d76342c0378d1d0dc209a43d986888eeb3304439475592fa1f14314474b980a17542f787fc8e7f) (ReplayFast.packedGroup 6 0x340c2f8840d053a36fc65989eb0d620a244cc87cb067d0a266598d950f6217b430087470be225e46b08977055e0c2c1a58307193e229c2458263197e335435b86bb00de1ebc1348d1d1a16266c2ac8ca7129230045f58bd7179e24b433c85a70b921b14376876b029215ac40f881b05121d7446088e5131107161f089c313c60e1418282b3038a0d0a4cac2c90589249e2f88153130a043c20a8407161e0a746df896b15f2037448c857905a607e44a28d03132a34942f68be3181a358408185cb043a002c65989a710aa327c6ca8387170227fc3448bdd17b2254c29f8bef0baa252425c8983194e1ac426d8926934f32cc692897912ee265c3d885ed17c6358408185cb043a002c6ca8387170227fc3448bdd17b2254c29f8bef0baa25244c1841f09b61ac465f8cd50d6e1aec03787af04d23474685899b0ab2329c64f830b0a8626644264995878e270a4c2c2e7130a216430087b1132a124418389991091265602a83e10a3212440d08307062e0d0c07b89c2930b0b9c4c2470d8e1a2874387416f82de36124c2c96b00aa265405e8985060e12424cac96b12320a7419b894300aa26541838490932b266419f80f70f96004c4f34985867e03dc4f347eb8a3616cc4bc47cb858603dc2df82b10bce1e0e0fc807c8d6725ac1848349130919864b5831b092e26122d9c7b1132e26f2298c5210a36161a078cca71aea32fc3568d6112ee02440458cef0d660e24078873e850f1844307876c82a70a1c0a9878112d5054e2a4815306de0bd41be80ff0b66054c2a4879f05ea14c22d9c9790f0615e42d9805307ce19823c1c2f513cd1dc64bb8675118e1902330c57704f61f2a0e2c1c5058909ee16282b3038b0ad41634153850e25ac17381530a921e020a9c287053a21b43d8896b10b225dc2fa87470c9a0abc3ad85e5038a19844bb82af080e27cc19b87831286148c50189b104f6054a330c9790ee211d44cb893f08ae11dc33a82bb0b0a12d43f58661029210344f949278eea15644ca47838f06143428c427b84f625da3c1c6d908c109ee33a827b0c4916ce49f85e50b7e0b0c2e6432b811616ca143c287082a0cac08780c50a920f1c3b08459134d160e4bb878311ca25dc3c189270ad50a1e43680550f620cac2a4858284f709ec143870c8bc31784407458385ce160a0e3c4910c460c1c0e3833c86571ec419547b3812233ba195c2e7065621b420389790c161e0442487290eb6179449f83a900aa16fc23b86d5020e28143be82d106120f542bc80850ba51bf64bb86c5125a19e43b588bb0ad50e1e0cb87b286570b9c02a838706fe0c5c183831b067a0f9c1958a06870f015443683868b07124418d8307062e179414e833d067e0b0c07b880f13ce24fc4a181f9010a25e419b848700ca04041ee83e501de09642c340e584be1d1c07243878eb63494305829d1b7e116c1958849093a30342c18a010e822be43948c9f179e0ff42f88cb30d2a172c6ca8875043a2e045ed89ff0a7e2f5c25c8bf10baa1ac44c18263197e335435b83870b061bfc37e880f05861f9c19f8309140d0e1e5f18beb1a0617b42f28387126a1564653894918022fe42a988990de227d4121438799de155c1c3837d102a250c24d4a07820204340734a0585860cfa501c38706fa13b20a2c7410c9e194a09cc1450272113a500c6d90eb60ea22bbc139028215da1aec4a706b90b8625182e093ff0d3c415890093fb076c003429d8f760a742038979138225da4fdc3e7098927e6237892e91570724455429d8f760a7434e82e706fe0c1c4bb893b13da26641a085e313e90a7614e86110c1e27b44bb49f78bce27d6161880e93c704e40a083428d2f048c34b429d853a278c3dd82e713ea0a7436b83d50ca61d1c1738491060e0c5c18d83410ba603dc04289e693eb25ac42c884907ce0f4c183849093e723a4248429d853a184430789ed12ed27be09c8141067527b636b872b135927ae09c814106810a7627184c909a6138402a82e7122a0a744bb87bb13810a764bc86d707aa194c3a3874112d612044f580f7053a12c4121834108a2022c182830901c527ae4b589190562016c04a8867004604e4121405b92d60254158807d00b6230c228835e93d3143428c49e79136279428c49e393c61eec2038979138225da4f1c9e312d618042a482f50a321b5c3b2477192d618043a387710c9a1da24f2c1a10561278e2a482f5078e278c27285a893c70f1c2a482f50a321e7c2d4476180a61d824f0c1db03c20b324efc74313b71804329420f98021e5a103c20f040e126a4ecc10307fa2c3c0c48af893af098c4d149b792ee231c13f85a08cef080433b89b693ab335435b49d3904a17bc12445d1849217442f78824836725bc12d81b292c7258c2ac49359ac2241468586c300de24d24c6cca70ab332cc2f8898c8837156400188a687f3106c1fc49d192a625924e6c09508a2047a4e3c5e70c8504d609a8b24938b17bc33447218e4216aa2d4c0c10315140e26d8cbe86c721541b141fd83fa16a2279c50309e522860cd88a08edb1dbc3b682ba938703240c549c1923626724cac99b0d6e26524dfccb3195232ec2f88968937b184430787330ede26ee3bc892e9373030c06a49b78d8a1c6437649b59236251a4d8c599123613b24d7c0370af11f3e65f806f19aa1f3c3d749ad9236))) (q (q (ReplayFast.packedGroup 6 0x1754005853f1306107c6928d0319de03fc4bb8cb313d61ac41598511056a0dcc1b8805f00c203ec18e8319063e239c3d5854306fe039419940fb993e098c65f8cd5126a1564653894912a609c40bb851501f608ea199c66f0c6505061f283e112d603fc0a0830506120ccc15982b506e60dc403286b301ce07c42284317800e0df407f8055090a09ec1f28007053a101c07f89e700ca101c4b582e107be279c18b866103f2113a13dc9eb04f60cfa242c96b05c2054c1f08d2507ca2c3c08185cb043a002c06e8af9033e01f45ee853f181a17c42f68d03000e0df467787bf01fe358414e8dbf02820c14184830b0566327c65982b509721ac41b9851106e21aec0fc806500de1acc39b8b810d122f645f885d51306098c65f8cd5120a342c68e8269089e36543d7444f880e121a214c27102ee1454214823b016e1142103c4630cf503ee092823e800f0b9c003408183ba12f203ec9ff109e25fa003c0810a9227c400387470c0205c44cc830706fe194c50e845a800f25ac48c808113e2015403e89eb000e0f9c4cc8339060a0c2418380f706fe0f542e980850122022c15882b3085e06840fb82b702d22652003c977055e02042a489f112d601f400389eb0f62015442480fb089e054c4b580fb136602042a487b100fa127464f88490e520a746df8b0f13e22be406e8007127e25dc2b08cb30206172c0cf85f10bda340c6068d250a8215146b0821d00aa03dc15087e7067e33bc0848309060e0dfc1ea85d3011610bc16c84270e6225fc1c284fd040d113e04a81a103ee113c19f8a050a4e1f943f082b3091a0adc25482c9058a0ffc0af862f0909113e183848c870b091c4fe887c81f702042a4807d0f62212439489f112d6001c49f89eb1232015407d893f06360c241c2833e81f7039c07d80810a921ec403e849d193e2124394829d1b7e054c58789f115f225ac06e8007127e25dc2b089eb1966040c2e5819f0be217b46818c0d1a4a15042a28d61043a015407b82a1067e33bc18486b301ce13f422882d9084e1cc44bf820681f703ec1e98339060e0e163e581a1091903ee07d84510f060ac40d081f711ad081e0f88d73070a25dc2b085ed181a35840fa8be3040d0e1624d851d17c6365439242079b2a1c920f8c51b02da118c227400792f201f44b5808113e201540f8800707ce266419c8305040d001e4bc896b0a921ec44f8805510921ca41c285490f622124394896b136625e402a8109000e03dc2408094800f25e44b5854113e2151402a833f06120c1c1bf83d50ba6022c21784b10ae205b428d844910fa02d4003438587a6081c19c41f1810201f40a989eb196625e44b5891901ba2be42f885490f6217b46818c0d1a4a27c458781030b9608740058055053a36fc1c2833d067e266421982c301ee12743938527193e2e042ab89ff0d122f745ec81f10a7e2fc42ea89490972260c65386b104c615643ba85111b2a24d2103c309060e03dc1bf89b3012a0f5407181a103ee05a44b3407d92d6246404087b113e225dc061807d132e24fc2d987331072000423b89eb0bce1e0c15881a103ee123418b831b01ce235c228407d8102152410388391aea25e4061815312d624642f887b10bda340c6068d250a8227c42a2897700aa2c3c14e89eb070a0cf419f83dd058603dc2938821103a207c40d85a705aa1a6c369807d0f9623942e245a79966183c4b5891901ba2be46b089770206172c10e800b1b7e150c64f8d9510ea2e044ff868917ba2f640f8853f17e217544a484b91306329c35882630ab21dd44cd86b71a161aec49a8d1d00de33bc134809112560f346be86e70b4d15ee2bd896a80fb03dc4b58977055e0b5434d866f0f960ac44a181f9010a01f424d80fb0b320d7c312825f04b60a122e2c8df127a262436d87570c4d15ee6c28d87081615ec35145a78dd60fe434585c71b1a102c39f857b84b226e22b1cd950b8d0a264b5845101ce164401d8633059a022c2bf420792f202042a480c302a625ac48c80dd15f217c43d885ed1a06303469289f1161e040c2e5821d0016015414e8dbf196627ac1448c9f070a0cf419f8999076e0b0c07b85270e4e155c5c089ff0d122f745ec853f17e2175425c89830d62098c2888cbf19aa07c44a48ca70ab2365449a41f192a617e40fa89450a46081c0f8438592f225ac2a089f10a8a0c1418486b301ce146c228816d08c6112a144c30b10aa0edc19e41c58c021ec42e085470a71043e4cb860f0a8616ca079c16d03be072a040c2e70101027e42c897701ea161413986210ed21f740a4408182a62c3c08185cb043a002c1c38b8113fe2f7429f8d9513d632cc1c28af700aa26140878407082a071469287b11a06249c300874712ee25e42b08d73081a358414e8dbf127e158c1a6834b060e229c24581a30a1a15e460681f905122f8c11f809f04ca15ec1858c9f127e040c2e5821d13fe2f742f68d030be2002c1f3842705b210bc26e886701021a240798bd901760f241c18cee8af71f9c161872f0af615322b1c601133205c2132c58b036e099444e428997de1d2c65985f10616327c35586b1181a260c14443778f1e158c2e28376870b054c5878103130a101c4bc810f082a24642bc8055038a249c0fc8945070e2e044ff8be30b9608745ee8bef0e96002c29f8c0d1306107c49f80951a4a) (ReplayFast.packedGroup 6 0x133c0a344038c16121c2b884b5193e1e0457c83fd0b96087400580070c161ec443688490d922e044ff8bdd0a7e303425c80cd1a4a17b468185f10eb6179429d83a91b7e1b145e78cb31b2a2f5c3588bf10baa260c1318cbf19aa1adc201877d0522149c2df85570dfe1bc449a8be317f2252c2ac44039ac215c469285ed1a0612d464f878115f20ff42e5821d0016001c30587b110da21243648b8113fe2f7429f8c0d097217c43ad83a919661ac43628bcf17ae2fc42ea898304c632fc66a86b70d7601bc6ca853b1b7e35d4394889312ee0f5427c88230aae241449a8d0b0ab23474653826912920f346be86e70dd60fe434585c71b1a1cfc44c8c0108062faa27cc5e500aa205c40a82c312861f9c19f84b1085e043406a44878eb6121a201c40317c5022e2b887810c161ec44368849011627a443687b10bca1edc02a8513058628143ef87e10fce182c248831107aa043408080ec811715c43d8886d0c1635d44f4878115f20ff400388490d922e044ff84b50e52224c64f8a011a4a17b468185f10c4614ec0d08dbf19662be41fe85cb043a002c5ee853f0c1635844bb81a301fe185460683d5179e33bc25c8bd70d622fc42ea85111b2a12444c186bb04c601bc65f8cd5120a342c68e8269079a35f4373867f1b1a1cfc04580d5076e13e22b8c549078e1d842b8841508b216a22b8c549078e14643cf85a88a3b0af41a2834289df34742774515882a279a0e9c1970e6a074a280c0510561034e5fb8bf90b5e229c125835501a512f609781a8896b1ec408a44878daa0ea213ec7410cf218d2132c9770cea231c2d0420192d625dc57b8689164a2c8c2d5865d0efe20b449281650a662e5c20b40f592ee0804102820b0cea231c34089b704fa192204fc7bd0f721df407a8a2912ee25ac3a382650b0a027c3ed862088f311d423b881f10360d8415d86db08f21ad2242c557079111963d88979010a30342148cef086a142c2ef83d10bce0e5c4118474848f0194123445f84ee0efa223c2710c0910a645c821d0016040c4ff8bdd0a7e12e46b085ed1a0634945e78bd717e217544c182630d5e144435d806f0f5e09a468e8d0b1966268a1dec6bd12450ca6384847b0e0e0ca21dbc30d0622174a1d8cd870796222411c4337866e21bc3c140cb819611621bec93f0e5d0dd64b587470bea19344bb84470b0a06dc325876906ea05243ed87d709690dd63ee87d909690dce0b482bd05990d5e341835686e3223415d40cf82e6120406781ce865708fc19582cc8667022c05d42f192fa1b5c1784329858616fa193c1df05990c7e40387310b010c66026833c862f156449a430988ca117c4c3430592fa1b4419341db83b6261a164c99b0a010ae66538775198224143568d0b0d6e1b1c44242b78d56259215ac0b10421001e003897d0f6a1b5c49d8617123625da159c5110d7601bc37086eb10e6233214ec003049d09ee4bb848d09520936317871c838f25dc4f9892d0cf2195a0c6c2710911054e04a88aa8273183c0c6411590da182c24e40ff8c161b143ad876a816b068c4f240ab815602d449140fb82f20efa040c7410c4d0196128824d0599017e45e898704de01a2003c2e7000e0df43df80ff02a6015402f87470102278c15982b506e603ec2a489f106e218040328061067a0454183827706fe116a07dc00701fe0df402a808113c60acc15a8373056e0b2407d837d0f7e03fc0a98055080e04e420380ff06de279a09cc37100ca01840e3811481f70b143f3408180be2164300843280bf001c1be80ff00aa04e44f182b3056e0b2413d815300aa04e44f1896b000e1efc1be80ff05660ad41b9829d12ee35842f682b7059202042a4837100ca018408e84510252133c26f805f05a615044f885450be236fc0b682070896365443a8af9161e25ac06e8b810d12040c2e5819f00fa30342f6837d12ee0cf407d830506120c1c2d9823a84f70b143f3423b8ba60dfc1ea420788ba081a040c05513c62c3c08185cb043a002c4b580dd15f2067c03e8bdd0a7e303448c8d0319de03fc6df823b12d60b8402a840708da27cc1ae814106e207e40328061089e190c08e827504de04a4228867b10fa161c040423b92f235cc162856106860c2c1838d95070e327c248848b170212e42bc879f0d1201846928bd90c862fc42ea827113a1020622e80808283101c4b589190f3e0ef41d8845903ee05a41ff815f051104e60a98b0f0206172c4b580dd15f2067c03e8c0d0bda001c1be87bf01fe0a746df83e1062e150426784df0272365411d806500c225dc4bc85611ae60f8469283e512d617c46818cef1ac22c3c08185cb043a015465989eb04f60c14184830b0d66039c64f845101fa1c94126814117c508ee1be80ff06e20dd415c89eb056505060b5823a8273001c18b84df099e15044f8815307ba0f941f083e7181a17c41be87bf00aa0a746df81411b2a21d418c8855193e1efc1be896b123204e4030806505a62be458780dd17021a2469281030b96067c03e8c0d0bda340c6778d6112ee087465989eb067e03ec16183290a4e16cc4108d750af61c942148be286332c3c08185cb12d6037457c819f00fa2e0434484df099e0f842f885ed06fa1efc02a83b70866030c30780fa827303fc1b882b106ea05cc15c8139056503ee58781030b9608745ee8bd917e2)) (q (ReplayFast.packedGroup 6 0x1b2c24d432586860fec19283dd0952125c2c88169021a18cc15c844d096233bc1d780910afd0aa639982930a4e0504144c9490bf21b14201414190aa327c2f68140840f04fc2a0854501ca21540038729112620d430786110c02030c4bc840700aa25dc103869b0efa0dfc3bc866505860cfc3f383470622039c093812301fa14c432882a8840f04fc2a0854500122c3c08185cb043a002c06e860115f2067c03e8bdd0a7e30340728855193e12e42f880070d922e043448bd917e217544c182630d5e1ca444988350c1e25dc30889ed1b7e25e40458d25080e35d402a85ed1a063584103813f0012039442a8c9f181a2c3c08185cb043a03743008af9033e01f45ee80070d922e043448bd917e217544c18263001614fc25c88310c1e25dc30889ed1b7e25e40458d250186101c3d889190bda340c33786d3080625246ca814105aa149c161867109a2133c4a181a9102a1ffc15842078e661de43328cb3058632fc23d833f19aa254c1a386b712921aec653806f0ab2266c6858d1d04d20f346be86e702d236344328d950b8d05a630083cb03fe15ea0a0c55708ad04fe00480e510aa327c6068b0f0206172c10e80dd0c022be40cf807d17ba001c3648b810d122f645f885d51306098c005853f09721ca444988310c1e25dc30889ed12f2022c69284071aea24642f68d031ac227cc4f481410762365428c81a1027e25242fc86c5080505064bc840713d225dc4f982e101ca2154003872911261b2441888350c1e18444f68601123201540b48601018625e43d889770cde1b4c0a085a10a3e149c0bc82c30892119c234828882d31ccc00087790d96199422782c3067e1f9c1a48347068a0f944c388bd04b209bc1c289b9059904fe6df86a9057206a4677811d8d961852072c0090c1e184430080c312f2101c48c805512ee27b407283e7107226643f38349068e0d2c1a282bf0d9613042a285410cf61fac10382cd08a2047404c80b50f220c341dc40e58012183c4bb861113da36fc4bc86010116349458781030b96087400580dd15f2067c03e8bdd0a7e101c60687b1123217b46818007109a039434d890d0efa0dfc6ca8b970a862e0400082950ef20a4425488d1193e1b2c2938bd90972208c1408bf10baa14944c1898b129211e467787ed059222a42b540e581ca15042a280090c1e25dc30889ed1b7e25e4300808b1a4a2c3c08185cb043a002c06e8af9033e01f45ee853f080e30343d889190bda340c2f880070712208c140813f05aa19bc36982c919de365443a8b810d122f645f885d51306107c201894908f2136c64f89390d5e239c319851119661d0465f8b9719aa09244df8934827f17b400487b10c1e25dc30889ed1b7e03942a285410712208c4bc86010116349458781030b96087400580dd15f2067c03e8bdd0a7e030c2038c0d1232340c2f880070a861ccc64f8cb31b2a21d400084b90d622e04365868917b22fc42ea898304c632fc66a86b709f225e420388751232142c04883d1072e0b2426781a102e60ffc0b4813f0f22057c254828889f333bc49a8559194e25244a985f906521d04362862687730c44073420792f2081c1dc44c185c2113c33d8521096b09d41f9447984c6115e2f886af194e1dd435b855912690b26285809105910e264bb89790c02022c6928b0f0206172c10e800b01ba2be40cf807d17ba14fc30786110186101c6ba8c0d123201546818d610a4e0b0c148847b067e0aec0838be306920d1c1a280d305aa19bc5f7810d180a12c44c1842f08a2107c16b89b91b2a21d42bd825f1702189c344827712a601a44a4809909b60ac42078cef0572327c49c88e70c650396004860f12ee18444f68dbf12f218040458d25161e040c2e5821d0016037457c819f00fa2f7429f80c3080e30343d889190bda340c2f8800713e627a41ae8b810d122f645f885d51306107c23c882307120b5433786d31b2a1244201894909b634944bc8cb3066e327c49c832306260c8431988dd01ca0afc22b438992f2101c4f48dbf0c1e17b468185430e66327c6598d950a32000413186b103421b2c30a8cef0712329c4a489530bf20ca43a086c50c4d11e64bc840706ba27a44f982e10c1e184430080c300aa149c161829105760cfc3f3866f06920d1c1a283e5021a12c4144830d09210ec6300873f0762097c4dc4457810a0ac2201c979080e254c2fc83290e82189a19bc5f10d62329c078838919de142c164c3d1086a0e5a0a0c81d1042183c4bb861113da1804061897905aa19bc36985a10a3e0a140bc867d04be1d0422b89b900061a8c224844b05860af415f82cd0d960ac404283370982230a086c9430a3620542f3805e8117101c02a8549078e0f842d489f313d20d7428e81408013022c00482d30af22462004c5710f62022c2038979081a001c305886d10921b2400480cc81d320ac299400990ae21b43d889770eb6265c2f2893f0f6e144c23b87df0fc21df40a488c1115a002423c408b8c16121c2b887b1080612d43c080070c1621b4424808b0e52224c074410192921b8465386eb0ab20b22076c7f70fe60522074c5410a8a1ca43058a0110da1ec4003875b0bca24fc3db80550752144c23b82c3140a1b143ef87e10efa1f9c1a283d50226043408080d501da03a41218311010a0e1424684fd00ca02d42af82c10162) (ReplayFast.packedGroup 6 0x34c4cb80090b66183c65985f1021e327c6068b0f0206172c10e800b01ba180457c819f00fa2f7429f84b90d621ec449f873308ee179c48c80010d96184412e88231b2a21046928779138236fc2b085ed1a063584003838717021a245ec8bf10baa260c1318cbf19aa1adc0728407082a15e46b982c908ca33bc078414186920d1c030805f09fa051a078c5ef079103966ca81c713ce17e42ef894919de0502069c0e512f2101c6ba8009161e040c2e5821d0016303448c80550bda340c2f880d307ce26643f38cb306920d1c1a58345057e229c36582890a9215142a08d2500c203c4286890d06fe36545c0831313fe327c5ee853f09721ac40a983a90dae1b146df8bcf17ae2fc42ea898304c632fc66a86b702de1564653894918022fac0c68be282df358435d806f1aea25e44cd89351a1633bc68e871704d209641e6840b124103c62a48d250a8a246436583e7080e2c3c08185cb043a002c60687b101ba17b46b0897707aa016c36b86d50da61b1450e8dbf179e116c5ed87470e921cf429f8af91116067c03e8bd717e217544c1841f0e2e33bc6ca887517021a242fc894909b60ae464f8855048d034e07289791232015400380f10a920334103829501a6143434e877d020e0b4c09c83a904ee1d140e482b1057e06a4012824281a7039407885491b2a00243d8849d193e2c3c08185cb043a002c00388490d922e044ff8bdd0a7e03740b88af90d122f645f885d50d5617c4606898304c61abc69289190bda340c06985270aae14440b786d70d8a36fc2fc8cb3027d05be07280090f6203c42a48849000e340c2f68919093a05c406e8b0f0d922e0457c8689020627fc64f8c0d0b9608745ee8bd917e217544c18263001614fc35585f10d5e365406985270aae215c6928d7512f201546b089770ca61004201873d04ee1d744a4848106c205bc15c8dbf127613842df81a90bce02543c182b082a709dc3a28152848f150c4224061868a0d2c123405b87aa1b2c32984010e8e1d0413b864309020ac404a808500c20d7c279805a8513246415f840700aa27a41ea8289080e27a41ea8919057e1b2c1a583470692015436b8a1d0982116c05e80950e8e02d41b9869f09250a2632984010e8e09dc24082b1010a0edc0ce413f929232fc6538cd5062d034e64f85491a4a15042a28979080e303402a85f11ac20b0c23d833f19662f8c4a9834501a632fc4a48cd5194e1adc2ac86bb133601bc6858d1d04d20f3409f83d50a923494606865308021d0413b8bcf090216e4412898f19f2341c68c81af014236fc27184e1099206a402d420780121ec407280f10a92127464f8b0f0206172c10e800b000e21243648b8113fe2f7429f80dd02e22be43448bd917e2175435585f1181a260c13186af019a34942a0854512f2101c48c80550bda340c4bb820706fe36545cb84a905121f7c3f08557050215ac05385110a4a19e46df898b049225246548775062d0a264bc840706fe1a743d8852705860a4419f877d020e0d1c2f185b50e9a20541db87f10fea250c12c814906121132103c7b1093a327c08185cb043a002c5ee853f17b22fc42ea86ab0be230344c182630d5e05c442488571a4a25e420385ed1a06081c3f08557014e14446df8cb3197e335414486c50bf205a2144cd75181a17b46818d6112ee194c200873d0eba0ca41b08be31b2a05bc39242078f62327c4bc8407181a01542f68d030be2358429382c31b2a11ec19f8cb317c6254c1a280d3197e252466a8ca70d6e156435d899b00de342c68e8269079a04fc1ea85ed12ee194c20089ad0e8209dc6df8481126a33bc285840f086a1b2c02d41699b2a25240a0c98d126904fe36b86c51b7e2f3c05085b90cd503c60728979080e002458781030b9608740058c0d0f62037448c85ed1a0625dc00389e906ba0f545c089ff17ba14fc086885510b2327c57c808b09721a246928bd917e217544c182631b2a14640a08979080e12446ca8c0d00aa0b0c23d833f1966254c1db8949010a03c409f89e68283149c411855705020a246b085f10d5e144435d806f0342327c6ba8ca70eea24146858d1d04d20f346be86e702821b5c6df8cb3066d0506606802f172e15641248cf7131e341c3438d1906f606bc0f9413f897a36fa086c7b1123221241e385a90f3e0fbc22c40e592f2002458781030b9608740058c0d0f6203746818977000e1804308860f15f2067c03e8bdd0a7e022c69289ed01ca36fc42a88310d92327c5c084b90d122f645f885d51306098c1038d95021a1df45cb82930a4e0a040a085250f51043600486110c1e25dc1038d9501ca215464f8c0d161e040c2e5821d01ba180457c819f00fa2f7400386c917021a245ec8bf10baa260c131800b0a7e12e441889ed1b7e25e40458d250f62340c15480090c22183c4bb8d95027e15042a280e510aa327c6068b0f0206172c10e80dd0c022be40cf807d17ba001c3648b810d122f645f885d51306098c005853f09721ca441889ed1b7e25e40458d250f6217b468182d50cde1b4c20189490282149c1618c9f181a2c3c08185cb043a03743008af9033e01f45ee8b810d122f645f885d51306098c005853f0972224c6df897712f2022c69280c3080e35d448c80551a0635841928dbf0186340c6b0897706920d1c0b4810d057233bc285840f086a))))) (q (q (q (ReplayFast.packedGroup 6 0x8740058c0d00aa17b42f885e70c8609dc138826f1b2a21d41d48be310fa2e04362869909fa27fc5e784b9093e126c5ee8bd70d620de45f785d517d633bc4c18c010a22098c09f408b9012208c14084b90d62098c65f8cd50d6e022c28587e90fda0b2418181a104f5022e67789350ab2329c4a485f90a662e5c20b405b8752016c2868152810b25dc00480d300be01944cc834b068a229c02a83e70fce0b0c65987b1138236fc49f8561161e040c2e5821d0016303406e85ed1a0617c46b08007011635cc04285491a4a211442a88590d92327c57c8b810d1227fc5ec8bdd17e2175429f89830d56098c3588cbf19aa1adc35d806f0dc2033464f8c0d04ee09c41d48be312a61b144a48bcf194e16e42ac88251336263c6858cf909dd033632185e71012155c4828d0b1a3a09a41e68d7d1b1a21946ca85c6810b25dc069805f00ca01541f387e7058624fc3d880cd108a02142f186d50e9a1f8c4044085800e1ec44bb80d300be01941f3899900aa1f9c161808b019a2114364872910b234941be834d0692265c48c80e5081a104c20a857913761b2c04a80850efa0aec1ea80d507b60d7c217820d05b21534119889d0e82230c25f84b509e503960048b0f0206172c10e80070d922e044ff8bdd01ba216457c868917b2215464f8d7312ee034c02f806513320d2c1a288a700aa0f9c3f382c319661ec44e08dbf127e15840058c0d0bda340c2f88d6101ca27a41ea82e100aa179c321827704de09d41d4887d00c21b6436284fd042e13b4042812113cd039640485571b2a0f22066c919078e16a4078836d06de10544f3408b92ee0024069805f00ca01541f387e7058632cc4cc87b1138236fc49f8b0f0206172c10e800b181a03742f68d030be2001c14485491a4a211442a88590d92327c57c8b810d1227fc5ec8bdd021e2fc42ea853f0f2e25243558263194e1ac43ba85590d6e022c2f388090aae365449a408b92ee002402f83e701a6019402a87e713320a242a48d250bda340c3d8884510aa327c58781030b96087400386c9170227fc5ee80dd10b22be43448bd917e21754087879704c630344a48ca70eea156465985f1001614fc35586b10d6e15042a2806112320afc365843f0872101c4e08dbf0c8609bc43e84fd093e126c1bc8cef1b2a24d2032c8390b65017e0698009161e040c2e5821d001630343d880dd00aa17c4003805f00ca152469280cd093a21240b88c9f0d922be45c0868913fe2f645ee8bf10baa14fc4c186ab04c61abc4bb8997028236543d889c11b7e24fc2b08c0d0bda340c6b08cb3197e335435b86bb00de022c0a08c0d021e258c4bb87b1138236fc2f68d0301ca36542ab893481cb25dc4cb8d950f6227046df893f181a17b4681852704ba22bc45a80ed19de24d40868558811735cc37086eb07f21a2c2e38d8d1afa0f341348d1d1a1624144cd85570ab2043412e406580ca35cc02f800912ee1ec406989c11b7e24fc4cb8561161e040c2e5821d0016303406e89190bda340c2f88d61000e32cc0458413082a15e436582d301ea150c64f8d95070e2e044ff8bdd01e23494424817108ca2be42f786c50aca1a2412e8bd90909022e032805f001225dc3d880d3138236fc4cb8c0d12322c3c2f8800706ba2e040a382c30e2a149c411808b0a86327c6ca862303420b2467780e5109210a43ef81c6828f002458781030b960874005835d170227fc5ee853f00be27a41ea8cb300ca0b844bb87b101a627046df8c0d01ba01542f68d030be235842e687e7067e349424e817107ca327c57c806109721a243588bd917e217544c18263197e335435b86bb00de051c36c86c50e2e33bc6ca8428828f25dc3d889c11b7e30342f68d030ca61d042fc8949194e15644cd8d0b1a3a09a46ca87ae82831ec42f186d5053d043e5ec85f911b21b14138802f0911043665389490bf21b142b240f1878e03c207ac0cd110603c622c85a881cb0f1c3cf85a88117033444185a90f3e1462032c00912ee017c0868855193e303458781030b960874005840706ba2e044ff8bdd0a7e12e42f880dd10b22be43448bd917e217544c182630d5e022c69287b101a627046df893f123217b46818cb3197e335435b806505860afc44a85bf0d961f7c2f380e480cb00244bb805f021a215464f8c0d161e040c2e5821d0016101c1ae8b8113fe2f7429f84b90be2037442c8af90d122f645f885d51306098c3578cb3197e335435b808b1a4a11b41ea82e10f62034c4e08dbf00aa17b4681833f0fce0f9403080650db21b1438b85f919de05a2032c46d07aa25dc3d889c11b7e30342f68d030ca61d042fc8949194e15646ca819d126a1ecc1db405f801225dc3d880d3138236fc49f89970ac22c3c08185cb043a002c60680dd123217b468185f11ac2001c06186010c22183c08785b30e662be43b78c9f108209743bc8477033e32cc6928d951046179c03e8bdd0a7e12e435880f10a8a27c42a0887517021a245ec8bf10baa260c1318cbf19aa1adc35d806f02de208c49f87b100aa06a415e8439087e05041fd833d0952125c1ee80f500be109c27e800300ca051a0d4c055067e0d241a3834500c2017c0f8824308a20cca0b7cd730dc21bac1fc868b0b8e36346be83cd04d234746858905133633bc2ac87ed0592329c0d0894904f619e42fc40f192ee) (q (ReplayFast.packedGroup 6 0x156a174c83d05d10c9636b8972862f02441e8838c862b097c10b43098112023c018845285c327c414f8970859327ac498814d027a0d02163c091123e074a15cc25b0b190ace4b88735059a05b449142a98e520e42151c763059901c6038807883e706bc0f941d38c1214020b5c16b03a50a7e1738874852b25e440482c3076a111203fc09900fd0a4e48e8280851315d434742818f8a23f20b4c971032e05a20f9cd7d03e509ee4b88055088d09961518654848f277419d421f92ea087c1c7407992ea01e410f824680fb172c4b88b97173e01f212ecbd717e21d2a123c07900e20e3a11dc1df12e1081e09f897083030ff42e58b9f12fe2f642928181028d08061e285a883db1b3c2ad41eb8a9627120e3cb0f01ba10920e2c00d086a022432341a997522eac4b88833064d0676052818b815a248a0b8c97d126e1d520b7c1e70b2905a60eb804d0a69054e4b5809104b6184a0a4caf912d62c3c06e8248828f0ff42e58b9f12fe105c29985f9179e152c1f888f70cd1050636c83a8800f0b9c00340e58c16039209fc2e7000d04ee15e844c80d31144166809900d1048609082b082730e7c1cb41218d960254433410f867a04ec19c410d8e8e276a080c6010ec903ee13b80fa81eb265c4bc40e9817e1912072c75b0e75001e4bb800712fa246c3da82f081ab05542c340d38efa0d6a065c7bb1381022e28886ba810b1d9422f83a880cb1b5c2de40078bda340c0038af707fa172c10e800b12d61d1c2f88d6112ee32cc03285490a8a27c42a08d250f02303442c86010f622c3c42488450b820154219899910d621a43f38349068e365443a82c311962e044ff8bdd0a7e021413b8a1d0eae1d943298539091a0efc262869d052a1e74254817909ba27b464f83ed0d1236fc25c888b17b21ac45f885d51306098c65f8cd50d6e1aec037808b127e110c1bb865e811730344bc8d75021e0402042caf707fa172c10e800b12d618043d885c10e8e21d45c089ff17ba14fc6ca8859181a32cc2f68d031ac225dc22d83a9130214341bf877d0dae151c5e78b9709520a546df8c9f17ae105c1f684b917e21754358898304c632fc66a86b70d7601bc06985f91292329c2ac899b1a16347413483cd014206bc68c8d0719f2263c41285b917c609c437f86fb0912197c1bb897880cb001c4b5874712ee1804032840d080e25e449f8859010a09dc50e875d0eca22ec02a843307da1f9c1df83770586022a042c97700ca10340038407082610544bc87b1136a36fc4b585c110b2265c2b08d730c0232cc2f68d0315ee0ff42e5821d00161d1c2f88d61019621b404240cb961e0154219833d0fce0d34161837d01aa25ac3a380c908b61434245830d0622032c0c540d59a4a05c448b886b1b2a0e1c64f8b8113fe2f7429f845b0a1a1df445d877907da099437e8377040215340a48bd90bf2162c5f885d50f2e188435582630ff61ac465f8cef0565034e3448533026a0b7c0b2408b82f2197a042c93f12ee265c4b587470bca0dd42e084770efa116a032c00712d618043a389e900ca287432940658e8e27a422d405f9ae610fc6ba405b892e0d241fd40098a820b82003c0d30f6225dc4cb805f13320194042808b13e2001c64f85430f3a151c1898315061e07142f185b50475001e02d8d7300be0024042883b1a4a25dc069806500aa0f9c3f382c30f6227046df893f0ac22c3c08185cb043a002c60680dd0bda340c6b080070272178c2e086d5179e202457c874d17b6067c3f7853f00fa2e5c67784b917ae23445f885d50bf2260c4a482631b2a0ae2003c08b0a8227c42a2805b1ae6017c0048085107634944bb80d300ca01541f387e7058632cc4cc886910d61ec44e08dbf127e15845878103123217b468185f11ac2001c6ca8875170227fc06a85e71012208c1408cb3181a172c10e800b17ba14fc25c86b112322e5c20b853317b22fc42ea898304c632fc66a86b70d7601bc37086eb07f21a2c2e38d8d1afa0f341348d1d1a1624144cd8cef0ab20b246538447129903565878103170227fc0308d73068a0d2c1a489770f6227046df85610b96087460680550bda340c2f88d610c8609dc138826f07522f8c43e86d90d8a1c9416f84fd060633bc2af85df0e2e0f54286869d0efa1dbc0008779058a0ac42c182c700f6052c1de81ed03d6073a045c08500be26644bb80d3132e24640458c9f0a860c4c16985790921022e069893f0012015402f83e70fce0b0c04588090502208c02d8d73010a20ec692899906960d144538cb312ee1ec44e08dbf0ac22c3c08185cb043a002c60689190bda340c2f88d61000e36541c38b8113fe2f7406682c919de0f240748bd8819b004c00b851481170b8402d805f0012021441d897701a601944cc83e70f6227046df8c0d1232015458785f10bce190c13b82751b2a0e1c1d4806117021b64362842919de1c5c2ef83d50af227a202dc08512ee0024069805f00ca26641a2834900aa0f9c3f3891905120afc2a2805b0a8e327c0048c0d161e040c2e5821d00aa246402f83e713320d241a2897701a601943f382bf0512151402d86c5179e2f6c203808510ea2e044ff8bd717e217544c1800b0a7e36542a080610d9610fc21c883b1a4a0b0c65987b1138236fc49f85ed1a0617c4003808b00c20d2c1a288a7196636fc58781030b96) (ReplayFast.packedGroup 6 0x230c2e9803b029a0b320aac72b12ed054609f839081ab01dc03c88ff05c225bc27084c909c625cc04680d502a20b844b7813f12e5054610f89770e561a742b281ac81ab01dc04683d112320b844b78973027e0b4c03c88fb09c2132426989f100e6087c15083a712ee0ac42f18877052901de170896f122a01e447f87c509c213244b9854913e225ac103810d0202036c0aa896b0a920b844b7807911fe081c47d87c509c2132406a8031011e01dc10f40d580f225ac2a4872902a225dc43b897905420a9c06d84c909c20b844b787c511fe081c06a897302020ea448a88fb08a60ac43c8804f09520c1c0c681c901f605ec03b808f072105ee4b7820712e6114c3a382cd00060cbc2f1899901261864387821f050614dc19a4155897614f41f382fb07a6015419c837f060e0c5a0a8c0db09921384170896f00f223fc103838d01261d3206dc2e112de01e447f8973021a1a74395897681ab25cc47f810d0d3a0b4c395897681a30bf4181827f064a093a05cc09301221252042c5f3023d01e603c815f0f8a0b844b784c909a6138c4b985410a8a27c44bb867902b60b9c0aa8601017225cc2a4815503062c3c08184e309920b844b7807902be25dc33c815b0f8a2e042a0854513e203440498091011e1b5c2f888b9043a19e45e78bdb13fe0974005853f181a260c20f8cb30d6225cc24a8c9f04c632fc66a86b700c218041738d25040e04342828cf112e22e5c28686a50d4209dc6ca890507a6015419f841702a21234239845517560f74042853310a621846b0849701b60a2c68188cb0bf208f44c3893b1a1625245f18187030a1b1c653875d0b720a6c6898d8500de156441284431a3a33dc4c78d7504d2341c34386e1079a34641bd81f281a31514170896f00f213240af89770cf21504030897302aa0b9c27184e113e2034406a86d712e50356103810d043e25c4286818707a6035424640b9842a157c10c808f006202e436b89728173043428289710a1a09dc02a8085091a02e40e484c504ce090c1f383dd04da0b0c2c3817d12760a940bd8819086e12620aac07902be24ec0aa418385c225bc4b9860b0a75056e12f8693042501e649d8078814b25ac15082a7012a0b34228878c80f301e4052815589c625ac26489730f8a25dc0ad83d109c202440aa859b0c3e029a0adc6d107310556018896b01220b9c1e884c912ee1f1427084e312e615042a286d7121e246c48e838d0abe0a84030897107a624641f382b1068227dc2ef407992e61b5c03c4097885e0f4a03cc2e112de02943e284e10992138c10380790a920b844b789730e8e141413b810d0a1a27c410380a50f8a138426484e30a8215140a8872912ee060c0ad85490f8a0b8426484e113e225dc184815511e6025a0aac90f122225cc4b787470a0a09dc086850d02a221844298971040e18040dd875d1312237c02a8473039213142a8842f07ce18dc0aa8591070212b20adc21f071a085406882af05ce25cc086815b11e615ac254837e82b7061c4b987470a0a09dc086850d02a2218442989710c02243c48881bb0eba262416e8987073a056c4cc833480f325dc0478079042a247449d890e854b1f142a4897305c225bc3a3850504ee0434286815106122184429860112e206344b981bb0eba0a6e4bc84ff04ee072407d842f140a197a0c1c91d1276243a0a8c9710c0212ec42283e705f6060a057c2710d2d029614d82e112de1324271897302a2029405780ad12ee1b5c04b891d12e201540ce81cb016a143413b8089062a189a0d6c1ad04be181a0a8c2a502a225ac04882e905360b844b784e1099225cc4f886d705ce0f441c6814308a20ca44b58451012209dc4b8805512320fd409080950f1a0b32194c3a9018603ac2bf831b06fe189a192c0030a6d0a960a8896b01220ba427084c9043d05460a882e112de25cc3a385490c020ba43e284e109920cdc0a882e90f8a0b8427084c90a9227c44b789730e8e180436b835b012e0ea44b8850d054a09dc02a83bf08e605541f383250bb60ca4047821e866f1b5c1ad893b075225c4286833504ee01541df83e7064a176c194808f043d0c963948391011e0b9c192415592e625bc30086d707521d743a3835b0a1a06ec49d88490faa123c394886110a612a410f854f1312154431b897701260abc2c5832f0c8214e4469829104d50546170896f12e61d1c2a486010f8a15144f886d706b624ec1d489710a1a09dc0a68077059a0b9c0a883e702aa16c4247833504cb0e942c3407792e61d1c300807700d60e9c132833592e618043ea881510320a442f18538829b01540a6813d05ce0cfa199c0a5015a072a194c9fb09750c9e4368476864b0294217833c85d30b844b78973000e25c2103c20712e50a6e170896f053625cc09f897085370a8417488f9002e000400a82e112de13844b989f10c1220f44bc832513e2005400b860909c20a6c16082e911f223cc00087c505c225bc264897304ee0c9c286877d06fe0c5c2f1880e864f0c9c4b9810d07a225aa193c973021a25ac048838c864b0ea430787330efa1a1218bc97107ce266419a84c5061a01ca174c2e112de1384264897305420ba43a3831712d50ba617082a10f8a1384264854913e20c5c4b782a1000225cc4b58601064a243c2828539064e0e34394884505f60ba2193c0930e0a))) (q (q (ReplayFast.packedGroup 6 0x1cc419743998b9218aa14dc29b12f50e5e2cc88d507190a6e173829a872b10340bc843d0cbd0e3e15f868e86df0dbc4b7414f82be053c319438992e201544b88173077d0e1e4b7858f0c6d0e163e385e0870725f4291828a8703217c3e285da83b3076435c896e817725d4303808f00e202ea196c34506590df64ba80910a1605ba1bdc631142219020d3c847145a2112076c0ed034d0de64b7877d11ce19e43a8437789ba201c4a881a883c307844c343758b761882098c97103ae04c21b9c6d7110d0dbe2c7863286db0b9c4b8829513d225ba1b1c3af08ba118c45e4361848e1f4428c4101820225ca1aec4a705ce212a0dac96f094e07540da432d854e0cb21adca150c6d013e4b881a3009e06321a6c9730c160ea21a1c02100460b9c21782bd06810cee6b984431ae909360bd824c866f25ec3048518866b07d42af43278bca24fc19340818d8a0202197c807111e06a2194c60d000606e217fc97d0e56247414140998e3e127a041c0830132191a019c2ff00650c9620a8458863f001c14a896e862f0f0c250418599ee3434363806f0dc2061433f431592d233dc0d64313835e0c464cf8d1a861b152417a8200861325f44d484f085fb25bc3be863285ef25ec17c889a85e325ec14d82d9800e25ba100c36504010666329865512e209dc02a83bf0a1a06644b740c5880e25dc4bc80c505b225ca062c2f5082a104c06284e500620f1c1e083e085d30fac5d4821d11722e0c5c089cb17550b864bc89410a51063e3a1818e83d707ac0a340f185ca03c216cc7bb06c5060620e818080f3107403c40cf819e25c216bc9e712f5082e1058676836306c44fc42b78dae26b20c6c18d12e107160fc81c482a321e40a8415b8e82056a066c0cd12f5016e173805a854b111c4b842a3890e25ca086c10d12e50a7e4ef897285370e1c4bd429585ce0d72145c97d0a0e13aa141c97d0c5a28bc2ff40f581ea25ca0f9c36b03e501fe05e807e84db0a7c4bd426786b625ca132c2f70ea5014617c8050837306e46894251803a00640d440638046007c0d4405d80ba018c4af424792f614644e48490847b1b642cc88f909d905be0b7897484770e74132421385b21832103c7690c8107460cb82fb0a3105164b9877d028907064be86cb0f3106fe157838c837334540708422836f065c4b7418f8e8e06e415141758da22474316416f85420e320b0c2f50b9904c60268472823f163c08f412d92ea143c1d188ce823f075c0b7402b83a200ac1df40f588b6286420040ed82f20efa064c0c30c02159a051c055048e1a3a039c07311d60e5204fcb0f12f60e1c4b78207013e188c3988833100e2ea45d581e3014610344be89730f8a2242051c9770796122c1898c9f1ac225ec251830d060e188c26e80e1172e040c2e5821d00160e1c4b78b8113fe2f7429f8d9503fa101c6b98d03014609c413a8be312e630345f7874b02c2084c21a836509ca24646928dbf15ee23444a982b7000e33c2051c97705ae0b3c2038979118a101c4bc840d0f1224fc32f817900aa0efa04fc207175225ec1c3896f175608ec0d181c1037e25cc11e840d04da25e404f80990af225f436b8170813f25ec1c3896f17522eac11d8207038206fc0d181a1047a09b4286809f12f60e1c4b78ba9175608ec10381c1037e068411e840d12e60084133896b07a21144051811f012a104c09889770dae24ec284817d00e5027e4bd897d0af2020c4bb896f0e62201c16b82cf082610d42068c0d12e6142c09084f503f207144b58943018603243a380f505162c3c08185cb043a25bc5c089ff17ba2e5c26e8af711a22f645f885d512fa250c285808312ee25ec398880705ae0b3c4bc882f1b7e35cc5d48bab03c6365404f89790f0e197c3808007043e0e9c404409f813e238c3818194813f25bc4b587470a16020c1698ba9175608ec15d8585013e011c09681b7043d027e692896f12d61d1c4a1850b0106358439882d70a2e201c1678ba902ea2c3c08185cb043a002c5c089ff17ba14fc08b85eb02b2063c04f825102fe02ea04fc987079e0a54157830b1022327c04f80e1070633c4141409f843e027c07687fb10250a564b78739013e0c7a145c46112f21e240ca86f910120e9c40e821e8507340c15b426d8342008420480b50132099c4e6896a84cf25cc28686010e8e0d6a11ec97b17520e1c1038bab04761244188830d12de25cc2868021047a25bc4b987470c0214341ad423d92d6114404680e301d6097c061835a843325f43e282f114662242109c50b011e0e5a103cba9175608ec21741fd92f6068420a862283e7021c0fe40a392f60a84183848b0922028c0e081bf016a025404c811e8377023c4af41ad9a1a1b1c03786e10dd60fe434585c7030b36346be83cd04d2060e32c8d1e82fb1664285862c82f723a44bb40f5880e03d44bb41558666084405980a9039505463bb892e829b17443908824827711441d7813a827f21dc4bb4031806225c206dc2bf067103562f68cf080f306044a4403185c225bc4b98031027e25d203bc899035100c64b9807900621844307872b12ed00c6170896f09c213244b9807707a202440a880d5006201dc1e8891905c225bc27084c912e6036c16982b1054204fc1c640db80f2036c0aa80d500ee0f4403c88ff05c225bc26484e312e61a742b2865304be) (ReplayFast.packedGroup 6 0x22d445b88b310ee041c2238877077625f428584bf116e12f445989730e1a21e443d873312f609dc4b880550902036c168869d086a0b5413383d503de110421f8693042e230c4b581cb0682094c16484b6820f25cc3868809055625f4285870b020e0b4434e815900aa25c20acc159057a10fc27a81eb0a82151422d83d5101e1d2439e8693042e0f9c235824b04aa093c19e82dd06aa261a0acc97d06720f9c40781eb0a42146c4be850b12e60ce419f83e702b2203c3e483090a82116c1ea8693042e092c4c3835106b2093a260c00712e112fe173897a877722dc25e88b310b625cc362897100aa12fc2b280db92f622d4459887b0ede1dec169880f07ce036c19c80b508860eea25fc2e712f512f64b9897b10ee25f44b883bd009e09ec0db8975097710d4259427d84fa25ba25ac6090b260ac2259c52303ea119a258c77d03dd12b61e681af014112865f1895a89372fac10742ff8da200c417f4103820624045cb89a4892b2e044d24479876e257423c8b80851b1a5414640ed90f603b209dc13b12f1067e140819e8927335c482448f99ae266a23eccd70d6d0fae26d83ea88df136c660444f84c60faa20ecc030f2d102e601894887fb2fbc60342e985d22f6a1fbc2e917b9002e174800a843b08745ed43f5843a2f721f9c21d00150fb634485a487971a242dc43b78d122f621a7c3fd069d0ed61fe85ca8207040c1a743ad876a0aea126c24d12ed0e5e0d2862683d7102c4be4081810225ca0c0c18103d507160e28972829706840a54393872625c21c2c17312e10d7e1e5897282e305c44be417582ea25f21adc91b072d0c0e49483ac85ab0fd44be42a990da0e1214ec31d071908a63bd811482a31e743e18150838b17f42cf407d981a2e5c1748be3038a27643ca807d04510a5e3e688f4851b14fc20e8794845308a44c142818206172a13ccc0d09720a0400582790a7e2f6c5e7828d052e25cc3ad86c506990a5e4ec85a2851b2c3c081807c850f2c3c081807c85032e5c174427f97c617bc1d8427980162f7429f422997ba2fbc3a541d185d22f3c0058bdb0a7d07165f1800b0d3214fc2f78bcf17b5070e1ad896e836f001c0db41878a96274a0b7c85f0c02069a02dc66712dd004e00981c4801b0034300896a801b25ec17386d712ee16f44ba828111aa16644bd800d12e2246402d82d5056210d40b7405b92ee1b5c149897b12e208a448c80550b7a25d41e8800904f200c41b6828111aa16643e286010c1e21dc006893701861ccc0e180010f16074415787d3112e02d4158838b00b6135c068818704be189c3a280fb0cbd061e1db835f030e22f20e8c87709d207443e9892e845325ec018897704f21f141148997048e25ba13cc97b001a15e448c897084531ccc3c582868387184439983ed05f6113c39941b188a202120b0c2d912e903661be82b080cb02442858064810b04641f3808481a309d41f283f280cb07dc48f400d801a25d40328976801b0b4c009800d126e030c21a80d105f608a423787c5107207cc36b89470b3207441d985e70b3a11d414b87330fda1a0c0e1847d0e1e0b243968279051a09fc06c830281a30b4c308846f0f8a251c2cc80d10e6606c43fc800d002610d4157808707a20e3206cc29d059d034606883e705a6184423787c50c1607cc4a385990dae25ec0068013086a005449b80c30d06070c3c186cb0bce11f4387897104ee1cb402a8119051a23c40af8303049e25b415c89ef12de001c06c40d185a6184423787c503e6251c2cc86d712f6021c0068013086a005449b80c307ee0b0c3c587330d06070c3c186cb0bce11d423e870f12e21fb43968161051a213406882a887ef1f140068013086a24dc061880f0bce1e0a0e1c6d7052625da01cc2b904b6055c16684510071059e34885968297052c0b3841507ed06c60e184b30361121e020803f0c650e0e1c1897c862333c4348831084e725ac2c78272890b1434245447b9b0a361c46d875f065e25bc23cc80312e1119e285846587ea00c420384f688c3241c659867288bf0244461445987ca0fca227c00105ad0746227897b12e611644bd84e309ce07444b8445992de001c4b8444f92e2113c4b58975012207e427184e909ce133417d816f05ad10c6218897488af209422ac2510e622552229c97508621b2a0b7c79302dd113e27184e70db207dc0fc897112f6040419b43bd92e201541de444d92f600bc28c444992f20afc23d4447800e25c21adc35b0c7110f64b585c309290e4e02a847283df25cc30081ee85fb07cc2bc4191800e07f421a897482bb25bc0d5819111ce162417e4137871a0e4c0ae8136860b25f43da8304886f25ec17386dc8707101c1c14433996617c4358433582ae0cd2218c3d106f900e601c80ee8853103421843e187c20e3a213c1230a59108e01f84a7078e0bb42f4441d84ba260a20bc17b07bd0886110822b0c71102e3d887c912ea142c1fa44038a9221221fac4f113e2126a1f8c97b053627c413643ef8ffa25ea1f6c78b0cc9084e10981b887d71ab46598cbe87b7015419c43cf87fa105a105c7430b9224b410543cb8c0226021e0c97b094e12321dec97102ee240a1dccb9f12fd0dee1bd8976876f024410b87170c3505c643b817085b7024c16d43b58f0a1dcc33243b197de30121d7c13312a90e7e4028328865f)) (q (ReplayFast.packedGroup 6 0x5ac166400b8d8a002a0f4c2f5048d07162ee870c82df33c44d0405792d2123a005c75b03d225f41f8897b03d225f4005827700ae25bc0e2860102de25ec4b7800712ea002c2c781e912fa1d0c300822105ea080442f862104e616ec103422192de002c2fd82210e861804329416f92f2101c0b782f5089905be4bc896f03d225f4005822302de11b2111c00b0e8608c44bb416f85f605ba0e2c7430a9205bc14f81c50c02217c3ce869b0ef61df41a7849d0f360f9c4e342218d36038a0dfc37b0b3206fa105c0c30ca507a64bd800b0e8607a43968223052e0e040cc828904160bfc4bb420b86c210ec105897883d318040f4420b852625da0f4c7430ca506be1e182e5138505d62818308826b201c2d540ed994e0882050c95d06ee0eda04fcba9175607a409a400b92f625dc04f800b081a27c41128174801725dc4bd80ed013e25dc6ca897b193e340c5cb800b06a20a045cf809b07ee14fc13b874300ae152401885410a8a34946068dbf0c02040414f84b9044632cc1f885f108e60b9c0f5896f17021ac407d837f12ea33c46b08679134a14440bd8497045a0fa425788ef03c21aec037875d0bf614e4000820b091212041a1823304fe10d44c183d70d9a2bdc4d08d0b1a3a09a41e680a1035e34646838cf7101a26ac4ae82cf076d08ce6b08cb3193e2e5c00583f70a7e12e42f886b10a221aec03789a51b2a25ec2448481068609fc4c186cd1342342c68e8269079a02840d78d191a0e33dc40689ab12ba06a426e83b715ee0f5c09040ed92fa2474141888110fe229401782e70782123449d896f02f6185c33c87cd01d9089649d897c841725e449f876f0f16155432f88c111d907866898d1504260e941ce81e0813f25ec080809e835725744c9409f92ee027c4be891d04a624ec238409f8536027c4bd82ed12de0af400389750c460f0c1b28413138503b64b7877d06e1027e4bb809f12fa2474129893b0469027e14d809f056a25e44bb897b04ee015c3e187c712de1df433c88bb01da22343bd409f853625ec3118d61081a25dc15a8979052636fc1058cf1035615846b9860106a22e5c3a1896f170219e44d288bb045a027c421822507d212ac3d187a10f160a3c3b88641127e09aa04fc97b05ce17c46598d251b2a327c6818b9706a20a045cf809b07ee002c13b805707ce18ec4cc84c5013e0384438895d181a0f22116c233045a18da105c97b000e0a6c4b741ab8c0225d42e48859125a1ec40d5820b05310d46587863c844311bc110434f8b1e0dd40a2418599e20612103c96f0b1e1d0c106897711ce05741bc86370ede1ddc1198206867f079c0364231846225ba19cc5f113ad0ad64bd8407074108c633c81cc835708c411682b48327180c6ca85ac820f064c0d5810681b7036c6b343098be22682122c2450bb1059e0b381ae85bb148428d898685b302443d642cf89ba06a20ebc1d7009a01b215fc27f179e097215ec97b05ea033215ac74307310aae0f982b082cf059c188428b82e610d410c426d8a92210a132c97b06fe27c42424255800e09944b74253881a188a127c0b70569092e0d28970848325bc0cb84a70ec508ae4d2895a837709040dd4221892632cc65d42178e2203ec386420d8cf225da0e6c96f11ce0dba0e0c34f12022e5c1e7419b9ac2342c363806f12ee35d46838183035a09a46c28d87100a10840b0c85101b505664c985d9081603d612284a081b706bc1948d18813725fc427810280f7256c42783ca80bb102415f8444805300a4173897a805301744ba802912f61034123896f12e6001c4b8405d80ba21dc014897d0a161034145844101b6178c3b782d10c2a25ec450896f10f621e4173862306c2026c4b9815b0e66099a02ec0db10ee25f42f1876f05a2103c3654029838221e443d887712fa25ec4b987330a8a150406d85e7081a00a402e8973081a07ac4b8405d92ea0dac03d80f50db21b142ef896b0026142c23381d9087e25bc02e82e700c20d0207ac3a912e209b44b740e38a8605ba03dc36b12e61ccc2f386f712e201ec29c896b017a1e0a03dc26d12dd00a610b81cd02c209dc0e0876f05a221e443d887712fa25ec4b9873301b610342ee807b0456100407a845b12e21b6412f826d081e0d0c285896f056202d40f7869302b60e140a5848d12d6057c491845109520f4411086c10052038a03dc1cd02c209dc0e0876f10f221ec0ac887712fa25ec4b9873301b610342ee81a704961b64362824f033625ec285872904ee25cc032809112de1df40f7845b07aa056c2e9815f00f6026c020848d041a12a431c82330051066e4b581d912de066c1e0424f92fa0b4420782b084970ea4486896e842f25d44b9840d12e207ae4bd826d05b1076625889728053230c4b98971124600a400381d9059e001416680250c0e0e420e6c2e712f505860e0876f05a221dc4be897b12e610344b8805509020ac44bd826d081e05820e0c5e301b505664bd82f501b6178c4bd887712fa1524206824712f621dc4be8549081a25c43b782d102b225ec4b88973000e25ba0acc97507c20702083c8a50e8e073206dc97b01b625bc083819712e1041e06d896f081a0f04173897a81b712f44bd887712fa22dc4598973097e13044ba81070db21c2c4b8805501b60b4420786ca820f12fc43c887b12e61ccc1dd84bd12f6) (ReplayFast.packedGroup 6 0x25ec0038029026e25e2074c05503460be4074406992f2101c1e882e7081e0ac4043892b01d601a4094812702760d141538531066104de4bd840712ea0f7c1e8831d05b102664bc804f04f607cc04c40ff81ba2c3c60685d0805300a44bd409992f2104422482b0810b05b40ef8922805308641f8802912f2246406e8c9f04f234944b78b811172021404c800719e20ad4018829905fa36fc6068287161e0fd413f8983089e14446ca80ff0e8a340c1af8af9076e26ac65380ed0336156467b40ff99e2327c13c8c0d11720a1c1fa827f1306113c28880311b7e25e44ba840f0be234941588095086a32cc1a186cd1a0626840cd8cf7101a26ac365895d010606a206cc17b0919026604286c517c62e0445c896f0e8200a44bc840701ba35d464f82791a4a14340d080ff072e30345878277172e040c1fa827f1306113c173800712ea33c41e8840f0a2202d404a80871ac202640bd8417117e00c46ca802f020236fc4958af900d20edc00f806313561cfc2e88ca701da06b42e7822d19ed02664b7800712ea0f4402a82e70cf21d04243827d065a03cc034845106960cfa046c6f30dea203a042c96f005225e42038007089225d40f980b5077900a6103897d07e20364014896f030a0d5c49f86c50bde2f8c103897d000e25d46788b811172015448c80dd080e0b9c6df8c9f04f234946ca81b10d3a1434236837f0ef608cc2a285410532125c6b082fd181a2c3c14383f50762260c2278511026e030c300872d0e662be43c58223135603b4042826f011a1e2c0bd893f0cf200a417382af060e09341bd899907a60d042cc88c911620f74293843f0e26161c1d28098811b340c68586c700de0d0c003897507a20b9c44987330f1630342a2877b172e24fc207891901ba00a4046860115f2183c6b08cf1193e349441c8cb3101a0eb467b832f03061744134831109590236293813912ea13ec23b85270bce0e94184838b12620ac404684df05160ffc0c582cc827306442c34085881e0f4402a83bf07120724042828b0562048c22888bd010e029427d8138826f25bc103897d080e0b9c1bf817b092e11b42a2850d000e25d420783d10cf21d0402a89190052066432a816d02e60a2c13b809505620b4c043877d037e1e2c3b480850386048c09380a5026d06c6014896f06ae24fc362800712ea0f4433c874100aa0b9c103897d036200a44b7818506ae24fc362820712fa001c4ba840f07a21d0402a8919080e0b9c0d080ff016a0e5c21a8095010e09dc3ab81c502f6105c47288df117e15142a0802f0aca1ccc495877b0f1601a4042816d0252049c1b181cb03ba02cc45e82dd05be13ec0f8849908d622520e2c93f12de19e43a08239037e231445882850e3207120d8c79105320204215817b04ce159413b84870e6607243bd832d0f1606c20c8c39d10510616103897d12de001c4ba840f03e602d41de40d9840e25f41f8896f01b2265c49f86c500aa0374003897519e22e0445c8d730be20b9c1038dbf12fa158464f82791a4a36540c289f10532159417e848d181a0a1c587877b02f635841fa819100aa2464173827103e608bc13d82b10c8610d400082a105820f9c13182ba832308cc13f8983089e14440c886c50c1e1d342f186e9042d06463b782bb0f1606443008af9044626ac65380ed035a156467b4191981a2e0445c83f504fe260c5f1896f0e821b145cb86791ae615840cc865502f209dc32f87690e62070c4ae8af91356174465380ed062906166ca896f132e24fc2f780551232001c4ba83d1170222e433c874105ce081c6df897d0c460fbc0c8840d044215e46b08be304660b4c04381bf118a1da414287310d3a1df45cb877b064e2e7c587897f134a0fd44ae83b1060630346788c9f04f2113c28885611a4a26ac65380ed0ab20612131c5e3101d06fe0df863e81b32e0445c80ff050e0fd44b78b97161e26943a086c5072e09dc4cb893f000e25d4103897d181a143402a80dd07a233c46b985f105ce36fc2b08c9f04f234946ca80d9090610ac13381ef0aca22fc3998af90ef600043c58223010a02d444f812303e6260c0d48be31356358422785d1194e03b4288831481b330345c088b901fe0a1c1fa820712fa25bc3a08679000e068406c827f130624644ba850d19e236fc692826319e2327c13c8c0d170222e414383f50342036413f8983089e144448c8975086a35846ca8b97161e26941e88d730be20b9c2b08d25082611fc2bc88bf19661b344d08185101a26ac365895d00fe06a2131c11d07a20a846818262862b173c18a40d9923225d40f980d884c7365464f8279089e1444173889312de17c44f98d610472084c35d8cb304c61f3a188c3110be2244a184c975010e177c1b584c7071903664ba83d1086a0362181cbe30bde126a0e1c58b07261b040e142ff8d3a157217ecb0f172e2692178c58704c90b9605a82b4838f2be40e342998d8a1d6c1a64283900e1cc41414297964a196c59142938032006c1a94289923210d2141c6a7035109ce4ba81f7086a114a135c85d060507b62eb85b703d9094e4bd82e705e108d6117864284671b142ee871b042d08b6431896884572be40e0896b01ba0edc60689aa844b25bc5c088070455026e5cf809a84470edc427895c8443246417e42078da20a4a005c00b06bd031e3b480c682d7)))) (q (q (ReplayFast.packedGroup 6 0x176422a81fa844f20fc0f4422583220fda101c0dd00e907ee0d582450942102a0fbc97100aa1a3c22183be83031f040ae85ed0301039657b8b97032225ac0508377035500165cb8af717020f3c002897080fb0ed403e83f501ca213c04c4161907e1b9408e83f9017607a40fb8d87100a0584400418b83d2041c0c541c3834607ea0c0ccf112ad03b668181c2810b0ed403e83f5027202643558983089e022c0868d131a2a038407688270109010e0c081871952010a0c8c3b5032225c204dc9710502026a0fbcd8f0ac504a66c68128820f363408341e99b1a158a0f0cca908dd04766ca811c826f365409b41df9b2a10b20a5c9d50295070e23e814a821b14440a5410393aa1aea04cc099113d03964ae889e81c7118467c40d784be194a040c0d70101036e2fb81e880b7016c4b9407b80f625c2050c07d172e109423c89711326213c07240758386028403a897912d625cc36b897b080e0db4086896f052a25c2050c075038600c44bd407592e225ec4bc81c3080e0284311822b03fa068c20780748143036c57b83b512e22e5c0c883f5027225e44bd81c31b2a35d44b5854903120d7c4b98c0d1a4a2c3c13b8a1d02020a7c0ef869b01c6327c25c8cb30be20ef400383f100aa340c35889771ac20afc6788b810392260c28880a11356040a0efc1c312e20fc44b740db92e225e44bd81c30456101c1168af7076a25c45cb819107ea2f3c12e8bd7038608ac4bd8d951aea25e44b585490a8a15044b98c0d1a4a0a344c1820303de143434d869d196610cc1de82e7000e0fc4681877b1ac22f8c3c88cf117022fac24b8511079e077c0ba81f700de036c06f818303c1036e69289770f8209a441f80db0dca341c1138cf71b1a20342b4847b022a0892116c62303fa068c2078074840725c40e183f112dd040e64f880d02060e7c101414d880e0c7a04fcbe317022bdc0a6809f02b1028657b80a112d508ae4b98975045625bc4b8800712f508ae0e183f112e1070e4bb821912e506b6026824280fb01f44b84005838600140d640a1879e0282114c97d10ee0ab2113c11d0b8e062a101c0ed03ee33dc101422192fa08843144225961e0532111c3a3093d088651986168403200c4b740d5846e0354100421380aa085a105c4fb0a361192071c5fb01c5080e3e08d0704d2106406dc23713221b9408e83f90176171c06d8d6084031a44189415d8cb205720fbcd03029507c61138be283c309bc1c941d79132075a0accbcf17022f8c1e5896f08ae092209acaf703c213745e78af7170207045eb896f02b204d4104828283872e0457b896b044a070a09acbcf15ee2e040e08bd712de25ac0f0813502b107a615181d883c32f3c5c081c117ae25bc072840503bf176444c8bcf02b217640ebc723050500f61a5803d03ad06fe502880e829b2f3c57b83cf12b605344b540f5841e03d420e414d829a080c0df41db82660a5c10940db9b1a158406d41c582f61b942b08d74838716ac1e541bf979e20941d78186832306440e04103993e03b408141b18f860c9a0d6c95b059e01ea06fcd1304763452040c0df01021f520d2c1b903ca060a06dcd7512f236346c78d851b0e20146bc846901b500a60148976833f1c1c384880e833709dc3134103901a040a0c8c84f0771062e05d83f8820733dc081418383c2000c0c141038296341c037815d031501f6081884f00f9062e3708269129d05962b68164830b359c0b241839a2634540dc83a5073a076a0bdc3cd0dc505961e68d7e82bb343468f414b9a161b0a09dc3f30d3104e61f9853e826f36f437541299b7a1a32093cdbd0d1504766df86ea820f36fc34640bb9b7e1a2a049c0930ab501d608e897c80cf019c03a80ba8143040c05040ff83d225ea079c2d912e903c62fe82fe81d7041c4b5405d80ba25e2074c1f7029503961f6809983820eda042c28300f102061f38118805300a44bd407d833e25fa034c5110d7d00a601480690a920862034c069005201f412a831f082a03c203ec97d12760c12034c02912ea0bd41008218805300a41f8821880b7182c3ad83a8805f148413a845880530864014896f0e8219e40ae805b02a2193c4bd899700aa08a43bd8733093a00bc1f3806904e208d2034c02912de1d0433c815d00b6265c4bd815105761ccc327802f0bc61d3402a893f0dd2085a02dc96f12f6001c4ba809912f62e5c4b7800719e2365401487410cf205745c088b91a4a2f8c36280dd00b61a6c1148b0f02060fd413f8069006236fc606807d130602041af865515f2030c1db89ab07d61444659817501ca25ec0d2897912de02144bd8979000e25d41e882e706860994228832301cd03965d580ff0ad233dc681819a81032e0445c802912de1d0433c815d00b61a6c1148b0f02060fd413f897b00d230344c1807d006236fc3bd81a500aa1b145f18d75172e001c6788d9511ce09ac69282770e5a1d5c3ae80fb08e612741f388691116190c65984330bce1444040855102ca0e1c57c822b01fe05d42b48cf7035a3582040c9330cd901a602d897b12f2101c1b6405b92de25ec02a86c512f2001c4ba802911ce19e43a0823100b618cc072820b008203a407585450a820204133827701e6120403440eb92de1d04362862712f625bc3a0802911ce19e4319804101d201544bc800712ea09dc240843512de) (q (ReplayFast.packedGroup 6 0x4844bb82e708520adc1648131059900fe017896f00a225c4014825b0a16011c082805b0d9600fa023c02f12de25c40cb8031008e0054209833680b725c40cb8031002a104c19b404780a202540e986cb076500be173897112e61b5c186805b000e1f140138055127600bc1f3809112320f4413980b7086a03cc04a82b110ce0a9c2be82d3002602942f3811103b20204148880e805f25c44b986d700b6001c048802700aa043c228891907a209cc05b843501e602541588867023215fc07580a4801b0034019896f12e600bc0038970805f003403c8975061900364b98031001a25d41298970801b00c44b8804712e6029c4bc800d0106094c28587c5126e0b9c4b5802f0dae1d9414d851912de13941d4821f0e0e023c049842f03b2266423b4047806225cc0538979001a020c4b882530a161f1449b82e712d6031436b876501f609c402a809d0726011c421831712e60a6c28c848b12de139405f8073010d03ee29d829b12dd011e1f38999008e045a04ec0550bce02742178999037d03160178972816325c413d89190555020e041897512e209ec0f983d1123202c2041c97112e600c4173800712de05a404180c5048d020e0608973000e25bc12d81b705ce07d401881b3094e0a540ab84cb0656020c1fd8576816302c415840d7827a0e2a041c1f506960d140414073860e01ca053c0d712ea12cc097840700620dac17380a681e30db40f740d781ae25bc4b9800712e1035e01884368183064c00540bf8dae067c1d4408785f60b0c1a0403f87a200fc04382c6816304bc1be40a785ae25c2019c973006625c2041c23f04b60cd4195403380660fc44be403392ee02fc01980d70f8a00a410c82db0a9203fc060840d09ce132c06283250af2029c4ba8083078a02c401c40d7894e02fc1e3803f0846096c0cb80c1084e1cd40de81570add02fe4bb8079043225ca03cc54900f102de4ba8435086102c630f814306b502b60a180f281572f3c078405d835a0b32017c971004f00a4013897a805300a4005402780aa1b5c011801f127604e402a86d7012204ec2858031004e03a40188055017a02fc06186090af2035c123896e804f05c406b8601001a25e40b68407005e03ec12f826104b2009c26c80ad027d009e4bc840702da142c02e844b016202dc231845d06c602ac2af812b01ce009c36540fb849e03ec225417181d200c4285896f04b6055c15c819712da139c19b413992d601d44bb8101027205c4018817712de06d40ea84a703f2063c47041778c0224540e440ad815a0516059855e827f248c0e5850d0335035e36b891502aa072428680d682771f1449d86d7044225da09cc13f02f903ee26184d9118503d664f85f104f21ac2078c0f1040203d203bc21d04ba0ec403b83b881e32f3c10781d701e903ae13b8504819b04ec09c85ef179e0872063c1e503b900a60148972810b25d405c8321053901e64b8897304a625cc03483f112f625d41b282ed12e625ac4b78747057a06bc20989e904cd01a6300896a801725cc005896b018e170c4ba882110b21ec42b989768017071400583f112e1002e063897b00ea25ac4b8805500d225c44b587430c0225dc00581770d8a0662005c97b038a002c2a4896b018e25bc4b88cb31ae627c40f58cf1172e10f464f8b811a4a3034018820503fe183410485ab0be22bdc0c48b0f1ac2340c042806f00f101a649f86c50e36177408082168017071400583f112e1002e063896b12f601d44b880eb15ee0ed45c081c107ea04e4063896f087a327c60684b912d6082410285ab00162e5c4b8825319e207146b0807512ee081c0e18d73019a2c3c04c8983089e34940ff860d0be232cc36689a100d201bc03c40eb927e1b1438d85dd0202084a066c18912d5002e4b7897112d6180406380f1038a25ec17380cd001603aa078c7c703d903ae4b58601038a03ac41b80f101f503ae4b580c70b8618040e280eb01f705140008224818f031c0e283f112e103b64d0895701d9031e0e2896f12f6083406389f112d618043a182e700ea25c449f85fb0d8a07bc4c0877d020206644bb82770f861e2c43c80d9072605e411587690cbe0dec0fb828f07ce09b2063c96f12f6031c4ba800712e1031e4b7820d12d618044b880c712ee25ec4b8896f12d618043a186c5020222ec4b5897112f604042fd8075127e0714203840d00aa25bc4c081d9033209dc07d878b08e606541ca822b0ecd031e0e2896f12f6083417380cd05ee10d44bd836d12de25ac3a181c505ce01d4248844d12ee27cc367823d111a08e43b780c6838725ec15a840f03860e0a112c365035d07164b9807512fa1b441148976832725cc014897081db03b40ae819280af256402b418b996605d202bc5f100ad05863e08269107e07a405d83f9020e1b8403785f1029501e611280991306340c36689a10f8209a441f8161038a202c08e818b00f1077e1ec8269083205846b0418b88f6062a0c9c06f04d21b8441f811d031707a405d83f882c31f0413481611a0e17c44ab416182c220fc6c281c5031503e64ac80ef8be2255a043c087076603e407740e3824a00ec1a5896081ab0604489826901c620fc68381e901aa20040ef8d8903260fe2114c97d123a08a20eec1dd059908ae4b7858b0f49027e04f85af104906d64bd896f032e0a544d781b483f7) (ReplayFast.packedGroup 6 0x2c4bd8971032e019412d82b3012a228a017c085006603045e78083172e21b4587809b04ba0084107841f086632cc4bb80030ac2001c6788d611a4a0384017897112e625ec1f380030096030400389750a16101c01a897100aa0f9c4bd80a5000e000c4ba850b0012246405182e7009a10fc21c83d3034212040678349068e09d44c38061044500d64b586010e8e028c21f84430332099c36c80ff06d900be6b98c0d0bb205d4281805a8053021401980c1179e020c5cb886d161e026c12e8021041e107c2198cb312ee000c2b0800719e235846928c0d0bb203aa013c03310be25cc0d38547033100664bd800712ea0a9402784ba8007001c4ba8033018201d4048897312f625c44bc84071aea00840058cf11ac2020c5cb8977179e349400480190352000c300860b1256032457c8b0f01e20b3439f8b81181a064405382031232061c03e809f01d202ac146827303c2009c21a84bb04b20fac2a2820b17c6046c0218050800700644bc8075000e03044bd8971009625d4285891904e6007c125800302da06740a28922800700cc4bd8979080e012c03a80070182004400c801f049625c4311854500422f3c0418b97001606a401c8b8111720ee412e820f181a176414683eb12ea340c101800907a202446ba8cf112ee34941668451007601240c68be30052002c166800312e601d44bc8007003e1a6c34e877b12f6101c12589710c4628544ba891904e600e4048850b12ee0b9c21780e301b226640f3826d0806021c30e85270c6e057c33a83ff0a6e10d410f402995f212943c681730902248c08581a5161e022c021818b01de01ca00fc007018225ec4b8891904e625d41e8809100160f540f785d30196242a00cc075000e25d41e880910096142c00c801f005e00cc4b985f11966001c0608d0309ba038403a897512e235d40108cf101062e5c4bb8bcf1a4a00d406186010c1603240578af901e22c3c5c08c0d17c6064404c8159013e00a42ec809d12b203e402b80bb00e500d64bd8075000e0304008897112ea0dac05a82e712f2101c0128518805f01c410f80f3025a00bc1cd806b011a25cc4bd82e700ea001c060801112ea0f44048897112f2101c28580c3017a014c2bf8013008201b4003803504e501b618d804d016a157c132806c811b25ec173897900ea001c060801112e225d448c805504e60134240871704ea09bc17883d480db03640a7404d800e25d421a8120809725c41f8896e804325ec00588a712e20084092803b001222642a982e7085e0134056806d03ca012c1f288ca804707e400389750bce177a010c02112e625ac4bd89710016229c120874712ee01d44cb841b0f1224fc3008bf904ce1a743bd808d101e1bbc1d440218aa622644bd897107ce0b9c04b400b981a25c4005805501ad00764b9875b0066182c1a68547108d002e0058971003a0fc44b7401d92e625ac3a38075127e1d6c3058021004625ec4b8842f05ce015450281b105521df422d400b804600740dc897700421cfc0038cf1006625ec6b08083172e03045e78d25161e026c12e828d1306040c0828b81134a002c1f58cb30686140c0ba8d731a06016a082c3f112e100e6003897b12e2246401c410392e2015406bc00712ea024401080230a1625ec1e882a705ce035c12140b1800e25d44bd80110161001e4b9897112f6001c1f8896e820302cc05481ce81ff009401840fb837605aa068cd0301a100e6060897500220f4401c40f1838e25aa076ccb3019903ae281817500b50356203808081a317c40c040cd993e0ce2014caf90a06054c014407992e600cc305811505460f543e1877c80bb00cc692880b0be20142025c35500960f7419e4033806625ea014c05d005225c202ecbcf00b900ce019897500f100ce4b889730066001c4b740cb8a16117a062c42f133102fe10889cf043502ee68180ba817b030c30080e6810335cc4bc89771ac2158404040bb8206052c2f6816e816f33c4681810c80bb2e044b781c1079e0172056c34b063100be4ba850b01220e4401786de807325d4032843500720ac2055c9750122142c13988c2814f2c3c06e8146814b0bcc1c7407f85ca25ea01cc1f900fe02f4044850b005e00e2040c6e1044e011a02ec7a703f5005e173805c8023004400b80b6807f020401f8128808f0204023813680f30c3403c400b801604d2002c36b000a1d3a04fc029015501e603c897a813b0a34219408181020fe2049c93f08ed014e02982ee810b2e5c4b8802903a1020e5cb897100522f3c1744081824e001405d4073800a077a02dc00502c1014600280ec808f001408e403f800a041a018c00505a9009e0028614801b13d4002c97b12e6009c03c87c512e200a45e78af7076a08740068be3019a349403a897710ee15842f882e712d6340c02a893b00621b5c3008101056e267467885991ac200fc4b78b81122a07045cb83bf057e1e9c1e78cb302f202ac1b9841f08662c3c002804702ea04340378c0d01e2101c26a84e5091635cc06884a3010a1b8404f8c9f12b20352023cb0f17022bdc1e78c0d026900fe1f88970804f25c40188973004e25d401f8973004e25d40658976807f05344bc402792e200c40fe8026805f02b41c84027805e25bc4b881970062009c00a8413066d009e01f802f12de014421a8971032e00c44b980270a16))) (q (q (ReplayFast.packedGroup 6 0x25dc0258003132e001c4ba850b19e2358404280831a4a0014009800d0006001c4ba850b12f625c400a81f906d60224018800f05ce25ea007c3db087e003a009c60907a60f6c1f1827704e209d45f183fd041e107c2198175016e01bc00980b902a21ccc24e83a90f921dec2a382d1034e0ac407b89088027008460685d9000e33c40198d25193e17c4217880b0302255c1348d0700350016006800712ea25ec4f88413080e004c1b58089000a0b9c007401392e625ec2038d73082600340108019181a17644b88cb312ee012c0018997127e15840038cf11ac2021404186090af212d41f182d1058609c43bd880f17c6178c1fe876d041e327c20f84330a060172007c00b000e25d4285897107b60f8c162827104ea0b2c29582e102fe087a006c0211a0630342ec897100aa00cc4bd8cb3001606a40038cf112ea35840418b9701822f3c69283e5001a0b340748027006625ec4b880c1001600340108c0d0bb2015465981a9000e33c44ba8d6101062e5c5e78d25032e2e0445c83b904ba02741078175016e01bc0078271022604240888be3161e004c4d280b512b620944ac80d104d2103c040400f801625ec4b88007059a03a40d1824b066600a4019897b00160b341998d611a4a001c0108c0d0bb233c40608bcf01062e5c0d48971032e2e0445c83b904ba083c0ba80b700de25d407481a3086a092c059800f12e625dc0258003132e030400389750a1602e40a881550e660f52007cc9f1016034413480d5001e0b8c0404029839602a40078011002d009e0ce81c9020209dc1388113021204445f18b0f00260ff404d8609041e02740ba80b700de009c12b8037170226944ad882512b203e40688d0704d2035400d402792e625dc0258003132e001c4ba850b001e000439981410752056c36a80d2803725ec4b880c101d2182402a810103920674025800712ea142c00d8977000615846b0817b0096002c0038975006625ec4b88d2513d20204023854102da07a44918185018e060c11b401b83de25ac048855f017e1b6412f819a802f012c0f7896a801f030400389750a161b2c15880890429003600581a9001e00346b080331a4a001c606808301822f3c5cb897b12e2065c5c088b90772027401085d9196633c412e820f02ea02dc03789750346068421a8271022604240888be3161e004c4d280b50af2256c412895901a209a4003897505c60202006c027181a020c0608bcf172e002c0d4897b12e2065c5c088b90772027401085d900b200b4659802101822f3c0418b97001606a44bd8971032e2e0445c83b904ba083c28181a10346092c00d897700061584025800719e225d46b0801705ce0034022800712ea25cc05c802912d61e340088094801b327c297805d0906017c0064027996600846818c0d0bb200cc0608bcf01062e5c00581a912e625ec4b88197170222e41dc825d041e140c0038cf102ea0274125801b00aa25dc00185610096358469281cb002e038c19d896b0e8e017402d8c9f065219d40e6400f82660a4c00d8021181a17644b88055006625ec659800b035225dc0018561000e33c46b0808501062e5c0608bcf1a4a00bc1f280211a0630342ec8971006632cc00581a912ee000c2b0800719e225d46b08083172e03045e78d250e6a27840168b8111720ee412e809d041e05d405b806f001e32cc0108d03181a17640608bcf01062e5c00581a912e21cd45c088b9077209741078503000e33c40ba809d003625dc0018561004d003e1d5802b17c6044c0848111161e004c4d2895b104a256407c80d11a0e09a40bd803312f625dc0018561000e25d46b08d2505ce003c2bc8047091a07a406f8164805f14d4491847317c6044c07e83fd161e083c20f84330a06005c01e80e306762e0457b804300a100a64bb88e712e625c43a3811e804f002c4b889e1006625ec00389751ac2349400b82e70676016c0d280df0a82122a00cc00b1a0600bc0d48085006603045e78083172e21b4587809b04ba0084107841f086625c402a897319660f9c4bb80030ac2012c0038cf11ac2349460685d902ea02dc03780350c021d1c014801917c6009c0038cf1172e25c40608bcf02ba03e4412895b07e21252013c26902f6011c0f48185004e0fc44b84027970226944ad882501f2059c4c780a30886009a014c033009635846928007010a03045e78083172e21b4587809b04ba0084107841f086632cc6788c0d0bb205d405b806f0a06002c01781a912e225cc4bd83e712ee000c2b089750a1635cc040802900ba09a40ed8c9f02ba02e417383f101f20f4c0628b8106160c3c0748249071a0a2457b4035804200cc0608bcf01062e5c4368b0f013609741078cb3000e33c42ec81750016340c01781a91a4a25ac01d896b01ba2e5c019886d01e22be401080c1179e020c587809b04ba083c659800719e217640ba800b1a0600bc0d4897100aa25ec1f38d25014a00645f1807b104a256407c80d104d200d45c0866302ce00cc4bb80030ac235846928007010a03045e78083172e21b4587809b04ba0084107841f086632cc67885d902ea02dc037817b030a07a401f403b807609a40ae80f9029200e45c0403b9ac200cc6928007010a03045e78083172e2c3c04d825d0042083c20f8433196633c42ec8175016e01bc0404035800e25d4060896b0122) (ReplayFast.packedGroup 4 0x741f8896e8007001c4ba897b018200045e780050f4e2f8c0fa850b0122000c01989730f920452001c003006207c403c8716800b2e5c1b3819101362be4587885f10da0072001c0010182001c4ba850b12f62f3c4b783670f4e2f8c0fa803103e2257a000c003127e012c00389750a1625ec00c8005011e003410f83a7001e0004209801105d61d644b582c310321f1c0ec400f800a001c4ba80c1011e0034285821f074e00644bb89730096000c4cb800f000e25d4060850b12ee25cc0258003132e1f0c3e3877b0e661df416886cb07aa019a007c4750a4e178c3c582bb0efa1ccc16886cb07aa019a006c085006603045e78083172e340c00287c9000e25d41b4897306d625c4006800f15ee064412e8021041e107c03480e1003233c46b08d25093a327c227808b00de01fc040826901da1f02007c97b12e224640fe804c801b25cc4bd800712ea0dac4b88369016a1f240608005011e00644bb804b0006265c49f850b13e2009406186010e6625ac3c5812307a2206407383a707160c0418d848c800b00644bb89730096000c4cb897b12e2001400686010c221ccc4b5877b0002024c01180b4801b25ec125804b003e005a002c00d12e225ec005800501d20b3417380ad12e1001600680211a06006460685d912e200cc4b9897b1966)) (q (ReplayFast.packedGroup 3 0x32cc0018c9f0002002c060800712ea142c6788d61172e2f3c6928005161e182c0048005161e25c402a897b0006002c060800712ea142c0fa8271016225ac03a800d06ba03ea006c1b101b625ba004cbe30f4e064457b80910022002448c803901ea30343658b8111720ee403b8ba91756094403181630352260c0f181b9009a1b340668d0303fa02ec3e0802500de09a4018821f01020e6c16e400592e201544bd800100162e5c0608bcf01361e9c5f1827101622bdc05084dd026606a40b584950355000e0018b0f000203045e780050f4e2f8c5cb897101620fc457b896f17020f3c0724003800625ac42f886d12e2) (ReplayFast.packedGroup 0 0x25cc4bb82190be225c4019897312f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000400088040000080400000000000000040100040a0000420000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000400088040000080400000000000000040100040a0000420000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000400088040000080400000000000000040100040a0000420000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 58, 77, 79, 86, 100, 110, 174, 183, 206, 215, 219, 234, 250] 0x4000400088040000080400000000000000040100040a0000420000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
