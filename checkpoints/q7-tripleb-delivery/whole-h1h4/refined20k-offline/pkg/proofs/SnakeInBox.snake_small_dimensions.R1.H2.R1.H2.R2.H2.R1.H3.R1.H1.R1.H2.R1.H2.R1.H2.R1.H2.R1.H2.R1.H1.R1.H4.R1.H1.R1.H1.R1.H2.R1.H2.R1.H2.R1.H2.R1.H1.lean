import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1ca1b432845) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1da39471865)) (.fork (leaf 0x13e2744d893) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfa1ec3986b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x2023e4748b9)) (.fork (leaf 0x1161ab) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ae324638c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023c4768e9)) (.fork (leaf 0x14227c4e891) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c23646a899)) (.fork (leaf 0x11518f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xba1340e80d)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x10d1bf)) (.fork (leaf 0xf21a433829) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ba2744681d) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1aa3144a855)) (.fork (leaf 0x11e23445883) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x103153) (leaf 0x85)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1a233c6384f)) (.fork (leaf 0x1e61ec39853) (leaf 0xd259d338))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16a2744a815) (leaf 0x131832))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x20230440841)) (.fork (leaf 0x1f22e45a899) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(bitC h 30 1 0 (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1822f45689d)) (.fork (leaf 0x1ce1dc33827) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x17627c4d81b) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e636c69893)) (.fork (leaf 0x104a07) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b232462889)) (.fork (leaf 0x1de1bc3582f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x102145) (leaf 0x1f63cc71873)) (.fork (leaf 0x1822844e821) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1f636c4d85b)) (.fork (leaf 0x13625c49883) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1a632c61883)) (.fork (leaf 0xd618c2582b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1d239464869)) (.fork (leaf 0x13e26c4781f) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0xf15db256))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x79072)) (.fork (leaf 0x1e62ec59893) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1ea1d439865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x15229c52889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ae27c4b817) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xda1ac32863)) (.fork (leaf 0x17e2ec5583b) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ce1bc34867) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1da394628a5)) (.fork (leaf 0x1b62744d88b) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b635c698c3)) (.fork (leaf 0xf61cc3583b) (leaf 0x12789e))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1da2b45582d) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe21bc3382f) (leaf 0xc758723e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1c22844f891) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x16228448889) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2023045c8b1)) (.fork (leaf 0xde1b435863) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x10213d) (leaf 0x1d239c728a9)) (.fork (leaf 0x14227c4d897) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1be3646b8d3)) (.fork (leaf 0x19626c45883) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x5b036)) (.fork (leaf 0x1e62d4598a3) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1be33c6584f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1ae2644b893) (leaf 0x132834))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xde1ac2784b)) (.fork (leaf 0x1f62f45d89b) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1822fc5b89f)) (.fork (leaf 0xf21a433865) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1422744a88d) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1b235462895)) (.fork (leaf 0x18624c41803) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x2023fc7c881)) (.fork (leaf 0x1822c456831) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3943a86d0cc1963084504a)) (.fork (leaf 0xea1cc31833) (leaf 0xced96242))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1c62cc51883) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1c23746a89d)) (.fork (leaf 0x16a2744a893) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ca35462845)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19e27c4888f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x12620c09803)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1dc39867) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d22c454889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x3c43c8750e61c630851062)) (.fork (leaf 0x1b22644b889) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1762cc4d83b) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 101 [102, 97, 109, 117, 69, 37] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(low h 113 [115, 117, 121, 97, 81, 49] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x390360680ca18822024) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1da3a4728a5)) (.fork (leaf 0x13e2744d81b) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfe1ec3585b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x17a2b4558a5) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1da1b42682d) (leaf 0x11f80e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023c4748b1)) (.fork (leaf 0x1822844f899) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1a224447889) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1722dc4b837) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x118a2f)) (.fork (leaf 0xf21a432849) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x13623c45883) (leaf 0x12a824))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x4f01e)) (.fork (leaf 0x1762d4598a3) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1de3446784f)) (.fork (leaf 0x1e61cc31833) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16a2b452825) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1be35c6789f)) (.fork (leaf 0x10e195) (leaf 0x105e04406))) (.fork (.fork (leaf 0xce19431843) (leaf 0xde19c27847)) (.fork (leaf 0x1101b9) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(bitC h 27 1 1 (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17a2d44e83d)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1aa34c62895)) (.fork (leaf 0x12622c41803) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1822c4568a9) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d236464889)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x121892))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1e638c59873)) (.fork (leaf 0x1c629451883) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x15a29416825)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ca324628c3)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1da3945686d)) (.fork (leaf 0x17e27c4b81f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x11518d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x640a813024043084)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x2e83d03e0780ea1c832034) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1622a452889) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e6394718a3)) (.fork (leaf 0x114197) (leaf 0x1338b6))) (.fork (.fork (leaf 0xea1a432863) (leaf 0x2023c440871)) (.fork (leaf 0x1762cc5589b) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 26, 122] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ce1dc33863) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1b627c4d893) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e635c698c3)) (.fork (leaf 0x1f61ec3585b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x110a1f)) (.fork (leaf 0x15a2944682d) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a232463889)) (.fork (leaf 0x1de1bc35867) (leaf 0x120810))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1422744c821) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1b634c6585b)) (.fork (leaf 0x12e25449883) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x19631461883)) (.fork (leaf 0xf61bc35863) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1d239c64869)) (.fork (leaf 0x17e2844f88f) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x15a2744688b) (leaf 0x12b826))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x6b056)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x19e31c4784f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ea3945a875)) (.fork (leaf 0x1101a7) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x2023846c8d1)) (.fork (leaf 0x16e27c4b893) (leaf 0x10960b414))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xea1cc2a853)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xe21a433849) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ba35462895)) (.fork (leaf 0x19224444809) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023f47c881)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1be344678cb)) (.fork (leaf 0xee1cc31853) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x16a2744c895) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1822e45a899) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x10f1c5)) (.fork (leaf 0xda1ac3282d) (leaf 0x11e80c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x114a27)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1b235c64859)) (.fork (leaf 0x10d18f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x1322240c809)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1e234467851)) (.fork (leaf 0xfe1dc33837) (leaf 0x12681c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1762b45588b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1722844c889) (leaf 0x10e615266))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x1ea3545a895)) (.fork (leaf 0x1f62ec5583b) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x17627c4e89b) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ae35469853)) (.fork (leaf 0xfa1ec3585b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1622b45588d) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ae33c648c7)) (.fork (leaf 0xda1942682d) (leaf 0xc4581300))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023c4768b1)) (.fork (leaf 0x1c22844f89d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be3746d85b)) (.fork (leaf 0x14224447889) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xda1341680d)) (.fork (leaf 0x1722dc53897) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1141bf)) (.fork (leaf 0x1d21a433849) (leaf 0x11a804))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x15623445883) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x87)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1be3446784f)) (.fork (leaf 0xe618c29833) (leaf 0x123816))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1be36c6789f)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x105603262))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xda19426845)) (.fork (leaf 0x1f22e45a839) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17a2d45683d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x128820))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b234464889)) (.fork (leaf 0xfe1bc2782f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f63cc59873)) (.fork (leaf 0x14e29451883) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1a625c49883) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1422741081d)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1c634c61883)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1e23b4728ad)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x10f18d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x610a212422843084)) (.fork (leaf 0x10d1b3) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ea1d432855) (leaf 0x12589a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1722a453889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ce39471863)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xee1cc33863)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 24 1 0 (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1ce1a433827) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1762744d81b) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b635c69893)) (.fork (leaf 0x1f61ec3985b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1da2c45688d) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ce35c63847)) (.fork (leaf 0xde1ac3384f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f63dc79873)) (.fork (leaf 0x1822844e899) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1a22c448889) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xda1ac3182b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1e23a473869)) (.fork (leaf 0x17e2844f897) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x6604c)) (.fork (leaf 0x1762dc598a3) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1de33c6584f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x124818))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x2023846f8a1)) (.fork (leaf 0x1ae27c4c897) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2ec598ab) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xd219c32829) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee39c71867)) (.fork (leaf 0x1ba2844e88d) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ea3646a895)) (.fork (leaf 0x13224444809) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023fc70881)) (.fork (leaf 0x1622b448831) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1151cb)) (.fork (leaf 0x1e61d439853) (leaf 0x122814))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xde1ac1782b)) (.fork (leaf 0x1722dc54839) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xe21b43582d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c23646b859)) (.fork (leaf 0x19e27c4780f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x18620c21803)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c234467851)) (.fork (leaf 0xee1cc33837) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x10d1e3)) (.fork (leaf 0x1722644a889) (leaf 0x10de14266))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x17a2d44e895)) (.fork (leaf 0x1f62ec5589b) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(bitC h 36 1 4 (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(bitC h 48 1 0 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1d2394628a5)) (.fork (leaf 0x1b62744d893) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e6354698c3)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1da2b45588d) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ce33c638c3)) (.fork (leaf 0xe21bc3584f) (leaf 0xc658523e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227c4c821) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ba36c6585b)) (.fork (leaf 0x16224446889) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xba1540e815)) (.fork (leaf 0x16e2cc53837) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x2023045f8b1)) (.fork (leaf 0x1d21a432849) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1f23a4738e5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19623c45883) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x5702e)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x19e32c6388f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13e2644b893) (leaf 0x106e06262))) (.fork (.fork (leaf 0xd619431843) (leaf 0xda1ac2684b)) (.fork (leaf 0x17e2f45d83b) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1d239c638a7)) (.fork (leaf 0x13a26c4a81d) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x18622c41803) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xb615429843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1622b454831) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b633c658c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1c629c51883) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x16a2644a893) (leaf 0x1308b0))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xee19c1b827)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ca31461845)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x11d88a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x10e1ed)) (.fork (leaf 0x17e27c4781f) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1b235c6a899)) (.fork (leaf 0x13e2444788b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ea2d452895) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1c2344678c9)) (.fork (leaf 0xf21dc39867) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1d22a452889) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e639c718c3)) (.fork (leaf 0x1422644b889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x2023f44087d)) (.fork (leaf 0x1762cc5583b) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1ce1bc33847) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b627c4d88b) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e635c69853)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023f47a8dd)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d232463889)) (.fork (leaf 0xfe1bc3582f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1c22844e891) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x16625449883) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1c631461883)) (.fork (leaf 0xde1ac3182b) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x17e2844f81f) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x15a2744680d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x73066)) (.fork (leaf 0x1e62dc59893) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1de33c4784f)) (.fork (leaf 0xfa1d439855) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1131a7) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x20238440861)) (.fork (leaf 0x17e2ec5589b) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1d21c434867) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x13a2544681d) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea3746a855)) (.fork (leaf 0x19226444809) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x20238460881)) (.fork (leaf 0x1101b1) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1a233c6588f)) (.fork (leaf 0x1e61dc39853) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xf61cc1d833)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1181c5)) (.fork (leaf 0xfa1b43584d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023c4778d1)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1f23646b859)) (.fork (leaf 0x11218f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x19222424809)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021e43a869) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1b22e44c889) (leaf 0x134838))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x1be35c4f897)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1ca1d432845) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ca38c52865)) (.fork (leaf 0x13e2744d88b) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1ec3983b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1622b4558a5) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ce324638c3)) (.fork (leaf 0x1da1b43584d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x2023c4768d1)) (.fork (leaf 0x1822844f89d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23646a899)) (.fork (leaf 0x12223c46889) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x13a2340e80d)) (.fork (leaf 0x17e2e45b837) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1101bf)) (.fork (leaf 0x1d21e434867) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x13623445883) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x7)) (.fork (leaf 0x16e2d459893) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1be3446788f)) (.fork (leaf 0x1e61ec39833) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xba15426845)) (.fork (leaf 0x1722d44c839) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17a2d45689d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1b627c4d81b) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba354698c5)) (.fork (leaf 0x1021f43a85d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d232462889)) (.fork (leaf 0xde19c2782f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f63cc69873)) (.fork (leaf 0x1c22844e821) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x16625c49883) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xf616c1d81b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1c632c61883)) (.fork (leaf 0xf61ac2582b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1d239454869)) (.fork (leaf 0x17e27c4d81f) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x10e18d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x2102202402803004)) (.fork (leaf 0x3642e85b0b416628849032) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ea1d439855) (leaf 0x12581a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1622a453889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xde1ac33863)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 89 [90, 91, 93, 81, 73, 25] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xd219c23827) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ea394628a5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf61cc2d83b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1622b45288d) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ae33c63847)) (.fork (leaf 0xfe1bc35867) (leaf 0xc758730c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f63dc798e3)) (.fork (leaf 0x14227c48821) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1be36c6585b)) (.fork (leaf 0x1a228448889) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e2dc53837) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x202304588a1)) (.fork (leaf 0xf61bc3686b) (leaf 0x11b806))) (.fork (.fork (leaf 0x10a13d) (leaf 0x1d239c72869)) (.fork (leaf 0x14227c4d88f) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1b235c698c7)) (.fork (leaf 0x1962ac45883) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x5d03a)) (.fork (leaf 0x1e62d459893) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1de33c6588f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x116a2b)) (.fork (leaf 0x16e27c4c897) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe619431843) (leaf 0xf61ac2d84b)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xd219c32849) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1de39c71867)) (.fork (leaf 0x1422744a81d) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b235462855)) (.fork (leaf 0x18628c41803) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2023fc78881)) (.fork (leaf 0x1e22c456891) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1121cb)) (.fork (leaf 0x1e61d439863) (leaf 0xcf597242))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1aa2744a893) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xda1ac1682b)) (.fork (leaf 0x1722dc5a839) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0xe21b43584d) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1de39c6786f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1c23646b899)) (.fork (leaf 0x19e27c4788b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x14620c11803)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c234467891)) (.fork (leaf 0xfe1dc39837) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1d22e454889) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0x1422644a889) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1f62ec5983b) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(bitC h 36 1 2 (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1762744d893) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b635469893)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x15a2ac5288d) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe21bc35867) (leaf 0x11f88e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c22844f899) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f63746d8cb)) (.fork (leaf 0x14224446889) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xde13c1780f)) (.fork (leaf 0x17e2dc598a7) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x2023045f8b9)) (.fork (leaf 0xf21a432829) (leaf 0xb5563234))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x15623c45883) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x5602c)) (.fork (leaf 0x1762d459893) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1a233c4784f)) (.fork (leaf 0x1e61cc29833) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ca2d452825) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1be35c6785f)) (.fork (leaf 0x111195) (leaf 0x106605262))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xba16c2684b)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1fa2f45689d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ee3a473867)) (.fork (leaf 0x1422744d895) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea35469895)) (.fork (leaf 0x14622c41803) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x104151) (leaf 0x2023fc778bf)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xee1d439863) (leaf 0xcd593242))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15629c51883) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13a2644a893) (leaf 0x130830))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822e45b8b5) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ca354628c3)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f23646b8d5)) (.fork (leaf 0x11718d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722d452895) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x102175) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1722a452889) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e639471863)) (.fork (leaf 0x115197) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd219431845) (leaf 0x2023e440879)) (.fork (leaf 0x1f62ec598ab) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1ce19c31827) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x17627c4d88b) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e635c69893)) (.fork (leaf 0x1f61ec3583b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1da2b44682d) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b232463889)) (.fork (leaf 0xfe1bc3584f) (leaf 0x120890))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1822844e891) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1f636c6985b)) (.fork (leaf 0x13625449883) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16e29c4b837) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1a631461883)) (.fork (leaf 0xde1ac3184b) (leaf 0xb956b236))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1d239c54869)) (.fork (leaf 0x1be2fc5089f) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x15a2744888d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x72064)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1de37c6788f)) (.fork (leaf 0xf21d439855) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3545a875)) (.fork (leaf 0x1111a7) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x202384688a1)) (.fork (leaf 0x1ae27c4b893) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xf61cc2d853)) (.fork (leaf 0x17e2ec5983b) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xe21a433829) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1ba2744a88d) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba35462855)) (.fork (leaf 0x15226444809) (leaf 0x129822))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023e460881)) (.fork (leaf 0x10e1b1) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1de344678cb)) (.fork (leaf 0x1e61dc39863) (leaf 0xd159b244))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1aa2744c895) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x10aa13) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822e45a839) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1111c5)) (.fork (leaf 0x1da1b435865) (leaf 0x11e88c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023c4778e9)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23646b899)) (.fork (leaf 0x11018f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x15222414809)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1a233c48851)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12689c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x112a23)) (.fork (leaf 0x1762b45582b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1d2394718a5)) (.fork (leaf 0x1b22844c889) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b6354698c3)) (.fork (leaf 0xfe1ec3986b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1da2c4568ab) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ce33c648c7)) (.fork (leaf 0xfa1b42682d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023c4748d1)) (.fork (leaf 0x14227c4e821) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f63746d8d3)) (.fork (leaf 0x16224447889) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1722dc53837) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1161bf)) (.fork (leaf 0x1d21a433829) (leaf 0xb4561234))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19623445883) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x4e01c)) (.fork (leaf 0x16e2d459833) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1de3446788f)) (.fork (leaf 0x1e61cc31853) (leaf 0x123896))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xea1942a845)) (.fork (leaf 0x3703e0600b916c2a04c038) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 92 [91, 96, 84, 76, 124, 28] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba35469855)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2023fc7b8df)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d234464889)) (.fork (leaf 0x1021c428831) (leaf 0x121812))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e638c69873)) (.fork (leaf 0x15629451883) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1c23746d89d)) (.fork (leaf 0x1a626c49883) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x14227c1081f)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x13e25c4781f) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x11218d) (leaf 0x12c828))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x2402803004003004)) (.fork (leaf 0x10f1b3) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1d22a453889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e6394718c3)) (.fork (leaf 0x10d197) (leaf 0x133836))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xf61cc35863)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x17627c4d893) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b635c69853)) (.fork (leaf 0xf61ac2d83b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x10ea1b)) (.fork (leaf 0x1da2c45682d) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x19231c62889)) (.fork (leaf 0xde1ac3382f) (leaf 0xc8589310))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1c22844e899) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1f636c698cb)) (.fork (leaf 0x340580a012223846010) (leaf 0x12f82e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17e2dc4b837) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x18e31461883)) (.fork (leaf 0xf61b43582b) (leaf 0xb8569236))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f23a473869)) (.fork (leaf 0x1be2844f897) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1ee35c63897)) (.fork (leaf 0x15a2444688b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x6a054)) (.fork (leaf 0x1762dc59893) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x19e32c4784f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x124898))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x10d1a7) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x2023846e8d9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xba16c2a853)) (.fork (leaf 0x17e2ec5989b) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1d21a433865) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ce38c63867)) (.fork (leaf 0x1422744681d) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ea3646a855)) (.fork (leaf 0x15224444809) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023fc60881)) (.fork (leaf 0x1e22c456831) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1181cb)) (.fork (leaf 0x1e61d439833) (leaf 0x122894))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16a2a4528a3) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x16a25449815) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1622b41882d)) (.fork (leaf 0x1722dc4c839) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x10e1c5)) (.fork (leaf 0xda1ac3284d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x10d1ef)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x12222408809)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e234467891)) (.fork (leaf 0x1ee1dc39837) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1762b4558a3) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1111e3)) (.fork (leaf 0x1b22644a889) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x1ba3544e895)) (.fork (leaf 0x1762ac4d83b) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(bitC h 36 1 5 (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(bitC h 48 1 2 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1822f45d89d)) (.fork (leaf 0xee1a433863) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1762744d88b) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e635469893)) (.fork (leaf 0xf61cc3585b) (leaf 0x12781e))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x15a2ac4682d) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe21bc3582f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f63d479873)) (.fork (leaf 0x1822844f891) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f63746d85b)) (.fork (leaf 0x1a224446889) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2dc53897) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2023045f8a1)) (.fork (leaf 0x1d21a432829) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x1d239c728c9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x15626c45883) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x5a034)) (.fork (leaf 0x1762d459833) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1be33c6588f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1be35c4f85f)) (.fork (leaf 0x16e2644b893) (leaf 0x107607262))) (.fork (.fork (leaf 0xd619431823) (leaf 0xbe16c2784b)) (.fork (leaf 0x17a2ec5983b) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe21a433865) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1d239c53867)) (.fork (leaf 0x1ba2744d81d) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1ba3646a855)) (.fork (leaf 0x14624c41803) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x2023fc7e881)) (.fork (leaf 0x1822c456891) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b633c6588b)) (.fork (leaf 0x1e61ec3a873) (leaf 0xce595242))) (.fork (.fork (leaf 0x101147) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1c62ac51883) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1aa2644a893) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x620bc1682b)) (.fork (leaf 0x1722dc5a899) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ca354648c5)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b235c6a859)) (.fork (leaf 0x19e2444788b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x11620c05803)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1e2344678c9)) (.fork (leaf 0xf21dc39837) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1722c454889) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1e639c718a3)) (.fork (leaf 0x1722644b889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x2023fc4087f)) (.fork (leaf 0x1f62ec5989b) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1822f45a89d)) (.fork (leaf 0x1ce1bc33827) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e636c698c3)) (.fork (leaf 0x102a03) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1a232462889)) (.fork (leaf 0xde1ac2782f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1f63cc718b3)) (.fork (leaf 0x14227448821) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1f636c6585b)) (.fork (leaf 0x1a625449883) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x19631c61883)) (.fork (leaf 0xf61ac3182b) (leaf 0xba56d236))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e23a472869)) (.fork (leaf 0x13e26c4b88f) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x7506a)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xea1cc32855) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1161a7) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xd219c32863)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xf21a433849) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ba2f44e895) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ea35462855)) (.fork (leaf 0x1922a444809) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x5)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1a233c6584f)) (.fork (leaf 0x1e61ec39863) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x1722dc1c837)) (.fork (leaf 0x1722d454839) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x19e324638c3)) (.fork (leaf 0xfa1b43582d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023c4778b1)) (.fork (leaf 0x14227c4e899) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1b235c4c859)) (.fork (leaf 0x11318f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17e2e45b897) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021e43a859) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023e47a8d9)) (.fork (leaf 0x10f1ab) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1da394718a5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d644de896085472d4c0f18292853f24640a841c5838a2d320ebc0ef021e05520d9c1d703650a7644588de853304cc0aa413982720552109cdfd042637fa118c23116a509de13b8b56852f09f40e54293845a2d4a148c91f02a1025e04b8b510bc62d62147c2cd058e0532139c2d904e507be0ad81e303de2d4436886b2851b2d644478958846f08dc5de823085172584611895e85132d64574890112b10a1e5398285837e2d32141c7b90e622152140c8e31842239a13fcb61156630c4557427d93da27bc0a8427592d209d213dc39d070a09e619c833b029909de12e894904eb25b40aa427385a20532044c0890ee109be04a820484cb0f2c1f38ad704c909a65748b5884cb21bc5278a1884c723fc481815084bb2d5c4a281331291096e271877084ab0944129c331065a0532128c2d30371093e19b8335029909367f78ffe836306c4730424b8362397a124c1b11cb9091e0d88e5a848706c472c40fd81fa35ca11ec0fd1ae108ae07e8d6e845303f46b6422781fa35aa0bbc1771ac908960bb8d62844705dc6b0422182ee357a10fc1771ab9060e0c18d46843b060c6a2421b8306350a108c1831a81080e0c18d3e8403002c69b41ff8342337a0fec1a119b907ee0d08cda83f3068466c41f7832232f20cbc197195907d60cb8caa8333066464f41a3833232720bfcc8f034605fc64041f3834631f20f8cb450aed07765a0855e83af2d0c15541d3967e0a7a0e7cac70b7e1dea0e5cae9112228f20e3c90116b106e61cb8384836722545ac41b19caa000472b41a783762d320cec087010100a65aa82f500520bf20cacb4b0e4a2fc43914193996a32dc0c3c5c1169d060e69d815b1a7905de6ac8d5b029f2d340a78b510da505d66a48ba91a9505ae6ba8d7702d3061c5a640fd9ace057c6b440d18c2a03445a9409b9a4e349467c8ba48017002c6908d108017069c04d81a119c2067c669819d1986065c65980fd02d605d40bb818302d2002c7fe8ffb1885002e0058c5082d305a462f4183832631a20bbc18318ed05d60bb8c8682d705ac64b40fd832a329204dc1a1033e06440cb819919ea33dc6718ce519be333c6688cc5197e32b464f80fd02fe05d463f8c8118f631bc04d8c6c81fb323c64480fd1691069e0d0819f0322342c6868cf9034a33c466f8cd1197a32d45c78cb6834b33e46718b9b19c9068e0d18c6b02ae31b20d1c17518dd068666a815d19ad067e0c8819d198106460cf81a1032205fc0ba8c911926322c63f8c8118f631bc04c8c6c83430664650419f832e32ba0cec19d03320654651419d832e32c20cccc990006326a0cbcca702b232a20cac16b032232520b5c17702d632120bbc18302ee31d20c1c1930306319a0c9c193032a3fec7fc8c40832b002c627419382d231720c8c16b02fe320a0b5c17702d631ca0bbc18302ee31920c1c18303223fe47fb8c3e8323002c626418382d2316a0bfc16b02ea31c20b5c17702d6318a0bbc17702fe3fdc7fa8c3c82ff002c625417782d231620bac16b18c205d40bb8ff31fe230e20bbc00b188d05d60b48c5482d705ac0ba8ff51fe630ea0bac00b189105ae62b81699686314a005cb3f188900260048bef0015059e0048bed001505960048beb0015058e0048be9001505860048bdd0015001e0048bc1001500160028b7d000d057e0028b7b000d05760028b79000d000e0028b77000d00060008b750005056e0008b73000505660008b710005055e0008b6f000505565a28b4116d1054e5a18b3f16cd05465a08b4516c9053659f8b4316c5052e0058b3d00110526595800a828b2ca400541439606002a09fca85001504f653e800a8277276400541399152001a09bc8a7000d04d64528006826722840034131913e001a097c897000d04b6431800282572184001412990be000a093c85d0005049642c80028247214c0054121909a002a08dc84b00150456379800682271bc400341118dde001a087c6eb000d042e373800682131b9400341078dc6001a080c6e1000d03ee355800281f31a9c00140f78d4a000a079c5fd000d03c62fd800681df17e400340ed8bee001a075c5f5000d039e2f9800681cb17c400340e38bde001a070c5ed000d03762d0800281b7165400340d98b26001a062c591000d030e2c78006816f163400340ad8b16001a055c589000d02a62c38006814f161400340a58b06001a051c551000502862a68002813f152c001409d8a8e000a04dc543000502662a08002811b001c29f80048117001c29e80048107001c29d800480ff001c29c800480fb001c29b800480f7001c29a800480f3000c299800080ef000c298800080eb000c297800080e7000c296800080e3000c295800080df000c294800080db0efc004406b877a0022034c2bf0009019e15c800480cb0ac4002406384fe0002030c2770011017e13a800880bb09cc004405b82ca0012027c161000901360ae80048097056c002404781560012022c0a70009010e0528004807f028c0024039813a0012016c06f000900ae0358004805301a4002402780ce0012012c0610009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x39e2111c3bd1d0d08861dd8e94836306c411082f91c8908861df8e528423092c10882f91c8508461df8e5083f309240fc82f91c8107e61df8e4e83eb091c0fa82f91c7d07d61df8e4c83e707cc11581991aa2088a0f9c16b1af9068e0d18229044208446a741a382d635ea0c9c1f90746064c0fa81a303e60f02223c6cb169d11167ce8a731f3d110e79b839f1e6911064e58b58887f13dc19f443d800222b4446886686030e74180432582b202bc04a8080859b056c166431d94962934192831c862f26f44e583350715043630583168057068441f4025969200ac012810c8877191c5fb864c88732d3c3bc8bf90eed10de3d28b50886b1dd45a744338ee62d3a218c779169d10be3d18b50885b001c42a442b8e4e2d2a1a9c35316ad10a6000886682cb05945824427800a22aa0b3c1670a4910964018b5288471ffc5a9442192962d5a20fc96116b110764ad8b588833258c5ac4415928e2d5a209c14f168a1b52208c94916ad103e0b089dc86ab0d545ab435786ae2d5a1adc35b16ad0d661ac8b56881b057c37a440b82b2020217ac2f516a910260ab802e838307045a642f385e62d520dec1bd169906b60d68b4a835f06bc5a5440788d22d7a202c15b0d6508261048b508417082c5a84207840e2d42106c20d16a10bf617e8b5485f70bec5aa42f785ee2d52201c71d169510063928b4a87ff1c7c5a543fd82ce2c7a1fdc95f16b10fe64ac8b5887ef2abc5b043f595662d821f9caab16c10fc64028b5287df1dc45a743ed956a2d821f5cab116c10fa65568b60820b04145a4410382062d22119c23316a508d611a8b5285170a2c5ac43e782b216a21f0c80716a5086e4008b5283f71ff45a94199843607ec697809b1a622d246888d1519fe066467180d119c907ee0fd8d1087bf098411c430f9e2a0c3c78b41ab83562d2a1eec0cd019205321edc8130b7e1922144cb5911220a220a3cb4d0302051c0d343d9969a05040e481c487ab2d24135805102050f4e4c0898316d90f061e08c8c83f707ec68c41ff83fe3f0a1e8c1ff1f81064e0c98cb887470e8c66443cf969e16f41e6cb4f0f5e1dd21e4cdfd0f6637fa1e3cf1512de3c5a1e2c12506510f0e002815285f338ec0d08e3884e3382c7068dfd1bfe37c45df8de8845f0be45aa420190221ffa0fbcb5505fa2e0417c405980b22d220e1c1c3169907ae1c48bcb070506964b5896716d906865a482711699067e5a9823f045e06460f681eb0299060e1b1896f16ad05f60ab855482ef2d3c3bc8c0d0ee905d65a78ac501fb1afc3b840f59216241c0a8400b82ea0f0c07e8177032e355c0c181f702fa002c0c8819f034234dc69c81a501ea33946938cb70c5503d665e8cd10402338c6928cc501ea2d22100ccdf199a33746798d071a2234720bec17d19da080404d8d0283ef080404d81f71a0e347c0058d38878705ac6c041759b2a364c1e18d8302ea36121e1c1971aa6089411e821d82d635fa0cbc21d078607ec68f819703ee34221e1cd3503f6346468841fb832e341468181a5033305fc674419782fe05f4677417f83f60f0c1e2819703320f040bf43c5832632ea1e1c3a319950f065a48c8900b2322a1dfce47000e39221dece81000a3a0a1ddcb551d1e0b5c74843b996923cfc1dc8f40876b2d541da8f9314d23e521dacb4b1f2612247ca41ff9f7e0d147de41fd9fbe059c7f040099fce00247f441f782fa33cc0ff83a3033e333a0bec1fd02fa064c0fb417d874633320b5cd7502fa35d40b58b530df635da0becb4b1aee05f45af43b196b239cc4498e74840b08145a843ad969e2b141d5c6c70ee10e8e6628097198d0e866928d270d3e1a640aa41bf9d823b5476b8ec71d923aec5ea8eb283771564322404b969a06ec02581be872b05540ae81528703156c393437f91da0dca1bdc5b90ef50de63bb8b4e86ef1b1c3bb4301873e0e5c180864886e723cc0aa4137826e04c450c4371829e025c3cd820486db286c60e8a1c86d7250c5ab43698ede2d3a1b0c3270642054a1aecb5500760c9c17b435196c22aac6158ab2841f083c5a8434d89a62d821a5c72116950d1e0b486fb16a50d1656c8b4e8687033c1d98386868311cc23e8b6a867f22444b1422d96a6077c0c6851704c208b219ac0b51691016602c8b4c817b02e405e814c865b0f941f1814c86572d5c4a48c1d12950ca64a28b5682732d644b1813912b10c9634d869d16d90c765288a4d1496293c0aa86950d2e2db218dcf7914a63dea11bcb5304ce05b411b42199bfa08646ff43198d421a8c5b643178b661912189c7310e6e2db2148c92105210c4640c87fe861f25fc4bc8154860f2d3414384a1060b2eac0e0403180622d52181c95d16b10c062dd8b5685ff36c46e342ef929a2d5a176cb5f07ad0bae4b18bff12c10b8e1178b5285bb29046108a4485b72d24133810c85a31bdc166c6bd0d650b1e5af8be108d1058e7d381631f510b1635e815085872d24130810c8273039409c42c196a6097c15142bf969209ac08642bd821a2d2215dcaaf18362ad215cc38717ae0e0a04bc09716910ade7758efe856b3d240b08f4a85673f241594127911a049c52142ad855a3f4a159c2ad1fa10a665268a4b16d903b60768298856325ec5b642ad9f9a05947e742ab97b60e2a154c7610ebe054214fc91b053d0a9e0848154854b)) (q (ReplayFast.packedGroup 6 0xae2005c1fd08ca151c6cb8545048a002a2a3c1f3001515160e88d828a8727947aa41fd9a92111c6a541938a86064c2ae81fc8a872d2c5aa81fd0082064a285c50b16a9110e2218b548a673f7400442458332065a099c2450a660fba097c133025e107a217c42f16a11506099812f083100ce019840886b3061c2df83588a7f2fd4323453d96ae21c4219c5bf06510bbe5fb82ee809314f45fa8432806300c4024840888672d3c3d684328a7b2d3c3d686c506f114ee40f864c84632d4c4148823046205b45a5410f87de043c21a43a98a760ea45aa453b936a2d5a29cc037081114de06c80c30c8514d64ef83f681030254040450796a6097c28340e587f2141420c80e502a9068e6d581db1b5905fe7848f1a813705fc04d81a28a6708fc2908b4e8a633a9c75d452f9b561cb46d641cf9046073a296cf7914c63dea0e8cdab03a236b2295cb4b0d821cb42004529843a08f2293cdd31bb503ae07980eb0821077e0ef81e10299149620c80e507f1148e35a84048a3b1eac28e443796a21eb421b45218d8e2d2a28fcb4904ce040a28ec7b116d914367868f1e8a17398c14d8e648a132d4c1338507830a0a4a254c055095114165ac8885083204d447442a384c20a8a280c88511d113fe1cc8384816f0ffc05b840089fb3dc47bf41838306054a27dc45707720ab422c821d056608f227cc6c7080513de3d7815489e309845a444ed9bb637c2275c5b507cd10be3d785d7085d13a62d883e684672d4c1498bb10465139e2df88230c8913965ab815504ea16f421044e381b2030c32344e187de03ac1bc44df91f223d45b640bf89022d2c3638a69143902ee05d80bf0299136640884bd1011135e5398406853721c414d8b5689ab269c4d7829886e70dcc3df87c309a90dce3dd87c30f8a1efc1b98b6c89ab23dc0aa44d394e6127c46f44d190da10f2267cb55090200f417a420984122eac10544378d9e10da0e4c1c9064113365398406898707ec608842489830c74257855b087512fe434887f085112f637c86f702a112e63898715142d12de07880f308590b3637b82cc88671b1421944b593c2278c0a844b3830a05c45a58811068e0f82136c9e104d912be5278a5102a90c460c2817116960d1c1884305969a0c1414244ad85a602fc253426d90d610f212cc25904da2daa254c033017e05bc20441e783d2079c0a641cd839207340a9403b969600ec0e681ae894f00d40c4840885cb0b94173814c894b279c4f4815089471d145a744a1911610a2096cb55135a0ea45ab4129825204b451e44539de63c2a227cef31e0d11367668ee288973a8c75b43bb9d463af217cc2f9077511267018e188783380c70f43bf840237b21decdd71bd90ec66eb8df283ff07fc6e3416b82d6368a1cacd891b450c9e0b58d9c848736246ce422183ea0efc76741f583ea0ef475c41f5864e07d411082431cd50c9e1d88ea483eb0a3c0fa84531c610a3e113844f1c35089e10f844d1c09087e100844b1bdd080610084491bb108060ff83c11b9107fe0ff82271b6507fe0b5821f1b3d06760ac8013049e06720b5c1ff02d6362a05cc18516a605c40c58201169500be007800d02ae014c147802e8103056405c808703c20202141c81d000e0a0a190c32711e223ec190839485a3056c4f4875f05a1126e424856a88c7274c2c043b594f215fa150cb190db1093658c857a8407147c150417f82fe118a0d1c17f1a2a068c1da8d2c83ff05fc101824d1a2d058e0b181fe88bf058c22f445788ae117a24ccf771f0512567ba8f8289273d6c7b444919eb63d9a246cf310491122e7898f2489133c4479244859e263c8a23fcf111e4511f67758f0088f73b0c76c44799d8a3b62239cec51db511c61158eae836338940d8446f9c4e06c2236cdfb1c1d11ae6fc8e0e88d337ec70844679b9e378a005c00b1b7d11960058dbc88c73454101417f88c605fc675446399ce3402004cfd7001108f67ea8008844b3f5c7ed421d9faa3f6a0cbc1971b4d07ce0cb8da48017065c0058da8833307cc6c6419788c6087411e82250332065c6aa446383e63642230c1f31b1d00267ec8008855b3f2c15641ff9f7607fa22fcfb903fd0f467db83d088b33ed41e841639f22058a22bcf8f02c50e8e7c683a287733e2c1d1424b9f12092a124cf3d0491091e79d8246856b3ce415a83b91e850ad615a8f4c877f3ad41dec3b11d4108ae738822a845339bc11442239cda088a1ddce6904410ec612183bb077a399c1d88e76877b0ef474243bb87763a4a0d8ce370361084671a821083f338cc0fc42f99c5e07d2121c45304860efc71682f91c790efe1df8e4a88a7385c227ce01089b37ac225cdd5089337141e0cdaf044f366c10fc16b1b0d080e69581a282d70ed40b58227043e3534694820282d705ac6bc43b59a2609366738cfc832731ec0c941fd98f2064a004c24d001207f47f2400980123fb2126c24d076a07f47f143b580123faa0b1c1631f4a0ed47cd416382c63eba1d1c3a31f460ed47cc43a382c63eb2125c24b1f420ed47cb424b82c63eaa124c24907723d1a124c2b51ea1091e12383b91e89091e15a8f4e845708ac12383b11cfd091e1de8e8c84570eec74d4229845208ac1d88e7c84570ef4745422987763a62111c22304520ec473d4229877a3a22111c3bb1d2d088611082230762) (ReplayFast.packedGroup 6 0x3b1c1778ec8861b0c34185822e8c5f26ac33843cd879a18ba029c05900a62392021c35300860d6a338c5bf129d19465ab85bf0ce107e632881f8844f194411342118ca20842237c65108dd06c632881b083eb19440fa42218ca20882338cb57158e0ca2337cb5304be0a4a066c0cd00a210220b3c4dd02cd19b65b08ac712020fda163c2df093e0b1a335cb611626244c1f94669878e3c12293ce0b04e20f2429346678ada2d3a332cb530a9e2e5c28346639b561cd46d646619d8e23ec764465f9c1237441de45e7816e179c200448389062d5232eca3d186628fa32dcac30b0116762ce8b568cb300140aa404d96a20984105804d040918a62df86428b3b167413b42c396ae25a4314404596922d4404982610586011410546579626162a32ac7510ea60542278c4f10465194e5b0862b07e51946715861b1c51065e0cb8d991b4106765288b57095e16ec13b40af815e067231ec74f169d16ce2d983e68c732d641fc8c27083918de22089bd071918ce28b8185047110462088631873e2d52151c2a316a50f3e1e7862f821e0552128c62b04a118b678d8f1d078e3c14227450b9696156c28542b192e60ac2315c91d16b118a643781fc8aef2d6413a815511121062285c0a90695124e3678a4087370e6c5b5446d872e0e32234c46d08d237f46ff8df51bd22efc6f341c9958a285a073c64701ce19120d7c6c71696111c36281c9035d124614c8b6d159e2862124c2490925088e124849083f307e411141f383e636e20cbc1971b75124e2bb8492845715dc7b242298452142c1158eb08c4708a4756462184523aaa123cf2f048d17f606985fc8c3f03445a4461d81a22d2230dcb4f105118660688b488bf301f42fc45e19106178227fc48109fd01260248b4e8463204c11844d193c2134205fc477017d129e16c84a6833b00340ce403380a200ca177c8f106c223ec17745638ac62d322e7c7430b5a173c1f344c389862d4a30bc7490d761bdc202426d920e09b228ac515068a2a3c1a6416983ca05a43f6829283a70a6c0e9439585f20e522dbc7430b6d18561308b5087db2ba41f64609958e0faa303caed07d518163a683e8867f2d641058af7067d0bae1758b588a6b2d844808ae90a69180e5a785bf10460eb2300cae904fd17fe79682468bfb03540a645fb8aba0bd22fcc4af0d8a28622fbc6bf080917d65278889148117ce5b0851306990ff656a83fc8b972d3c2e583ee8b6f16d42db45f187660e3a2f7c0d3081517b606380cb0299110e2218490806702c40b7803286cf0d9c5ac83c716ad15e678d82b58af23ca415a45eb9b560c4c6d6411982322d22104c20916a117a63248bf10c95179e089815486cf3c541b38f168bcb349c69281191691178e56883fc8bc312d443484288bbf3b1c5ea8ec88bb7245c5ac45d980ae2d322d0cb4d030a1682280c9bd0a0117564d589a28ba72d4c0fd8c0307e1173630685b10e8616da2e5cc1306d10b5e16b8b548b9301a40a945c796a2379c1e485c59be2381a219c43316ad170e488891502a116de48a85dd07cd00d60c7800d05b200d42db42719c1a09c46f38df08b83032c20445b7829a02f420445af8ab205f22d4cdfd0ada37fa0d6cb4b047e06b22d3cb55045e2f0c17b40af815e02c40a645a59e3e3dfc7968f71048e168e2bb8f628b43127c0d3459f852a054a1abcbc306ad16762dd81548b37189c31281508b33040c5ca81048b2f025c1fc4595937a0fe214dc29b16a9163e039806f0b1e2d4a2c9cac313be16322c8c8130b7e19120d5cb4b090206aa2c7c811097a108a2c6ca191816287a2c5c75915d62ada2c4c74d169d06ae01e81aa8b0f223c21441c3958a2ada0e0cb4d03822e1c0e143a796aa0e9c2674585853621ac1a94583937a0cfa2c0c9df15d22ada2bfc50f04a1151e7598ed31d3e112a0f2c54703ca2d42027c1ab009e06b22becb55052a0bf227fcb4b0d8e29a41ff44fb94d2101c1658b54891b094c27f446196aa0bcc5e682fa80bb018402e828485df057c0aa41fd96ae0bbc20a419983fa36645a68b4b1b0a07440cc8da11b69111622284fa8887110c246424b888a092a15ac44305690be60fe8460844f142c17c42238a16088a0c9c1fd0326089c70f42298a1608a2238c50b08e107ce0fe81f28af707f40cc416b832607f40b5419783fa065a0fac1fd0a16064c0fa43bf83fa064c1df421f83fa064c10f4221832607f428582211dc50c9e0c981fd064d0a3e0fe8193051d150e0c981fd044e38620ffc1fd032607fa04dc1fd0326026a100c1fd032608046f944678016119a22bc44508ad058e222816288bf111422f43a3888a0e8a1dcc4450771124e2a184928923150c24842478886091a124c4431e6609222bcc5431ead15de2a18f588aeb182c30781508ae72ba45ac418d831a063c0a6457184e237446ed456d8f861efc0aa456b969e1cfc2b4c7af02ed159e0aa84af110e290a29acac30a690d2e5a5842b18160d2a2b1c1bd176a07122b0cec706423b22219c9ab08650b3e16782d50299157e5b0875915da0fca2aac5d70605154e25789df05b9154628b82508a9f2d4c0c2823584be08d22a6cb4b0ab2208c1ff454b832607f46cc81fe869f21c41a78187065114ce1568459056614ca2a4c2dd11220a645388a3c8a8f1d1c5a7446590d6285a122c441137a))) (q (q (ReplayFast.packedGroup 6 0x16722d9c60b0b6511be13c81ea855726ac15540af80260054057403580e601dc2f0400f8022003c01a422988de08a20d8c1b1045111c62378470855b06c42384225855a089210ec2ad043911f636b847c8eab1b5c77e46db8dae3bea0f9c1f30db5065e0cb86da8423388c10846d99b6e1b62210c42116ad18563a686148853278421447058c3a1c1233ec67d16bd0b1e1638b5e8bf3020c2fc472385ae22c208cc82702311ade4f187228a871d544f186d10599089e2a182268bc7294436686768a530254081420585aa081207ec0fd169d13ae2ee84ea882726cc2f143fd8cee291c57b837086572b5c40985bf16aa0e7c5e583970b220cac19486d504ea28445038115148e1dec4aa86830132237a106c26b06e108160b786b681ef03dc3628412823326cc1fe4093969204640494039840a00e410642ab873e0aac37744f78a52109a186c4f7045d0c2e18584f706191dae70383c08c7b1dac31e477d96aa0e7c17a803704f21bca3bcc275095e16ec4a747779e063c22213c275095e109c0aa42a98552196a3bac32f037107e656b82c28327064c0fc4773895e291a1dac3b510891dbe04f815089fb3dac7ae831b09f90bfe17f83b086870b241a145439ba2150a3b6c44103d50e2e5a9851303c60e2a213c88910de109a0bfc17f048d06660cc86d88dbb3b4c36e476b8dda381a3b4cd27023a34923b3c26704711bb61e48de8889311241134215842a1bb23b2ca4f110e291a2b3c08d00fe022c2b342179bfa37fc2d48217042a0f0a3b1c22b1ee11d76020864483e301640f84741847608e2224c3d108911c8e3a087228e7b3b1c76486610a510f361e686fb8df619122efcd8516962d346cc81d10e79151e36e85df0a8d1d6e75d87468eaf388410845c9805a17223a7cdb50db11d1e76886dc8e7b090c17f45a59daa11fc36b84431df6125478685a48e770bfc6ee43d185fe0ef2159c3d105651136225867108991ce676886dd1ded1ace2578a428b8f37742e345a58b4a1112002c0050741171e6f385c71be21aca39bce1d03f11cae17f8ddd1be11c963928b548e4f17f411c472585fa2e1417d428f851e089a27ec4950b4613f4222450191e21402391c6d10bed02c602880b1094d1c8612685648e3f112c22646058e821d0c0a845998b322d22208cb61158e181215cc3870572104238ecb6107950eae5a78ad707551aa66fe86a91bfd18565a981e50e8a185414941bf96b23c0c1e381be8e2b11043774713910e23c4470470f96a6033c284455596b225b42aa45b38eae16ca386cae116d91c2e36385ca8e13033c151470783ca078c21147058c260a8c5a443a3981e0e8a1e7cb4f0b7e1ab432280ad079d1c0e0a782048df702b432446f58b7e03f656b80fc8943183c2ba826309411bce1d489ab07091bc64d586448b6717742d946ef875226ac1c344a190d612820dfc47f037e110c24a46ed8d52054a32dc9010cb50e8e03f808b0d9d06fe7598ea9037e3aec36b85471df60e8a375c07d01061b3a214c86b111a10a2374c2c30b391b9e43583288d5b1ab45aa46cf895e291c16e88870d9e05521d1cf0d0dba3c7c77b83a28dcb12bc16e46e390d61a0a370c6cf05b91b7e0ae81548d772b1c5a746ad88760104355c6bb0c911a9630d843a8c87029c321454b90d610ca294c8f102a90e4e5aa839316d60bf4036838e87473c242ff8f1b0b460ad47b88f611efe3dbc22f8f7d055a0e8c294845988b20aca068c6a501a2152a222c6ad08891136355844c83270344352819288fb1aac23e42b78d560ada0b5c0d102d50efe06886a5077d087e06886a5043d0c9e0688326851f0344352828e8a870344352854283ff034435281fe8137034404d42ff8d4a0bfa100c6a501a20802233c6a508cd002e352800b1b9e3792156c6ad05590ace35682b28dbb1aac77346db8d4a373236cc6a51b951b5e3558ee889ef2d5427b82fc8dab16fc40986bd015a191235ecb5510260f6c35e843a8a6f14dc47046d382b609e2210c53704ea055409884208d97224452346c995ee18e213bc10f04ed1a561c28b9f071913de1d48694820b1eb427b40938126041235ec0410d770ea417a46b7806e033235ac3dd0705075e40989ab0c26075a08ac109022a290a110cb55073a133a0fac6a50d5603440fa844d0d5e0882299c6ad08be14ca359ce091ba60ef2358c3bd07830f040fc46af8bbe3aca356cb591f8a2bdc7e346ab9dba1aac76e8b59120a3b7a355cb5706663b7a138cdf704e10a9e03e808d02022d3c40983ef06f216e415346a98f66085c5a841d78ed60f6c32280ad03ad1a9e1f781d708691a966e081e51b8515c65a88de91bea15c2351c5a31ee11a8645688af02a11a6e4d5894e8d2f112411340418aba01045a5423396a609842f682328d2b01043224693949e1632348cdfd042a37fa1c5cb5304c2033c119438987162f4c1c4466583ca306c5a9851b0cc91a3e5a985170cc91a361d980b5070d1a2e24184068d132d7c1e5468782a2170c214467f867a0e0a32fc67f01a3338c67280d1169118f66ee8df10cbd07960f2863d16a51a163108ebe8d071d243a581508d032d7c288867c8cff026c688467d82f219ee24084068cf300dc5a5855d069519de5218c2314890e6e0c0818904f10e4e1c9839a8ceb3b1c1b08ec88ce707e47038e1c8ce3) (ReplayFast.packedGroup 6 0x7542b141d38ab610ec062834a8367130418e85bb0bd101961d9817500ca0d2417481d303660c522e0c39d02e914f62778340855f2b5c29e42038d86294450d41b38366080c15744358a1e018c1f284348acf13ec50b456582e219ea294c8110d06108a033c5c50e6d019603280670629148e366852289ef2d240c48181029a0f74294449b87661ad222ec1810299116e02a84ac886b02ec13d44338dea098a074cdd11bb603a45a743eb87d630dc1f444219026184c21144059c0e08421fdc51916bd0f3e3d7837a833f026c68841198232067c2878b5e844b291c6078a42833f067c5b0890116b1067e08c819f16a21e345af85190449046608c8b5e878318843d343a78e4207c21d1c07d0d8a03721cfc76d0c710c9608e815283af1e2c368826282332d2c08c848116a90466539819f16a22d3c39f832500920cf45a6849716962d5456b804f05a604644f288130dea06d45a48695073e2d641e7860f04c50466614890b169e2b5c39f849f092e29cc40985bf0dea184c0d5856b0b9610d407a86a10b22075c04c81b5110e27fc47284d306fe23bc4c889c302321472192cb51169e2d840cf875915d627ac3368b58833f0c945a98513064a0e8c7d9819f064a012447e8b58833f2d545a78b5f05a6067a1d1c325009224045ac432596c20c944808b5886573b5423e432596a22d845758b4f0e8a2b1c1fb89e4861b08145a44169819e099c0b4430b87c60642181cc0707e10b8e1ce86948543094c3cf422596c21d6457586bb07d50026112800885130fec60f8302835706ac5a7425d816209ea0c9c3c10dda064a11ec51d06f105fe1118ef702fe13f2110cf1b048d08765a985fd058107e605a85f0837f188c75f41af83d20c920d5c5bf1026043a0bac3dd0be103de0038b6c806b00d40aa404996be2d2c027804881d30ec431e40bd8c4e18942cd84b5014721ac2c3404f96aa0b4c11040498092028c5af8b4b0f1a013c5a789e507c62f8c1f283cb169a2d645a480bd112210a440985bf15ae2d54169848114e61e8410283dd03f209e43be838503d6178422084d311d202ac210819d0d8a178c1b685750655037639f81050ef502f624f8b4c80a71ae4202404f8092028c5af8b4b16aa12045398613135627945f1845b079611745a785bf1026164436a830d00820bd41858b5908522d5430989ab0b22010456b89bd11220e5c19588e9169a06740d7836c80932d7c3c680bd169e2d7c5a9878d01ba2d3c2df8ad716962d7c5a9817901462d542408a730f1a26ac4f283e317c60f9422d842901d203dc0f281e303222d4401b81b5009208bc1e7861b009e0c845a485c116b2224402940f781ee2d2206ec0dd02ea2d541698b5303c613247d9819e82eb05d45a440bd96aa02f45a64111822209d20bac509169903de5a985ed0a122d32074cb4b16a605e430e86110e0a18345a48b5102a21afc2e5861b046e2d3206ec0d301aa0cb2051cb5f16962d54240878d05ae2d3c1f183e508ba03a426484c701ee088405180dd10261d342df8ad70f621afc3b840dd81ba0ea434a8b4881bb0b5c36a81aa815b2ba436540a385ae08842df8ad716aa12045a985fd0eea1df41c182e30ca20974220861b10d6028c3248645013a02b432a86a6814716fc051865502ea054406e828881ef03a45a780f70e9a2c4c32d8b5881ef03a42648b5f17c60f941f18b4f0f1a2d2c07b8b58835b087411e40f794e61ed45a88233169103a616b8b5f169603a41108b4f035a0f941f18b5509021e3407b877d07ba2d2207bc5bf15ae0b5c5aa80f70c321dd4194886b0dea15d207bc5910daa03da0d5c5bf15ae0b5c5aa859101ef010404e81dd05ea126c1cb88b7065221ac39140e9835a2d7c5f1845d13ca2d3c56b82d716962d542408a730b7e204c30989ab01ee00f426783a703ee03a421981ab009e21ac22381bf093e2d320dfc8af184a1a0c3bd80eb09ee2d6207bc9ab035a184c5a78b5f17c6279416b8b4b16aa120453986bd0b221b54020809d03ba159415080f7169e0b5c5af8b4b16aa12044d586130daa204c2df8be313ca2b5c539873f036a06fa07bc8ad0d062d644d588130b7e2b5c1d1867701ee1dc227bc891022a13dc19088e1014e029432743a395ae29442578779141a03bc1bd41bf820a1dec36286bf02aa173c35041b58746159a0d6cfb316be11741f283e3169e0b5c3c68b53035a2d4c5af83e507c62d3c5a5878d036a078c1198b48836b2d445f18a730f6a2d620d6c5fd033e0b045a6419f9c2a3a7c6c2857b032e002c5a583e507c62d4c2fe8dd11bbe11a4156865f072a2d543ba8eef1e4e2f8c18d83cb1eba3dac5a88de7079237d470587570c422d342ef87b7093e074434b8eb30e9e3afc2e384730e6e0adc0df40bd96a611741f283e31696120401e80bd033e06b40da800e8f6f197c2ef8dd107791ed62e6878b0f671b4435047b18c3215d43ba86f30dcd1b5e45686d70d410f7e2f683de8ecf17b43b347ad859217c237acb4f0e92204c37a47a98136090a3d3cebf0f4b3b5436d47a39e06113a3d0c32f0f3f0e5c34a479d812a102a3ccca51027108d656b86e882db2d4c0b68234881f0dfc20740fd969e1d2407e47938e8e1b74330844b0b521a5a3c6c50f16bd1e2e57a88910cb91a767878f1e881f1a7420746d78b3616da2f0c08300f6)) (q (ReplayFast.packedGroup 6 0x120417d8b4b13d60a6c0238b4e815b145c5aa82d3112226f4574891300b202b45a4836f019e17c2085cb5f08ee2d4c5a68b490a2e05a4085447796aa22bc5af86f9169612045a681711226027c44889bd09a60b4c203850f13ca0fb45a743f392262d4c57489df03862d3a0edcb5511be23ac0be831f03b5042e1ab8b4e815b26f45aa82d313d6145c457891300b215bc5a68b49030a099c2e080ad08ee120c2408b4b095e16645a740ad95d2135c1f98505015a072c085815487e72d3424b841b034d0dbe5a480cf06de147c04b83f887db2ba41f68c1707e51af63a3879311e23b1a2ebc6c10e5a10aa2d0c14f0b410ac62eb82b112c91aee3d18f1c86ab06942b383548d732d2c25e83fe8d6b2d7c1eb469396be13ac0178b4a83f30cbc0fc463d85a613aa30ec64d0b8b01045aa45b395ee2d62079c0f3095d16ae2f6842083e707cc6d581970af636146c18bb71b5905ce5a68b4b02e61bf20eecb55008207721d9c4b10c79064e0c98b4e84030b241d941d383a62d2a05ec8fd017907fe0ff82008937117424d43a3811a0e8a19ac9bd06690c261848b5e8acb0f945af414182822d32210c42116a513ae2b28b5e87eb240c27543e996c20fd461783e883f707ec5a942bb85762d82254c3370b890b8617084a88ae7240c2d9418383063c521f6c3ed16c1007628782d30f41006600e80190345007e011801f034507562d581d4889f091c78d8f1d078e3bc422744238846033c5a444238ae62d4c4cf86930c3a108c4088b4e8d271a4c5b08b530ec21d7c35046ad93be0fb22b9c9e50d262d844cf89990ae62d4c3498b610dee1d84350457387e615ca349cb5f0d251a9e40c86fa8d270f8c1f283dd1691057e0af830e84d309a420c452996a612f4294467b90462d3a1c4c0fb0edd0cd62208335071119de14d835283073c5c1b381828cdf1d3456283f48cd72d2c40c85fb07fd076e02082f6839b2d5c1cc808706a506560a981cd03b6065210dc4810b4d07ee10d8c1503f5173e5ac8af50bae18e22e4c14f034d010e02185c906b5157e5b08b131226173c61a855e8cb71d3429ecac507ed13ce279853c8c7b2d3c1a284ab06d21f0c105460d96a606442f685088c072d7c1f245e196be0f2a2e2c087035d17065ac89bd15d2224448985248b331b1c5628a1c8b073dfc7b885a30bfe16063bb8f208acf25d44be8b6c8abb07940f1827e85d72d644de82ea853b26f414e41c38e9a070a1d6c58316b107261d68b4e808f1b1c0e4403f807e011a1d6c74d10220eb2299cb5506a60bd40c3875c86af2b144898580847f186c11f864486ab2d5c1ab8354808f2d5c02383570a65149e6ed85711bee149a2aacb4f10461c2a299c047007e0d5227bc49d16bd128e1c1861e8403197c17c8da10e9e3774100863d169d10467bf83b9082107e61cc81f887cf1d2c1f3421f80fa294410f855288eb2d7c0b8848f08ea101a10fc1011431064e10f81928937053417280cc8823117c299845907f606b20eac5d107cd068e6d58dad169a068c0ea434796c22ba4335431183ca19bc2518b5080af2d6444886c8805f0b7c017805716c22d3c4f2841112022d62184c1850bc10ba61d4869480af1a2402b42c58c260c42031c1a10b89015e5a7805716c21d343014057969e2b5c363849f00ae0d1c37c80630e961a0c43584b509ee285a031c057068e2d3c56b86c71022127c1d585b5097a21ac4f28be70acd015e5a48b4f15ae1b1c4088063093e27945f383e307ca126c24184fb0312117417485550e7e0b145a48b51012a09ac02b81f706121662162c5bf1356184c1b486ad0c8a1b540778559095e0b122aac49f17ce2d3c24d84fb030a0f8c5a483e503120ba4017842089372f9c4f28b4f15ae1b1c50b886b09361a0c2a68b55093e159224dcb4f10220eac2df42e984f2126a0a0c14105d113de27d8be6892721bc3494413856e11fa200ca6708250ece1ce827903f10df605d8384858b1b8c2c641b38a5e198c0aa410d90221b1c20041038b7a1dea051c5bd01b901564f080a2805f27940178b6118362d64574866d169d00be16f83fb093e18345858b11180e267c4c7899b13ca0f2c1f2802f07360df413c8b5909f6055c02a8409014615745aa845b103206cc08682c506d900be1eb83e313ca18344cd898f132a267c6038b1116160b7c1fd849f005e0f941f182df07f62d242e08b54805f20645aa81b30aca00bc27d881903662d640518b4900ae0ecc448865b16b2155457a8492805f0f2c4f2836d0d86127c16f8b550aca0f941f189e516b2028c5a4805707660f740ba88910aaa2d4413584f70206101c04a82f1005e0cb22aacb59103216cc57a8555097a074c2bb465b96a209ac27b460d96920ecc16f83fb093e0f8c1f283dd09360e1c1cd8279019a2d5417884068aab2d6457a85548c1316fc1d546078a9a05422f0c517080d0fae5b0874d064b2b1c1f540939692024c19245cf96c21d6430340638b9e018c5b08b59120227942088b4e83ab07540a945cf80c62d8460d860284df09ac137430396c21d34304406385be018a032c185060612ca031c3cb169e1b1c4f2829b15ae285c5aa8be7093e13ec1eb83e500c60e6c5a4805700c9171e220828a8b6f18942db41118872100405b811088bb062422e45c5829e069a1a4c5450e9d0c567c383b885d3) (ReplayFast.packedGroup 6 0x1a841c146098c122d3a302c1ed0c09177e3568b60868f0d1c5b0416d82da2d4a2e9c66f16c1106620c8b588b2b18f45af43c5878a2d822bbc65b16c10e962ca8b6082cf0e940b3405393c6014a02ac8ff00a90fd63a183f48a4701f4333425d85a6143c12e4505867a0b4c28785df05c510b65a588110a090b5623482d483631d5c0d842d58d1606c2066c2d501990d3e04d82f885f72d446f383c90d85006635480190cc60bea168c90116b10aa628b83fb0ba5083616f868c834b10b45ac86130c16183c5a4827d034a1fa43fa820d053e2adc5618b5716aa00745af429785ae1bf2106c1a50dee2d2c305860f16b203ec5af850f169a0f5c14b8a730c7a2d520d2cb5911222d24309842d0c322d7c287862d0c862d5c48081a5041a13242638ac309461bcc2208b4d16aa13ac1028049065a09a61a78596841b1c8c3218b570c5a2d7c2878b5911222d24309842d0992131c25d854309462d441688441169a083431c41a5898e182c307827d0e461d7c5a585230c862d5c03c8b59120218b45af850f1122184c601842d0946110413485250aee156c5a582a906962c24587872f0e660692391c4c716be182c307864316ae2d64480815110d618b428786190de619445a7464396be184c30c832f0afe2d52316cb5f05a62d522f2c0a50c8503962a380e4878717943b483c3074117be229862c885b2ba45ac43eb8a1e0fec1f541e181c612ba048c81d085902160428091066207842f747218536013a24bcb5f092e13aa232cad708c91b761eb8b6087e30fc460383e08d773bc422986ba8c8f18ec20145478c8e237a129c1d1169906e62a387468027004c00682530371112e3a386dd0d5e112a302c0150026144c393438b8caa1a0c3028b6107162d422cbc0c90b2e102a385cae90cb5169e26f85a68c97184c2c8453f8a7e192a384c4a90659146e0d6851b001113e66938d250bca1a643384483890612045a5882309f1199e046866686ef2d3c411837683bf077c3ce430396c2240418144118b461042381cb5700920a6c194468b8a4e1d5a2cac34d17cd140e5af86b117cd095e12b8740890f1a2c5af4183911e1a1a0afc15f030511e65a58559069509065ac88910b29059e1208503090e059a239c47308f21abc75f42438cbe090a2efc5c316b10e8e40985bf15ae0e8a237c20508dd03a60cc80e90bbe197a2d2c62108f63afc15b85a48dfb1e845aa45d591fa1752185cda10e9d03a65a78dd101d21cdc18581e31c251bb65b0832f0be50d1e4ef83468dbf021c205416d83c605b2089c10702260b7236ac89116b111964f084648d971c245a946c9910221a434346c39bea382a1f9c66307e51b0622882848d7b26ac35cc5bf0c9d1ac65af849f059613aa20bc9e514e6105c523441b93ca053c20d8a408d5712bc112465390322d3c34186c70b620fba2ecc57d02a516862ec85a08c8f02ac474462790260d42029c6cd00a50d7e78a835f1e2d189650f8c0d143513ee24f84fa8be30cb42e4c9e5068d17062578a40832737440c94599819e2d222c1c0bf16a9155e2e485f685f71a441e185a8800f001c11d40058bca14bc00281a2804f009c17d41f785fa0ea40fb422f8c3a1aaa0fbcb55045e01040fb864687db09f41f6453b91222bc45388a468a7301bc038851f8d4226f446f41018202147a162c185058a2d4a28fc10906f1141636386b8894b000c34b44779d7611163a386bd1d91067e6e883b1033e177a001c6a9000510467b88499082104f646f813d11cd0a76456829c82f705ec16c8538886724045ac4003879216a45a880030d22054a20cc88912e210621f9c52f0dbe068a1e2c91307d90e0e0a8888b0d0d0dbe5af83e485130a245ac431f861e000c0c142e785ce2d82185cb511bce0f2435842e7894a2b141f4408f810a023c205403385ce00ca11dc48f093a2daa0bec17d05a62d520bec17d07ca05f42888619063e27945a481790e0a2d641b7838507520f140bc861902fa144418f8b4f03c62d24382836f047605e430c8b4900a214e45aa423b87060ebc1db823b169e1fdc1f9817d0a22186418f8b4902f21c145ac8b55040a0c2a1f9c5750d6d08ee30789e516b2097c11c823b04821fc43fb83f30a222d640f1825f08ea2dac27784db0be60cb414f80950e0617da1f9c43316ad0f161e2801d16a90f165a78b570b7e1bd456b84a1078a15d21b7c27900a214e45aa4351969e16e42b5431f8c16183c3098b5116b218640be817916922d3c3fb86b702a20c7c1698b54863f0c2c028853916a90c2e2888b4f16aa00745ab88ff0b7e2b5c43583290de60b1e1f2827882fb2d844f58b5902fa18645b087f10ff62ba41a8865316ae15445aa417d8fe218945b0862704fa0d1c5ac40939a4e024c692416f969a05bc135805107b102b62ab856f02f9011e48989bd0c2222bc02389a316262d4c5a689eb15d2055c5a480cf0159011e4c7804683b7007c2b041c39dee3c3c2458443092a160c222412d8b7214ea085c50903ca132429e8b4e815b2c4c5a9826716be061458a829303ca2d3c562827f0615011e4f2861116aa22bc0858b5f05a604b40238a73169a070c28b80ad0cfa05f45a5855883872ba44898b5303862d3a023c3f3169a22bc0858b5f0c22145c5aa82d3025a22444de8185015a05f446f88eb03b6010418f82c70906)))) (q (q (q (ReplayFast.packedGroup 6 0x25fc00d80310cbe0dd40494053912226f4474854716a20f941f189e516aa12040d086c700a60cdc262824f04e600dc0ed85a705ea14041b0811b0536057401c814f0405014e363889116aa120409b851503d2079c1398157006e076c2d382f50642046c14d805302ee16c434344c196b2224457a838d048112e62928772896f244448a8b4b097a1b1c24f84fb0523155c2a685c283c300340c383ef02ee1a34079c1e101e5066e3098b5f1026016403a81590b6217c45a4817b03de0a442d5412b81420b5c5ac8b5516be120409589e50c26068440980590d8e066c0ac85b10be205ec0f781d5006e166425782f508420a6c3888a1a83df2d2405882b483371b1c45686a10a5212f413481ef0b3208e40a7819b03890ad605382b488db035c355413786ee138409b811502a9118e05480a5080510a62fc82748823127c349440d9d661d6a0eec09903b91006310865287a716c432743c19ba213b41da43bd96c22ba433643bb9bd237c45a88405042200641dccdd107a10ed631e80190ce5070e77881c2870302a45a584bd07010e9e5328a1c845f27945a5881307fe043450e86250c761904567829b045e0c4c360422591ba23644f28224871b1e543c7865c85db2d7c1eb41179356184c40981170c95049605380a50249077605281dc85a3235c166cec91d660f02160c5c508110ae6257841a856b029432642b396c2277c2e9429f89ae2f9a0eec3a703b900ae0f883b500550a460b981f108c61c02137c9e30bed09a64f182cc8437053c12e420382aa12bc10187170819043e2cc8e12809b078c02641038b6a043a075cb5701d6040a0edc21b16a906ee1de86971d3e2d5438f81db03e901ce30788190ab2193a038c07100e606ea12ec3d70d65092e19783970f59045e08b86bc843f37c431e421d88a617bc7908247044610420cfc3c71e0a3c220ccc07300ee0bd414d84b50b0d064e7098b4d169607440cc873b033e18f20b1c26f16a104ae1e585c8824b204c35c410b8cfe0ae206bc627169d01e603c80d71692042c00e8b5481af2d5c16889ed0d122b0c4358b5915d207f413a821f05d902ee75483ba80f301e46f48b5102163c9c18d8b4d0a1e3acc000807d00f601fc33080bb14e63e1c6cc80d716ae3bc41978603024a33e41d0829716aa0b4c34484eb003a15fc7ae8b4b1b06343c2fe866305f2064c709862d0ae206c43ab822708f606fc75482b70f4a3aec3a38ef71e1e160424585ff0446168c24c8e9f0e3e17bc15a8f611ee63dfc1dc8163035a0acc1258f7d1ede3dac1764125865e00041be8b5481af29c4539850f000221ac35d8b5505ae1a2430184eb1696164c06b812506fa131a092c67b034a1304584840081af2d4c0c2821c8177042c446850f01760b5c095812504ba035c085888d01b2029c47084411692131c287800116aa07ac1f283dc81af035c05280c311c21104263838d075219445a740d784ba2d5c03c8b51169a143c06b810b04ba2d5c5aa8001034a0dbc263837d0876204c5a740d796a6078c06b850684bb2d54085801d1691035e5a9868f0a9e035c35240bb82162234287854708822d5416986bb16ae0cbc2364079817601e4039829f16b102ee1f280bb16a62d54169810b169a143c00085fd0eea2d5c2148b490e1e2d3c26586da81772d54575810b169a27b4446850f0002069405d8b55021600745a440bb96ae21ac2c58ac3161e2c242f083e5017607f412e8ac31032164c525831d098210ec1e984b9105a12da12ecb4b0b2a1324263804916920b4c1ee820503d61bcc196844104d102ee05d825d1691042e1608b5100f201cc14889ed169e2b1432b810a85832d3416086fd030a16245a946fd85822d3428780010c0608743a68b4e85832d6437e8b4d16260b0237ec357169d0b062878b53030a0b0400083e50bf9042e03c80730522143c5a68b5115d600043018b4916a617b4085437d85a60e741be46db80ee01e416b812503be1a541d486508d770b4421445ef8bde1aea1bec50f06f90b8601782e11695062e0c58b4c8db30b4c17146758cea2d52357c32b0d5e11f2364c3f307a1194e3d286530d5f1abc75d46ad8d8e20445b083790d1a079c1f18b5e85f30be436c8d9904850c5e220831717b60e1a354cb53019e099c149463d9ba22d3c339863d079237a41e8468d868a2b141a6468b85362862079c5b309ea03cc20e41e183c213d2337c56d0f761f144768b6c89eb16cc27a8a468b7b294425782750b7a1052333c74f0a8a026a2c5cac305a2162a32fceb3034619c4113871e882b2d5c56b8414837715d440c81ba821b04345a5465b8c5a15c20b2c16512f625dc0aa455584860f42233cb4f0b7e2b5c2aa40679d3e2d543d286530ac23aec00f86911d4e1cec033409b81361b646cc87a884a70e5439d82531b050b5623382d483630ec431684690ae206c22abc9e30aad042e4f2810a82d70d3c0b546539dae1b6a321ced70ea911f676b847c8c473b543aa46218c463b02239c62108e5084670482108c7b382439b41f383e63782005c1f30015065e0cb8dde8c5b065c6f043b1832e002a068c0d107610ef606883bc872b03446ee42f98cbe0e5214bc65f05f1026e04d839483ff1b240a8419383fe064a10fc083043d01960c5806483bf1a8414b400d801a077a1f6c3ed16c101be03786528707) (ReplayFast.packedGroup 6 0x2d4457a802b148101ce52583a680a72d444168af500560ac42e0404596be006c0b88b4b102618245ab403996be0f5a015c78f0f220fe200dcb5f16aa2d64169805316be2d54169801b00561e845a4402b96be2d5401c83e507c6006c344859505a62794409804100560cf41be8b5916ae1bd4022405396c22b144f28ae9077a15dc13f8b570c560e5c34a8b48808b23fc19e857504c6055c04c832d0b222d2406486f280572d54169802b0f422d22015cb5916ae00ac2df8ad700920a6c214841480830f941f182d3014e02945a48205003a0f74163827b16ae1bcc314403980362d545af82d300721e845a440399696204c3048b568057204c3048b5680372d541768b5f16b2068440986130036165435889e514e626f4448802b1336176c4cc898911fa244448a854711d22d5c03985c30bc600e45aa82d309020e5c1ae805907b20c840ed857d008200f401b815301ce0cb412e80850712108201cc09316a100ae5aa82ed16b2006c3588891137a3acc2ca8a7316be0b4c4f2848103a2184c3448f5d1f0e3a7c7818d99001634441a78da10cce07cc23481a1102601642608b511bd2196c1ec847100560e5c01d84b90b660514570803915d22c2c3ef87e7133e3ecc6e880531c2623a46ed8d850eae0d746f887a908e61a140af82170c7a0f4475386970d5e3aec23b847f0c863c3478f822309fa091c78d8f091dee3be4778871f15ae06ac2b0403996aa0bb45ac801b0b2a29cc35889bd16be0b4c4f288910c2613045a8802b007612e42d98039065e0e5c6cc800b1a220d3c6d0866703e611a474f865b08e2068402c83d91bd20f941f18eb3093a11d424081d10d123d747c38f0306ae3ecc0228b5505da2d6401c8b5f003616544f286b1112200ac197839714e613045a889bd07c61a24409812b0a8e23a425c85b3026e1a340f38205169101166c287a90e7637c46e883d1042211cc3428045014222f40cd8ec90d420cac37a85e31de20c7c3d2847f1e1a3c7c11184fd048e3c6c7848ef70e8e3aec75380e903261dac346859902ce084c10c85a90726293c34540938da21e2a039cb5911220f8c30981a102ae027c04c832d08422d243028599047e11b40c3800d16a101165a88b59112226f475986131eba3a7c78189a311d226ac1ae8ef102be085c15b876b08fe3a9c75d84011e1a3c7c11184fd048e3c6c7848ef70e8e111433a8e130b32078c022403b814e02942a38b49131a0814384853e80732d645af8b5505da006c2ca82d313ca1ac4448802b072e36640058d11069e368433381f308d23a7c53984c10cb611c40d0805916a20f646f489bd07c63acc24081d10c261a244098447181a1b1c35f86c50076361418f85610f5211ec39d8df10072267c4c780e50a8e23a42d9832103b615f4020803d006e054c07381e7006100e65ac8b5f16aa1ac444883e507c63acc53981d11eba3e1c74f8f0306ae3ecc01c89bd0ade151c0cd86a08073085c20286851ba20cac1e8847f0ed63a9c75d87470c463c3478f822309fa091c78d8f091dee3bc42df804904ea0a6c34d4031843600e2015ca730c262d5c2df89ab15ae1c0c363809280372d2c363861316aa0bb43448b5f05a62d640d08059137a224400d899b0bb626644c488fd1222245425b8b57040612f40158a7311d227942288031072e2d2c36382d310261c1c025868d0b6613d432e84af140a053c0ae810d0cd607140a08295032900c65a88af5071a1adc355841d0b8616e40788072805724445a58915097a1b1c243829080372d541768b59112226f45a586c70c261a245af82d30342204c02c80310fbe263c285804313ca0f8c1f28093072e0cbc00d81751691006e176861316962d644de889100622c4c02c881303421a243ef898f0a16010c2608b51133e27943638093065e07a477884b90b662d7c1f18b0b16223e1c6888d9911d2006c09b814b0a2a079c0ab802a80c72d2c25e860680971b1c09b404396b222445a586c716be2d541698a73050e135c025848713ca14ac27f85c500c60e5c197812f06da02fc31283450536010c230412f944604e2031c23516ad00c65aa82ed16b222444de8d991a22360c3d48b4b0d8e184c3448f5d16be0b4c7c38e9f1e06002c1a78da10cce07cc23481a1102601641ab8fb313ca0f8c1f2803116b222444de861303420164539814914de234c1438063090e268c23189af134e04bc5a58ae116da0c4c08d81770c7e191a097c79905b900c62608b511bd2196c238821d131a22f446b88ad08463b24759847b01260cbc0f48ef1056e080c25c85b31ba2376c6f883bb0d0a1e94786848b025e057c1878031022a1ab2097cf1f044613f41238f1b1e123bdc3a38ebb1d4e0ed470981e30d1a0ddc270811504ba12bc0aa8371025e286210ecb5906ae26f43098b5505a6268c1d489ab135e269c5ab8ef1065e006c0ba8b488407204c05380a507a60e020f4c8130c11024e4098b570b7e2b5c09286e9022a1dea00dc32f00160d3c6d0866703e611a474f84c10cb611c46f48b511f662d6444889bd1b061ea45a586c706363dac7ae8b5505a63c0c0d088131d66151c47484b90b66051457085eb1ba204dc39d82ff07a21a341dd81e303ce11cc70984ad056e18f467c8ea7080211dc7868ef70916160410e8f09044613f41238f1b1e2a3c5c1b3815f06c6)) (q (ReplayFast.packedGroup 6 0x135c01841958a26092c5a4419396b2051a0c1c273065a135c0c9840882cb027c5ac8af5137a1bdc2e1854113ca0e0a048c8130e7e184c4048b0b16222d641f8859915ea22444de82eb07f2039420c8b4912ee025c5398a6f16da099c16d82850a3a0c64398809082c3279412e8a430b720c742f480b11691054e0588708806b1bdc40983a50d1a096c1bb84e10b62045425e86a10069028627080a08297097c2cc823882930f941f181e7065a093c0898106828f1d345898356828b053c0b140ab83162d2c05580a9014a118c24184fb099a23a435081590b6207bc196413f96b2224457a83f90a4a1e6c37240e796b214bc07385ea826309ac5a4412d96b2170c25a84b882472d2c20484a70b8a19e41ff813f16da048c394812d02a904865ac8891102629cc26b8307090e13fc2958635169204bc135822e821b053c3a4873f03ca2d6444889bd0b8612e42d981631691041e4f2865d04ba16cc2dc8b49074a09ac04a83b281cf05540978ae1159e1f040b2400f9026184c4048b130a161b1c5ac81e30a22224402c810714ca2794090814f0ac603b44c38997001e1b340a580990b85003e5ac89bd112223a41f189e51026184c4048b0b16221b1c2cc81e30a222d240f085f1001e10242e2867901ce1cc40aa837f02621242083cb0b16222c4c363851103c62d642cc82391122204c08683ff0b8a03a40a781070ac6018439889e503c614445ac8891137a044c3b284b9148e05544cb8a4d053216e4474816104b6169c279834c826f16cc34640ed96b222444de8813097216cc51483a50d1a0dc450c82a704b603b415241218a2203a2089c5b314521a3450e40e98cba16cc34689e509c20972050c4af0b05014e39d80e88037006c3a68b5f00a62d841eb405381422d545af801b0e9a2d843eb87d90e961d244098b590a1e0b4c08e805302262d545b0801d1691044e09b81430d0605040ab82c680a7006c3a4874b0fb21f5c0508b59023a3c9c5af874d16c2143c1e38f030e7e34446cc834f1b42199c3ed8e130362196c3ab8e9f08e62d547d98de916a22d2c6c1802f0f523acc3428f870d123d740298b5905a6143c19783970c6e044c00e8b4880a73bbc15b847f088613f42ff8f1f1e1a019c09080528287143c4f28ad711fe21ac0fe85f9008209d20a0c5bf10261a0c04c8045169104de00d874d0d122d82090c52f0e5504764de81138d421752050cb5716aa2d7c00d874d16c21cfc5a881e5034201645ac8891028e143c169832f072e18dc089817109020f6426b811d02ae02844748b4906ba0dbc1f1832d07ba023c1b085d8823b1d345b0850f16aa1204169817109ae27945ac8b57072e0cbc31b873f0e961d240f28683006200745a4411396be006c3a68b610a1e2d541698b5916ae0cbc39f8b510e3a3d7418d81471d663a7c3eb87d503ca34446cc834f1b42199c0d0881300b22d2c6c1850b0d8e1ea4089873f1a220d3c3ed8e130362196c3ab84731de20adc7b5874d1f661d2c3a488bd0d4204dc7648f871e4e070c3a38ebb00e63a9a089c14302ae026423c854d169204840a08a67027e0dbc3d089e507c60cb41ee84a9012a023c15e840b030e191432689a7023a1a640ca8153022619620a1c7d916961d345b08b570d8e143c1698397065e1c743eb87d50e961d2434181ab096a2d2c5ac86371122204c2e1818309a2268c4d789a7028605240a284b88287066c2fd866b069604fc5038a0f024206545b6811302860eb20d5c01d169100c65ac889116aa1a842e1854711d2134425c87250b660d840ae803083372d2c5348455134e26bc5a586c70c26068440984ff021a18d409084d5045d051e5af801b0e7e2d440d08059093e051c3a68b6116ae2d541cb832f0a1e0b2c1f18175169106560a2870c8327171427f41899be200620c0c5bf1026049415a80b5055502fe7868ebb017d005e00b8015059e0a820bfc37b02a9052e2eb8b4a8287050c0b241398c4a0d1433b4137917a0b42095c8c711ba0b3208dcec908190116171804481e30efc3b540e99bd237c41dc82108193184c5ab8ad711fa26ac1d182c3024a167205fc7471e3e05fa053c397059205d2042cf1506ca3c5a00cc673003218f2039cde907822d42034c5bf1026184c47e89ab024a09da02dcea70801014e6f48b511d3e1a1403386530a5e18f4753404585d2191201fc3850de60e742f4402b8c3215d40bd86d280372d645af801b07f627945f385d315d22d82012c73b043d006e5af801b02e206240c08b55007e2d7c5aa802b008a00945af801b13360b12022c01d169100fe5b08045007e0b4c1508b48808b2d2c409860916ad00fe58982c480731cec17f402b96be006c0b88b4b102618245ab402596be2d5402282d3017e2d7c00d8189030201141278b5505a62d641cb86370d1200e4448817116961b1c409818b0a162ed430982c516222c2c4f283e308aa0cb40ac805315ae02144f28b59112200ac1a2898f16aa0e5c1278b591122068402c81e70a2a16cc120841b012e1e5c0de820f1692016c01f83dd095200942cf853280a71b1c0398b590c6e2244409805316b218dc36381e706f21e0c5ac8891034213841f78379095e046c50c829b00520bf41ac80690ace0854053841e817f1e845a440a7812e0cfa042ca51140a282c09c854d087a28a413481508057) (ReplayFast.packedGroup 6 0x2d7c169850f072e0cbc2b283e302ea2d22003c19316c2184c5aa8029013e2d7c28782d3004e001c5ac402796ae16fc4d5812515ae009c5ab826d0d062b5c4d588130dee1b1c25e80f501d6040c5ab8b5f02aa0992013cb4b09d61c0c37a80f4800f2d540c98b6116be001c0138159061a0cb2013c029013e2d540c98b5116be2d84344800707c6143c16984eb14e6140c3098891137a00ec013802d112226f45b08b5505a6143c4f28481072e2d4440986f70d8e1c4425e85c30d42066401b8149025900b604f81730dfe09340f8402791222d84287832f10261d2407c80fb169208140f380e8800f2d640c98b6116aa2d2c36380290dee0cbc5af818b05a6143c04f8b510c26006c4098059137a22442e180ab000e05643a585b109d2075412d8b49012e12bc13589e507ca0f8c19683dd093612b41ea82bf0b8a18741d7811f0c8a263c21281e30be60ff427984d6800f204c5aa861316be064c5b0802916961bdc44886c70a1e0b4c4de80ab013e170c1cb832f03162d4402c8151096a000413684d1000e2c44585898f0fd600d401480070ff2384c3f5898f16160164309819316c22d445af818b169626f44098b550dee224434486c70a1e0b4c055809f02a212d413680991d66170c26886a103fe0e0c1cb8f871b323a7c26b8307004e057c01680010d8e0e5c5b0832f009610fc255897506b5012e02584b103ce161425681870c8a17140668b48806b04b42d980350962079c25681610a66053c22881a70261012e5b0832f0a2a0282003c01b0c26064c5b08b5100522d7c0c58b4b137a204c5aa86f711221a24363850f05a602ac04f81510132170c26886a1072e0cbc4d189af000e184c4de8029013e2d2c37b85c30d42268c0c98b6116aa1a244098b5f11221b1c28782d301560cbc0c58b51003601640258613137a00a404f8b4b0dee170c35089a3134e26bc02c801b03262d845a88b5f0316204c5aa88910d121b1c28782d30156054425a826d01323acc26881ff072e3e1c6cc8e9f14e60c1c03587ed1c26009c0af802c8097012c0f28a69135e12d41c18151112226f43638b5f025a2bc4089845104ba049c182831d05061352025c6f70b860544268826d096a1b1c0c58613102611440354007899a101c17e88e90646012c0f280070259012e37b84b5112226f45b0832f0a1e184c409842503c604b409b804a800f2d842d98af115c20d3426f84db09ba001a016cef1118e3b246f4800b0b5211ac156847b056e29c46c1857b1b422d2c7ae8fb31e06039c23f874f00d218b42b88df10eae19cc0958ea7017d009e016802680d70e5c5b0832f05a6143c21281e30b32052c1c7805d00d60d14050406b96c20d6c1d2806b09e502660008b55072e0cbc5af82d30a1e15940ba8b4880db0404270815480d337446ed402996a2064c5b086130036204c02c802902ae02642b78b4900d22d24409861316c22d445aa832f16be0b4c27f836f13ca0f8c19681e707ba12a404a86d5057e102c0c386450c9a263c34c81fb095e0c24539804280d32d5c2df81170de202d415f809516be0cb2021c25d09ea0512018c41116bd00a65aa819316c2041c4098613003600c41f0868304da2d5c1cb832f133613443a5874916b222445af8995131e0b4c585899f16220fec6cc800b0052010c240850309d6133c39284d711d214cc47c83230a8e04b447a84db09ba08ec57080f680873664005802916aa064c5b081071026184c00d803107c21a0c1368b57065e266c268800116b21d243a584b5070607944488b5f132a263c16983fb16a2016428583e500d21a24409804304d62d22034c12d0b660e9426d84dd00d20f745a4406996c22d543448b4b0d8e09b45ab8397065e22445af8b5110260e3c0348a69090e281c2fd82fd09ee123c093842b00da0e4c0a7825903b20712034cb4b0d8e2d445b083ff05820522014cb5503262d8408386891026184c00d803107c21a0c1368b57072e3bc44cd84d100022d643a4874b096a0e0c4cf81ff1c263c0c7ae8b5f05a63e1c1fd8de91f663a7c22e81711696360c2858dd10d8e15ec2d48455032e11ac33580290d860ab4503815f0eae11cc15b847f05f2376c6f886731d4e016c7868f1f044613f41238f1b1e123bdc034868316b21d243a584b5070604340934069918e237408d4031820e1fcc5ac806913ca064c5b0832f020e26542cc83fb16be184c4cd8b55131e2d440f1825f0c6606143f98b5911221a244cf801b102601640ca80df00621afc137855714e6151c076403196aa0e5c5a881e316be0b4c02c815100622d541cb8b5916be0b4c007848103520662034cb5715ae01a2007c32f16be2d54169881300b2003c285804281bf2d7c0c281e304be224402c81590b6213a40ea809705b6037c15a84af07fa0f940c141079026006c30988090e96064c5b0874916b204740fd8b5f096a2d5c2cc85130b861a844de89a307522d5416981850d062d4412f870700b20654018819316c2184c5a888130e0e006c40487490e961a0c0fd851304be2d6408e8b570b861a844de89a307522d7c5aa82d3030a0cbc2cc84d10c661c74083848103520bd2083c6c70e9612d43a48b590d4207fc4d389af0b8626f4341888d16a22d84309881300b2142c0838a710241041e0968af115c2048c1968107021900c65a5848107b2))) (q (q (ReplayFast.packedGroup 6 0x135c47e89bd017e23ec25c405596a22d2c2a186c7102200d45ac889115ea0294000873f16aa0b4c07a80df11fa16dc13680bd137a134c1d684bd0172121c088400196a22d645ab800116920b7c1cc820d03f2157a000cb4916b22d5c1cc80a516a2018c1978335006a00045aa817111220b4c36c83d70902135c3c588df0da20152000cb5516a22d2c2a180b516b22d5c1cc80a500c60cbc19a889115ea02c436c80ed010e180c4ce859b051a00042688097029a073436f84b0810f2d4439f80a501720b4c031803516b22d5c19786d90bc202c45a586c710220e6419a889115ea134c24389e507c60cb40ac808701d6293c07780af0fc20d442f340ef82b2130c26c81911222165a076c99901da1a82057c0a516a2018c2a186c710222d645ab8399065e0cd4448873f0b1e14141c180ef14160de2052cb490a322d4405780a516aa03d65ac873f0a6a02c436c82c6815f2d640528519015e02945ab801d16a902be5b080690c561b645aa40a38116028a052c99f1616266c5888b5116b2157c4ca851916aa029422d856504022d22052cb5516b2157c4488b49014a0f5c2ca800709a502965a586c710222d644488af516aa0e742af873f01620eb412080970bba0f5c163832d000e0a0409e813b0a3a10e4218837916ae061c1a280af06a60d540f684d1105a0292077c77f0f020fe2076c5dd07f103ae09c8a1c81d30c840ed40e796aa054a072c52f037501565a486a102b2015206fc5430dad033606d840281930fec28782b2817f238461288e4815701440bd40a98df216ba052c4bd07e10166364869680770a5c6d08059064e00ec0c440a189f2089a04fc60900e21a0a04cc151097a16ba048cd270d3e3492046cea91d7606e2011cdff0a4637f2010c023004219d203ec07b00fa1cf2035c08b011a1cf2034cb6113be1c2a032ce9f00b5018e5b08aeb056501661a482f880ab2d7c058832c808317442d683e680632d7c1658030807f00ec6f84035800e0bb2015cb6115d219b2013c44b1ded001e0138b57000e2d64007cb61158e240457482bb13c9001e0138b57001e001c2b98b58800f003c5aa8b5f05a6009c5ab850f0d122b5c003881300b22d6457a8891006a186430784b50056183c5ac889115ea1cfc56b85bf1026150c36385750942098c3bd88d3119e04a43c283f880572d2c27581430056010453984170de6075c0ce403596aa2d7c169802716ae143c0078b4916b2224457a83a30e7e001c00d8813096600fc21780350882230c0c08426806b18e402a89e509d6010401a40558e7e2b5c2df88131696150c363805516961b1c53988d3090e018a02ac77b0f0a1e2a01aca730d9d003e5aa8b5f004e2d5c409800f02b21d2c5a480350c122d2a007cb5916aa2d7c0138b570d122b5c0038813001e183c25a80550e921fa43418263028621ac5a5850b00c901565aa8689001e183c5af802716ae2d6456b85bf000e204c02a814302a21afc3b84055804e2d5c4098609169500d6102832c801f2d4401f8b5916aa2d7c169802716ae143c344800710262d246888091069e2d4401f874d1f66003c709802716ae2d641e38f0316aa2d7c169850f00623acc344831b1eba3e1c77780071e4e3a7c7b58d83013600d476488bd00aa01aa032c5bd0b1900fe007802716b2001c00d881307c22d545af82d316ae143c34485bf10262d2401f8143040a12f41638068807f2d5c40986091695003e5af8b5916aa0b4c0138b570a1e1a240038813169200fc3f68091001d00fe5a48b590b322d7c0f1825f0c6606145aa82d3004e2d5c287868915ae16fc003881302660ad401f8b57013e07c412686ff00ca1bd40b9403f807e081430482c700d102461028143058e0502007cb5710262d2c285806b10d623fc2de89e1001d01ae5af850f05a61a0c0a08157058d01a60ee8044807f2d644488ad716be143c16985bf10262d2c363877b00d227945ac8493022a09d40aa80ef01c60c0401f8387067a171a034cb4b0d8e016453988d3090e155c031c05500c5019625a8b570dee12f4007826310d616f2012cde90049012e5ac828b087e0dc201dc3950a8a1cea01ac65b03621d5c2d2402796b2009c01a8b5f16aa001c00e8b48806b2d8448d8b6115d227ac2bb402d820a05fa013c01b16be009c5b0874d005a0fec154809f16b20b9a016c027000e2d245b08b5915d22d545af82d313d60e5c34a83330aed00a620b8406804f001c5af8b55003a2d22007cad710d61632003c00f000e03245ac400f800e003c2e68b58801f001c5aa819316c2003c28189e516be0b4c28781710902135c39f801b1026184c5ac89bd11222bd43c58b490dd61b440ef80e51336170c04f8808801f001c00785cd16b1003e0078b4b0d8e2d640038b4b03262d845aa854316be0b4c2878613102626f444880270156142a013c0070e7e006c57a8437085e12bc0aa801b000e1cfc4098b5f00ca08942a186a10c2601640b2880913360242007c007001e17345ac400f8326001c0138b4b16c22d5400d873f0a862d7c363881300ca0b4c28786a1001e02a4052838109062d24000888d099a0dbc1ee8547048a2d62007cb59000e2d2c2a189bd001e027c25a85c3027d003e0038193004e2d8400d873f16961a244de881316be0194287861310120fc44cd898f04be003a013cb6116aa) (ReplayFast.packedGroup 6 0x44067818d005501c65a78b4900e22d5c04f8b5f019e00ac0c28b4c80572d845ac89eb0c2a00aa04fc51716bd02765ac8b61008e240456385df0252046a038cb49169e2d5c2df8b5916be2d34133807116a22bd404e81450b422b5c2338b4b07ae279408e85f5102605f439f83cc813b2d5c0388b5108ce01c45a68b57169e2d645a5809d135623f404f8119055d027e5af8b550a22165204ecb5f16922d545a68b4b01562d64448807116a2099c2888b4f16ae16fc16980cf07ae04bc11889e5023a0b1c236817d017501c65a48b4d04ce2d7c0c2851116ae078c038809d16be2d5428886b0813b2d2c017850900aa032c196407196922d345af81850a22027404f82971ba2065c0388d8305f2149c5a7809d10463acc5af8b4d030a14445a48b5916ae0f1c2df8eef01ee3c9c3658f0305da1a247b58f5d0636052c23383ab03923a7c6f481690fe213b40e985a9080a04e434284130286143403287a50ed600841f983d11b32090a038c09d16be2d340c285111692027c5af8b4916aa2d340558b4f013a208c0c2851116ae16fc16980cf0d9605f41f282790de6011403887190e361a24232838b0755027e365809e813b2d7c2888b4f16ae16fc5ac8b55169602744d588fd05a6047c33e409d969e2d345af8511169605345a48b5501562d64448818516ae16fc16980cf07ae1b2c097800702fa16541b7846f04f22b5c37a84410de6011446f8703013a098a0a8cb5911221bec38a80b8829b186c409816c82971b1c5af826482932d5c2df86190aea1bbc09940b59a2236646c1824316962d3400f8b4e811b26ac05a4003811a1ce4010806b0005008e3ab8022825f2d7c5aa848102e2135a091c1850ecd04765af83e507c62d4c2888b5501561832011c065023a008a04fcb4f10462d5c09789ab0b7e027a08fcad70e05002e0058105813607ca01cc0390c7903ae781810502063c2422740c78c2616c448a83e680670c9c01940c38bca14da05dc2b50df618c434a82d711ca030c06c843a81730ad447080c301d501565a981ed018e0a4a002ccf91b32026c02a8005007102d63088122809f3acc67c829705f218b45aa80b508f61d5c27c804e80ff01fc05c403b8176009a00fcde916a233e404d8025003e00ea054c11f0cd202a2050cb5519f202340508738811b3acc046414596aa26ac3188513068500fe010806b094900ce019803e828717fc1248495014604fc28d41419e0602a209fc6a30276022204dc29701362d3204ccf7f013104ee7bf831481473e1c05140a988fa02a208fc47d0909013e0278270820b1d1c77c40ef823e2d3a00bc6130209005628980ee8023004400b400d802a003202ac0331b320c9c1298055169904e611480b4826f1d5c16a80b480ab0bfc2a2805481e333e417c82430e7637c45aa87a500ca13e4078413396ae2b5c373413196ae26ac47e86130df61ba2097cb5715ae241c2a5412d92ce26e44d8840e82572d5c2df832900e21b8a01ac6a10069039675980e482532a7c3a987510caa21ac1c140e796a6033c116818f04a9039607280e68027034c009412796c21d1429e41258c56244c2a841238ab2139a019c033169902ae06580aa82432bd4080411f8b7215a208bcb4d1b32045a08ec6910ce5007e00f852f0785046e5b089df0c01045e0e88554822b2d8457489df1586240415d41138b721a64324411196a6145c354410d8b621932083c8230d8e1dc2082cb530c3e13c2081c777015903f65ab896d01f9040652886e081fb16ec1b540fb96a617b415140f5875e03d207cc41b034d03de0cb80a481eb0e441c740ef819e092a076c1a3051d008e75987570d0a01943d2867300461582046c08d1ded03ae06c864c81cf3a7c0fa405985a61dd2001c00300b1037e78a8f1706ce0d8c4bc81a30006112204dc09b05f1034600f8674819b00045a980cd0a222d7a066c00116a62d240598b5f0a1207b45aa80b1065902f606180cc817319bc477856c8137151418540338136151401940b59d3e11ca057c22b093102b67878f2081533c3424440a5876211a2005c00b08d1028e7d9845681333ecc22f40899f661162043c9e504b9020603d80a280ef2894097407380e62d3a026c04d16a10036063800c80df01dc03740638c1e02a202ac0d1009f0be41ca403d8662020201ac575013100060008b5e806705ac3a7400f856e1212000cb59000214642878b610e9a2b141f489e480032d245ac805500022d843a68534800301540078721006605c456b80b500022d645aa804f073a0b4c01e8481006a018c17b80071122039c4f284d7010e238438988df11f60f2c21a85f911fa26342724087937a0c5a007c05516b2003c5aa80b1058e2d6402a8b4b11222d54058839d0d8e204456b800104d60cd436c88fd04da0f8c196826503ce056404a81af097a061c04485cb06d203f4341859b0d4202b42b68209067e083c2d9896d057101565ab800116aa02c402a874d16c212a4196405596b201545ab80b1000212a4196405596c201a41a3862b0db100d6169849680032d645a880a50002143c5b08aed0ba62792000cb49000200d45ac8b51014a01545aa806385c20f94100403596b22d44052800100aa00d45a4405596c22bb4181403580022d4402a8171006a2d644488af516aa0e7416983d713ca00f424080f505ee)) (q (ReplayFast.packedGroup 6 0x16e42b583a1061e16a46f4802101ca040c22980551ed60f5a001c01716a63a7c7098d831b32090c5a58b49169a09ac5ac814706363d745af86c7104626f44f283e307ca0f5c7b580070006173439f854302421a8401a8281122212fc0aa804b09c6263c1624003802e3acc14b8d8305f218b46e885270eae1a1409b8ef116962d645aa8de900e613b40328531000605040818f031e1200bc02a836701be1132017c22316b22d5402a849506ce028c338800901d604fa00bc01700222d4a00bc02f002e2d542818b4c805f005c5af850f16962d7c0188b57005e2d32018cb55002e2d7c2b28b4907c60cbc0534017802e00445a9401796b22d845748b5516be0b2c3a68031002e01a40648333072e1a545a4403196c22d645aa8b5f16ae24041f580311699016e7ae852d00b90156111805480a3016c298850d0e7217fc784805080c32d7c20382d9065901462bc805080bf088c7848055892a088402a401596be0f92000c01516a600045a6405184921d8c057805080bb125402ac6a300a3028c09d8089001306b41fd8008808f1b1c4088080802b00545a6402780fe0dca010c739004e0084076403f90460f3a01dc739007e00ea00acb5f0a2e00040c280c1019a2d84188801516ae2d6429a401396c2242402a8047002500f634e819f015900565a48b5f002a145c00080b300a208b401e82e5091a02c45aa405196a201445aa4015802a2d640668b61158a244c5af80170cca177a00bc01716c100560668b5116b2005202acb6112120c92028cb5f16b203345b08aed016604944f28126802f2b1408d401596c22bb448989e5024d004e3a983ec80232d7c28b8010801b00345b08071169e2d645af8b551c2a043c092806880232d640068b6115d201c45a78b5f16aa277c0088127024a1662008c00d16c2277c5a78ac516b22ba45af8b510022051c2ae8b4d030a04445a4401196a22d240068b6113be2d3c5628b5915d201c45af8b55019e049403483f701ce1852006c00d16be0f2a006cb55001a01c400a8b48801b004c5a78b5916be22440068b5115ea173400888230d8e005c4f283d707c60f940808b4d169217b4133805116be0f941f18b490bda00345a88b5907ae2d340088013169e17344de807116aa120408e80ab01ae150c003832d049e06443508063050200d404781230b860bbc0d484d1072e0bca028c04b00a2035c2a1800700d901465a68b5f07ca0f8c1eb89e516b22bd4306850900a2079407786ab095e29cc07c404b96b22d3457a8101169e208c2e689bd16be01ec0258a7114de015430686130a861cfc00386a100c60a04026838306fe299c507823c80ab156c5af8b5505b2014426b82870e6a120a025cb59137a22443c587b30a8d005e5af8185169900465a7800d16a20f245ac8af5052e37440cb82fb1bce3acc00980111de201c407b8b5f16aa2d2c6c2817902ce0be42768405027227941eb83e307ca04047b58b4d022e1dac03281bf169217b408e80ab028e035c0c8873d04ae3a7c29881410e7201541af808504761652006cb5f001a0b4c5aa400d96be00340c28b4c801b005c5a78b5f001a1b1c1f283e307ae27940098b590e0a2d345a480fb000e012c5398487009a017457a85cd0202035c2a1806c80bb2d3c03881e313ca2d7c1f28b55001a1b1c00b8b4d04be004c3828b4907c603ec0258a73090e17b45ac814707ae001c02684d707be26f44488397065e03d41c783b700d6017c02e806100a203fc0e0832d0416053c0ac85b30c2e106c01a8a51122201da001ceb3003214c4001405586363d745af810300a901b60aa86a100c607fa035c1e316be2d54279834109b61bb2026c82316b226f4448855b016e02f420186f711ce031408686a080972d3c5af83d7000e004c0068b5904be01c4363882313ca078c4de8891017e14e446f88ad0d06012c411855b0176036c37b842a8097013425e851f04de0cbc4cc804b097204d42d9868d00d9014e23d8473004201ac1f9805280ab088c24a8f0301463c2428d8221027d01364f28b59137a22445a785b1013e1d2c0798176802f00345af83e507c60f5c0f18b59002626f44488071169e2d54240817902ce135c3408b4d169208cc2f683df0156001c12b81a9065a093c05f84d302b2025404781db0d420d841918543009a13bc11d400d96be2d5416981e300262d2c00b8b5f02f22d5424083e507c60f5c4f28b59137a22440388b4f09ae0154340809d169a02e45a482330156001c196824f0a72134c0ac800d115a147c0c386830d7e05dc12d80f3069902e65af83e507c6078c5ac89bd112201c45aa80b9030e2d242f680ab065a093c3ce40bb96b226f44488547017216c4350409f96b22d7c06383710ba2021a04ec14d169901565af817916aa120426b83d713ca078c5ac801315d2244c25d81cb169a097c1b88240802701c45af8b5500b20354069832c8023027c5a78013013a0042009c01316be01540c28b4c80ab2d3c00880c3017602342df8b4908ce2d444118b5f04c20eac136868305460154065832c81872d7c1698b5481772d545a580bb0d622d3205dcb5f16aa2d2c2408b4f15ae2d245ac801111fa26ac2df8891137a135c203804913ca0f8c1f2829b0bda18bc2fc82750186186c40982371699004e5af83ca802301c45a78b5f16aa0b4c0098b49003a) (q (ReplayFast.packedGroup 6 0x2d4c5b08ae90605000e5a4800d16ae001430f8b5f000e0044001400796c200ac0e38ac700122d645b08ae90c16183c003400996a606145a6400784fa0aea001cb4d16be0f2c5a9800f1b32384c5ac800d1d3e002c156810506363d740028b53034a204c0018f031ed62d5c1e38eef1e4e005c4488eb3000e2bd439f85cf074618e439e847b0826110c24a800916b22bd40068b5715ae16fc5af8b5505a622443cd87890cba1dec097852080130bec3ab86850f4a14342ff86a30132002409d8088800f026c0058f6b000a000c7818b531c2606945ac800d1d3e2d5c18d8f5d078e3bbc79382970cb61d5c09c84130886125400380171d66384c67c82970136196c3ab86851bd22d44688800d1dde2d543d2802309f200ca007c0050c1600345ab8ad7169216fc30f8b5f16aa000c1698b5911221104251867f05560e1c085839b06720cec0a48133065225540ad849b08de1714178842d140e00a2006c00f16b200345b08ae9000a187c0018b5f16aa01a40648250801f00445a9400d800a187c0018b5f16aa143c02c4005800a00445a9400596b2001408a800516c22d645748b5f01922d5c0028b4900062d541cb8b5916be0b4c34a833300d100160028b4c800f3c9c0518009011204ec35185ff1e061432002cb5f07ae3664082800716ae2b5c7b585bf16be143c4098b5505a62d6400b8891001e001c5ab8b5f0006143c5aa82d316b22244002812f002a0f8c0068af516921e2c10283dd0f360b1c1cf400d96be2d5400183e30a1e0b4c00a84eb000e2d5c409800d169208141ee832d03ce0b1c37981eb012a0f6c089844101c20afc02b81b702c500365af8b5507c6143c169801513ca005c097800716ae16fc4098b5911222d2410283dd065a079c0a884af008500160038b5715ae16fc4098b5916961b1c0a5800515ea0fd439f83a3007e03743bd812d0d4e074c3d5878713661be425a8548800b2d7c2878005001a384a002cd991692001c5ab8b4b0d8e2d6418d8f6b078e3bbc009808302ba25b40028ae90e9a10cc0e780e30511001600b8eb31d3e0a5c6cc809b0cb61d5c34286891eba3c0c0024013802e3acc5ac80071d3e33e414b809b0cb61d5c3428b4b001611c46c1824300a62d5c7778d111692007c0328531015237a45af80030a1e2d54169814b0d123d7418d8f6b0b7e0f1c40981b30026028403e80910ab600f411380450e3e114c02a84c6801f2d446f382fb15ea2d24007848102e204bc4f28015040a00a40da83e307ba0b1c0a886f301ba12bc50680fc801f2d640038e9f19f2002c2388b5707461cfc1fa83c901362b5c18d83c71dde2d7c00188131e4e005c7598b4b1b061b1c0a58047048600b41d081b30e7a1cac0e9847b080a344425e8685077e03c403c876b001e3c0c0284013802e3acc14b8ad70b7e1b1c40980030296037432d87570d0a1a247ae8f6b16b20f1c79381b302aa0094009853100ca02a4221805b0bfe3c0c28640138d8e2d64574874d0aa604240e7400796be2d54001801d1691000e5ac800316ae001c5b08013162600445a94007800e00445a9400796be143c5aa82d300062d5c2df881315ae2d6409886c5135623f45aa8b4d055e001c0958770800f2d2c02484ea8007006c5ac800307f6001c001850f16bd001e1e289e480070064001801116b22d4c0a3400380222d644de800316a6001c5a885cd169a00845a48b4d16aa2d7c24086b502e22d640188026803300bc0088b52800f2d4c5a6801916b217340018b5f02e22d5424089bd0d6a001c5a4802700630b5c0ef829f0125009e5af8b5516b22244269859480332d4c5a6881300062d7c0b88b550902005c5ac89bd1122006403a8159122a16c4020874b02ee00845a480610062134c05f80bb05ae021c1968109006e05bc07440199c263664082809b1ba2149c3ab80171d66000c5a681d1004e36141218039037e37a408b813716a6006418d8f5d10262d545af848116b226f444886b5000e3dac01888df017e14e428f82d7096a3a7c37a85e30a623bc403381410076040c1cb898d06ba3c0c271815f00bd009e5a98b4d1026000c5af817116aa120400b8b5911221b1c35a8007006a01d40ac89150b620104063874b00de0184218809716922b4c539826b017e02ec04384af13ca053c29d84f5004e081a01acb4d16a6001c00b800316b226f44488035169a2d545398594806b237c29c829d133e14a2018cb4d00062d5453985948007000c00dc61300222d4a001c011000500665af83ca800f2d7c00386dc80072d4c5ac80190006143c5af401996c2051a001cb4b16a600bc00185bf011a2b5c1368683020d000e3448b4b0d8e2d345a9801716b226f4448800316a22bd42e6873f0a861a8400c803f085e2b4c41a801b105a00d409e8911056100665a98b4d003100be5ac8b610e9a1722010c2ed000d006600b8b590b9a2d2c2a186a116aa2d7c3638823137a27941eb8121000e00d41408911097e13440aa82d3009a036447d8a6903ed00166c1829705f218b40528e9f055a344402784131b32090c7598de9016a019c298850d00aa3c2405080d10e71000e6c180171c2633e414b82f90c5a02945a98e9f055a34440278b59028e0c6c7ae8ef11b32090c5a588231d662d7c5aa8dd10a4e00143ab801900461a1429881410006020c03d815d0116) (ReplayFast.packedGroup 1 0xb4f00022d7c002861f001a2d5c5a48009000e2d7c004800307ad00260068b5716b22d7c1fd85170a1e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a000009000000040006000000000000008084000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a000009000000040006000000000000008084000000010000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a000009000000040006000000000000008084000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 86, 91, 99, 157, 158, 174, 204, 207, 229, 231, 234] 0x4a000009000000040006000000000000008084000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j5.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 49 ≠ false
    have hv : Q7.OrbitH7.ext p d 49 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
