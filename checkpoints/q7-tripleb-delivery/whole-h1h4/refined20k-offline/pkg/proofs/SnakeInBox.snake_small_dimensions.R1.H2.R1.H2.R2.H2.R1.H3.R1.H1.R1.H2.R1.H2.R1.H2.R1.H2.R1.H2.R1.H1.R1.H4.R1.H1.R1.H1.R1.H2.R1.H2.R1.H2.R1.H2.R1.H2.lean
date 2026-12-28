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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbae1ce838505d30ce419d819c85b70aec4a482d192da0692162c2d10339022604487708587025410242bf87960f9c56b82be85832ba45ac42bf90de293c50c42bd91fe240c0d042bb96ae251409f89488573138c3b842b785660ad6198832d03390ace169825c85630cdc19a819c855f0c5c18e81a2855b3fbc7ff425384a63982155c2531cbd0aa61298e5c854f094c72d42a584a639620fec1fd1ae50a8e0fe8d70854307f46b7429f83fa35b214ec1fd1ad5081e1038d64852f081c6b14293840e3582148c2071abd0a361038d5c8437086c6a3428b84363512144c21b1a850a1e10d8d40850b086c69f4283801634da140c22919bd09fe1148cdc84fb08a466d427b8452336213cc2111979087e10f8cac84ef087c65542218442327a11ec2211939080e647823d0406320213ac23d18f909ce5a085c484e32d042af426f958e16fc3bd426995d2224451e425d872e0e1212dc61f1626202212ac68f0d222db2129ce550002395a127c1bb1699054e5a1814f02a5092e043808080572d5417a802b05f9091e5a5872517e21c8a122ccb5196e088e2e08b4e843b17845ac421b9a7606cc69e42079ab2356c0a7cb4d029e2d4436942019a922ea46a541ff9aea35dc0c3c187169907f66b381dd1ad103de6938d2519f22e92052cd0f01ed002e0058d211a1e07ec0058225045234840528ccf19be33c40058229042234840528d231a0e342467c8ced19ba091466641fb99c62e8467240a59a1e33145c98cc68017091c052822919c2089466982231986087c65981ff03fa0804103821b03f6002c7fe8ffb1885002e0058c5083f707ec62f421b843631a2103c20718ed08061008c8683fb07f464b41ff843a3292052c229044a084410f822119ea33dc6728cdf199e33446638cbf195a327c125820303fe31fc6408c7b18de0294636424b991e322c32f4247845208941088d0b1a1a33e41218cf119be3344122ccbd196a2e3c65b424399f2338c5cd8ce4847b08f463581a718d908f60ff8c6e845333540e38cd6844b08441118cc0842308941148211040607fc6488c93191631fc6408c7b18de028c636422984423282112c21f195d088e1118221043a328a111c21f1961088664c80031935087e65381b1195108760fe8211192907f610081fd19090806103820118e9081e10d820718cd086e10d821d1ff63fe4620421d8016313a10dc1fb18b908460fe8203190507f610081fd18e50806103820118c9081e10382111ff23fdc61f421180163132103c1fb18b5080e0fe81ff18e107f610081fd18c5080610082031fee3fd461e42038016312a100c1fb18b107fe0fe8c6103fe08047f98ff1187108060058c4683ff07ec62a41fd83fa07fc7fa8ff3187507fe0058c4883fb315c0fdcb4318a5002e59f8c44801300245f7800a83f300245f6800a83eb00245f5800a83e700245f4800a83e300245ee800a800f00245e0800a800b00145be800683bb00145bd8006838f00145bc8006800700145bb8006800300045ba8002836700045b98002836300045b88002834f00045b78002834b2d145a08b6883472d0c59f8b6683432d045a28b64833b2cfc5a18b628333002c59d8008832f002c59c8008832b002c59b80088327002c59a800882eb002c599800882d7002c597800882d32cac00541679652002a0b2cb230015058e590800a82c32c6c005415f9606002a0aeca850015056e541800a82b329f4005415793b6002a0a8c9d90015052e45480068293229c0034145914a001a0a1c8a3000d04fe4508006827b227c003413b913a001a09cc89b000d04de44b8006826b218c001413390c2000a098c85f000504be42e8002825b216c001412b90b2000a094c8530015049e427800a824b213400541239096002a090c6f3000d047e3788006823b1bbc003411b8dda001a08cc6eb000d045e3738006822b1b9400341138dc6001a088c6e1000d043e3558002821b1a9c001410b8d4a000a084c5fd000d041e2fd8006820b17e400341038bee001a080c5f5000d03f62f9800681f717c400340f98bde001a07ac5ed000d03ce2d1800281e3168400140ef8b3a000a076c599000503ae2ca800681cf164c00340e58b22001a070c58f000d037e2c6800681bb162c00340db8b12001a06cc587000d03462c28006818b160c00340c38aa2000a056c54d000502ae2a580028153151c00140a78a8a000a052c5430005028e2a080028143001c29f8004813f001c29e8004813b001c29d80048137001c29c80048133001c29b8004812f001c29a80048127000c2998000811b000c298800080ff000c297800080fb000c296800080f7000c295800080f3000c294800080ef0efc0044075877a0022039c2bf000901c615c800480df0a1c000406d84fe0002035c277001101a613a800880cf09cc004406582c20012031c15d000901860ad800480bf04e4000405d826a000202dc0ab000901660528004809b028c002404b813a0012023c07d0001011603b8000808701c4000402d80de0012015c069000900a60338004804f0184002402580560002011c027000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2d62265c1b10b510a264038b5284fb20045a942218ffa2d4a0fdc0090a4d00fe01f8b54816f0a2405b8d2f1a4a349c34340b7899609f468781fb04fa343c26580b704423404673827b08d6091413b823d092609d463c8b8318f507ee67c8cff03f6088205bcce3016e3392272c2610471138e78a840d1e2d10565a98819082906ae0d58b4a89c30b74171819c887f2d845758759087d136606680c90339135e40985bf0c910c3e5ac8891061d13565a68181028e093a269cb4d028207240e244d1879e0672267c0090a16149a249c493191909f613e8d1888f311e47e144cd88f23f02265c27d1a3509161228cb888d711ac66444c3969e16f45a787af0ee91306763831f1d9112f66fe87b31bfd12de78a896f1e2d01c65aa82f500e20bda25ac005034512be71d82651c7112b67058e0d1bfa37fc6f88bbf1bd112a63ce8b50894f0e0c5cc838c85f30be45aa44a390221ffa250cb5505fa2e0417c41c383862d3224cc38917960e0a24ac96b12ce2db21dac391075a0e32141cb170ac5099641c8b5304ca2d4441e427996a608fc1fb422f96a608fc117824383da07ac0ce422987660ed4112c5df0ce1086e1b1896f16ad08460d38554840f2d3c3bc8c0d0ee908065a78ac503ff1afc3b841fd96a21b3c3d687a0814b242c48381a08017080424a81fd040e087c6ab821b04f207fc0058211044a08a469b8d251a72338c12180a519ca349c65b862a814b32f466880a519ca349c6638650814b337c6668cdd19e6341c0528d1c83ff07fc676828301ee340a13cc28301ee09e46838d1f001634e224ac17d1b0108066ca8d93092a360c1008d84892b087c6a9829705460a2e0be8d7e843f0a2c24a827d1a3e087c13c8d08892b34d413e8d191a1e34cc6938ba71a4909f610f8d051a06090c110c20319d1087e10181ff19dd080e13e84950932087c1108493040512661228cba892b11ac6654493991215d464544919c8e001c724448b9d020014741448996aa3a3c16b8e9087833cfc1e08f4088f72d5423d8f9314d23e5223dcb4b1f2612247ca44799f7e10dc7de42819fbe07e47f0427f9fce00247f4427983fe33cc140846b044a333a0ffc27f03fe091413c41ff88d633320becd7502fa35d40ff8b530df635da0becb4b1aee05f45af447196b239cc4498e74840b08145a8446f969e2b14236c6c70ee111ae662821d198d119e6928d270d3e1a640d241bf9d823b5476b8ec71d923aec5ea8eb2837715643224061969a06ec03081be88cb06940e381a288c72d845628745156511862ad872688a723b4229445f8b721dea22cc777169d115e3638776880b0e7c1cb84050c91114e47981a4889f052409e8a18889b053c10e879b0409112e30086030341112650d8c1d1439111e4a18b56888b1dbc5a74443864e0c840d1444196aa00ec19382f6887f2d845558c2b1565083e1078b50887b134c5b0443b8e422d2a21cc1870df62d4a21bcad9169d10d633a80f508671a040d2443188e611f45b5422d9122258a0c6cb5303be063428b8261045910be05c80bd033910b61f283e3033910ae5ab8949183a252a07ac67501ea19c2214c94516ad0cfe5ac8963067e2562213c69b0d3a2db2212ca51149a292c52781a50d2a1a5c5b644239ef2294c7bd42199bfa08646ff44218b66191220fc7310e6e2db220ec06103450cb6490832c882b2d4c37b875f0ffd104e1de8a4688232d4c41987591005103e40c87fe881b25fc4bc81a488172d3418684a108132eac0e0440795d203ec4b1403180622d52202c5bb16ad100e6d88dc688032d645748919111e0ffe4b18bfd12b90ff65af83d687f725345ab43f996be0f5a1fbc22f16a50fd6341872910a90fce5208c2114890fb635e86b287d72d7c5f0846887d32ba417f8a4083e73e9c0f98fa887cf1af40d0433f81f60cfa1f0cb5304be0d721c0cb5911222ba41c043df96b2270418843dd955e306c55a43d5870e2f5c1c143d39dd63bfa1e8cf4903e23d2a1e3cfc9078d0f264e48b58825f22340978a4286ef0ddc7e943c786ee3f421e1ca4d14962db21e0c9cf16b10efe3038646877b2b9456e8b6c87772064302864687732c3c572883716590e8e51f8c3714850dd61ba8b4a86f72ba41bd43a18c0216a21cac6c303490e061a889588687040c1a1437f969a127c185437b912225621bcc97b16d90dde7e681f51f9d0dd608881130e390dce17f8aaa86a3246c1a843719002306c403436f822a06921b6c671180219ca1b4c8190c0a19121b0cb59137a25821aecb5303c60ce21a8c919034107160e28b4c869f041408c81a48697191460086428693208c5a74347820e06921a2c88b11bd0d0e09f81a486832d644b08c2f12b50cfe0a581a4842737f41098dfe846308c45a942db85b62d5a19cc22d16a50cb648f81a0846f08dc5a9432b87960f441348b60858f0b34163819c86532d340a68497049d0b1616c82c4864b021c0448ac716ad0c764ac813912bd07be0f681e303d607bc5a8819d15ea1e7400086d103410c6e0d981e303de2d4436886b286332d644478958862b08dc5de823086232584611895e861f2d64574890112b10c36539830b837e2d32182c7b90e622152181c8e31842239a180cb61156630c455742ff93da27bc0d042ef96b20ccc197895915d22d82168c96905a10bb64d489a516d9) (ReplayFast.packedGroup 6 0x724190463794e611a2319cad7169d18c61108c110a7d18be21285f10ab6154a316cb6d0786299450d462b90d221fc2a04629905e20dc1e1461581ea19d407385f08c071be437b81a08c0303e4082867687db1bdc1f645ff8b7619fc32445fd8c3e26ac2dd867f103219222fdc6c5034917e650e8143142d17de362854a8beb27844f181a08be706140b88b4b102210e414445e993c217a22e5c0c10b9517c65278a510349103e0c28171169610e420745ef93ca0f5c56284e68bdb099412f853e88132d34204830a8bd70b4c05f85c88bd321ac05744d1879a134212cc25904da2daa2f3c82f101a0dc22f2c033017e05bc01741e783d2079c0ce45e396aa00dc24245e1839207340d1448596aa0a6424282f48b97097c11f816d047100ee5a5803b039a06ba2e4c035031200ba2e3c61709950b9617282e7033917164f389e90341170e3a28b4e826b2d544d683a916ad04c60988135147917067798f0a8b0b3bcc783457b9d9a3b8a2bccea31d6d12467518ebc8913124424445779c0638622b5ce031c3d15a62328dec8acf375c6f644af9bae37ca14ec29d1b8d05f60be8da2891736246d1447182fa3672152cd891b390a4613b84af1d9d09de13b848b1d7109de238827705220a94735447188e23a9213bc56304ee15ec7184563894615e470d44a3892615dc702449388ca159c6f7446588ca158c6ec4465853a124c6e4429d851a0a746d9428d82fa0a346cf424b8362004c158824a82fb0a140be8d8a87eb06145a981710316128c5a543279042001c1fa4305903a001c1824321864e23c447d832108c90e8648d85b103621d4c2ed83a08a3f21242b5447b93a615a223ccb190db10ab658b85c884a3147c128420384061612122c2031a2a091423d8d2c850b080c14282ad1a2d07ce0f984788afb15f423c458183e616022dbc57d0b0116ce7bb8f828b5f3dd47c145a99eb63da22d3cf5b1ecd169679882a88b473c4c79245a19e223c922cfcf131e4516767888f228b373bac78045999d863b622cbcec51db116567628eda8b270a8475742539c4a094a2c8ce2704a5163e6fd8e0e8b1b37e4707458b9bf638422c4cdcf1bc5002e0058dbe8b0f002c6de45859a2a0a12101c585040633aa2c2cce71a0109fe7eb827e85473f5413f42979fae3f6a145cfd51fb502de05b8da684eb02dc6d2400b816e002c6d4421f84ea363205bc58505160a8c14b80b7043e35522c2c2751b21160e13a8d8e84ff3f6413f43779f960dda23ccfbb08f116067dc8478899b3edc266457f9f6a13320f9cf9103e515f67c781f288d73e3423543d19f1611aa155cf8905550aa679e82a8854f3cec15343c19e720f441e08f4287a30f447a644af9d6a122e2388ea0854339c4150429f9cde0a7a149ce6d05251226734829088e30a94244848b1cce11c473b448b89163a12244c4891d25094e71b8252850f38d4143427b9c6609ea248ce2f04ed0a962bd82a5092238b42578e3c89231244725457b9c2e15e670085779bd6159e6ea85639b8a124e6d7829d9b360a360be8d86850b34ac122417d88f605f414e828d1a9a34a4142417d82fa35e223dcd13055b339c67e423d98f608f2140cc79047909fe156827f05023f9213fc27f1fd90ab6156847b05023f8a23dc27f1fd507ce0f98fa508f63e6a0f9c1f31f5d11ae2358fa308f63e62235c1f31f590aae1558fa108f63e5a155c1f31f550aa615483c11e8d0aa61e88f50854f0a9c1e08f44854f0f447a742a185420a9c2388e7e854f122c74642a189123a6a14fc29f054211c473e42a189163a2a14fc4891d310a4e149829f08e239ea14fc48b1d110a4e2448e9685230a4414984711cf10a4e2458e868523122474a425384a60a442578e4485231244729428785560a1c2578e42850f1244728427b855209ec2578e4084f712447274277854e09dc2578e3e84ef1244726427584ea0a8405b8d51052509d60be8d7c848b091414f8291050e353a122c17d1af508f613d846b048a09dc11e8275092515863658b4e8abf3e745398f9e8aab3cdc1cf8f3489ef272c5ac442789ee08b2057c001115a22344334081836202bc04a808087db06cc1f64425949629342138424884307c44c089dc8773182c210432b878a0caa004c0090771154e3238bf70c9915465a7877917f21dda18ec31d16b10dc61b88b528a9f1e945a8454d8eea2d3a2a5c773169d15263bc8b4e8a8f1e8c5a845458f3e2d422a1c72716950d4e1a98b568a83000443341f583ea2c12292c005115507e60fc85248a7f200c5a9453d8ffe2d4a29dc94b16ad14e64b08b588a6f256c5ac453592c62d62299c94716ad14c60a78b450da914be4a48b568a5b000c2cb452b83e227721aac35516ad0d5e1ab8b5686b70d6c5ab435986b22d5a294c1dd0de9149e0d8808085eb0bd45aa402f834e00ba0e0c1c116990bce1798b54837b06f45a641ad835a2d2a0d7c1af169511a62348b5e8a4706cc359420984122d42105c20b16a108361068b5085fb0bf45aa42fb85f62d5217bc2f716a9148638e8b4a8a1b1c945a5450b8e3e2d2a283c1f9163d14164af8b588a0325645ac44ff955e2d8227ecab316c113ee0048b2c89f32aac5b044f1900a2d4a276c771169d13ae55a8b6089d32ac45b044e7955a2d82119c23316a508d611a8b52862b0c545a943118622))) (q (ReplayFast.packedGroup 6 0x3416c803510d921ce01a82f4895b38342568de71be108d611a8b97067121c6065802e90db0674217802e90cf156410848659bfa1efc6ff41ad969608fc0d6486396aa0be45e182f690c33c7c7bf8f2d1ee20a9c42fc7fd1ec5217624f824e86af2f0c1ab485b8b760692313c82f0cbd189631386250341216610e850090af26f4280429b85362d5242acb5706b62e341aa484d80fa01e44268b52895320cc25448539586277c4254851902616fc322484796961204423484f8006068a426c8110c0614f2425ca191816287a424c74d169d211e01e81aa908b223c2a04843958a2ada0e0cb4d03822e1c0e1484196aa0e9c31e483f853621ac1a9483d937a08b2415c82b169d20e64ef8ae9156d20ae3a6846e904b143c15948219d663b4c74f8578903b0e6419986a686930d2423746198c321a6a0f2c74703ca2d4240bcaeb09f110ce33f843280cb06ac03281ac901b19d45fd8678900f2d5414a82fc900b2d2c3638a690a15200e534846905962d5239cc6090c9105de01b817703550dce5b08aeb06e51ab615a86b08b4b2d541798bcd05f5019e03580670615160e0ee81a485032d5c39c8532843f0a046cc8b4d16963614378821f1b4236d22afc55f0d5915f62af857c8aab15542d242ab8abe0aaa1e0c5550781128e140858289131b5424442938daa0a4a11ec281047a128c70f429f8daa0a7a2c9c6d50b2509d6140827490030a0410f417d847a0a040be40b7850202da13bc2810daa08f413b4569850208f42b44493850208f42494291847a0a0436a82911dc511c611e828108e1158e140823d0ac51e6611e82810946386214ec281047a0a72146c281047a0a32142c281047a0a1207bc281047a03da232c281047a11946f94589801616222dbc55f0b6d07ce2af81f28b03157c2c0446b8abe11aa1e8c55f07a116a63cc85a88b4f1e642d342a78aaa0a9a154c5551e660aa23ffc7991ead1ff63cc8f588ff7182c30781a082ff05fc0c1819c8fef2ba45ac423796a608d45d182368f4b1d345a9874516a2097c3d28ba304691fd62568dd11bb51efe3e187bf03491fa65a7873f0fcb1ebc10347e3834a17c44438a428e3b2b0c38e443b9696150c605843a8fbb06f45da81c48fa73b1c1908ec88e7726ac39d42cf859e0b540ce47d196c21d6457684f88f9f349c3438d248f9b338c67286088f9717c44ef83f28f93145c159441196a61d645a98411106630443fe47c793be17c450e47c596a606143ddc25f04691ede43781a48f6b2d2c2ac88230a151ec611e82811b320a723d5c48102f21ea65f184688adb15b42ab82108f4f05340e147a58e8a1d345a881e504be08da3cbc3770afe0f1c3cb45458a8a304c25447a387e622441e18a7114791d1e3a38b4e8f4320445a7479f95861e364358a168b0f13dc4de83d480170a042c3879f1b2e1e743c6800a8f3f09d4005479d8de2360a3ccc9e51ea90a066a485611a9508f63cc823d0aba0a023cccb4b16aa0a04020823c8dab1b545aa45558aaa2d523cbcfdd04fd1e3610f80b68f1318642ec84ca8f0f2a9c54c8a3c8f0b03043584137827e04dc29c47798c3218740d045478a8e2d423bbc13f026e14d23bac033005d1dce06c80e50ce51dbe33b80d10ce11dae11185bf06b11da634080e10c951d765fa86468eb71a0c3428b6c8e7b2d5c438873b8b7e10a239ccbf707f517de39c8bf50bed174e0d285710869012633f85d30ced00c60188049005d17de5a787ad0bed1ce65a787ad0d8a1162393c5710ae606940d086bf089d1c9640f864c8e472d4c4148823046205b45a5411989da04642a643a98e460ea45aa4723936a2d5a390c037005d1c7e07380e10c851a2e2ef836c8d131a2c3448b6c8e3b277c27f47158bbe1ea2041c09101051b2e5a9825f0d951ade28086b70a6a03ec0d247138bbe1402382cdab03b636b2122cd990549080e7848f1a81ef080c07b82448df73a9c75d46f59b561cb46d6426f904609ba379cf7914c63dea378cdab03a236b21ffc3ff16b11bbe5a586c10e5a1432376cf611edd1bae14582a28dd3374c6ed410182120404297410387f6040c21446e783be07840ce46e596a608fc0b682308dc7045409083a28dc314d407d85008dbf37f43df8dfe8d6b1ad429146db8f561b6a2a7cb510f5a153a36ec11b08b11b6e3d88b6c8db33c3478f40838106149a36ace6305363992369cb5304ce1b2e0c283388d9301542f246bd81ba031433946b796b2221429a814511d10d76130835c8d67221447446b187320e1206fc50b01be1432357cf711efd086e10d81a28d5b16dc1e883770afe0a2c1e382a28d571b1c29046a98f5e0692353c389179e0e12282cddb1be10d1e39a8520863b2d642ef8505063a0d1c33b46a58b7a253a2a8c1110aa1151e3d785d70a8d1a8e2d884ca8d43285c08d8a1e84672d4c19c8bb104651a7e33d8bfd0ce91a7633f85d50ced1a6e2ed84ca8d3316fc41186448a772d5c0d282d10b7a14ea34ac0e701c2191a349c4ed02021162348c8f911ea2db2347c67f0b721922346c48116961b1c5348a1c880b0e7433f84048cd702ec05f819c8ccf204430188088cc329cc234429b90e20a6c5ab465f934e26bc1e1465794e6127c46f465390da02ba328ca1d0be2037407285208c7b2d54240803d05e908261048bab0415153e367854e8c73) (q (ReplayFast.packedGroup 6 0x29ee5aa881309ae29ec2a9471f8e3e2382542c9c9150715cc46f4a819122291a53fcaf712b90b6e08c82da94fb0e145cf838c94670ea451946a98f5a1aa253dc04114f30ea417a4a77806e033208dc121088a046c08889f294eb18144e4869d0ba5048608a812114850a465aa839d0c7909de52d87b30f9a09dc2bd8a5f05211e5e52e85810f2d29b637385ca94d738246e9856694c7159c2b5c56b04f529862ec8a5494bf22847594a5d96b23f1457b8fc68f673b743d98edd16b2241476f47b396ae0ccc76f44ad9bee12b21b7c099014204445a7881309da11642dc836e8dbb048436e454d8f66085c5a8434f89da0d3c2a64a5b9b8207946e147f596a237a46fa87f494b303041ce838494af217c7b84a55915a22bc0d04a49813e026c2f84a4580820bd2439c3a710e528fe5278a1e947726ac4a74a398aee1222020c55d00822d2a51bc0a90c8928d65a98261116a08ca519c0410c8928c614c82fc945f293c4254a2b9bfa08546ff4a2196a609840678232942b09840bc823f0166144411c49a983ca306c5a9851b1351284e5a98517135128461d980b5070d280e241846894032d7c1e5498b834221e42a0428d8f9a343c3e7828c850b0a143e6474f9bba37c44c541e583ca1d3c5a949ff918a3afa4fec7490e9606824fdcb5f0a2227e2142c2850f9d27e60bc89f7890211a24fac0371696157421d438b871a2e8c1c549f39486308c522439b8302062417441ab8c9619244558041105206aa1c9c393073527c676384431d9127be13d8e071c3927a676385831d91276e4d589da80a715d402988e493bb0d4c02c835a93b716fc4a7497196ae16fc4ed427b92e209ea244c97109110a1e4b882868b2325c42c8425392e2094a13bc97104ed0a464b8829093b72d5c563842893b32ae43ad49d78c5221d24d0c9a101ae0e12486cb4f0b7e24324eacb5304be0ce2066c0cd00a200ba4e9c4db09ba072a0fcc4dd03f1273e5a985111351272e2fc81210349011e02280470409271e5b08ac7120213fa4e1c2df137f127c1f549bb96c22c4c48984f8937318144098808936f12dc78246e99c1612b425e86e8936b1efc5a749ad890611dc22449a996a61f145cb86ca934b36ac39a8dac93233b1c47d8ec8931738246e885669153037c454850c8907120c5aa4983947a30cc51f4981958620e242dc85b16ad25a600281a480c72d44130820b00c6081242dc85b05b5252e5ab8969129525ce3a88753034124fe5b0891d09f11a5e49f8bf10bfd108634b842092e338ac4148e28816f02dc6cc8da092df2d3c56284ec92d7143c4b1c32f0d61258650a8c33142d257e28b80c107a91d3e3a78b4e839f185c30d81a08397073c0e58b6a92bb2d642808c270a6d256e27b89bd071925664cf82d70709255e28b8185047124365a78ac710461d44486452f8a5e0e7c5aa49558592250a1aec35d16a5130e26181190349254e302880892a33c6c78e84b71e0a16124a4cb4b0ab625221bcc97306f125362ef894d084a0f0c4dd880c929b20c4341867a923b24745ac494b90de0a024a4c0d90875251e1598b56928b0a6c17e439b87362daa4a1c397071925062ad8646927f16ec33f864a8f6f2b0c2f887c710a61b0c3db47fd87b20f6c45146d593921a2a2c7c5590c99162e2c7858b1bfa37fc6fa8de9177e379a31ccac5142d18a65a78ac50d2503f632380fd0c89185607380db0cf106be3638b4b0ac21b1431c81ae8b5318a430a45a787862db45678a1885530aa42d442938552169a13dc27b052509d613a8db8816f02dc6dd45a98ffa16a2150c7fd1ec90a7e14f86d505423ac2465c29f1d59231614f8eaa854f3cbc15348a381a6232a414cb4f1051220e04c88c4902f220c451474796c21d1c40b4805890220123d5c7ab16bd17de2fb8b4e8e47204c39149398c0a20bc34186748ca72784329468d88ee1a322e3c74b0b6a171a2f3c5e716a5172616c85c884970034125477580a21dd230cc9150c31160e478844311f6160a11ac23516a51f763ee8b4c8b9f1d0c2d685cf099518c63188b528d771d2435d86f70a4517363a585cd0b5a171a2f4c9070bd1145628a8437151e10f20c3c1e5030e1fb419c4273844609ca245c4a3091524de1328833062915162a28b50926b09845a8493395d213aa498caed09d124b61ec83db0339245e3a684e6845b2d641058af70459243e5b0842c921b1aec276471d96c22404574871c91b32d3c2df88d5904611ba468cae90601233e79682a6919b015401748cb81aa0672464c55d05e923162f886c51431230e35f85229183293c4448a40917f2d84289843c912b2d3c44a84ec91770ecc1c748b981a6149a45ac0c7019606722aac5550b4d1dd6058816f0ee90d9e1b38b59096e2d5a3ffcf1b07831ffc79483c0916736ac20f8dac841308245a848ab8c922fc432548a9823e06921b3cf1506ce3c5a453cad10a0d229613e8c190a79228e2fa88690a8122867638bd51d91227e48b8b58913b015c5a6485d969a061442e46b3937a1aca44dc9c50ce122664d589a2912f2d4c1108c0309e121de3a185dd0d45183630685b10e8621da44acc1308890b5e16b8b54912701cc0d1488596a2379c25e887f9be2381a39dc73b16ad21f610c821316d521ee3618a1690f3244448a81a090ef24542ee84ca90eb2b143e3486d831e) (ReplayFast.packedGroup 6 0x165459483d3037d06b65a9845d07ca0f8c5a58481007a10bc11781ad036a003a5ddccf9050a1e246e88566977318345ca8bb58da22952555c6210ff609ec5608aaa94c3298444d44e5916a13925b2c8b516c92ece4e08b8097630b2445d4ac9969e1d244098ac882db08fc0b68b64975b03dc1524bab8baa19f25d4cebf174f3b545484ba59e0616125d1c32f072e29f25d0c0950a4d2e7e528833e973b2b5c55647bb96a605b43dd41ff969e1d240ff4b9b96722a4c4c8857910ca28e25ccc50f16bd2e5657a889113052a267878f1e90db25b429c4817813a025c42d449985d212622c8c07d011a205a007c011001e21b214fc591053d094e129829e8b2716442c9437784a6164a14bc377052d0a2e1bb828a8b372a242cd4b7d95123bf2548ca891df509d613a8a90816f02dc54842879c460a1a545cdb715152d0e2688b5e942b2d0c5a949358e9a24d22a0c9e10a8121ce4398b5493f3078c50a49a193f22d7a28ec51d13412dde1eb8b5e9387270c5af4883813a220a4d8c25f16991e960f287a491630b5c458476383ca1d8a126c8290499242e5bb8b528e87242c3a1474193c61d02210c9b108411d563aa89e30da20fb2244cb7d09112a165428b1e89531b442544b93865e0e643534551822a1542254cb510bbe12a25c8ca510d9a27ca0b7c2d502dd07fe0ff8b4e936720cc3b748a79366229a53bc9f3148e2bdc22647998f3212220b7c16f14ed2e3e40d880f0785042e08586c50a61196e32d88370caa12541884b8d9c262ca25c4c73f10112e1e102804b04191f363e68524946728cc17c4b719c0e15aa3a7cb710e9d0e7e5aa839f05ea00dc1748ac0929f0b442f885bb129d2e167818f088a4b0b442f88525034909ee197825c847b08f413d4b838be2291a5c0c5df15ea012433b876f0be227cc52386cf111210ca554c0ab034110d62198aa908692dfe7b58f5d08461aba201c403095d2c6604e8b1893b72b5c4ed4b7d9ba21e625bdc4f709312de6197895494432d4c28981e314411496444886f0a49080e10182a6843f087c5454a939da62a4a5bbc60510662d0a5bac5610a952dce4d884d696e32d8c7034b6f969a3664378827696d315dc2484b678866112c3254b6584ce08e25b1c4bd1bd115de2bb8488862b2d4c11a8315017a090a09dc8870276291a55dc88714ba051409e894e842b085455d4b5d949e221c52345fb8bf611225adc0a10136027c3f142179bfa37fc4328217042a12d2590c0410c8908ee11d82388aef13342bb47418e822c825a4cec71d9226443e64acb8ae2203254ccacb0c89207e2df8683103e2a623c4cd8516962d346cc86f10f112d1e5a9842f04f1208654988a11041052675d8b388277052409d4b459c420a1a529cf7914a63dea5a1c73f102614fa5a0cb55007a2c5a59fc02d11252cf66da8a8a96770c5c40347438b6a1d0a59cced115252cde12a85f08f130a9420147438e861e2259ac7ad0a512cce2d18f1f0aaa233c3574b3188063772266c4030acd0f1e26683c68af715e44f4857a965f3aa475d4b2d9da22a4c77b4b2b8be2290a535cddd14d505de0bb8b4a94d7379c4428df114d52ca670e827a964f100c6ee8df0964b33e468787cf0ad12c8e5aa82fd170a0bea2b1c56309111abe2d7885f0d5e157a359c8f10d652c8636888c28163014405885c8963f06842e3c5db0b8d2c762bc857a96371d043a181a09633025c5ac82d10baa0f7a58bcb55073a0bd258ac69111d1245e5b08ac7122d2c165b083ca88db2d3c56b846c8a9b37f42a68dfe926b2d4c0f28745126a0ce20dfcb591e0612dc0df4b0384c2033c19c4b019d8e1a447644aff8ab61a042a94ad595662b5257ec5710d2a238255fc4f7157d2bee44388f111c12be609e844695df10cc2a94ae795c22db2572cb4b14a21b0c4f98113048d2b7e132823495bb1b1c44a4adb819e0d7256cc1e503c614f255ccc0f1571130e5a785bf1532191406e84c295ab2ae455a4acb81ba1922564c5bf03ff2b5c0ff4ac1875226ac1c24abf875226ac1c341bf8b3a06fc2aa85ae957715340d149cd8bfe06924c0c901130113ee4e684fa9573026c04f8aa6956b01242e9446b8136174a0dfceb31d5206fc75d8a8910423bec2354ab3813202745534ab18132027436287c6955f21bc51f454190d622342a04aad9296216a555c86b085104ee09d8a5c95332a645aa4aa997fa19ea553c5f1148e0fcc44386cf034911ae7868a931e3e3bdc2354aa58be20fca550c86b13f92a7636783f29537071c0d24a998aa6010453cca790c91209e413881f16d92a5e41485528c8703443214a5d91ca2fcc47447b38f662d6252dc86b0e751f3647881a487272d541c98b6b05fa01dc1c747b391222d644e486eb8bbe2bd44ae446b9e12233c78d885f07823dc47b08f7f1ede16047be837708d61bac2bfc57f078d1ec652d87cd0f61157e52e855e8af71ecc2bd423d8f9a296c11e459b8f66166a1e9c7b307a505f63e6817c8ad31f3452d856889271f3452d849288e31f3423845638f9a296c2b147998f9a296c3cc429d8f9a296c14e40f78f9a03da201ca5b0805119652d87cd08c9162652d85888017296c0058dcf1bc90dde52e8376878f29741e34a938f663b9a548ca5b1b992a2e52d8dca95131ecc7744a3396aa28cc17e4a878b7e204c53d80dd0c89)))) (q (q (ReplayFast.packedGroup 6 0x74e0e98b6a966f19ac3564b1f903218141b842ed85be0bb22fec84b149a18b2291c1850a4617ca1fdc66b073a0e3a176c3cb169e1b1c4f2829b15ae285c5f3849f100610e40b8818914ca299c42583e500da0e6c5a38b5911fa22c40d88439030a293456b88110c3e2b442fe8b1916a219ac2f881e905da187c5ac88fd08722c444cf88450ada06844fe86bb0be628b4514882f163d0bb613e882f106e125417683df166e0fea5a3c3cb169e279414d8ad716aa28bc441884b17ce2d6440888710c0a16fc2198ac91502154c45585f105a215641d485d5057a2c1a59bc21d04952c7e24a83fe960f0e3427b831095a3187c39f88330be52aee15e8b1e95731cfc4198288916306244584ab7829e093a555c245152b1e7459e4a879f0e0f42542c1d50fb92a062ad855301ca10ea535c62f084a16ec4554a5d873a08ca519c4ef08611cf656b873c93ef1b0c5288a1a90e3143c03683e510e118b63168a670c5a2b4450b49b18be21a324c0ca4b149a2cda4a7c17113ed22ee40889fd0a7921fe43f8b28848b122c1228a8a844b20cc11248b785fe211235ac6cd0d6917f630988190bfa2bfc2f8487b850221ec16848b183020672442c0550bd521c633582ea90a31d34408884682ef37446ed8177169d13a62748c3709cd211e29e8c0509e11f8e40986130a7906b60d68b4e8f5f381c143473b8a322d7a393c7af08bd1b965238c0f148512a65a88af509511b6e4628ba88d730264362810a8d4b2dec4ae46498be228622f6cb510f65173e76a859a8b2328e425e8b4e8acb2d4c06086e4830f033c13381868a47301c278451f873a29f2261cddb110911763ac84fe852f2d843a289c684ff0a5c13f42a385462d3a22dc56b16c608f21e4c6db08b1080e1498ef704062dfa1cfcf1b054d05b6059816c87072d4c45183e0869f02d445d430f91963afa15dcf1d054d02060f48080854716fc4098118849309240fc429192da1a92145c1b1085908ce26c88ba8403001c5b641b58b220692029cb5f1696030c02941ad8b7e204c44a4177895e1d3a078c86b1089030e5aa82d30521014e02980c316be2d2c5a789e517c60f2c5a68b5901e2150456b8b5505a6120453988910c0a171c4e48a8514ba29ec32b8b910cfe1c9a085c73f0d521dea078c49f1699019635c852280a72d7c5cc810b169e2b5c5a58b5f16a605e40618b55090229cc5cc85bf035a2d3c2df8ad716962d7c5a9817901862d542408a73173226ac4f283e317c6116c30380f103ca078c1218b51006e08bc2fb82f9098620a40bb80650ac20c842a586a9036a21c45ac889100a506d64e28433159503c64d585bf15ae2d4c0bc8b55090229cc4e280e901e20fdc55d88290c9228cc2ff843303ba1b142228a6b16b106b616980e90f5609ec4f283e50a820e7c15d81ad16aa0b4c5a981e309923ecc0da41ad87ee06b45a585bf15ae2d4c0bc83f7046620a422586bf112a26c45a841ad905203c43248a33079217fc21981dd0d8a11145358b5882172d540d68b4c81e3127c5a640e981a6035421640c396be2d2c5aa848114e62e6416b8b4f15ae27941f18be307ca117407484c90976131c08582910b7e030c3a6881301e2204c3a685bf15ae2aac35f877081e329ec10083a9073e0bd41c68a7d006e13dc21686810cfe03c45a88b4d0ee21b1421987e316ba053c54a85ed008d080616b8a870a3d03c6575822f10662acc55a40dd95d22a02061c2d7052216fc56b8b5509022d4c451827b073e0e0c1fb8971057613dc414886b0186192432280a901ba25cc1a740c38b7e030c4b98201034203c4187410b81d22d3c085874d162626045ac410b81d213245af8be308ba0f941f189e5169e2e645a5810b16b106fe14582a282172d1c4d585bf15ae29cc5748b4d115a22bc5dc889112e62d445238ab70c0e1f145268a4b160e2c34414875b0c9103a65ac82d716be2d2c0748291169e06fc40985bf17c60f944f28ad716aa12045398b991122042c1d4839f1646188453d86810cfe046c3e6410b8b7e2b5c16b8b550216188413d842910d62b243fd410b90a22a1c085451f8b7e2b5c16b8b5510a2042e02080a904e20bd428f8397116e10a443588b081d306fc5af8be308ba27945a78ad705ae2d2c5aa848114e616fc40986131356042c01e863d10821284074873b108e019443585610aca127c5a64565915e30944fe877b020229ac5ac410b935606fc3098b4f16be2f8c4f282d716962d542408a7314f621445438041015209c42b2847902162d3c16b8b5f16962d5424089ab0c262a1c40985bf17c6279456b8a730e7e08bc2e7410b915a27f45ac89ab102616fc56b894f13e6042c3b84a6b912204843e6832111c20344062864e929f2b5c52885f1129e2834082845e8b9f1aa43bd86c50d7e06942e78a54845f2ae45ad41bf9f662d7c22e83e507c62d3c16b8b4b17322d4c0df8b5316be2f8c4f28b4f15ae0b5c5a58b55090229cc5cc8b4d035a16fc4d5822f03c6181c3dd88290c9228cc2ff8b590d02224408d87cc845f2d445f18a7317722d620dfc291114606d41f08b4c836b385474f8d85100202dc0058b4b07ca0f8c5a988a31ba2377c2c5837719f20a142458b5504f63bbc7938be308460f2c7ae8f6b16a2379c25e8df51c162d144628b4d0f122eec24f86f114723acc59e8ebf14d6) (q (ReplayFast.packedGroup 6 0x2bd438946a383ba138a275cabd13b103be384870b0c8903b62758b4f01da2d4c077874914a913ae0768b53169e2044311899f0a7a1bdc2d88a5481db13ac45181b31332188c52a80ed01de1a8c5a744eb86fa0dac27585bf169d13ae111899f133201b41a9843716be27941f18b6109d62ba45ac4535890616e4411868d0d8e19444a085f085830b0429a4bd796a6180c45d4bd590462d3a5e9c09f17a12aa60878aa88f8f0a6c1a9421b9e2e0d9c10d45098a120ec41c646c38d861f1a5e8c433034a175433c47858a2e1e125e7c74d158a13f25e6cb4b103223242854bcb80820bda5d7c29b1095091e5ab8399010e0d4a0edc1a30bc2076c123462d8902218a027c4090386013c31640278386009c127422184fa305411041bd8c662ebc0de4bc98b7217c25e3c14f049d2cfe4ee8b3f06b524c63638ac50bf11f465b08b13122624c461a87d091ab0d6411188d5169d2f163a68bc3958a13fa519c4f314652f065a78437095611143e1820a977f2d4c12188b50da52ef65af83e497332d7c1e54629969e1d345a786c7102218a25c4c087010111765b08aeb08b92d8e3638ac5143928c65aa8477146104e609c814511c12c8678785a30aaa16bc2db827f0afe0f4458ccf7f1ee2217c4678b07970a3c82176c2ed16b12bbe2a9864d0c8e088c1d4835295bb25d44be8b6c959b03045c94ab783ca078c1804aab96c21d145758300950b11945944345937a0d123d0c2230f4213b2421c74d108529fe44181a4907b20f45ac498193820c62237c46f169d1076016841c8c731b1c31c404d809a260202dc05b034511be3a6881108dd29ae5aa835305ea088c5904839958a244c41c48cd96a220cc2a246dd8d261b740d242c7833a0b1c1abc17f11990d565ab835706a926065ab805b06ae260252ec4a3169a36646d08aaa8dd3376c3fa8df70dd1285e5a7882315b9260602d804d06a91d3e24e8b5e871313dc4e0838888cb0a142518da1167a3774232874f169d254e1ed83d90cd524ae7bf858187a216021a7c399069d132e3a584ca925320bc1b849178132294448b87ca924b17c44c085710ce9248e5af8171091e11d623a8468922f044450c445b8926116a3cccde90f311e5e4e485d512c916062c087970afe1cec0df487b8ba2132a382cdab1b5a2d343828b6290df2d8457489ba8b8707944ea85c316a121465ac889114fd20ae456862485db13dc1d9869c835b187c176416385be058c0d68b61169e279448b890116b1207e30188508d4f06145cc452d8e6a14b233dc3a914f906b650081ac899f0ec427984ce881f184c207463384ca2ada1cac141150906b65a78811035a20ac2df42ed90662e220eac0df072906b65b08b4f15ae1b1c408849f0a1e16fc236874b035a2b245ac86a7124627920d6c9e507c60f9415f8633169e2b5c40885bf08da079436381ad16a218140b186eb0a1e2d64176849f103e2d54287839d110a19ec33582e9033a2c641c7808303a9207e437848314ca200c40f8a7b030a196c13e486f8c0a2b5c3638a1707ce21ac577855913f918ce21c860310061e320eac0c316aa143c363849f0c66120c4018b17094206142ae8307055e09f421d814103aa09943ee463381be18ca353cb610a1e2d6419e88fd16aa0e7444286a7017610b23f7c86f145d1ef6419875912a51d5e1e9859c8517103c14586308dd7299c4534697873a0ba41a745fd906617f227dcaf109f519ee287866b0fdd0c763b7831c8c5b05040d145fd8eae18c2292c66b0709143637a89a50349125640886c70a190f9e3618a5108910eee3168acd0bf90ee62de877a8517099412740f193c203c20b1c9e502c62d8460d8b5915d2271c5a7416385be1cec24f816316162c44603899f131e266c4f283cb07ca0a2c1cd837d05d22d6440181a700aa00bc078855d16aa221440c8a6b07720f9c224428b82c6266c4c78c0716222c2c16f873b093e0eec1f283e305be1cec176828b09062d54250830907f50a2e1f283e305be1cec1458a5d16a90a2e0b1899f133627945ac80f116aa1254442828b0c0512561e58b55093e0b7c39d894f13ca19ea1ddcb55129e1494241880314ca10e45aa82df05da2d6440c8a8114d61a5c1dd8397092a2d3a292c3cb13ca206457f86970c65125640f8ad70b7e125429743bb9032232417e83bb08760c7c341875b0a4a12545668ae1023a07d233dcb4f10221b1c33d44058dd62d620b1c3cb07ca279416f873b05da127c5ac8bbd1032181457f8b4f15922b5c36385bf124611142768163065e0e6c1748803034e2a8443d41639032181457f83cb0d8e0afc4f283d716aa2d6439d84050be218cc0d289ad14ce299408a87bd14f61d6c0b189f2880b2d644b685d5080a2c1a319c6330729248e40c860515fe0af42ac85530cfe17c4492884b1252248c1b44925925624941b44bbd87ca0f8c39d866b16aa1fbe16f888505d519ee2858b4f15ae112450b85f910d622a42ea86930b7a1f643f789fd088a028c082867a9777177c5a84bb98b7e11b21cac5f1143a2abc1ca4ba98f6a0682577c81915dd2e6628b846896f72d843a684e9958e13a25a3c67501ea2602339c679180a19ca4a9c81912a524c65b0875912610bb65a382ed16c22d6448089e5122e2d3a5b1c1d503452d1e1768b6118362362161c26b05852c7e132825f163d) (ReplayFast.packedGroup 6 0x6842b9869e966b1a345aa49259392249406e4b19852a2c8a56fcadf16bd2bde5e388c295bf0b4c5aa4abd95ba3c5a53cc0d301aa13445af44b5945612d44324647800e1a1a0ebc1d716d500a601482fa890b2d541d3803d09090be617e83a905f112863898a7885f32d5417c80410942191a54dc2ff06d515ae2d88618835706ac5aa423d8f6237442b38285048a05dc5a7856b047a153443280050e090c76367831c950b22445788a71148d2a0603c807b14c729544de88de94b3044452c440f830a103c5a94a59822a116207ac0f50cea039c0d24a4585360a642f889df1431248624d8a38923f248448f860291e33aec59c88f11d9126fe16589be946f2d3c6f88de91215126e2a6849a903f207c5a9492b9ee216cc49549d1852a0bea4e1c0f7050a343c0588cf882b3237c0ac88e6868b22b41a24721939208920bdc17b05b21c824c9cb5f030a270a4c0c90116b1133e5af83ca893712f44328b51000628ac0d1426384c6126c267496f920220745ab48cd919a2b7c2a246c18d822cd24a7c0bd006a0042475cb4d03862e2c0e248b796b2177c57a898090f71bd454d8704880b244c1b54387870e13dc202484783c6130e5a78dd109851d9e0d0888b13151d965af83e48ec7138c001821a8dab1b545b0472596a2379c25e8a628dab171456284e6811f021404785268d870b9c3ba468b85a62962343c48f093a2daa341cb4f0b721fa22b7c01b16ad157e1f282e88aaf3e1c3fb8b7e8a6b2d54240803d00e113e669386871a4906462ab856f0421029e5748913137a22444578b550c22029c5af89a30a320b4c5898b53169a06144f584f90ae622bc3088913137a029c5af89a30a322c4c5a68b55032212045a58558832314d45a98185137a27ac5748913018206442e1887a8a6b27ac5a78481169611dc241807d00f62b144988ab10a6a2d9a27cc5e30cc2195c24b80dd04d215bc08b833e814f263c0534375803a1f4a18fcef71e1e168c2aa85af1632157a156c6c3034909ce132825f177619c211bc5b90e49064636981e509922f0c5a740a793ca18445aa88af014e2d7c169819114e608dc28b8573134208445a58558846f2ba44898b5310862d3a0c8c993169a22bc0538b5f0c22145c5aa82d3026a22444de81850ae6084446f88eb12de010418f89c30906120417d8b4b13d60a6c31c8b4e814f2d7c4e88b530a2e26f44488b550156276445780a71342195c5a640a780f6184403c89d1137a22445a98b55015627644d581910a2e27ac05388af15d2244c0d38b4d0cae08dc28b8187129d08de2f188bb0906211c11b8b530182170c4a74237935e269c11b88290daa034c3fe842d06d613e434587630ece1d9423c82ad04e6193434187a306ea14c2345c68b107622da36ac33913aa1b524ecc2d316bd27465aa88af16be1be45a58481169a05c448980ab112226f432b82d308d2143c4f2836b169d264e4898b5315d2277c4218b4e92df2d5446f88eb04220c7c5e5484783ca211a4a7c839169d08de11b87c50dab099436a8b5086d72ba41b58c1709f123c659c8b9b11e23b1a4a6c6c10e5a150a4a0c14f10b9175e2eb837912c924ce1e0890f974a3c7245dc7970baa041c33c48b78d1625343c583f290f72d4c5a6818515d222dc5a885df0ce2099443d8338916f2d4c5a6818513aa21ee5a789eb09922f0a423c4c909f1205e5a586030a151fde5af83d68fc72d7c1d5816316950d3e197834e801329c400447a785a60eaa004c9d100111d865a684970f4d1c4e326870f80822d5237ecaf716b114be297829b05e903ee08380fb0ce51b2608485f08d2f2d541658a4484eb09d46d580b7100236146c18bb71b5905ce5a68b4b02e61bf2138cb55008209c232dc4b1178107560ea8b4a824f049c32d404f809e2d3222dc45b169d1196164869686af2a045a5423d847a0a7614e8464802300441ab46b9853a2a12353c0a10d7117f604688b68bc71a9c5af45c787ca2d7a1cac395169916ae3f18b528757253c5af42498756092227ec09f102d139e5b084fd185e139a110c22116a50f761ee8b608abb0cdc5c442e185c21b2229ec9030b8d086e10d8f14883b2d541cb85e286d724cc5b0401b8a1e0b4c5d140178036005c382401d80420074382420d96a61d344098846840b0994419820481db16ac43d40bf96be02fc06a80d301da10b2025c8e1040a0834025858281df11dc01540ed81de000405f80c101da188c4c68b6106d50df65af83cc81e70a9c78d8f1d096e3bc42c240ef817e03545af80d301de243c45181b301e50dae5a78713104628da079c993115e2954079838081df02fc45181b301da295430c8b58817f03bc5a9899f017e188c29e8811169d02fe05f8b6116a61d843af8a548517277c49940ef93ca02fc5b0899f133203bc5a980bf16c21bdc3b08a5481df13e43fb40bf8bfa2d445a98b5f01da267c1be898d06d60b5c31188bb087230445a680bf115603bc54c86450aba1c3c3868a0113ca250432885f1086e286c224829b025629ac4ee835306b60bec3018451008601cc216802508121074145874b169d02fe5af80bf017610b24a0c3e307ca19ac33f88aa91772d4c4cf8623115a22bc45d8b4e914b20445a745fd96a6267c31188a5133e22b45a986230c0617f2452c8a510311c4e5a786c712e6208c4b7470996b2))) (q (q (ReplayFast.packedGroup 6 0x1d745a6428b85162d82337c911111519a65dd8b5e8c5321bc5b045fd8f762d4a2b7cbcf16c1130e59d8b54887f26fc5af440597122d621d2c91312dd0dee3d38b5e84e7099c13942cd859a253a1b9c40516c10dae5e28b6081d303a45af434980fa17f2192c85716c107e61d281f880cb278c03240f191fe03c2175c09913690b564e08879134501be74f806e84a70cf4169850f0986147a122c37b16b106b64ef8aaa8307246c43b40cd8b1603320b6cb4504a5033658b825280df03342c9806f1b0a200405b8dd11bbe087c37440cd80de361440080b7043e2dea037c06f1b3209d2037c00b1ba2377c2c583770b26385470986e900de384c70a8183169d01be0d6806f035a2d8406087bd169a366452e86f70df22d7c4e180f70a2e343c06686f916c21d6440c8dad0dea26943818707169e2e34122837d16861b9c0d88095064a0dcc48e88b8819b2cf46d088011b0627940b68747087e2474196894680df2d446f48df51c162d345a78349096a2cf45af851716c22d3c03789eb16b2029c175836a80df033416a8b4f019a145c5b0874d1b3236844008d831372279453686690cde01bc1c08b590ebe1a2a1a4cd0f01ee2972175c91d0d150b5628b8b4f16c21be46cc8da11002360c53680010c062b145cd4245969e0d2431485b1144106b65af82d5169e2d642898819171a078c12280f71a1e27e46c18801112236646d08b3d096a382c6fa8de9035a2e243aa86f910f10b5616a80c10a260b4c5a680cd05d62ef216acd0f01ee29720c1cb8d169a297407b8d0f0306297407b8d0f0e761fcc5898b5f0d1624745ac88d90ade27945748bc483072d843f9881901822d7c16980b116b22ee45ab896b0aba2492066c03503060b5406645cb81ee128a122c245169a172c6c14b8d96a2379c25e8bd8896b153400b89a509692dee0058de10b1528464808b588b232ce42bc87d3003a1222249c4930b21225e28b873b112d1e6616f8a1086570f143cc832a90e72f8443984d0959b0b5c5c64799822e0372321c0c50c8506f65a68265029e06f235bc0db0d6d16462c8879890e72d5414c88729367144c56644bf897e131c1c249518b822542198c50f0e762dea07cc0f90be1040e132825f0c6102465ab8ac310d6040a042c08501220cc40f088b8839f073c4d94bf58536030a5f9cb5f092e0eaa2fec09306a217f23c6cad70f192fc61eb8b6089e313c46038288921f3bc42e0890e952718ec29040db81b6237a203c4f716b20e044488351080d10e621c846890431bc45a6425d90422ce2009c013001a0ad412e457996722a4c52f8578944306943638ac50b8a17e242cc97313fa2c6c5b08a2116a1032606488590a4d2fbe5748bc497db0b4c5aa4beb881a2d625f4c69110c51d7602b837e8c971d743254bdb8aba10b228dc1bf0a3609fa5d1cb5f05a62f6a355c48309022d2c41186aa936b02844da4ba1969a015c42e4457969e208c22b492b8dce2e8227dca71106e2c4427d448d90be24aa23ac48d08e913861bc85f080672d5c5d18052802310bc0ce84e1006600425d1c29b08512c5e3748b449397272c2244abd82fe2752501c29b162d1e5e4b6879690af10f45f3425796be2f045f3423b84ae08ea209c3c308251e265018b5e8eeb223c4c546a38d46086a281cabd1e29121e5ac889110ad09064ef884283f30904281848703f1165e1cc85248b2b16542cb8a5f1d7d1a9e4e2888d14aa237a152c285054919f62ef89c90cf9130e43c8b588933204c2df8ad70d4d05de0b7849880bf2d2c02f84c3001a2d3410f81770f1203dc1428d0f19f21dd41728b5e971b2e8c5aa44c396be0f8c10f84c2908f2d4c70a88471651130e12184c31719226647e88988987079c2614be59b422cf2392c2950bc10b3e167839d0a4905de5a78dd102ee2ca439281e31c2522fe5b0832f117d21be4ef886e97c72d5416c887297bf069447d8a3097bb021c29347bb83c61eea08fc113023e0fca1dfc433077d1e364f0878c97b72d7c28b87aa81df03bc5aa4adb95b62d4a445c9bd11161402440c88110d2262a5eccdf51c152f2e0d98b58978f10b45af487b934a21ea185c451061511ae04b846a925b16fc3274025925a0094194446b813211aa5e0cb5f093e0b2c1d54bbb8596268220bc9e514e6105c523441b93ca053c20d8a40976f17c43724ba5828219d633a8679043a0812530c83314c12e6e40c8b4f13fa1b1c2d884ec9283293c4a049b193be2d3c3148ac5136125065288ab48cef175433b81070a6d227644e894081b7036c4744b8b93be2d725c4c9c10e11274640986828e2b20cc38a48a7969e1d3422c40658d9a01920e8c1d10e5a2d2a2ffcf1506be3c5a279c14f16d512962ba814f10b906ce0d98b4e82c32e3c1e185ff02c2229a0fdc4f3094a07ea18bc31713a11d7e5b0875f10dd06ce0d98b5e96d715d4539824e96cf287c6068a1a836706cc3a68b6107ca0f8c4514adf893e200a492c42d08b72794437422b8be22902113cdd108b506ce56f89e50456089c31080d501a6033c5af87fd085a2d845628ae909ce13fc3f38b09161e06cc33f8425166a11a453989248367034c06a842d16c2246453c80cf07421ff4060822b044e18840d98ac5102627940368b6709062ac45b58a4f14e92dae3468b5496cf11a42508a730b7224920d9c8a30366) (ReplayFast.packedGroup 6 0xeac3c484b3167e148402085a4825b0cb45aa82d30a1e21ac5ab832f072e0e3402d812d01ae10441d18ae916b10f065a5848105ea008c5aa84b3085a010c41f43a38aea2d441948b5505a6143c5ab832f072e0e3427b89ed111a2d6437085f10f9613cc06e42ad855a035c27b805b11a604ca156c34916b107ce7548490826727b403e809316b20e042ea85f101ba1fda02dc3e5074600042878b4d08222d442a9860509ee2d5416980d7065a27b4446801b072e016c2878b4d16aa0b4c53983ab1696133c537832d0036002430284f701ae0004099841116a22d342878b5505a629cc1d58b4b065a0cbc412839701ae010c0f984cf13da2a34511884b096620fa0f9c1f3055a2c7c4d88438855b011c25d413391621e2426484bb026627b4275867f055a21a451f41338cea07cc5748b5880b7238446f81330256016c50089ed07f20f0427b80fb08010f062f88a47151a212a02dcb4b09020dec3fb8441099212ec02d8053052a0f040e3867f174a068a1e0c5f101ba2d6202dcb4d16aa2234470832d08222d4400d80010a1e154c30282d30782071c33f805b0cea050422143c181ae27b42f880dd16b10e8e5ab840109ee01f40498407169a2804561886b01ae10445a8832d13da22342f8862f143204e40d287f702220e8a0f9c14f16aa0cb400d83f901ae1f2c07d840081af10446f48b51065a3c9c2118b4d0a1e3acc0008099012e026c4c880d714e63e1c6cc862f16ae3bc41978bbd0dd633e423384a316aa0b4c50083ab003620947ae8b4b1b06343c45189a5050a089c70987bd0fea05b45a284890b320c3c75483d3174e3aec59c8ef71e1e2c1c2d188cf0526217c2d98e9f163a243c1e08f611ee63dfc1e881f3037e0f1c1558f7d1ede3dac1fc46eb865e00044a88b548c5f29c4539850f000221ac2a08b5505ae28045de83ab1696214c2a9862f12a2131a317cbd50c0a18bc58486ea8aa72d4c0c2838281af0cb4446850f0e020b5c099812b0eb21a0406b80c501c2238427b84c7071a0ea44b88b4e81af1d645ab841116a22d3428780d7065a1d645ab8b55000218143b284c712a2154c4098b4e81af2d4c0f180d6901f2d544f6888d0a1e00043b284c9098e0f5c4a8841301af035c36544138c0a00242a9880f08251d663808b5505ae0cb44f6888d0a1e0004197801b072e20941c6857109ee238447b88f301c2039c3ac876512a2228c1eb8b530c1224e400484130aa51d66446832d0e020b5c287832f16aa0e5c1c684f70ae2238447d80e7169a28040958003082227b4000805b090612045a58639169d104e40d841281af2d4c50987c501ae2a5a02dc50f065e2d541cb838d09ee209400d8b510eca201c43188a30966132425d802316a610b43048043008a19d41aa82090282016a380c32d111a143c06d84f716aa0b4c2a08b57065e250a23dc17308f61c02372c26510660ce2208c3e5111a143c2088b5316aa0b4c000832d15d6228c13d8b5711b11046575888d0dca1d643028b5505a60cb45a6850f00360cbc1cb827b071a20cc27b8bcb0822062c0b8828910322d2a372cb5711b11046419860513da223428789410dca1814419894115d627b44468411151e2e641fc884b148221a442446e59696120433086e507ad21263678ab4865b0cb45a68a6d151606144248b52951729b45a6850f00022ef41c1874d169d29b65ac8a8b169a2c4c5364a8b90722d3a536c50f16a606141f0800107ca228a196c09300fa0cb45a888b692a30b4c1ce8a6c8a8328442a0490f92a2243a541cb5f17ce10e2536c50f0a490c5e18b8b5494c3058c1708b4a8317062c5a64a5d85a6147a4f8c9f116a927e62e789f90b35288643d84cc918b2e9c46289f994be3aea49eceef127a3bc21fbc82910220fda4e1c6c710222d8422c89b903ce0f8c5af472d8d8e2b4c53389608d8317c40d2872d0d81264e5af851713250a161428a8b1b320a9246ccb590bbe236242bcdd1169e27bc42b84bd1bd213324dfc2d316bd26e621b8ac5087926d614d8a188d931bf427a86c90a6d03e607c84f58dfa13d4523497b969a015c133806092df343c3e7847092d72cf43ce80f692bb13343ce856690db2d642ea886c929f3acc38289e909122c724a3cb5715ae14ca495cb4d04ce2e8203cc07914aa2a0a0ddc7fb103206ea24ac4951695245e3de87f483eb07d44bd8977034923665ac89c912b921fe15284cc90432d6448a8486877b2d2c5a88195969e16fc56b8a1683271d34287873b0da905d674f8b55174e23143e98ebb003a28ac7538b3110fd05ae587819302ea05ac0ca83bd048103de07b8a8b1b322eb22c4c48b166220846c140cd8b1203320b6c7b10f7a162c3fa816c9197278c57b417d8b9605f2462ced7152122e676b8b7c8b373b5c2cd488b9daa2df22cac8cb0b2922064658ec090ef23142ca486f918a3b02143ce09050d215e7048b2884eb09d46ef482b84ea3782005c275001502de05b8dde8f7b02dc6f047b1816e002a257c7b1095d159e3d8856689171ec46ee4285850a122a251c285094503de07b848a824f049c5ac429d91020682113c29d044d1eee04e89168a47062c291432b93ca0caa3d3ca5515991d9e55e8b528ebf0034495475d95362d82353c0930d4d19de33b8b588e8f20ac530470794aa1d9a381cbb9169d11d623a8b5e8dcf)) (q (ReplayFast.packedGroup 6 0x1844f2815106fe127c56f8633092a104409287370cca04da0a8c5b50c262d2c5ac89bd112202fc58985751026099450087df131e2524030899f13ca1b1c23d84f91de22d7c1f18b0b1f0e19b46cc88e9058605441b0866488c32d2c3018ba887bf1b1c3dd413786f20f7a030cb5911222d2c3638b5f16aa0b4c539830d0cc201843c489e50dde20143878137072e0cbc20f84490d1a2d9c21b829b167e169220fca23067d04de5ce8b56817f2d542da8b59112226f46cc866d1b062eb45a586c70c2628047ae8b5f05a63e1c74f8f030016172c6d0896b1056162c13288130aea20e47d989e507c602fc5ac8891137a184c132857514e605a453788d3061a18cc3c489a30f2a26bc4d3813716962b845b6841f0246081c31f8a92826f2e7c1f940bf8e162d446f489170b2611844c688bd11ae22b405f8ec91d66166423d832f09f23bc41e980d106361bf46e88ddb1be219d44ff8ba71e1a168c09b86a309c600c409089c2826f3c7c1498b7f054e3c6c7848ef716723aec753863b1c26078c4dc84570d26048420885f1034a113409b8a1888c32d6441c89bd0c26268c4d589af134e2d5c77882c3093e18cc4f988370c4d034640980d1018a193c23044f990261c0a23dc81316ae16fc56b812d155a04843bd42c3865e002c2e58da112d620ac2c58e9f0e16245c2c98de916a23ecc5ac8891137a360c5d68b4b0d8e108c7b58f5d16aa3c0c4098eb301b623a418d86fd02ce2b844598dd10f762cc420184cd137219d40f181e710ee384c2f583d310ae33e475386eb11e23c3477b85a3160e0b0c784829316fe0a9c78d8f151e2e0d9c1b1897f129e13e219bcef11d3e002c2e58da112d620ac2c5837710ee0f4c7ae8f6b1f0e36145d68b311be21c046e884cc858b22444de88e901b62d441f283e313ca2d5424082650d8e1f8c19b84c505620b1401b842117d20bd4359844302460a6c0e38b87029e11ea3f1c6c711222d5424087bb0a2a07a40f382c5034e00dc2108be905ea0c84091829b00ca081c2d8898a8e571cac281470b96b2224457a85e7090d1b266f8870a86371b845c1419b922224545a586030d8e127c56f813391961ed443c40f98ebe088c2768207137203b607c86c8815b02b416b8b5916aa2d7c240813313ca184c13285750d8e066c0d8892502f615c40768037179617c417a85ab05361c4450d419b8d8e22b452a8bd70c060fb418d8bcb0472053c0cd81c489e7034427947bb88ae1a4c227812103491e5606c80c50a411df614d89db0edb220c1684759893e1f8a38bc09107a61bac2488579063d19b63368d0e8e1b1db42a1470b899a1c02384cb4114f5052675981488e033bc442b8ea70dd623c418f462f8c5e089a2c8cef11d4e3aec375831f04ba164437a84888dd72204462464f8b62193a36dcb5f0a4a0f3a36bcdd10a0a18ea350cb6115d2271a1a4c5af069119d66f48df116a21ebc14384b50c833744266463b90ae18be25a89ee863f3bc418f40e381c61c4a230c0d91696180c230462d94ca2872185c9e51696204c2858495143a2d9c31d8641159e0a6c250841f0615179e3ca878f130516d65af83d6825b0344062812c8b0333e4238455391ae15367648eb30db51506387802e8a5317c420d44f3818a19321e3cb6113be15ba155c3c71f0e0aaa275c66117cd13263be84c8899f2d5c14c84df06b513263c086a9110e260a263c9e311850fb64f183ec897f05c41bf448d829e104223dc1a50be227dc38b8528877338545e58e1280c7078c03141198b6a0462080cb5702020ee2210c62d16a9104e2b38a391d3e2d5458e837504ed06ee30788190ab2193a03ec07b00fa06ea208c3d71655101e197839717610f0658e8a2b0a9a27c21d1c8cf09c63c7a1a4c8610b010cb66f88856858717044878f21054e0a4c24642ad896e3c14784428380fa023417a829b0bea2112138ce13169a2d2c378821f166228dc42b416185862d42099c3cb08b504c6753886e825b204c496411193a22d3a06bc6210709024e5ac89c90e11024651c84b50911016e088805b055a0d245ac405b81220f2c1f283d7098e04b400486050222035c19689ed111a143c000807d0126284456185410f3e2abc5aa8a1f0d420b5c0d28951149610cc2dd8131097e0e3445184f700b622f4469842102c22e3c209882f06e21c2c23d827082630ea41cb842881230f5c26380d708222d441968b4d13da2234287813316ae28442a082d705060e8c1e5813316ae2b0c4f6811107ae0a0c3dd832d098e28442a082d7025a002430280d708222d3428784f700b622f4469813116ba2f2c0d28ac101210e8e1c683a9012217c43178a4685072ba45ac4133898e035c196850f05060b5c5aa8397071a13dc02d88d302650a0e088834916b104c65618b5113da223403e809302621eec5ae8a470a6206942198a4b14121b5c210880f050609c41dd870d0bcd0ab65aa82d702220cb42878b57065e0e5c156838c825b10445a88b4d0a1e00042a983e482230cb414d886b16aa2d5c169832f072e20941e0832d10d62d5c1978b55104a0e5c5a68001022222c4021883f096504461968b5505a6143c4358b57065e0e5c1c6805b0aea13dc434829b01ae10445a88b4d13da01f4049812d04be2d4c45283f916b20e0457485d50be21f2c0d280dd03ba044408f8a730816) (ReplayFast.packedGroup 6 0x18b205fcb51105a2bd402085d7045502165af803b02e22d2c409870316ad017e5af83d680831e3c3c8850080772d7c5aa8b5904ca15d416980d116be2d541698f871d3e3c0c5ac8d99001619b42e58da112d620ac2c582650aea28042da8f5d00763c9c02086f106f62f044f28a731d660f8c1f288910ae2017c19e895119f202141cb827b12b618840d987cf0cb220cc33285731c2611c40568de9122e0ddc5a28b311de237c443b885707a63a9c3758f0d0b46155405f814f038a07343518f1f119e155c7d98aa30702043c106408596be2d54020803b1b3219b42e58da112d63e1c50085b50de20dec4f28bc11d6615c402f8b5916ae2b2404240d196c22b144f28ae90d42139c1b5830116ae1f7c0b28b09123a0e5c1c684f7105e20cc3328b51065215c45ac8575112215cc1a08351119629cc06e8a4b09c1021615e857280bf2d641f283e31e4e108c7b58f5d16aa0b4c74f800b1056162c33685cb00be0e5c197827b0b2e256c31081b319f21f3c32c88330cca384c2388de9122e0c441228377166237c45a28fb310ae21dc4ff8dd11d4e13344fc8701125e135a02fcb5916ae017c2df8ad700a60a6c3b689468083360c5a5803b1e4e2d542da84231ed628047ae8b5f05a63e1c74f8f0316b23664005866d0b9636844b5882b0b1615d4448804101a20cf44f283e307ca15c44a88cf9010a0e5c13d895b0c422f2c3e78659106619942b98e1309162d446f4891706ee2d146f888770c5e3a9c44089f9015a3bc43758f0d0b46155405f8633093e3acc2c88fb3154610541c040d196aa16d45ac8d83169600ec79384231ed628047ae8b5f05a63e1c74f8d99001619b42e58da112d620ac2c5881307c60f9402f8397065e09ec2cb895b179633e43e788330cca384c2458b511bd2245c1228377168a37c47d988770c5e37443818ea70ace3bc438b40bf8f0e27cc7d98a5107462dfa056c92709ad02165a588130e062d5a02fc8130e062d5a020cb4b0d8e360c01d8f2716aa16d42118f6b14023d745af82d31f0e3a7c5ac8d99001619b42e58da112d620ac2c588130aea29cc46388dd0cc22ef431987891d923acc4f283e307da1e54042833d12a233e402f8b571de209ec5e587cf106615cc709848b16a237a448b83510081021646e8eb3118e3b2446d8b5911223c9c7ae8b5f16aa0b4c7c38e9f001620ac2c5866d0b9602144d683e7083d02165ab8ef1065e09ec2cb8bcb0f9e20cc3328cf91c262d446f48917048a122c020405f8f1a240c230404186ee2d146f88fb30b3218bc1e9859080772d542da8b5f16b209944098613017e0dec5e089e514e626f4448803b133626644c488fd1222245406d88e916ae15cc43c8b9100be2d541698481072e11042ba84d3064210844038041007a00dc0d180fd085a10440428aa90b55017e09b8b5080772d542da8b59017e2f0444889bd1d660dec5398b5f05a6279424086f114023d747c38e9f1e063664005866d0b9636844b5882b0b16099440985750e162d446f4891709a6164c06883970ae20c6c37e816715c200ec5748b0b0fbe1f9c4cf8fb31ba20b1470988e91bb636145a284411be22eb443b89ff0d46085c42b84cd1d4e28e44fc8ebb11e2167445c8f0d1e3e0a4c5bf82a71e363c2477b8ef91de22c7456b82a30fa500ee5aa85b516b202fc1bd8a73178226f45af82d313ca22443858b5101a215c418d8ae102ce1bf401d832f072e3664005866d0b9636844b5882b0b163a7c48b859304ca15d42698de91d66127449184810de228047ae8f871e0620e47d9805f16aa16d45ac803b16be02fc1bd82d313ca2f0444880d1065e0e5c539870b16a226f41f184810c26280440980ad1346036c47489af06361bf40b38ae10f7626e40f38037105e2fa202fcd85175a2cc46f88dd1099a0a1c43b89ff026622f42b58ec914aa173c5648b911de21d8c5d3859d1e1a3c7c1498b7f054e3c6c7848ef716723aec753805f04e22dc44dc8bcb03f2084c10c88650726293c4da41378da22e52099cb5116b222444de8eb30c263d7474f8f03134623a44d589af08823bc4351821707a62dc42ce8ea71d761bac7868f1f05262dfc1538f1b1e123bdc59c8b01105d00ee5ac8b5f16aa16d405f837b05a627945e0889101a20e5c6cc800b0cda172c6d0896b1056162c74f8a730e16245c2c982650aea2d442698de9137a0f8c75984810de2184c50088130ac2303436386bf0d8a00ec6c287630fa62eb42cc8b311be204cc4cf898f0d6e036c47486fd064210844038041007a00dc0d180fd03ce041a099cb5916aa2f044488eb314e61bc47ae8f871d3e3c0c41c8fb3026626f406d856b14a904ce10b87af13fe37442e784cd0b3a2dc47538ebb1672222c7868f1f05262dfc1538f1b1e123bdc77885bf00a60b4414d8a3a820f12345c340d194e6184c5ab85bf13562b5c01986c708f502fe5a586c70c262d542da8a0116be0b4c5ac82650aea26f444880bf1336227c4cc898911fa244448a819b16ae0344301813314e623a44f28451020e0e5c5a586c705a6204c56c83df13721bf427a89830be228140a781c7092a2f340e28395052a076a083cb5115ea179c3a08bb70a6e21e42dc8107037504ce4888b4b122a180c3638789026502fe5ac8891137a2d2c5008b5f04ca204c2ba80bf16222c2c3ef898f1292))))) (q (q (q (ReplayFast.packedGroup 6 0x14e44b383ba823f3bbc1e9859d0aaa2dfc4678f1f1e1a05d408f815082cf279456b88ff10d60a04441857105a1057e3a480e2824b00ec3a68a0116c1047e37a8b26815b26f452a8898810b042418f404196be00ec39f8b510fb61f6433682650aea0104056817109a615cc3a68b610a1e2d5424082d302e219844f286f116b22d5c1cb832f12b61cfc5828eb31c263ecc3a5874903ca36644fe8001020e1f3c793842316aa2d5c1cb832f05a6143c78185cb1b4225ac0b68917168a3a7c43b8ef107a63dac6f48f87066e1d9404289510b0102b65af803b0e9a2d842878b55160a3d7421180411d663a7c3ea866d1b32172c6d0896b102615d45a58d8312922eb4056873f0cda172c3ed8e1302da245c5a288771de20f4c7b5874d1f661d2c3a488bd14aa08647648f871e4e0c7c59c8ebb03363a9a056c5730fb22d2c7c3874d16c22d5c3638d830a1e0b4c1cb832f0e7e2d445828f5d084636642e58da112d61f6c709816d122e2d1443b8ef107a63dac7d98de90fae1f543a5874913fa00040de85f516962d644ad8891102621e43ba8653134626bc4d380ad02d2059c18d40ad815a23245e6843b02ba281c507812506522db408f815f107906f679387cf024633e44a883e4820f2d644488b5514aa21e406d88e90ca60c6c59186fd0886071c0834123975a048c1808590815b2d2c5348455134e26bc5a586c70c2609944098805092a18d4092865f061502160568f5d1d3e27fc7788de9166202146f8836702a2167478680ad1eba02142aa8367069102167788e9f13e22e9c5908ef716723aec0cd8ea680832d645ab8b5516be00ec39f8b510faa19b46cc85cb1b4225ac13288130aea237424f84d5072e0c8402084bf037a27942f089f3038e15c42f840418e7e2d443a68b6116ae2c147ae842316aa0e5c197850f0596235c4508f0316b219b42e587db1c2605b448b8b451d3e21dc77883d31ed63ecc6f487d70faa1f643a5874903ca204c5a58d8312922eb47c383e3106e20bc3e786590cca15cc4fe85f5010a2d644488b5505aa21e433789af0cbe0d8437e89b90d1a0102042cf2712a233e40918df103763a9c3758f0d063e168c59c855509222dfc04284888653059c57340ad96ae137c056432196aa0b2c26183170e1e2012180cdf10375075e7868ebb03ad0b6e6f886410e010b1622f81a485872ce445c42a3929a2d2a0afc15f03e909c65b384370f8d08ae3358b92843322f42a94215918e23742a641499d920522099c51f0265084e6f48df10c820a1a101c72b09c5076e3098b5715ae23f44d58499129604b442d41d796723c7c10141cd872e0b2411940d99e2a0d9478b40c581b2031438684f2837727bc25a8856833737a436b8b50830316fc409861311fa26ac09682da82133a7c08441659d4e1baa0a8cde916a23a7c4ff8175118a1bd442b8ea6826719ec32241238f9e122a084c0ef11e21bd426640ef9d3e2d5475d88f116720dd426640e38ae62aea068c29d034900ee5ac8b5f00761cec4f28be70ade2ba45b040bf9e2a3c5c351836506be075a056cb5716aa0a642678a3101de2774449405f96620cb2020c6c701a22b741bc85f114320a6c17a876b01c60d6201dcb5f007605c45a586c71026062c4a4818903022d545ac81091d3e3664005866d0b9636844b5882b0b162d7c01d81851c260ddc0b88d83175a204c0c58949169606245aa8b590082017c19980ad00822d7c01d899b081d02b679382b305a628041cb862112b60fd432c88330cca2a8c5a880ad086e2b5c4f283d707c610b40f380430846224428a8355017e1bf45288122815b3a7c00585cb1b4225ac415858b16be06147098377122e2d1443b8b5506660acc31083f515463ecc6f48b510f9e0b4c1cb838d14023d7479381711b062d2c0c08f87102627941eb83e308aa3dac2cb842319f202b42458ef11be20f4c3178ea70b221bac7598a5f063e130c1848b3905f2124414d8489145e21ea084cb61158a04cc1698397056a256c332857302a20d444c0889100ca0d045f588d5021229120a8cb61048904ce5a588130e062d5a084c10908bd048e5f58536817f2d644488f6b1eba3bc47d98f871e0619b42e581e70a2a1bf427a8a41118e23743c98ec91d66245c2cc8b4507a627fc5d38f0d063e168c59c85551d762dfc75388cf1e3e1a8c00b8dd10c7602be5988402810b233c00b86a31e3d01ce1b1870480bf2d7c01d81711696204c3818b5680833a7c6cc800b0cda172c6d0896b1056162c5af803b030a384c1bb81711b062eb4409818b12922d2c0c481811f0e2d547818b5900be3dac211808505620b4c50083971eba256c0a88b5f007606240c0808505622d541698b59072e256c500805f112205c45a586c71026062c4a4840f16222c2c4f283e308aa10b40d88073015e27945ac889100820ac40f385150dfa121c33240738d8e03445ac895b1122204c05f8b5912b61b1c0f384590f062d6444882650d2613b422c85f10246286414d802b05fa1dac0398add042a04cc29c41519e4e20cc3328b511bd2245c1888245168a3ecc43b8dd10e06376c7788df107a618ec75386eb1e1a0c7c2d1855516fe233c78f8f1506ce1a8c271897f13d2005c36f8b69167104ce10e822c815f29445028a0b067e1ed40578a2907da0682020cb5115ea010452040d19496) (q (ReplayFast.packedGroup 6 0xa4351802c8227044c0f28a69135e17d438381a1112226f43638b5f02522bc40a88451082204bc2048425060a197a089c6f710f2068432985e90bea1b1c0c586131026114403a40ad8c6e11a417e88e9064602b40f280a3025102b637b85f5112226f45b0832f0a1e184c409853f03c604a40de83de81472d8437e8af115c210f434884db09ba191a016cef1118e3b246f4800b10ca16341bb859907a629c46c188011b422d2c7ae8fb31e06028c2ce8b3d015a1ef43fa8df1168a27bc10a8ea703ad00a6016802880eb0e5c5b0832f05a6143c29f81e3036607d41c7806700ea10dc08f407596c20d6c19280751465041e0008b5514021b1c1cb832f16be0b4c287849f0b8e2b7c234840904661a7407c40fd94b21a4c0d240f996aa17c43468a1b086e0a6c43489dd034a07740e882af0d561c3c2d240ad9ba2376a015c02b0ae5018620884f502bd00be3ac8b5e80572d541408b61005e204c309803b015a0a244fe85e916ae0e5c197899b0ca61d2c3a48b5911222d7c4ca898f05a62c2c4cf8b110e763664005802b00c2120412b83ab0c7a2c8c33088e914d623e419180db025223d426d84dd0d0e2b8410040619b32002c0158b5505022d8401788130c2600ec056828913fa17a45ab8397065e266c329800116b21d243a585f50e0e267c14e81e511222d7c4ca898f05a62c2c588873b16a215d45a5894907ca03e45ac8a0116be204c539806108161e2413586ef14e903e609486fd15c20c9428a84db09ba03e426c8a7514a20484572868d064e2b7c58a82fc81f32d845aa8a0116961b1c2f48b57072e0cbc4488b5f16a2184c409838f01f229a43c48a0711920bf43a7848f025e150c03b8393029e09640ec81c481f32d2c3638b5116c2142c2a081f080572d541408b61005e28044098613007602b414489fd0bd22d5c1cb8ef11336194c0008b590e921d2c2fa8707133e0a747098f031eba2d7c1698f870e7637a45a88fb31d3e22c40b88b4b1b0625246e886c71002219422a80b70b1a2f340158bd906ee281c3518b4510ee0f4c2ce80f91bb637c44f78ea702ca3c3478f829316fe0a9c78d8f091dee041c4fe85e916ae2d643a4874b0bea1c1c07e812e820f231c46e814881f303dc1428d0f0aba33e2056c02f0fe62d6405689e505022d84197802f132a2f2c39d8b5f0c26266c5aa898f05a60e5c1c78b5103c6097c4ab81850fe62d644488a01133e00ec2ba82a30ad603e435f84c7119629cc06d816881f32d541cb8b5103c62d7c16985750342041c5aa839716b22d7c169800f090206a414140ad96ae2b5c0c0400f865e2d7c5aa82d3102615d4007894900c100be409803b0c2620243a5828116c21d245ac80ad04422d7c2fa8b57065e06cc289887914aa26f44d183a916aa0b4c1c7818513fa22345a8825f15b215d4151810705022d843098b5110262b6401d88090e921d2c4fe82210a26097c5ac80ad16ae21e452a89bd13460ea45af8b5505a6061419781b30ca6255c582802f090206a417a402f8d8e1d2c2fa874916b2295414e89a7135e21e44de89fd111a2d445b086130076204c2ba8949005e29c4089402f82522bc4570802f085a07c407c8a6901f9041e5a5848109a6198408342a38a26237420384a505da11ac208428196b2058211cc0ab16b22bd44de86f710f21ddc4f28706846f2d644488404843327942088a430b7210942a488ab01621802109c0b117b506d637b8813064a26e415c84570d2616c4090860314aa06d208fc693023d07d612f81b3047107c61f283e303ce10b4158815101f105863a68b131071057e0a7816082bb2d644488af50a021b843cd8aa481472d6437a80a3116504ee1358a7482532d6443c85f5063500be5a5802f0b921c3c4fa850b02ba2db40948729046e0692089cb591122204c539866108161e2440286ef0c6a29d420f826b061503f60a787490e96295439f81e516962d6444889bd102627f443c829d0ca60e5c18d88c90dfa10ec0b0811314e903e64f2898308221bf42dc869d064a09ac04a865a8147069420f8ae1159e1f040fa400f9026184c4048b1312921b1c5ac81e30a2222442ba81f114ca27940af814f0fba05a44c38997001e1b3415180a310f1003e5ac89bd112223a41f189e51026184c4048b0b16221b1c0d981e30a2204ec07c8925001e00bc38789f501fa1cc40d28453027a169a0f8cb0b16222c4c363851103c62d640d982391122204c24a850b0e1e04940a781130fba01ac39889e503c614445ac8891137a05445ae831b148e06944cb8a4d078616e447481f105722fa4519843c827729d409d844f037b1bf44dc416996b222444de881306361bf451483251372113450c836f05720d0c1b0415f8a2204920a8c6fd145226e450e412593061bf44dc89e50d26104208fc5f11669038e4348b6680832cc4109403b80761d345af804116c20f5a020c04116be00ec3a687d703ca2d64071811f16aa12041698b610a1e2d64197839712b61964332870910a20d34192411f824a059c0af40e380761d243a587d90fae01045ac80ad1e4e2d7c3a68b610a1e12dc781873f0cda36642e58da112d61f6c709816d122e2d1474f887716aa3ecc6f48b511696360c0b18bad1d6627fc7c38a011eba047c3638b5905a6143c448832f072e256c41b882f0cca038c4f088ff10d6) (ReplayFast.packedGroup 6 0x172c6d0896b02da3a7c3de87f5168a21dc1e98fb30f9e108c1c68f5d104a3e1c6f48b511e4e3dac1f283e3085a0b3c0118cf908e201d45af8309093e0bec3c480aa80eb3acc03a86f11662374436440ad96c2246c5b08ae913d60daa03ac075169502ae14d8b66805b2d64007802d01c62d845af80ab0c1e0bfc0c9862116c22bac5aa8b5f05660ccc1b540ab81c62d845af802d007603c44f58b5f007600b439f85f3001e038c5b08aeb16aa0b4c1cb8813015a00b40718b6115d62d7c01d873f0be6003c4488b5505a6204c23b83eb0cc2105c1958a3d0da202ac1e7889116c22bac5aa82d30e7e29e4159858700260adc199893f10e6107422e833f0ff20312055c28901560d441b540ad86d624741c28a7d12b606cc056828881e31cec28b8a1481c72d545af82d3005a1cfc1cb800f0076204c1978a010036143c412838d0c4213dc2f98bcb05122d64056c941015617d40248af517020fcc53986cf15521e2407185d2814b1aa4162402d80762d7c0168b610e9a029439d889701562d6436a40a58c0a2d540168b6116be0b4c01d874d0be627ac0078b5911222ba40528b6116b22ba45aa8b5f05a627ac1cb8a7d06660daa052c9c90ae21a7456285f1166a021620b8468806f0594042402d801e2d7c2878b55065e0acc1cb82d3071a13dc5e58e130036343c2e58d991b4225ac0b68e9f0f7a1fd45a28877140215cc2fa857108461f3c3108f5d1f0e37a45a88f271ed600ec5ac88910d3a17c41f283e30b2e33e4238802d03ca1d344fe8fb3006e17c45af8b5511ba2f0418484f5169626e459a8945109500de75989ff014a2d2c6c286f10756122c2b484890d7229cc6f88ea909ea27e421e8701069a23fc029402d96be143c5aa82d316a22804007801b0ae617d41978571056618841cb838d09ee00ec5ac869d0be20f941f1859711222f2c7098f2710260a240168eb3006e02b408786f708222d2c53983aa815b3ecc74f8d0f0b9636646d0896b0f7a1fd45a289ff0f9e33e42388b5116aa15cc2fa85710be222440b6887708463d747c38b5f1bd23dac0d080ad1f6611c42e58da112d6108c7ae8f871d3e2d547b580f113fe3d7445e812b1d922d9c42585cf0e222b5c03a40f181e23bc41e981231b061bc459882da815b2d2c6c281730de20eac592822709161bfc5398ea71be211e420889f90e02154429840a588e228045af850f0b9636844b584231eba3e1c7b580a31de20f4c0918d830de22cc46e886c881472b5c435884a80eb360c091403780b62aa41f4402d96aa2f045a586c716be127c017803b102615d42f9828915be11a4204860313ca1e5407c402b93a6072c277843c8053144c5e5827a801f003c01481db16b1003e014800f0c1a2d62007c02916aa0a045b0800f04ae27945af82d30a1e05c424086610e7e00ec409861316b226f44488af5172a2ecc55986d10f4e1adc4cd887901562022007c029001e18345ac400f801e2d645a5857100521cfc01d8af50a9e151c0d2803b00521cfc4098613047220244cd8236801f00a4007860d16b1003e2b88b5900522d2c3aa89bd001e02ac2fa887902b9003e014828100562d8401d873f169628044de881316be148c2878613101213c44cd898f04be003a015cb4b16c22d5401d873f14021d545af86c71026148c169850f072e0cbc3098575093e00bc2e38adf08d21e544f283e3081200ac07c84610c1a2d62015c2330b720124176867f130a0e3c1fd873880530a045b0861316aa00ac0558b5f0a1e0b4c016802916b100b65ab85bf135604b456b802d16ae17a44fe8ad71356204c37b86c70c060294080811916ae2d7c0d282be805b2d2c1d5803315920292014cb5505022d845af850f05a600a41d58a7307c600ac0558b510c2600ec2b8802d10f200dc3a585b10d3500de015803b16aa0a045a88b5f16c200a41f1850f05a60eac5398571005a0e5c1978891137a2d541d58a7316be12045b082570156184c43c81a114aa04a4329828311d22c8c01b832303ce028c58589af05a900b64488b610a1e279419788130e9204340878b9116b629d40b781e7024900a65ac8b4b00561bdc055861310f200a43a585b10d3500a64098b550c262d7c1408b6100562d2c37b88910d8e143c16989bd0ae202ac43c8397065e062c5a8803b0aea068452a85f50e0e0a7400085e90ca601d45888b0b131e1fac089802b00ea1fe470987eb131e2c2c2ba803b0c260a045b08b5116be062c5a589bd10262d5437b88911402143c1698571015606842fa85e9020e3acc43c865314aa0a7438383971f0e366474f8661081600a4351802d00021b1c1cb8b61065e02b421384ab12ea0d6a056c0ad0962079c41f85eb044622ac342411382521bf40da84b103ce20fc2f58219044629ac0a7854908a2093c090813a815b2d841978515023d01d62ba803b0c260a045b08b5100562d7c0c58b4b137a2d5437b88911402143c1698571015606842fa85e9020e21e43298a55072e0cbc4d189af015a184c4de802b01562d2c37b887914aa268c1408b6116aa28045af850f0ae20cbc0c58b51007615d40898613137a00ac0558b4b0dee21e452a89a3134e26bc2ba803b05022d845a88b5f0316204c5aa889114021b1c28782d30ae206842fa85e9020e3acc329829d072e3e1c6cc8e9f14e6102c03a87ed1c26))) (q (q (ReplayFast.packedGroup 6 0x8dc2d4415781022d5c1cc8105065e03241f183e50cd62d544a883d716961b1c5ac88911392279405a848314ca299c0ab88af12b222b44fe83f5020619844708191006a218c47a82330472078c3184191915a0f5c1f189c913ca10b40f381b1047229543018065046d055e5ac84fb019222444e48b570cae0c0c3c481891162079c043824b043a19cc44d8157105e169c5b68329053614dc4be8358820b0b4c5aa40d781f614da064c61f01ad02ae2de85d50ef60414339408196b206740408b610e9a1c72040c19d01022fd4361817115ae02d45ac8b5501860e74169803d090204bc06482f7001e224410989e50cc227244708afb11be23ec1e58871110623f44c6853a810306745ac80ab16aa02c42af8b59033a2d2c4488b5501621b1c4088ad7016a09ac4e48a5d11fa17a41f1842d057e079c0d880950102180c1118089112a11140ff89fd0c4a29540c887bf041208b410786fd12da14a20cecb57016a2d54058819d0e9a2d842ae842c833b2d640ce8b57016202d42ae842c833b2d8409f8629123a29720a4c30316d623a2097c2d317e504960a484d0816b2d645a882eb016a143c5b08aed0ade2792064ca6107ca119205acb510f660bac5a88b5916ae02d416f80c9106604945a88b5916ae02d417d87d107f90496007812f05b608a2064c2df07321e641a787d0816b2d5c1758b5116b204bc07c89c9024a2d645ab82eb16a204bc19789c901f202d40648b54824b0974390862103ea2d52064c17111220b4c52e83d7090219845ca88df0da2049205acb5516a22d2c3aa80b516b22d5c175812f065e27244488af50162297416280c9177a267431283190002194c10e819d048e2f7425840c996a21cfc17583f505a604bc07c8b5916ae0cbc52e8b9901622d2c3638811073227244488af50cae1e244f283e3085a06c40438271149e032412987e10d0622a2064c1b10c62199c121891101910b164cc82c514a9094e1758b51025e1d54363881116b22724448873f109a094c38382cf14161162175cb51060a2d645a883010bbe0bac28c889113920bbc1858b5916a2177c44889c905de0bac28c8bed0d62254a185c00f0e4218841598b54860b1ecc5ab422987320cbc4b1838d0c4208a2180c51916a20c041758b5516b21cfc38e80b114ba157a180cb5905d6146418082eb16ae006c5aa430196c204fc48e8a5d16a90bee39f8b5907ae2d845768ac512a6279440e84fe85eb2d8431086170c3620742e2836a85d7266c5a88b591122101216dc9c104b90b5635f854a859f1dfc3c08500858b1774280427184e22872153c61f16aa120401e817116b222444de82d7115e29541538841090a108433089e510f217342ed8ad305362bec470861514fd0a9e30f8b55090205c444889bd05ae2954210866113ca176c470889b11f223d411942a393c62d545a58481007a05c44488841090a1084330829b15f6238450c88fb0db903d64f18b5509022244210866115f62e44470823711f208cc07a421396aa084a144c4530b510a0e4d2848885031bd4209425d8c3e0892092c74714aa06c4092425b96aa120401e8171001e2d6444889bd02c22d8416b8b990cc2279443188410426238447a8afb11f20a6c396861f0466226c07a85db17222952124c72d0b4d08f619487a28473187c3908b51112226f45338a650b5208cc53b889a846f055c22985d50ce508ce41785a90652291a110c329083508660758520842b1cec28783c6840315c4340867c83eb276413d41f196aa0e5c58c41db9b322dbc2448dfd1bfe008458e87c31691076640883d716c21d34589825b123e17ba09cc8e102722be20ebc11f0d262f8c2f88bae83a3238461288e4839f037c43a417b80a205ea0e5c0f7166236645d641c58df2219a0deca21147106d623f8248804b011c012412d8e760dea024c4a31b4204b423880490601064e56b8aaf0be217ea0c1c70300fa27f20c0c1a10c06219a095c6f5134a04aa0b9ca7d0cba0ea445541698e1e218a0b3cea91d7609720afc15d163905460a88226804337fc1758dfc803f008400f89f082bb025c04c8b488143027c0508b4882a3269411e414987e20fbc123413f96c2277c5f7413b9d3e0592097cb6115d60f1a01bce9f1de2374401b412d952a0a12095c9690e0904a63a185e9034104965af80b10859048e5af81ed085904862e885ad099504667d986ae82270e741748100805f2d7c165802e806f37a40cd8ea7006d043e2f88084821b2bd42ee8820820f0b9c2f24101937e149207cc00f0b6903c65b08ae9138d038e5b089df06a22fba062c5791ded02b62ba814f0fb901fe0f181f4801f003c5ab807f16b202ae5b08ac712022ba41ee89e480ff2d640078a010ae62d5c0b38ac91575017e6f4805e80eb2d64188842708990126245879d166100b668780f70f9e0a34011c5cb122e01043788b4b1b06122c33a400f805a182c01180ab16b2003c5af8b55003600b43a5860b00760cbc1cb802301e20b4c1c684f7140201fc2ec808d039e224457a80490be22d7c2f9853700ea2792055cb6103062d6203acaf517020fcc53986cf0f1229d409f8b6680472d6401680ad005a182c01d874b16be17cc5aa82d303620e5c007832f1402209400d850f03660e3470983a10a7a176c27b876f0d3a36642f889e51de22d7c5aa801b1a1e) (ReplayFast.packedGroup 6 0x3d7474f80b11a1e03dc5d6884702763a9c0818109003a3bdc3b1811881632d7c0f680b1085906060038b5f02fa2d445ac87b316ae024c1998b530a221a2c5aa417d96a6078c4e7415f8ee61af42904125939218742b9827281df038410c401d83ba00745298e9f1d662d4425e8de7099a03bc51c8ef71e12041414985af01ae06fc06483d11efe295c1cf81250575046636c8f0905260e7c08c412589c6057c2c240939122024a05fc79d17c9000e05f8003024905ce5b083ca82af03dc3ce8038825f03d40df41139ec2044a093ce9f10ed049678a8f1704360d941af81d2823f0a842d9411390be3dca082cf0f1e41040e78685a08017002c2c641018f62162a07dc00b0b1503e67d885b681eb3ec42bf40d79f6616da064cfb30afd030e08f8b4e8177198c0b940b5889209c2055c9e508210236512841e806b00d45a9408b84da07ea044c19b169d018e0318b5080f72c0c5a9407980f601e2041c0c70ebd020604686a680ef183c0e2406f8f522d7a036c04f095d003600682cc809f0a14245404b82561ae201fc8330c0a080201ec7fb0301001e0038b5e807305f459e403787a6167a015c4e30e52080a003cb59000e14642878b610e9a2b1427389e4800f001c5ac80370056058c5a58bc116a900de1e58b610e9a1c72015cb59000e00ac5b0874d0e3900d6405892880572d640038ad713ca0f8c1f283d7001e00ac0b88bf5110600d44f283d7000e00ac5ac800f139200dc1698b54806f23f45fa817111222b5c5aa839d007a12041bd82f70cc2195c470898d035e23ec1488648806b00d41698b54806b22444e48b55073a00f4240810105ee198448288e110da00da015cb5907ae224400783e307ca19ac4e480070a7a2b5c4f28b4b10221b1c5aa839d05a600e45a586c710222d641eb8891001e02044e480070a7a2b5c4f288fd0bd2187c301803f16b20204003853d07ae17a4301861f11fa2d54169839d0d8e204400783e307ca19ac4e48ad713ca02d42418a6514ce00d4301861f11221d244fe8a6314aa15b40c882110056212a01ac0ab006a0cec0f480890a4e087433981270ce100d65aa889107c6279421688b1034e00d433081a105ee238435a8036807f112406f81d5032202ac3a48a62807304040898387120a0e6c25c84c50bd600d4436803916aa120c3c482f70cc206e40db804a80731e3430181d4806f23ec3e6402b807e280a003c9e5010202d45ac8b571de20e6401b800705be127c0368007093e0b7c5ab8399010202d45ac80f907c60f94197822b0cd60e241c780c902c20eb41d8803902e20b840da842d03ce00ac041824b043a19c41328535009d00e60408b5907c60f943358b5707320cbc1c480f9006e001c16f838f0192127c05a8b55110a10b40f380870106092c10e86730ce209945a586c710222d5c4f28313061200e42418271149e2944219403996aa2d2c261843910c600e401f81a3072a150a036cb61027e1d345628ae902c2246c48c891d074a139c17a83b50a12129c05d895307722c3c5848f031ed6003c036817108ea0eac234878908fe21f4037819f06261022037cd85043e3a745ac84f7044a37a468785cb0f6216341bb8917168a21dc1e98b61158a2ac437881611e4e3e1c7d88f5d0846072c6f889ef02ca3c345998f151e2e0d9c3b1836306ca072403b406d96b213dc4f28b4b0c0601bc2418adf116201b418482fc80df2d2c363881116c6073c5258a4d00dd01de12c804e80df17543448672806f2d5c1cc8b5907960f34582813f02c2247409282e70db5001e01b800702e22d64448808113922d5c5aa80c3007a120409784210cc2003c47081af11f601bc5aa800709022d5c01e842102e22d64448812f001e02044e4866111c206bc46f80c3051e0e6405a83e5065e2544064825b054e1d2407a8ad3102a0a8a037cb61158a29142ea80fb068100de1698b54800f2d5c1cc8b59020a001c1e583cd079e2c1409f866b02c224741c24007820a2d2c5ab8b55000e15d400785eb00760f641ed81d9166d001e0408d0f1b0603dc0828b59000e2d840b08b57073204fc48e838512a63dac5a580c90f0a36645d68f871d661c8470985cb122e2d142118f271f623d747788b5500de3a7c43b83d3006d001e5aa810516961b1c4088b59112202044e48b570732279405a83e307ca0f5c19789510cd6032427d8157000e22bc4ac8999131a22b44fe810300ee022c0e880d7086e2b3c569819d14de272451381910d7609540eb81a0833b09c450d82230536186442a8a5517ae180c03283ed03c6037c206807481af29bc4e487a112c22874283829b149a2d1c513819106b220bc11e8255033901de45788ad13fa0f8c3638b5713ca10b40f381b1010e092c52a8271043a0fb45148486800f055c5ac808116ae0cbc5aa83e507c6254427d8105073219ac1c780c916961b1c44889c913ca02d432b88df0606035c0d38189006a11a404581e50e9227f443c86530b4a01dc47d8191143a2b3c56989b90d22001c51940d787c62d5c4f2842d03ce021c1258271043a293c5288a230c2a035c0d241d78bb619e20cecadd0a55064644889c9144622ec2f8408b96aa00d4363881116ae022c569872d0536169447d81d681172d54363881116ae064450e827114362b3c111808b053615242d285830f721a420c8c9c914a2)) (q (ReplayFast.packedGroup 6 0x77c04841138226047a119c0f9119e08cc28d428f96be2d544f58b4f0e8a2bac4118ac50bee1b1c0e280a50be2221c3468084825f26ac14740b1820e2cb400f80a10161047e08f842281733a7c05c402199f202440108a38823f047c0974233846603d2097c0f904ba04ba16ecb5f16aa12040b8866085b706145b241298c0e2d3c56b8b5f16aa12044f2866102510b565af83e507c62d4c2888b5502f62efa0adc83b15e62b52094c22f169e27140b386a90b7e04a44578573101a238c342867f0866064c55386c502b62bcc5718827088908ce52b825c83072d3c4118b57046626ac2df8182852b156c14a42cf96be016c4b942cd8cbe192a164cad7006503ee07d82c5801a20aa14ac6810c9902be057885685033c0c0f7c1ef035e3c2407942738592384c1dc827282572d54164839702561c1433f829505020c5a00bc017017d0aee04b8bd28553184c2d8891509950a9e2128b7307850a8e6f48b4b1b0a1bc424441c982ae37a45a880490392017a070c6430e3d02f627988e101c202f2063cb5303da031c19c42a1969603bc3ca855b0a590a4667c806d0f9d0a3e308820e84e33acc59782708497128c0ab87bd04961e7402742818e1e2bba094c5bf0bd22b5c0948b1b05a906ae0d28433035509e63a28ac50e4e21d213bc6c71046287432885f10ab6192a05cc0b9096a086a129c8230742112c2c781a080e7094c3ab81651e2a3c5c1b3807300bd09560f980c4849f093c4db8254820f3acc0834139910e04e213ac01f01422482139c51304f509c674f824684db233c15485af01ae066428d426b9e0609520cec9c10c0e0e7c0b386a28097128c0ab87bd0202013c2c98b4510ee1d5c1298f151e2e0d9c0b2897f0095066652b825d0191065e0cc819703390036251800d169909767bf8a8684b73aa444040d79f0e035a07ccf8701f109667c3857c8207173c08142558b36040a129c3d30205093e2cd859e809f013c256424b966212b2123c579117108fe2bc8ef883df2ce477c402382ae008a0e2c1ef169d043657a81c48107144c0864015802a020a11ec29b06b501b60ab8d9908e216240368b4c824f0a7c09340cd968a0334093406d88061e74036423996ae26ac47e861315322ab211bc195169508d601d8b4c84672d5c56b890714b508b65ab85bf085201f4550403d94aa00f2115cef1036908a64d286f517a1086e759821a8147028c55d421f96c224644f383dc843b2a7c3a9875112e621ac383420396a6033c0c6818f056d02e67598489078202e20dccb4f16aa2d4c1018ac50d8e2d7c0c2849713ca097c41182d30bc606e43c4868d03ca24c436e855b0d561cd43b0421b850202e2009c0d3002508665b087451785084e29785328423247448987c8841f156434c415782ae2d320bdc0cb02f5080e5af83c48403156c1df41ff8f3e272c2258afe83fb24741c541fb95ea068a0fac661065507be2dc87e483bb2d346cc81dc835716e45ba81aa83d72d2c5a686f11b321f3c6878d851c2a33e46e8849283d32d844ef88d083bf33e468787cf0acd06066cc8b4d0f9e06020eec6f110fd0766340880c83af2d8457489df158624041ee41d5809e37c20e9c5b10c99072e41186c70ee106b65b08ac5035906e65a987fd0d9500e601c8b311c2a215c35c81b91b0507263788b4a83731bc40dc41c58e7e1eb43678714837b03540698bc68373374420141b78c12181436541b58b8224ca0d7cb850209066e5ab896d0335068e5288a9c80430084233419f93821a720cec329111225dc4b2419b8b76111a0c8cb53116a0d720c0ccf91a1e04244ae417f96a6228c3b3417d8c0a206457f4173856a0e5c1c741678d022b2a08cc3af0231057e20d824e824b02dc080412385be033c1d983d482330e441c7410d819e101a05fccf91a1e02fa084ccf912dd041e0b38ef681ef277c18d40bf8f9e09da05ec0e70c9902e674f827681670b4c13d40b1893606f2043cf151e2e0d9c1b189790e0a021a049cb5303be2752043c49b0aed007643d8be480232c742e0400d817e0a12005c00716a6002c0f189cf16bd002e00587b316a1002e0058b59000e2d4c5ab89b313822d7c0c28511093e05f45a885df15ea02c40068b59000e2d7c0be8b5115ea177c5a98511030a002c5ab89b30666007426288cd0dca1b4c049400d81660034005800716a62d7c2888185002209e405e80b9085900365a586c710062d540068bbd074e27941f1842d024610bc5df8087119a1b941fb80b50da2057c51685f10ef219da008cb5f03d607b41f1801081672d640038b5f02fa2d4457a85df0016127c5a98511030a2d5c4d983eb05c60b740b98243122608d4466826504ce024e368809281632d6448888b6803b2d645a885df000e2d4c05c8b970166002c4d9862313820ccc19a801d02fe099418a409396b22d442ef89c1116e1de400ecb5916a22bd418e854480172d640038b5316be0614288817d16a2177c0498af5030200740038b5f02fa2d445ac8b530bbe024c0c0810d139214440c2800b047e03044ce8565126e049413981ef0aea041a005c00b16a9007611a88cd024a1b4443c400b9b062d2c0038b5f02fa2d4421187b31de22d646cc8b531ba209d45c684bd1bce002c70a8b45053e049c1e985df15ea07940fe80930302244c2888f871d663c0c2da8b991ed6) (ReplayFast.packedGroup 6 0x2d341f283e3070502a63038b5f16aa12044118b59137a22442b88afd0d0207444d789a7026a19e447d82f714ee06a42d485fc802b2d7c5aa82d303c601f45a5860716be05e45aa848107ca0f8c1eb89e516b226f44488033169e198405489fb01962d3407080ad146a05ec007842d05622a0432b81b1002a22b4531822313fa1afc10382b901da10f2056c07d1696181c5af817916aa12043308b4f13ca0f5c0658b4d01c2097c5ac89bd112200cc0568b4f16962d3403e860716be05e45aa84810cc227941eb80cb01c22d644de88910dfa2bc4074800f1272074407886bf17222f4409e88ef11da113c56985a681e3097c5af83e507c6078c5ac807d11222d3c53181b1015605fa074cb4b169a2d7c0bc83e507c60e0a056cb5d147a291c52885f117a210cc0e385b9015a1c9425040e196b226f444880db131a2bf2069cb59137a224406d80bd0b622952055cb5916be0aa422685d10155032e1708b4c81532d7c0bc8b55090219841eb89e503c62d6403e8ae9122612ec1348b4d04be1134243407d80662d7c5aa80b301aa034c216406f8f2a0762009c0a900262d3c03e8b5f00de06145a6406f969e16fc037882300262d7c236819516a204bc2f489fd07c60f941c18b4c80df2d545a580cb00de2f045a640cb96be0f2a037cb4f0b7e004c4d58b5f169605e45aa848116b223f4169866100de2b5c234805313ca1df2037cb591122181c2b8876903a1004e0098b6100de084c5a6406f96b2004c5b08901169e032c411803316aa2d7c16983970b7e22444e4806f08ee0a64464834b125e0b02037cb5900262d84574890111221e5c065890d169e2b1c4118b5f0b7e1b1c4ef84450fde07fc0378185169901be53489df16b22ba448088910f2e27244868b4f158e208c5aa8b5f05a616fc019866108d201bc20b811b0be210cc0708253125e1002009c03316aa2d7c169801304f6035421640cb96aa2d2c0658bc11699032e5ac8b4b01962d845748b4f16be05e45aa848105a6279414b8b5101e207944808ac707ba16fc44889c90cc21e5c5a687a50d961ff40db882901ba02f42f840cb96be2d5401982d301d209ea063c55503bd00ce5a7812900662d5c0548b5f019e031c0c28b4c818f2d845ac89eb126a03c2054c51716bd01f65ac8b61014e2404563828b043a07a2019c03316ae17b2019c129169a099c5af81850a222d5c0f1803300fa2d7c5aa8511178101f65a581630da6031c065842c806704a45a68b5f030a144401980a919f2128c6e880b700fa360c14286e9169e00cc4118eb316be2d340c2851102522d645ab84b70b7e3bbc0928f2715b63c0c2da8a011ed63d7421182bf032a11b42378e9f1bd2061c3f8850506ae21943d7812713fe1d5c13686d902762e9c5b8801f10f613346cc82a480fb00cc5af8b4d030a144409480a916be04a45aa8b4d02f62d3c0198823030a14445ab85bf05a6033c56d860507ca0ba4560813300fa1c6438d8a010f1a216423640a995b6060a019cb5f0a222d3c5ab85bf16b22d545a58033135623f416982c9134100ce5a78b4d16be14445a582e102522d540bd8b59112206145ab85bf05a6033c1eb8adb05ba003c302837b0eca05dc1748ad7159213dc560813311be00cc05482bc82732d644488a99157e02f2094cb57169e2d7c5a6814316be2d340c28b57169e2d645aa8511027226ac47e860705a604a424f83cb15ae13f412b87891696279413b414396c2050c28b821396be127c5aa82cb169e2b1c0c285bf16b219a44f5843f0f122d2c3f783e7121a18e4219886b04a5050e5ac8b5716c224045638ae916be06142df8b5511221e5c169851704262d7c28b818516aa2e8c5af8b5509022d645b08ae916ae2404448879713922b1c2df82d313d60b7404280f1052e09a40f287a516a2045c0db8829017a0b440d281430a65084e4f58b4b01e20a5c1ee882303ca2d440db86cb052a035406982130f6e17c420b878884272d7c268412996ae04e45aa8b5f05a614445a6818517320fe40948b5916be14445aa8b57027223f41698b4d03c6084c5a581830d960354069842c82532d44094823682732d7c2888b4d030a2d5c5aa813904ae0b7c1de413996ae17b45ac8b4f169a2d5c1718a011d3e108c5af851107f23dac7ae8905120227247598d9902123c9c67c84a31ba202dc3e78d0f02ae1ba425b85bf1dde04940f181b705ce2d7c5a6851103c606dc5ab8b4f16aa2b5c0c282d307f22d6444889c90b7e03a416e82e113ca0f8456080bd0236003c09c89cc85cf2d2c6c1819510460a5415f802d1bd22194093815102761bec01b826d151202c40838e150ac6003c11442e396b222445ab82e316b22d5c5a78b4d16aa280456b894b08462d7c28882d307f23dac7ae88911b323c9c67c84a31ba202dc3e78d0f02ae1ba425b85bf1dde04940f181b704262d2c6c1819510460a54363802d1bd22194222812702a204ec01b82e7013a1bd408a8563020e2a241368ae90f950b9e4e48b5710da0692171cb5115ea2362109cb5916ae2d3c56b894b16be14445a682dd13ca2d7c5a68b55090214441eb8b59112227245a78b570b7e078c0db82e1017a046c5ab8b590866084a170c829102617f216fc1bd005e0f8215fc6c716be0afa109c71305a2084a119cb5517e60b7456a41df8b5e08ca08fccf91a1e)))) (q (q (ReplayFast.packedGroup 6 0x208c5aa8b5f0d8e181c1eb8b4d030a001456f806f04f2360c0098ef1098212f467c84a31ba202dc3e78d0f02ae1ba403687af00a238544f780591bce060451c825b174e049414f85951b323dac2118f5d1e06040c74f8b4f097a004c7788dd116b22d7c12a81af1e120a4c2d780d70a36032412e8a5701e6005c0ce406396aa00145af8b4d093e19a202ccb4f16be0f5c013807d16b227043038b4d00a22d7c5a6818507ca0f8c1c1405196b2003c1124041969e2d7c5aa8a1717921a32013cb55000a00cc0418b5f169a06145aa80050596127c234805116962b7c5a8825f00b201f43038b59138200cc5a786c71046078c1f283e307ae27941cb832f04c60e0c451895702c2003c1c78027075a28745b3804113720a6c033806b0dfa015418388eb085a169420d81b10e1e223c40b405980a201f43038b4f16be2d2c363882316a20f5c4f2800516b2026404d855b0d020efc4d789a7169a061412f8adf002a1e5429088eb0d3e1cbc399814f06521e8a028c00516aa095c5a6402796b229245288bd0802b2d2c2ad8346800b01f45a78b5916be22440028b5115ea183400a88230d8e018c4f283d707c60f940d18b4d004e22d4133805116be0f941f18027116a00145a88b5907ae2d3400a807d169e18344de803316aa120416a817b02221d54007842d0562090c52a8077060600f404782db10f2160c0d48653072e0bca028c06500a204443aa800f00b101465a68b5f07ca0f8c1eb89e516b22bd45df86d300a207940e28bb70be229cc0af406596b22d3457a81a3169e208c30689bd16be025c0328a7114de01e45df86130eaa1cfc0078a5500ee0c0c018870708a6299c50783c880f3156c5af8b5505b20144330830d0e6a1aaa032cb59137a22445ca8bb501b5009e03e800516a200545a78b5f19f2128c6e88125016e2e3425e8de716b20f5c6cc800d0a0a1ebc0938b4d1ed62bd44f281a300c626f42118f5d00263bc468781810f9e181c5b881670276138c01b80691c2a28e408381af052616bc032800516a22d645af83d7169e2d3403e8607137a005441189e5004e29cc1bd8b54804f059c5ac8891176e2e540138b8080cb360c03c8b59137a181c0b38065051d01e606b851b0192097452b839f04361702034cb59001e1c82032cb5f05a62d52031cb5f030a2d32013c78b038900565a7800516a212f45ac8af519f2128c6e880b7171a379c759807d00263bc4019812516be2d545a58d8502f207e414285050f5e049c4f283d707c60f940d18f6b169a07745b8813b061e005445a82d502f605840888243169208ec74f86fb04d62cb403285ff01b21a1c1bd401580fa00145a88b4b16be0f5c4f2817916aa0b4c5ac89bd0c0e059c5a68af503462d7c5aa8481169e1834448808505ba08cc5248b9500f2056c26488310f161b44383865f141606aa002cb5f000a0b4c5aa400596be00140c28b4c800b018c5a78b5f002a1b1c1f283e307ae279403e8b590c0e2d340028191001e009c5398789006201a457a860d034604443aa805880d32d3c01981e313ca2d7c1f28b55002a1b1c0318b4d04be01f4303800507c606440138a730f1222d45ac816107ae003c018866109ca26f44488397065e04641c783b7008201a4033806b00a203fc0e0842d0416053c0d886fd0d76106c01e8a511222023203aceb303761bec058406588463d745af81af00fd01660d28a5500ee0a72020c1e316be2d54519843109b622fa018c82316b226f4448855b01be03bc29086f711ce03940e98a54804f2d3c5af83d7001e01f400a8b5904be00cc363882313ca078c4de889103a22a0446f88ad13fa009c411855b01a603ac37b8542804f01943018a63098e0cbc4cc80750636051437e89b901f900462cc8877003e028443d8040800b018c5a6825f00fa181c67c84a31ba202dc6c182850dd200cc5a78b5516be0054363882307ca0f5c4f281e316b226f475980131de2049468787cf010229cc5388a6f0f12366404a80a9006206cc00787211bd200b40a8812702760c3c0138397065e00442b18229000a29242fc870516ce02d421b8059047900465ac807d137a24e45a7801510462d7c36380a907ae3dac4f28eb308463d740098ef1020e2cbc0d7826b052616bc06b851b0192097452b801114a228745678ad316023c0c74f8b1d03dd00467598b5909c62f4474f839f01420042018cb5f169a0f941f18382804f37f443282170bf2009c018843703ee0ac421e40a9969e2d6405382cf13ad02564118b59137a22442ad846b0d02148432582a10e5e26bc4d3865f0442070a040cb4d04be01f43038b4f16be0054363882307ae27940f18b59137a22440408095001e24e427d806503a2237c52a8b9117a204f447788ed049102565a68b5f07ca0f8c1c14081969e208c070407f852616bc78180d71e12146c1cf819880cb27945ac89bd11222d3c2d880ab0e9603b41034063802a2d7c1f283e307ae078c5ac807d137a22440198b4f16aa12040bc81f90cc227ec5a68065146a22d4272817b001e08ec0d4842d0562074432b81b1012a023c2108a5508860c8c3aa806309de1a1a032cb4d04be2d544fd8b5f02f2120433081e300fa181c00a83d713ca2d644de889100662d3c03c80a9015a01fc00781a90cae020421089fd15f615ac5e88a550c060192056cb5f02f2) (q (ReplayFast.packedGroup 6 0xd9c01582af02d2150a01ac32f0399005600a800516a500567818b5916c22ba45aa8b5f059633e4409874d00e200545b0874d16b22ba401a89bb13c900d65b08b5915d20f1c5a68b5f00e22d541cb82990e7600bc21f837d079e062445882b7056a010c1a983ee802b3d7400a813f03ae0f1c5628215043e3c9c199891b1de22c3c5848605072e25541c28a7d09ee06cc1dc8d0f0f9e2d346cc849f025a04245a58d830496180c3638e9f168a00d41b8804b007620cc2aa8de90392059403981cf14d2299428186d9119e044c3ff8f0904aa12244d28309148a0bf2039cb59013a0aea038cb6116b22d545af8b5712020cc40178b4c80cb3d74379806480df096c5d381f304aa019e13581af00cd01b6781806a80bb0a4c02e406b85263c2402ec5af073e0172005cb5f07c9001e0058b53000e2d32033c555119e01962d7805d94ae035c02e406384b20aac02c405d84ba032402cc1bf0e7609fa013cef102ca37a45ab80730aaa16bc06b81bf019209740138a568017002c5a6405787962d7a020c8230e4d00e61618275048d009e46786d9035e021c12a4025965a09d412a400b96be145c00381850182002c5b085c3004e2d5c5ac871c80272d844848025014e004a019ca89055a0412013cb5f030a002c5b08007006600e4019802716b100e628b80c11426024c2e181e105ca1ac44af86ad066613dc5ac81a715d209142ed82ff09fe2b12019cb59006603045af851716a2177c44889c905de0acc5aa403396b22d442ef800b16c2244c5758486804f002c5b08ac512262d7c00a89a90515005600a8b60804b2d8448484e8803b360c4008b4b02762e9c4f7801f014200742824015958a07a2009c7530eb900165af851700662d3c5ac8b5f16aa00145b08ae900260b2c00a8745169a061424f89eb178210fc23487891696208c5628463035a086436381c50082048c48e87950ca20e5c4aa851d09ee203200ac0150026264c5a640158066004c5a88015169e00145b08b5916be048c0b089df158a2ba455b8b5516be0b2c06783b300f606340c7817280432d445af814d0832009200bc00516c200cc5a78b5916be2d5470a83b9042204fa00acb59169e00145b08ae913be2b145a88b5516be004c16588911392005448983730c0e2c345a68185093e097c5e0878916962ac45b186c71496025419f401596b227240028b6113be2d3c5628b5116aa2d7c00982cb00660e5c5a68185093e097c5e085e30f122d2c00a868d156224c441186c70866005c46e8021123a08444aa860906262f44150840a80432d3c5a586c71046097c5af818500662d541cb801316b222440028b6113be2b141658ae9027e13fc19f81e505421b2c1bf88eb01aa0c4c0a382b50715005e5ac889116aa2d7c1658ae91306053c475885d05420c4c0fe80f6802b2d7c1ec83db0029004e0198013000a2d845a68b55072e2d7c1698b59139211dc4488ae9030a0df4042866103ea0f3c451821107fe0cfc370814b0ae22f7c470401396b200145b08ae900263bc40198cf90946374405b8b4f16be2d547ae842313be005c25e8219035a0844793860903660b4c0678e15169a36644e48d0f0212061400681670f9e092c147806d019a2d145a581eb13de1eac12d82710041005e5ac800516c22d3c562801703d2029c4b9816116a22d545af89df15d22adc5a687c510521b2c0c2860704be22b40008373137a2244169898f11461a3c02e81490d2a17c459a808480433dac02b4017802e3dac6f48b51000a2d844ef8b4f158a108c7ae8eb316b22ba40098ef119f2128c6e88125016e2d7c5aa8f2705a6009c68787cf02ae1ba42828b4d030a36640c08287024e00e453982dd0f122d2c6c18ab11262008201cccf90946374409280b716a2009c68787cf02ae1ba46f48505000a2d3c5b080171eba3c9c0c08287024e36647b589df08462d644488eb315d2004c7788b5f147a2e2c06e811700b200145b0801716b22ba45c58cf90946374409280b716a2009c68787cf02ae1ba46f48505169e3d747938b4d03020a1c0938d9902122d7c0c2803316aa0e5c1698f6b08463acc0098ef109021bc4031874d0f4a385401c813b061e015c0f58a39035201c424d40638de233e42518dd1024a02dc68787cf02ae1ba40938d9902122d644e4803316aa2d7c1698b6113be2d3c56284231eba22447598ae900263bc427f82110366385401c813b061e015c51c8865093615c40f888fb11c101665a58d830043054409d830f00ae008470a83c70fce29d202bceb3020e2cbc0d7826b018d009e0028b6113be2d3c5628b5915d200cc5af8b55019e084409f84ff040624d200bcb5116be0f641ed8015800a2d845a78b5900662d7c5aa8ba311462d2c108813f03722d32002c00516be0f2a002cb4f16b22d7c5aa8005059627941eb83e307ca009c57a8017116a01640318b4b10461b1c5a68185093e099c02b8adf113a2304495897b0dce054c00a81550d520944234847d00ca019c126406596ca08c40f281ed098a044410382c70be2088c17880b480c72d7c5aa800505962d3424f83aa80b32d7c1f183e5002e22d45ac802715ea0f5c4f28005169e078c130889d11822d340c286d30e46044402c8b5f169a001424f8b5505960eaa02ccb4b0d8e2b7c37380150d81005e0138063169601f45ac89c1169e) (ReplayFast.packedGroup 6 0x37a40e4813102ca1bec13580148033000475986fb1b062d2c5968025003e028443d8b24802b33e46c181d51d3e108c7ae8b4b16be3bc46cc82a51c2600046e88075017206bc2e080031ed60f5a001c29316b22d5402e85af06ce035c4f4805905020662000c001000a2d4a000cb4d16be0054000850f16aa00bc5ab860500362de427b802716be00542878b4d16aa127c1bd8b4b00562d6400c86f900062ba412086f706a1000e5aa8b5f05960054000850f169a127c1bd8b4b003210e474f802f16ae18141eb8f6b19f2366400684a304e600a4015801b121605b46c182a50f9e343c01181c90b2a37a45a88b9908463d747788f27098201bc1418002804f011417640199d3e2d7c00a8b4d0002143c5aa849f06f600bc5ab83d71ed60b2c014802b0036242c3e78d0f1e062e64211827319f236646c182a51eba3c9c10680268003000400c85b916b22d5c4b689ab11fa10aa000c01516be143c0004035813e025c04e861316b2067c01d8034800300545aa800104ae2d32000c005000100d65ac89c117a100065a58b4d16b2184c00c8035002a171c000800f07f100d648a812080030064309802b002a2d5401a8985131a01cc03b8000806b006430988130d1d00065eb80010069006600c801516aa095c5a6404d974e2cb40334019802a2d7c2878b4b16be00645ab8163169900665aa801516be171c00c83e3006900665a58b5f0032058c5a6401996b200545af83cb02c2108c1eb8f6b1eba27945aa8397065e3bc43e78d8319f2128c14287bd1a1e013c4e0828d16961b1c0808613102600ac1658b4d1b32127c03d800f16a237a40168939053e0064111804d016a29a45338a650bc62a0c74f8e1304fa21dc0e488371ba20594281811f006e09540d7805d1e063c2200cc7cf1b0633e425182850f7a343c0278101169a0054309807b005a0a7c6f48b5116be127c6cc8b59079605841eb8f6b1eba27945aa83971de227041468b4b0d8e204c01582cb052a3a7c2f888770006178c5418e1304fa072441b81650032212c50e829b14ce299425086970d0a19543ad843b06d211144c4811d032e0692026cb59138224e43098a51149e17c421a84330ab620dc16640199d3e108c3e78b4b0d8e360c56980191ba23c0c01b811f0db2095403540038f9e360c67c84a3050a1ef4687804f02020a7c74f8877002a2d7c1e585f11b3227945aa8397065e3bc45a586c71026120c23e847308aa2cd450d80b5086e0a6c4ee812b164a089c09881650006024400b8e1280073a7c5af8b4d093e0f2c21183d71ed63d747788b5903e6095413581af052616bc06b80590192097452b804d07620c4c78184091e12000c1cf404d96be2d3424f83cb08460f5c7b58f5d16aa0e5c19782cb16b20e3c0458043085a0154204800300d9011601d8072805700ac00a8b5504ae2d32015c73b00562d5c5a68b55005e00145a9402b80561cec00a8b5516be02cc03f802b0e762d5400a8b7909ee2d7c059860900360114039823505d9011600a8b5516be00ac00d87cf1b0633e425182850f7a343c027810104e62d1414f873b16f213dc0598609051a2d2c3638f27104613045ac804503161f7c1fc8057169a36647b5805113ca3d7401781c9001e2b7c6f484231de216541b6807110ea176c2f8860316ce21a474f850d00f901165ac801516be2d54015873b016606cc3048b4b10462ae45a8873b16aa00545a68b991d3e108c7ae802f16be127c6cc8b59005602cc0d9801b0f9e182467c8d83051a343c7818397065e09cc5a586c71e4e208c165807916ee130c2348f6b07c6062445881e7008a010c0138a8f06e212ec259820504120d4c0a0804d109e291203fcb53037901f6244806e804f33e40e484a3050a1ef40278b4502020a7c43b8b591ba2009a03cccf90392360c25182850f7a013c5a28101053e00545cc8e9f10ee108c7ae8b4b16be1b1c4118b590906073c03c8f6b1ba2009a015c73b16aa00145a9802b16ae00bc5a6404b813e02745ac8433175500ae39d8b55002a00ac5af85c707c600d2015cb4d000a2d4c6038b13002a2d644e0807b16a201e4015800f00e500ae5a6800516be012c2418b5316961b1c6038b13104601e40078071005501ee5ac89c100a216d2038cb590132026c06f87df086900ae5aa873b000a2d4c5a6802f1de213047098b4b19f2360c6cc82a51a1e374414881bb0f9e092c5a28c0716b2270400a8b1300f201446f4811f04b62e9c25182850f7a040414f8595001e3dac5af804b09062e647ae86c716222c2c41185f100561f7c3f586f70df2279434f80c30ad606845b38685159e3a7c43488b303e6095443281a504d606bc05f829305020192015c00516a62c4c03c8f6b16be012c2418b4b16222c2c5ac84951d3e00ac038407996be2fc2038cb550e762d4c5a6802f1de205940f980c5035e00dc00a8b9908463d74589805d1e063c22025c73b16aa00545a6800516a600bc7788cf91b0636641528b5f093e2d2c3638b1116162c4c70984a3050a1ef4080882305962a0c2348e9f06ee37443748b4510ee012c39d8b55002a2d7c1f185c70069012e68787cf15a207245a88de90262059408f81f3018a09ac0d7898f00e20264025407196ee3dac5cc84231eba006402e8f031e11012e04d820080332d64351801916962d545af82cb16b2))) (q (q (ReplayFast.packedGroup 6 0x5e5a88af500d2005c240817105ba2794005816f010a08bc1f184d90abe04e4560810b0be228340cd401796b2004c5ab84990e7e2b5c4098b4b0d8e0afc052803e802b2d644e480728023006c67c8d83054a204c0098b570b7e2d2c5af850f057e1b1c00680fb1d3e2b5c0078eef00023acc251817d0216245c2c98011003a005400b8e12803b2d644e485bf16be000c2878b5505a6224402580bb067a21b200ac0011d6633e42518ad70b7e1b1c4098003057e042c48b8b4513fe28047ae8f6b16b212dc793850d034a017c00a86fb0276093c2aa8065119e3c0c36c401b99f2360c152801316ae2d2c00182bf14023d7407d8b591d3e003c7b584b71dde3c9c0008eb31a1e01a401687cf139205f4125812713fe08a403981a5044e1bec09d824f0aaa005403288cf1e061b6200ac6c716b22ba43a687cb022a09ba009cb4d16be0f5c5ac8b5f16aa000c28780b30366384c67c801b0f9e343c6cc810904962d140008eb305a60cbc1cb895b00a20724187801305ba3a7c37d84a302ae1ef408081271bd237440c0803904d627943788f6b08463c9c5008f5d0aaa16bc00f802300062d545008b59001e00044488b5f00363a7c169832f0a1e0e5c4ad805116a201cc7b5842319f2128c68787cf02ae1ef4080824b016606cc7098b45024e204c793801d0029008e6c282a303b608fc0d788cf14ae097412c806300b23df406486ed142208aa00fc4231ed62d645af8b550006143c05981b31c2633e400d87cf1a1e3664084824b168a000475982d3065e0e5c4ad805103920c3c007801305ba3a7c37d84a302ae1ef408081271bd237440c0803904d63c9c5008f5d0aaa16bc4f286f11272007c0018b5514022d64007800111222d7c00d8e9f05a60cbc287839712b601445a880731ed6108c67c84a31a1e1f3c0ab87bd0202092c05981b31c262d1409388131e4e1b1c00a8b5900022244470807310262ba45628843114e037458486e30511007e6c282a303b608fc0d788cf14ae097412c806300b23df406486ed15d2210c0b580dd036a2c241538ef0802b005477885bf02fa2b5c15f811b17a100760008b5916be016c1d08aa3103d004e5aa8b5f19f2000c00d81090f9e343c5ac850f016606cc70982d3065e0e5c4ad8051039237a45a8800f00e63dac00e8b5916be2d54001850f016606cc7098cf900361f3c687810904962d140008eb3061e360c5a58dd1023e09c425181570f7a04040938b2f04d6108c7938a011eba15542d780131de224f449d817d0be22794425401d96b22d7c5aa80030a1e02cc0d98e1319f2006c3e78d0f0212092c5a280011d660b4c197839712b601440e4830f16a2360c6f48b4b1ba2047c13884a302ae1ef40808127165e09ac00780731ed6108c7938a011eba15542d780131de214f40be820f159217d42f880a280273d746c18b4b00063c9c0008cf9020e06bc4678a5704ba018c7be86ed017206d2001cb5900062d5c00e8b6100262c4c0028b52803b00740028b52803b2d7c2878b5505a6000c5ab85bf10262b5c5ac82390d8a26ac47e8b55169a1cf400e822d0ee100765a580530755000e0148b5900061cec00e80030a1e2d7a00ec37313c9000e00f8003000a2d645a98160800700145ac89bd00062d4c0118b510c1a2d3400e807b169a2d545af84810fee05c45ac802b004d007e00f800516a5008e5a98b4d004a2d64306800316be05c45aa8481137a1fdc011807b004e00ae16b87a709d604da013cb5f16aa2d64448865706f500965a98b59004a0aa42ed40259c2633e46cc82c5001a37443748b4500023acc0018b4d0de200bc6c282a5015e0c3c6f481dd019a2d4c01384231eba204c5aa8b5f09022d644de88910fee008c7b5802b11be07445408a6305ae17d474f8ac917221bec778817504d600940d78397131a110478186950d4601aa017cb5316b200bc15485da805f2d345a980230002000c5ac89bd112200bc5a68b5514e60dea017c8df15020d144cf8bd680572d340018b5514e60dea001c0030053184c0028b5280070014001402796be0f2a011cb5f001e2fc2001cb5316b2008c001850f16bd008e5b08160802b3acc4ff8de91eba3744044850500ea1bec09d81af04d6013414988cf00ca2d22001cb4b16a6007c00185bf025e2b5c2f489fd0395000e5008b4b0d8e2d345a9800116b226f4448800316a22bd4306873f0eaa295400a80410a8e2b4c41a803b105a00f40ac89110bad00565a98b4d0029007e5ac8b610e9a116a00ec5b5001d00560008b590c1a2d2c3aa8a5516aa2d7c3638823137a27941eb81fb001e00f418189110c56194c0d282d30062039c47d8a6905f1000e0008eb316a63a7c7098cf90946360c14287bd1ba21ba45a289ff019a2d6400a816108463d745a58b5f1de23664152882307ae3dac001809d012e027c2dc87e909c621946f48505003a01d401b81af00ba3c0c784400396be0f5c7b589e516a63a7c5ac816108463d747098b4b1046000c3068ab90eaa043401f87a70df20342001c0011d6633e42518d83050a1ef46e886e9168a27fc0668ef116962d645aa8de90112141409d86fb00ea09ac0d78f031e12000c02e8367010e15ea00aca0119f2128c6c182850f7a040468787cf009e00047098b45024e2d4c5a680351de236641528eb316b2058403d8e9f16a2) (ReplayFast.packedGroup 4 0x2ba44098891027e0f1c48e8b0905662d341be83ef15de0d4c212804311620212000cb4b16aa2d7c2408b5900162d84000800913922ba41698891078e2c245a6800f02e20b7400a8939010a23845288453078500366878cf90f9e055c5ac800b16c20e840008f6b1de22d5c574881316be2d5400182d31e4e224475984a31eba108c09f891d12320acc30181b31c262ae45a68d991bd2245c0b6800f00922d1400a859502760c3c74f86fb04d615542d780f900b203d412e8a57119e06bc00c8b2d090205c40ae810e80172d345af83d700262d5c56b85bf16be143c4098b5505a62d640008891002e36640098b5716be000c2878b5505a62d64448801105ba002c1f1800d15ea01a45ca816f09b21e6c2af86a4801b2d7c5aa83e30a1e0b4c005800f00262d5c409800d002a05bc26c855f15821a3a006cb5f16aa0f8c28780051c260b4c00589e500020b740b8848100262d5c2df881316b22244006816f09b210b40f381390be20182006c0011d662d640098e9f19f2128c0068917168a27fc07d812700062d545008f5d0846003c7b58b570b7e3bbc5af850f10260b4c79388911a1e04243e789c9039224e405e86fb027617c40c9824f010a0374542855515c216bc06b80590192097452b88cf0066041c59682a314ce2c02008cd990021)) (q (ReplayFast.packedGroup 3 0x2d6400581d700162d845ac8ae916be08545ab800b16c21d345ac8009001a00040078b5900162d841d0800116ae204c5af8b55000604fc48e89190566180c0d98371157209945a6814d004210641ec80471161003e5a58b5516be0b4c5f98b4c801b12a45a887210ae6038a004c00316aa0e5c5ac8b5f05a629f4199813e8003002c5b08b5915d22d7c10a800116a200240018b5516ae0e5c0058b5f05a62d6453e8333027d00260348b4c800300040058b6116be2d6457482148003000c5aa8b57072e002c5af82d316b2000453e8333027d0006000800d00062d545ab839716be11dc16982991192002c5b0800916b2) (ReplayFast.packedGroup 0 0x5a78007000218140028b52800300040028b528003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a00000900000004000a000000000000008084000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a00000900000004000a000000000000008084000000010000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a00000900000004000a000000000000008084000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 86, 91, 99, 157, 159, 174, 204, 207, 229, 231, 234] 0x4a00000900000004000a000000000000008084000000010000000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
