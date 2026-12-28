import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1578fe)) (leaf 0x1d22c454889)) (.fork (leaf 0x1a21842884d) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1d439855) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x19231c62889)) (.fork (leaf 0xd619431823) (leaf 0x12681c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e638c698b3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1762cc5583b)) (.fork (leaf 0xbe16c2981b) (leaf 0x11e80c))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0x18624c41803) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1a233c66891)) (.fork (leaf 0x1d21c434865) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2402803004003004)) (.fork (leaf 0x1be2fc5089f) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e22c456831)) (.fork (leaf 0x1aa15422815) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1da3446688d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x17627c4d81b) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2023045f8b9)) (.fork (leaf 0xc21742a81d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19e27c4888f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfa1b43582d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x14227c1081f)) (.fork (leaf 0x1422744c821) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 62 1 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x15a2944682d)) (.fork (leaf 0x1a61cc2d853) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1be36c6585b)) (.fork (leaf 0x108175) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b63346588b)) (.fork (leaf 0xda1a432825) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x120810))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19a2444688b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ae35469853)) (.fork (leaf 0xf61ac2582b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f22e45a899)) (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021f43a86d) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1a233c4784f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12b826))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x85)) (.fork (leaf 0x13a2544681d) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ca354628c3)) (.fork (leaf 0x10115f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x2023c4688b1)) (.fork (leaf 0x12e25449883) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1b235c698c7)) (.fork (leaf 0x1e61dc3a873) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 86 [82, 70, 22] (by decide))⟩,⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(bitC h 46 0 0 (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2bb)) (leaf 0x15a2ac5288d)) (.fork (leaf 0xb615429843) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23646b899)) (.fork (leaf 0xf21d432835) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d234464889)) (.fork (leaf 0xe619c31843) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ae27c4b817) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xf616c2981b) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ca38c52865)) (.fork (leaf 0x11e23445883) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1c234466851)) (.fork (leaf 0x104169) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x12222408809)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e62ec59893)) (.fork (leaf 0xc21642a849) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ba3546685d)) (.fork (leaf 0x1f61ec3985b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xd219c31847) (leaf 0x12a824))) (.fork (.fork (leaf 0x102145) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1ba2744d88d) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1c631461883)) (.fork (leaf 0xc217c2d84f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x1a224447889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ea3544a855)) (.fork (leaf 0x10316d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x15629c51883) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(start h 5 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(bitC h 53 0 1 (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x1aa15429815) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1dc33837) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x19a32c6284d)) (.fork (leaf 0xea1b432845) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1b62744d88b) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x17a2d45689d)) (.fork (leaf 0xba16c2a84d) (leaf 0x121892))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23a4728a9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e635c69893)) (.fork (leaf 0xe21b435865) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x4207c0e81b)) (.fork (leaf 0x1c22844f899) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17e2ec5989b)) (.fork (leaf 0xf61742d853) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x2022043c861) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe21a433849) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xa212423809) (leaf 0x6604c)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1021842c821) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1aa2644a893) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xbe16c2784b)) (.fork (leaf 0x1171a7) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2b3)) (leaf 0x1762b45588b)) (.fork (leaf 0x2a0340380600a213824010) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23646b899)) (.fork (leaf 0x1ea1d439865) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1a232462889)) (.fork (leaf 0xe61ac33863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x13e2644b893) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f62ec5583b)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1da394718c5)) (.fork (leaf 0x19224444809) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e234467851)) (.fork (leaf 0x1d21a432849) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x11620c05803)) (.fork (leaf 0x13e26c4781f) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1762d459833)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1c23746a89d)) (.fork (leaf 0xfe1ec3585b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da3344684d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x10ea1b)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ba1742a84d) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1da3946686d)) (.fork (leaf 0x11018f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ea3646a855)) (.fork (leaf 0xda1942682d) (leaf 0x131832))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xea1941a825)) (.fork (leaf 0x14e29451883) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(start h 1 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 89 [90, 93, 25] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0xea1642a853) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f636c6585b)) (.fork (leaf 0xfe1dc39867) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1121cb)) (.fork (leaf 0x1ca1d434865) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19a2344580d) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1b635c698c3)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x13a2540e815)) (.fork (leaf 0x1822844f89d) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17a2ec5989b)) (.fork (leaf 0xbe1742d853) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x19e32c4784f)) (.fork (leaf 0xf21a433865) (leaf 0xf15db256))) (.fork (.fork (leaf 0x101147) (leaf 0x4f01e)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ca354668c5)) (.fork (leaf 0x1021842f851) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1a626c49883) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee3646b897)) (.fork (leaf 0x1e61dc39853) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xba15426845)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(bitC h 36 1 2 (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 45 [46, 47, 41] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(filled h 14 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17a2c4568a5)) (.fork (leaf 0xe615429843) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1b23544c859)) (.fork (leaf 0xea1942a835) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b633c668cb)) (.fork (leaf 0x1ca19431845) (leaf 0x12789e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1422644a889) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b616c2581b) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3b472865)) (.fork (leaf 0x15623c45883) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xda1ac3182b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1b21642a849) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ba3344e85d)) (.fork (leaf 0x102a03) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1a233c6388f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x10c145) (leaf 0x2023e470881)) (.fork (leaf 0x1422744a81d) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x19a324628c3)) (.fork (leaf 0xbe16c2781f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023c4778e9)) (.fork (leaf 0x16228448889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021c436831) (leaf 0x1328b4))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1622b41882d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 86 [88, 82, 94] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1822c456891)) (.fork (leaf 0x1aa1742a845) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021e43b859) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x19a32c4684d)) (.fork (leaf 0x1ca1b432825) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1b627c4d893) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1822fc5d89f)) (.fork (leaf 0xba16c2681d) (leaf 0xced96242))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1aa34c62895)) (.fork (leaf 0xda1ac3284d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xbe16c0f81b)) (.fork (leaf 0x14227c48821) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x12622c41803) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf21a433829) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb212422809) (leaf 0x7506a)) (.fork (leaf 0x14227c4d88f) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ae33c648c7)) (.fork (leaf 0xce19431843) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16a25449815) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc214426849) (leaf 0xea1cc2a853)) (.fork (leaf 0x1622a452889) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x18c7112ae)) (leaf 0x3a05c0b015229852028)) (.fork (leaf 0x1a21c42884d) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1b235c6a859)) (.fork (leaf 0xea1cc32855) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1b232463889)) (.fork (leaf 0xe619431843) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1f62ec5589b)) (.fork (leaf 0x1b617c2d84b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1da3a4728e3)) (.fork (leaf 0x13224444809) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1a233c64851)) (.fork (leaf 0xf21a432829) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x13e26c4b88f) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1762d459893)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba3346284d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1298a2))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x2023045f8a1)) (.fork (leaf 0xfa1742a84d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19e27c4780f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b235462855)) (.fork (leaf 0x1da1b43584d) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xda19416825)) (.fork (leaf 0x1822844e821) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 62 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0x101153) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x102131) (leaf 0x1b634c6585b)) (.fork (leaf 0xf21dc39837) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b633c6588b)) (.fork (leaf 0xea1a432845) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13e2744d88b) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19a2744688b) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e6354698c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xda14426845) (leaf 0x7a0d40e815)) (.fork (leaf 0x14227c4e899) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17e2f45d8b3)) (.fork (leaf 0x102159) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1021f43685d) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x19e32c6384f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x87)) (.fork (leaf 0x1ba2744681d) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1ca334648c5)) (.fork (leaf 0x10c15f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1a625449883) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1e61d439833) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1722d41c835)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(bitC h 40 0 0 (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(bitC h 43 0 0 (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2bf)) (leaf 0x1da2b45588d)) (.fork (leaf 0xb615429813) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1b235c4c859)) (.fork (leaf 0xfa1d432835) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe61ac31843) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1422644b889) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1b616c2981b) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x15623445883) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e234466851)) (.fork (leaf 0xf61b435863) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x15222414809)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x16a2944a835)) (.fork (leaf 0x1b21842c855) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1f61ec3585b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xd219c23827) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x105145) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ba2744d81d) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1c632c61883)) (.fork (leaf 0xc217c2781f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1121ef)) (.fork (leaf 0x16224446889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x108a0f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(start h 7 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e22c4568a9)) (.fork (leaf 0x1aa1642a845) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1c23746d89d)) (.fork (leaf 0x106a0b) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba3346584d)) (.fork (leaf 0xda19422825) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1762744d81b) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fa2f45689d)) (.fork (leaf 0xba16c2a81d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1d239464869)) (.fork (leaf 0x19a2744680d) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1e636c698c3)) (.fork (leaf 0xe21b43582d) (leaf 0x1308b0))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xba16c0e81b)) (.fork (leaf 0x1822844f891) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1b61742d84b) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023846e8d9)) (.fork (leaf 0x20220438841) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d21c434867) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd212423809) (leaf 0x6b056)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x19e324638c3)) (.fork (leaf 0xd619c32863) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1aa2744a893) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1622a453889) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(filled h 42 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2b7)) (leaf 0x1622b4558a5)) (.fork (leaf 0x107151) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1ea1d439835) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1d232462889)) (.fork (leaf 0xd619c31823) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ae27c4c897) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xb614c2581b) (leaf 0xc4581300))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1ca38c628a5)) (.fork (leaf 0x19226444809) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1a233464851)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xd613425843) (leaf 0x14620c11803)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e62d459893)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11a804))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xf61cc3583b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x19631461883)) (.fork (leaf 0x1ba1742a81d) (leaf 0x123816))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14224447889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ea35462855)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x105603262))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xee19c1b827)) (.fork (leaf 0x16629451883) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(start h 3 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨(bitC h 39 0 3 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0x1aa15429845) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1f636c4d85b)) (.fork (leaf 0xee1cc33837) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1da334658c5)) (.fork (leaf 0x1ca1a432845) (leaf 0x128820))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762744d893) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xc21742d84d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1e23a4728a9)) (.fork (leaf 0x19a2744888d) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b635c69893)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x14227c4e821) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1f62f45d89b)) (.fork (leaf 0x1b617c2e85b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1be35c6789f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x19e31c4784f)) (.fork (leaf 0xd219c32829) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x10c147) (leaf 0x5702e)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ca33462845)) (.fork (leaf 0x1021842e851) (leaf 0x12589a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x13a2644a893) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee35c63897)) (.fork (leaf 0x1e61cc29833) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xea1942a845)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(filled h 22 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17a2b45288d)) (.fork (leaf 0xe616c29843) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1ea1d432835) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x19e3346584b)) (.fork (leaf 0xea1b434865) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1722844c889) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xda1ac2582b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x13a2340e80d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1b21e42c855) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1181dd)) (.fork (leaf 0x1021f43d875) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1be3446788f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xce12423843) (leaf 0x20238460881)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1aa334628c3)) (.fork (leaf 0x1be17c2d81f) (leaf 0x124818))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023c4748d1)) (.fork (leaf 0x1a22c448889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021c428831) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 86 [82, 94, 70] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1e22c456891)) (.fork (leaf 0xea15422815) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021e43a859) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1a23346288d)) (.fork (leaf 0x1ca1d432845) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xfa1742d81d) (leaf 0x122814))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1e23b4728cd)) (.fork (leaf 0x13e2444788b) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ba3646a895)) (.fork (leaf 0x1da1b435865) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf616c1d81b)) (.fork (leaf 0x1c22844f821) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xbe16c2984b) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e6394718a3)) (.fork (leaf 0x18622c41803) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d21a433849) (leaf 0x12d82a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2102202402803004)) (.fork (leaf 0x14227c4b81f) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ae31c61847)) (.fork (leaf 0xe61ac32863) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f63cc71873)) (.fork (leaf 0x1aa2744c895) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21d439855) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x20238440861)) (.fork (leaf 0x1d22a452889) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x18bf102ae)) (leaf 0x1d22e454889)) (.fork (leaf 0xe214426811) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1d439835) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1a232463889)) (.fork (leaf 0x1c61ac32863) (leaf 0x12689c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e638c59873)) (.fork (leaf 0x1aa2744a815) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1b617c2d853) (leaf 0x11e88c))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1181e3)) (.fork (leaf 0x18628c41803) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1a233c66851)) (.fork (leaf 0xf21a432849) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x640a813024043084)) (.fork (leaf 0x17e2844f81f) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1762d4598a3)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba36c6685d)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1a23344684d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x129822))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x2023045f8b1)) (.fork (leaf 0xc21742681d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19e27c4788b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1b235462895)) (.fork (leaf 0xda1ac2682d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x7a0d416825)) (.fork (leaf 0x14227448821) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 62 6 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(bitC h 48 1 5 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17a2b44682d)) (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x1be36c4d85b)) (.fork (leaf 0xf21dc39867) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ca1b434865) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3cc72875)) (.fork (leaf 0x13e2744d893) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x120890))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x15a2744688b) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1722d44c839)) (.fork (leaf 0x2b03603c0590ac15024018) (leaf 0xb956b236))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021f43a83d) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x19e32c6388f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x7)) (.fork (leaf 0x17a2744a81d) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1aa334648c5)) (.fork (leaf 0x10615f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16625449883) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b235c69897)) (.fork (leaf 0x1e61d439863) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 86 [94, 70, 22] (by decide))⟩,⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 44 [43, 42, 36, 60, 12, 108] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(bitC h 46 0 2 (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2bd)) (leaf 0x15a2ac5282d)) (.fork (leaf 0xe616c2a853) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1f23646b859)) (.fork (leaf 0xf21d42a835) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1d236464889)) (.fork (leaf 0xe619c31823) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x13225c4a889) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1b61ec2d853) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x13623445883) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e234466891)) (.fork (leaf 0x107169) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1322240c809)) (.fork (leaf 0x17e27c4781f) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1722d44a835)) (.fork (leaf 0xc21642a819) (leaf 0xb5563234))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf61ac2d83b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xee1a433847) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x103145) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x13a26c4681d) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1c631c61883)) (.fork (leaf 0xc217c2d81f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x10d1ef)) (.fork (leaf 0x14224446889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x10616d) (leaf 0x106605262))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xda1ac1682b)) (.fork (leaf 0x1c62cc51883) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(start h 6 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 90 [92, 74, 26] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1822c4568a9)) (.fork (leaf 0xea1642a845) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1da374668cb)) (.fork (leaf 0x1ca1d436865) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xfa1742d855) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f23a472869)) (.fork (leaf 0x15a2744680d) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e635c69853)) (.fork (leaf 0xe21b43584d) (leaf 0x130830))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x14227c4c821) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1b61742d853) (leaf 0x11d80a))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1be35c4f85f)) (.fork (leaf 0x20220438861) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe21a433829) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb212423809) (leaf 0x6a054)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1111c5)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f63dc79873)) (.fork (leaf 0x16a2744a893) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xe214427811) (leaf 0xf61ac2d84b)) (.fork (leaf 0x15229c52889) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2b5)) (leaf 0x1762b45582b)) (.fork (leaf 0x2a03403805109c13024010) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c23646b859)) (.fork (leaf 0xea1cc2a835) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1b232462889)) (.fork (leaf 0xd619c31843) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ae2644b893) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1b617c2d81b) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1da39471865)) (.fork (leaf 0x15226444809) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1a233c48851)) (.fork (leaf 0x1d21a432829) (leaf 0x12e82c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x12620c09803)) (.fork (leaf 0x1be27c4d81f) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e62d4598a3)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1c23746689d)) (.fork (leaf 0xf61cc3585b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x110a1f)) (.fork (leaf 0x1422744d895) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x18e31461883)) (.fork (leaf 0xfa1742a81d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1da3945686d)) (.fork (leaf 0x12223c46889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1b23544a855)) (.fork (leaf 0x1da1b42682d) (leaf 0x1318b2))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x7e0dc17827)) (.fork (leaf 0x15629451883) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(start h 2 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0x1aa1642a853) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1b632c4d85b)) (.fork (leaf 0xfe1dc39837) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ba334658c5)) (.fork (leaf 0xd219422825) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x13e2744d81b) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x17a2ec5683d)) (.fork (leaf 0xc21742d855) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e23a4728c9)) (.fork (leaf 0x15a2744888d) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xda17426845) (leaf 0xea1541a815)) (.fork (leaf 0x1c22844f89d) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f62f45d8ab)) (.fork (leaf 0xf617c2e85b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1be36c6789f)) (.fork (leaf 0x1021fc3b85f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de33c6384f)) (.fork (leaf 0xd219c32849) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x107147) (leaf 0x5602c)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1aa33462845)) (.fork (leaf 0x1021842f821) (leaf 0x12581a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ae34c63897)) (.fork (leaf 0x1e61cc31853) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc214427849) (leaf 0xda19426845)) (.fork (leaf 0x1171a5) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(filled h 21 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17a2c45688d)) (.fork (leaf 0xe615429813) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be3746d85b)) (.fork (leaf 0x1ea1d432855) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x19e3346588b)) (.fork (leaf 0x1ca19431825) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1b22644a889) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xc758730c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea394628a5)) (.fork (leaf 0x1962ac45883) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ae354698c3)) (.fork (leaf 0xf61b43582b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xba1340e80d)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1822e45a899)) (.fork (leaf 0xf21642a819) (leaf 0x11b806))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x104a07) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1a233c6384f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023c470881)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ca324628c3)) (.fork (leaf 0xfe17c2d81f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023c4778d1)) (.fork (leaf 0x1a228448889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021c434851) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x720dc1a833)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 86 [88, 94, 70] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1822c456831)) (.fork (leaf 0x1aa1d42e855) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021e43a869) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ba344668c5)) (.fork (leaf 0xea19422825) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023e4748b9)) (.fork (leaf 0x17627c4d88b) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ba1742d84d) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x10e1e9)) (.fork (leaf 0x10f18d) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xda1ac3282d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1822844f821) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1b61742d81b) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e6394718c3)) (.fork (leaf 0x14622c41803) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d21e434867) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd212422809) (leaf 0x79072)) (.fork (leaf 0x17e2844f897) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ae33c638c3)) (.fork (leaf 0xce19431823) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f63cc718d3)) (.fork (leaf 0x16a2744c895) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe214426849) (leaf 0xf61cc2d853)) (.fork (leaf 0x1722a452889) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x18ff1862e)) (leaf 0x1762b4558a3)) (.fork (leaf 0x1a214426811) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c23646b8c9)) (.fork (leaf 0xea1cc32835) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1d232463889)) (.fork (leaf 0xe619431823) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x117195) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1762ac4d83b)) (.fork (leaf 0xf617c2d81b) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1d2394718a5)) (.fork (leaf 0x15224444809) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c234467851)) (.fork (leaf 0x1d21e434865) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x13e26c4b81f) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfe1ec3985b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x19a3144684d)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x202304588a1)) (.fork (leaf 0xba1542681d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1da394668ad)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ea3646a895)) (.fork (leaf 0xe21b43284d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x15a29416825)) (.fork (leaf 0x1c22844e821) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 63 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0x108153) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1b634c4d85b)) (.fork (leaf 0xf21dc33837) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3943a86d0cc1963084504a)) (.fork (leaf 0xea1a432825) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x17627c4e89b) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19a2b44688b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e635469893)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xba1540e815)) (.fork (leaf 0x14227c4e891) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0x104159) (leaf 0xba56d236))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021f43683d) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1de33c6588f)) (.fork (leaf 0xe21a433865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x4e01c)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ca354648c5)) (.fork (leaf 0x1021842f859) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x16626c49883) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1e61dc39863) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x20230440841)) (.fork (leaf 0x1ca2b452825) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(bitC h 40 0 3 (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 101 [102, 97, 109, 117, 69, 37] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 93 [94, 95, 125] (by decide))⟩,⟨(bitC h 43 0 1 (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x63e)) (leaf 0x1da2b45582d)) (.fork (leaf 0x1a616c2a853) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1b235464859)) (.fork (leaf 0xfa1d42a835) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x19e334658c3)) (.fork (leaf 0xe61ac31823) (leaf 0x12781e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b22644b889) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x19623445883) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1a233448851)) (.fork (leaf 0xda1ac3184b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x19222424809)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xf21642a849) (leaf 0xb6565234))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fa3746689d)) (.fork (leaf 0x1f61ec3583b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xee19c31847) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x107145) (leaf 0x2023f470881)) (.fork (leaf 0x17a2844e895) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xfe17c2d84f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1181ef)) (.fork (leaf 0x1a224446889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021c436869) (leaf 0x107607262))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(finish h)⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1622b454831)) (.fork (leaf 0xea1742a845) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1021e43b869) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da3346584d)) (.fork (leaf 0x1ca1b432845) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xca13422843) (leaf 0x112a23)) (.fork (leaf 0x17627c4d893) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17a2b44e83d)) (.fork (leaf 0xfa1742d84d) (leaf 0xce595242))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1d239454869)) (.fork (leaf 0x19a2b44680d) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e636c69893)) (.fork (leaf 0xfa1b435865) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1c22844f891) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xf61742d81b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023846c8a1)) (.fork (leaf 0x20220430841) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf21a433849) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xa212422809) (leaf 0x72064)) (.fork (leaf 0x14227c4d897) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ae324638c3)) (.fork (leaf 0xe619c32863) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xba16c2a853)) (.fork (leaf 0x1d22a453889) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 45 [46, 61, 13] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2b9)) (leaf 0x1da2c4568ab)) (.fork (leaf 0x10c151) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c64859)) (.fork (leaf 0xf21d432855) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1b234464889)) (.fork (leaf 0x1c61ac33863) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ae27c4b893) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1b616c2984b) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ca38c62865)) (.fork (leaf 0x1922a444809) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c234466891)) (.fork (leaf 0x102169) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x18620c21803)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb4561234))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ba3546689d)) (.fork (leaf 0xf61cc2d83b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xee1a433863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x17a2744d895) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1a631461883)) (.fork (leaf 0xfa1742681d) (leaf 0x123896))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1da3345686d)) (.fork (leaf 0x16224447889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1aa3144a855)) (.fork (leaf 0x10216d) (leaf 0x105e04262))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x620bc1682b)) (.fork (leaf 0x1c629451883) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(start h 4 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨(bitC h 39 0 5 (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0x1aa1d42a853) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1ee1dc39837) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x19a32c6288d)) (.fork (leaf 0x1ca1a432825) (leaf 0x1288a0))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762744d88b) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1822f45a8ad)) (.fork (leaf 0xc21742d81d) (leaf 0x121812))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e23a472869)) (.fork (leaf 0x19a2b44888d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1822844f899) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17e2ec598ab)) (.fork (leaf 0xba16c2984b) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1be35c6785f)) (.fork (leaf 0x2022043e861) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d21a433865) (leaf 0x12c828))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x5d03a)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ca35462845)) (.fork (leaf 0x1021842c851) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16a2644a893) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc214427811) (leaf 0xda1ac2684b)) (.fork (leaf 0x1111a7) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 45 [46, 41, 37] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17a2b45282d)) (.fork (leaf 0xe616c29813) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1b6334658c3)) (.fork (leaf 0xda1a432845) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b22844c889) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1822f45d89d)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xc8589310))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x15a2444688b) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ae35469893)) (.fork (leaf 0xf61ac3182b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xda1341680d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1722d454839)) (.fork (leaf 0x1b21642a819) (leaf 0xb8569236))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021f43d86d) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de3446788f)) (.fork (leaf 0x398370680ce18823026) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x5)) (.fork (leaf 0x17a2744a88d) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ca334628c3)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x124898))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023c4748b1)) (.fork (leaf 0x340580a012223846010) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xea1cc1a833)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 86 [82, 94, 22] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1622b448831)) (.fork (leaf 0x1aa1d42a845) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021e434859) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a23346284d)) (.fork (leaf 0x1ca19422825) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x118a2f)) (.fork (leaf 0x1ba1742d81d) (leaf 0x122894))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1e23b4728ad)) (.fork (leaf 0x19e2444788b) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ba3646a855)) (.fork (leaf 0xfa1b43584d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1422741081d)) (.fork (leaf 0x1822844e899) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1762cc5589b)) (.fork (leaf 0xf617c2d853) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e639471863)) (.fork (leaf 0x14624c41803) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d21a433829) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd214424809) (leaf 0x610a212422843084)) (.fork (leaf 0x17e2844f88f) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ae33c63847)) (.fork (leaf 0xd619431843) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f63cc69873)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21d439835) (leaf 0x10e615428))) (.fork (.fork (leaf 0xc214426811) (leaf 0xd219c32863)) (.fork (leaf 0x1722c454889) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf464ff83d087b728e45188b8687ab107420f826a875f0ebc4ec83d1940609c21c6c38d04d50f3e31683cd813e0a3a1e5c12f026209ba1dccbe510ad0ede4cd899f04d90ed614c8bcd05290ebe5b989d5049627621d5c415082209aa18ec38f06390ea620d841904d50e961f083e704dd0e161408441085a02021c1d007202d0c5618a8e6287030c54730437f862a397a1bec3151cb90dee18a8e5a85870b0c6bd4379858635e21bbc2c31aed0dd61618d7486e70b0c6b94191832235b21b8c1911ad50dbe0c88d6886db06446b3436b83223592176c2ed1a9d0d9e1768d4c86cb0bb46a5436385da35221acc2ed1a8d0d5e0058d3e86ab0c446734353862233921a6c31119c50d2e1888ce08693057466242f785ee32d21a1c2f719650be617c8ca6862f0be465242e1992e0c5c1708c8886570c5c642432996c21fa2193cb6306cd0c96592870110ad0c8e1c485ac864326745ba431d8962127a18dc12516d10c5672b80011cb107ee0fd8b6c80bb2dc41de805d07890bee65e8cbf012f1c0c04b8b7285e31c445ba42ed9a860a146a241919ac2358c0c88b6c85cf35445e38d5285ab35f46bf81bf837e2db2161cd6f055a35c206dc73501b62dba15fcd2f1a5a34045df40ff9a2e03fc68c400b801634a468b8d190582002c17483111a520afc66b8ce719f2002c188815d1a520afc6958d0f1a22340467a8ce506363352160cceb177633b215fcd191a2e33345d78cce80170c74161831119d20ba466d82fb19960bdc65d82f105820b5417382ed057e002c80a90131895002e0058c58857f0afc63342ed85da31c2173c2e718fd0b5616a8c8e85830b0464f42f185e232b2161c31105d2057417b82f919fa33fc6758ced19ce335c66c8ccd199e331c65a8ca7062a0b841618c871912320c63b816718e90c5664b8c911926044418a431d86220ba40ae8d131a2a340418c8cf919ce336418dccc5197a2ea465f43199a0233ac5db8cec862f0c5c639827318e90c5e1618c76862b1e145b4431199ba0a2466f42e982ba0bec664415d86220c5417482e10586326464d8c93190e32246418c7702ba31d218ac2f919510c4617b8cb685f70bec17c82f119550bee17b8cb885f332840018ca285ef32bc1408cb085e30b041748c9c85830b541608c8c85ab0b9c16a8c7c85cf0bb41738c6e85db0bb4178901320223122178c00b18ad0bb615f8c6485d30b041708c8a85830b541608c7a85ab0b9c16a8c6c85cf0b9c1749011201e311a174c00b18a90b9e15f8c6285c30b041618c7885830b541608c6a85ab0b54170900f201a3112170c00b18a50b5615f8c6085870b0463482c305aa402c8048c4085ab002c62742c3857e3172160c2c1058640348058c428587002c62842c198be0afe5b18c5a80172d7c62640098012303400542bd8012302c00542b98012302400542b58012301c00542b380122ff4005400780122f9c0054005800a2e5c00342ad800a2e540034289800a2e4c0034003800a2e44003400180022e3c001428580022e34001428180022e2c001427380022e24001427196ca2d845c1426f96c62d7c5c0426d96c22d945bf426b96be2d8c5be426796a6002a130cb4f00150976570800a84b72b6c005424f94ee002a126c90f000d092e48580068493241400342259206001a111c901000d088646a8002840b234c00141f7918e002a0f8c8c5001507b6461800a83c3200400341df8ffe001a0eec7fd000d076e3fd800683b31fe400341d78fea001a0eac7f3000d071e3e88002838b1f3c00141b18f92000a0d4c71b000d068e38c800683431c5c003419f8e2a001a0cec6e30005066e370800283331b7400341978db2001a0cac6d5000d064e369800682fb1b44003417b8d9e001a0bcc6cd000d05de365800682e71a6400141678d26000a0aec6910005056e003868f00090566003868d0009055e003868b0009055600386890009054e00386870009054600386850009053e001868300010526001868100010476001867f0001046e001867d0001046600186790001045600486770015044e3358008821f18fc004410d8c720022085c5db001104262778008820f13b4004410589ce0022081c381000904061bf800481f30dec00240f786ee001207ac375000903ce1b9800481e30dc400240ef86de0012076c329000103ae193800081cf0c9400040e586460002071c3210001034e18e8008817f0c6c00440bd8632002205dc317001102e60d18004816f068400240b5833e0012059c19d000902c60cc8004815f065c00240ad83260012055c15d000102a60ad8000814f056400040a582ae0002051c0bf0009026605e8004812b02ec002407f8172001203ec0b7000901ee05a800480f302cc00240778162001203ac0af000901ce056800480df01fc000406d80fa0002035c07b000101a603c800080cf01dc000406580e60002031c06f00090186036800480bf01ac002405d80d2001202dc06700090166032800480af018c002405580c20012022c05f0009010602e8004805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x3f6232dc34d1a450bee17d8cc08c3f187c66845cb853e0a745b8826f067a172c1e24657929e2dc2301c0dd0466180a326c27b179209fa1f4cec907d23b2a301c281082a180a323cf1d140a3c7a321cb71077a03dc1df4641875612d4252463f9c7a091c71d463d9c1e37b46fa463b9d92260c7654639893a2ed425343c187822dc231bc8a1111d17fe0c785608b472dc41e28b9b0781125e1ea85fa87ef0a5c147856100ee16f2029c0530d8a2da21eecb790a1a0c4a1abc9770abe23fc5ba434987e217fc138420384062db218ccb1d162e2e1a189c5ab17de168a188c3410c32150a183ca0113fa2e1a176c99d13420ba61ee8b7a85cf2c2c4ce8b7285ab0a6c14b4247848e0b541898b6c85ab22f45b44247860e2dba122c247048a09aa161c49716f5064622c8a0516e5057627e85b90a8503fe139869c81fb3b241fb8eca80170b9c31b82c303220bdc6af82ed06920b54005815d05d20c4469f8d2d1a8233ac18c80fd19da34bc65f874a81fb331466c80ff19da33ac6978d2d199a333c07e877716d103fe6738cd519ca33ec68780ff1a490b5616a8cf506ae0afc685434986ae0afc1a48d0f1a4e002c6a04637836a3622173cd9d1b3618dc6c582e71b1918de17b8d5b06e20de41b3c1b51b0d0bde1b38637069a349c17b83491a2118de69e834d1a42345c68c8d3b1a5e2f04696434d85ee3434685831905f30b8467842f785c20b5467b42e1869a18dc31c82f705f218d4170463985f6330a31bc61f19a518d631a8b6919221b1464946359922014c649462f9c92001c725462b9d06001474246299d2218a474883931d2518a65b8891d1d2512a62548b691e9a13747a744a99e9a12a47a746099f5a16547d7446f88de3f5c3048fd488df11bc5bd43559fee0af47fc43539ffe0024800434985aa33ec1aa861f05d2335a16ac35305aa0bec1a442d58c3e33520dacd7d036a35f416a8b6f101635fa0dacb6b1afe06d45bc462596ea39d447f8e768c4313d420d461f999a028466746179a5a34bc3e187c104e118367618ed71db23b247658ebd17ea3ad2301c08b01011806138828904dd17fe47189548bfb29345238b868beb00041c58337065917be4d386f50dd517b63bd876e880b10144c18b708aeb3e442ba8f928bc7274c5b945e1880e0ff413745dd96f62c1461d8b0c8bb7028c03f827886470c8c5bc45d990522daa0dfc1bf10162dba2ebcb690f36169c2eac7a704e1172e5b8829b053a0a8413783f90b962e122e9c229045609aa059cb71078a01742a58543020202cc13745d191560bcc5b545cf8b6616fc5c2416b853a05ac13f45cd81f6229c01c8b6a8b972dc42d983fb0789171e11580808b8b03245b4405380a62db22e0c5bb09fe150a2dec56b0ada09ba28ac5170a2a09aa2dac4a916d1169e5b4879b033e1e5a2d2c3a5077d16664ea8b728b2f0a7414b424f853e09ba0fbc1f7049e2e1a13ec279174a09f22cac5bd16f1140e28185a48b273bc44df8ef28b231f143e38b868b1f1bd43b5458d907a20e45c34587907621045c34427936e109a2c0cb6f100e213c4474565923e09b2237cfd51fae11bc5938b728abb229c447455b942a283c13845578c3211122a8cbcb04010b1e3938b47058e224a23ac47516e1153e4f98b748a770fc44a745079b72373a282ce010546380a278ca6b145d1386012805b004e1382277c9f9183a27ca094c12916d113b64ee8b72893313dc24c41db96f2142427341c783b62daa0d8c1c7036113ae3ed87d489d32de42d18c010b4d139e2d18b7889cb3efc15a8fc089c72dbc181843e89c32db40c7820089bf2da4185812a89ab04ac5b444cf84e2238c4ee412596d22eb409244cd961230b458742f189422fdc24e40a181420bc45b444cb9dda3c0a262cf5905663d6a259cfe10965130e5b483090249122e2458b70898314242f744bb89fa17c2233c4671fd512ce2338fe8890312045b944a994e62dd2214c4f70851126630285f8892f17e45ef85ee85af2dbc16b8bdd05a5089645387270ed9088e5b88223044a252a245c96712be253a236cb6b10520764413424b88da2dc20eec1dd16d506a60d4824a83b7077c0ed88248497092c13841d583aa2daa241c7230dd507760f081dd1049092e5b8824b049a252a214cb7b0c5a10a2240c44917da112a125c1a9049511d613883f1122e23644a844739f2215bc7c9446f9faa186c7eb446d92b2258c4a7446996e2253461b894a88cf3f9415c8fe688af115c5b441d583aa075c412446590a2213c136443d936210f2231c891185a225a230cb7112fe2b044a744578f2e307c3cc445196ea29944fb443f96de08fc1694431948210c20d8c1b1104d10f64d7826c887725f44bf8b86884b10945b844378ed6307c3b4443596622ccc5c344338a8e2fb42a4442996f608b42144431949e29645b98413093d092e1258270885f2dd44fb8c3d13e1108e5678422875f0ebc5b944298c0e17da169c2d316dd109e4da826c884b245c46e894c884713d42d4442184e20fc447c89768837150c2a580b30ad609ba20ccb6d031e07ea1c6c395071909264f7824913e9103e142884b0fb21f52206c18f0ab1102e5928b06881320cc41c83d085bb089c16e41ff83fe2db21facb3f163a2b345a643f1930225ec13843ed96e21abc4c0895087d714241eec62d0bdd) (ReplayFast.packedGroup 6 0xdee1b6863f1da10db61a1862b1d750d0e312834306da0dec73646258c4a3a9a1a1c65906861bc471946598c6e1bbc70e46378c6a1bac70446358c121ba46f946098c121b9c6ef460986e618d46e8437386d60dcc6dd436b836a0dac6d341b586b206d46c94601837a2dbc0d681c30c6e2daa211c42316f1101e203898513160ff4300448393621bcc140884d0e1e120a272c8b3057a29345668b2d16990e0e45f87ea86a319641a842e185c21c4218bc2e11a3a0c5c3048d3486b30b841ac83831a3d11be272846e8e0f1394383461f8c3e1c1a3afcf8f1f3d1d767c68f9e8eb73e3c7ce47599f1a3e723abcf6f1f011d467b78f7e8e9f3cf41bf474d9e363cba3a5cf191e5d1d2678d8f2c8e6b3c6479647319dda3c12392ceef1e051c8e7628eda8e433b1c76d471f9d8e3b7238ec3771d610c5671383148e3738a418a47199bfa384238bcdff1c251c566eb8de88017002c6e3471380163712388cd1d06b10b8638882e119e51c466778d0886a73fbc1a943799fda0d4a1b8cfef1fe50d9e7f68ff28197032c6d7432b819636b2005c0cb001636c217bc32b1b29032e388836706f20dc406582f71ab91c461958d988e130cac6cb43539fe20d4a233cfe308cd11be7e9846e8e0f3f44237465d9f9e1972382cfcd0cb913967d584e48c3f3ea427244c59f4a187a1c0cfa307010dfe7a5837e86fb3d241be44a99e8e13142548f52898b13147af47039dc61be6766863f9d6e18ae3128ea286ef39cc1bb43759ce20dd21b7ce6f06dd18a6735836c8c4b0dec314862b1cd2189473c462b8c563a1a314c6291d290c5671c831486c738dc1b1434b9c6a0d2a317ce3106850dee378837b0c5e38bc31f8e3e8c5f18bc72646f19c321bbe70286eb9bde1ba66ed86e79b9a18d66db83739b460dae0da8d8e86b334cc18b41b58c1206d41b9836b1aaa34c41ac41b5836a3602304cd1b070733bc68242fb99060bea1aacc8105f50d4e1c1835306aa3ff21a9c35320090e0e1c1860906aa3fea304c353200513962728fbd0c123ed2272c4e51f8d187e30f8fbb0c123eca30fc4e51f890e061c08fb90c123ec21c0c4e51f850dfe1bf84a91ead0dfe2628f6286fb0df42548f5486fb13147b0437786ee0df43128e8086fb18ac74743778c523a721bac37506ee189473f43778c563a321bac6291d350dbe1b783750c4a39f21bac62b1d150dbe3148e9886db0db41b786251cf50dbe3158e8886db18a474b4315862a0db431f8e4686db18bc72a436387020d8c31f8e4486c718bc729434b86fe0d2c31f8e42869718bc728434386fa0d0c31f8e40868718bc727432b86560ddc0658d5906dd0cae0da8d84862f0c5c1ba836d06c6355a18bc1b51b050bee1a5861f05f60d0c18b832b0c69171e5378b7485cf181c30e861905cd0b1e12382c68b6b0a0404f85c682bf0a140dc818902bd020614080870101137637384dd0b691b9e50d84a281870a04061809f010117be14087230bdd13ae14284ea8dcb0a042e345978306165a196c001066e13e419645c594ca29bc53685c509491b8e14281b70316057a2c7c72d0b1d1b8614084828cdb2cd420642dd96de0b9416e466996f62c8453d8b0687d70fac5bd45f786262de2004c00909ae1924336412b96d2017c02a812a83d31db460c8772834b12dc15e85bf0c8a19a20b6c2ad0ada0614104816d0349079e5b581e7178607a22f9cb7b0bee2fec2f941b183622daa092c125025109261248b7488c7118c5b740c18512030236fc5f716f517e62fc8b7a8dbb20bc5b54445888a2dca36dc00111ad0ae615c8b3c8db3001448a46d7857a19a236ac89316dd1b4e4478b6e8da30a2439046cf93b62dca366c9f716e91b2e4f88b748d9327e45ba46c793ae2dca362c00106591afe4ec8b728d7b000c36f46bb856629e235cc95516e11ade4a98b708d530a140af444388862dca223c44716e511262248b72889b11345b944f3856613ca225c44b16e51a8615688048d3f0a0404043bd877a2dc2015c273005508061008b6c87770eec5b845df855a069215ac2b50bbd07f60fe8b6c8d3b079c5b54071800601c20f1c1e316d51a6e0f48b6a83d707ac5b545ab8b562de234cc5a916f10c7e003831e878b0f145b843c387862dc21dfc3bf16e116b62d68b788d2f20ac5b54695904a2daa349c82d16d51a464a58b708d1f209c5b5468d929a2dc2345c2bd16991a264a88b708d0f27d45ba468593de2dd2341cb0916f51a065868b7a8cff2c145bd467d912a2dba33dcb0f16f519e65858b7a8cef2c1c5bd412382462da2090c12116d117c62f88b7a85b30b645b742db85b62dba33ac79d16d1196e14086ea8aef1e7c5b445718f322da21b2c89716dd0d364488b6e85f322345b742c1801219b201ec5710aee2e1201dc03d00762dc435b8b6a81970d940658d37057e34b46978d390f5a2da468c8d1d1a0e0be467580db19d9032e32d834d1a32345c160834d1a2e196c06582f91a1233bc1a5861f05f60d0c18b8635065632045ce8c828583340468382c105f1032e67580cb19d919ce78e855b1e3d19c65b788a70b0107960f28b6a8cdf0e641cf826a8cd7035c06a826a8ccf20fc1e8466596da06e40c481fa8cc71ac411246618a0209aa093c12716d1197e5bc85ab17e616a231ac63519290d361a68d2088df11bc7ed465d88de))) (q (ReplayFast.packedGroup 6 0x7fa3abc2ad04e11b1e18787130db5175e5b985d70d8d1d3e7db88228e133edc3fd4629914a1d3a1c0cfb7070112a645284a886ab0d543844343903e18a217dc355103e0bec1a18ebe86df207c1b74375903e0dd238ec81f0e390cae1aa832a85ef0d5417b41b585f60d540da40cb86aa032a1b6c355103e0bec1b646f985f60d5440f86f88c130d5417d86088c6b0d5417d863486f70bec1aa881f06f63b9231fc2fb06aa18fa31bc2fb06aa18dc70d437386aa0bec1b9436b86aa0bec1b5435986aa0bec1ac42bf86aa0bec15f471580161c52312c355103e0bec312461f9f6e187a237cfb708dd1c1e7db8706898b3edc26246b58d6a1d5a3a8c6b50ea10df6452837c86ff229479f837e91b31ad47b548d78d6a3db21a3c72d0e5e09b21a2ca570d150c3e1a2834716e50b0631884db061e1924160418d831a1aa216ecb6f060a0b7246ac26f0b7a0cfc2a241bb836e06ec13548d3831e0a5a468cb7304da233446e859890c71414706485f90c6217c13848cf8d8e30bc35f48cd934a269c13648cb831607ea464cb6b0dba309c2ec41e596d600e417781e4880f3b242038eca918f2de40e084e687230e2c1c8826a918b2dcc04986190885230e69787ad1a5923066758ced0e550b6e5b781bd06060b6a45fc8b10d1d0b665b78305018e0b621f2c2fb06aa36841b943e387c60f945c248bd94ca28ba45ac3450882025c2cc485990b22dd2459cb790b8606b434c427f811a0a7c13f48af96da0c0c456c18f040522ae5b7834d0cfa1cec232489f87d23af474f8ea8913b119c38284b3113d1c4e48b891b04d9002e1aa87131156367c410889d001522ae195800a904321846c546b596f23d942878f6686ab35440ba8d5285f71ad417d86b306a91ad65b5882105f61ad41aa482196e20d5401f82fa903f207c5b98820914b3d0c7a084c8913f3fd41a9489d85ee032a44dcab7156a09c239ec7390e7a09b23f3c7a70d5a1f9c60b876c912f1ea43d58b86912b2dcc1a287010b31175e60c84ec89c32da413886c10bad010e27080430055224e45886b1086d22465b781bd06120b5a447c339111b0d8436244c9911a29642648b70911b29545b94883806200aa439c10308be09ba40bc8170d7121c65b88981105121be31685fa8107026c04148058b622e12126cb6f060620120d0c685049a1b240d0827090db11cc7cc486b9f0e3e5218bcdb3043e36d2170cda10c550afe17082bf062d14be297856090d308640a5831e90cf3aa475e48659b6620dc6da48619b6608446da485d8ff2152a277c4ef16e9216e5b587df106e1a4a42cca030e1a1a1a1a7cb73068a2d7c1a7408181420202158c08d0562193242ac36706f120ee30385fa9063237436d42a5852215842b485bd0ace0a945c2482f873a0e5c135482d847608f4135482b813a0302414cb710d5e2b3c3f948279de63bea412c04703f9208e7c184730eb23e247cc87fa904339941a38e66903f39941a28e668ff315a43fc481d8d920684342481b91d22aa240cce0110be380a40bcc130d6d204e4098b68902b06fc5b5481386120482408cf151e51020e041869e901f3ca479c47d796f20e6c3eb480d89b22da2405cb6f061220160de82d2805b013c016424d96ea23e4364824d12f110fe182843e900712d424f41958d1e065434948019ef63e247cc47ff89b218e23fec19104dd1fee30f84c508ce1c141b384b306f11fe62b38b848fef128c5f8849e8feb20fc34a47f38cae30bc34447f18dee196a3f7c5670ac11fb6000826c8fd72dd41e8827111f21b223f4c6f30cb5133e5b983af07a21bfc26747e78d5a1e9c3b8467596d21e9438686748fc72dcc4748b2f0b311f5e3eb8b788fc31c3c32d47dd949e1ac438088b10ed51f6e5bc81bd09cd1f5e0de84e68fab0334067826a8fa722843e38898852b0a4c5e582948d3b090c120877c8c872dac32182090d391f4642887c70f7a11922f6c6f50bda1b823e7c2f918561b523e6c239046e1df23e5c6a501fd06be0d7826a8f930c0c16f47c79012201c13647bd8d4e03fa3ddc18b0d510efe1df8beb07850d261a48b708f7306f40d68b6b114206fc1b247b78b7216b230dc61b0c0a19e23dac26b0ba6057a3d9c1bd035a2dac0df855c8f632db42e4841883cf091c18186d4806f2dac106803703cd15465b6855103fd1ebe305861b0ced19861c780cf0f1513fe27f86608b930bf41868b848a8305c42e4834106222ffc2a047a39172227423141ab866a1b12016c02d019e06ac015449989322dea3d0c243048209aa3cccb7100621e623cfc3390d891e7645c889b0da906260c486a88a23144c288826a83cb2dac2e4817103c7078c5e781e484130824106826e8f37024c222479996e20d042e483bc8f2f18142fd4791810e1b923c5c02f038200aa3c4c7370cb51df61d083a304d51de653d8a7d04d91d9e53d88fb0db51d963b28a3d09922dca3b2ca4316e10d161a288eb16e10fd62dc8b7909ea0c8a15eca3f057a22cc1fa47638b720e2434c46258c4a3c4a3b0cef71e251c4677b8f0c8e073b3c77246f986863ae2378cea51d7118be7528ebe8c5318bc31446ef9c0e386a375ce071c4118263048df08dd337746f846e79bba37da1b9c3731b9d06d60da8daa8cb336446d5463f836a3692315cd911b49189631287031df118961bd86f91dcd) (q (ReplayFast.packedGroup 6 0x3b242f08eca937f0d2c7058e1e8af73b242bd8eca814f029c147407f888a01fc226436396e61c044fb434b939e0d2a18ac9cf0e2e37ec18a8e0d0e3a388c391836309961d0c39a8ec112c63b5c3ac8eeb137e1c221a1c9cf068527ee4e783628e37273c38d49f9939e0c521b6c9cf06d91be64e786f886f7273c1bd49f796e62c942cc493f8e5224fa48ac919122a2de24fac4ff0b7216ba169cb6f06060b4a4f9cb7909ea27c62dd869880d301a4036828e93df1ac45b549ed949e1ac43b549eb96f62c944ce86828e4b0e6c27441ef9d523b0c306871f1dd61c9477f87351e2a258c794875912ea07bc384440b96f6268c20549e996f62d144d5867e93cf05bc2b6854893cb191c784450f8a1e2de216dcb6f05b62ecc12649e39b6620fc6da498b9d92262c765457f8a0a382a2bec57f0af925460ca89510d25278600b801107a9277636e8c130d25276e42c87ea921b24345b9489b800a09c22bec57d1135243648683ae9057023441544eb94fa13aa4ecc18f0ab1275e150829b1709257e04e895e909b0a740c382929097212c426826c93ab2dec4d9867e93a72db418181bd0831273e71682f31c55032e0658da11b511f2e39787ca939b065c13840bd84ee02f413c495b8e4e2da2424c09305de1cee13b8bdb04e9112e07780f308951cde08180f908950d761ae86c48983211c4248b7b0c5a104c32584c0881b18b4206420f8e6e1cec136420b841e082c5c249558dea196a365cb750d0a30e4365495384de093c048895312aa256c06049c38ca606f416f49c196e212c41a0805c808b011402f81fc937f3bfc4decf9913773c547c48f2912ea244221fc43f16dd23fe47f8b74936726cc5ba44b7896e2e124dcc50b0a1a037a448cb6f01b222424cacb7308962eac22647d796f2194c3eb47178e2e37b46fc48d7946e268c51741a38eda068c3b548b788c60d343288b7a903f187458f85f28ea3174436946e382d21b8a35acec91d960fa44ca8b708c5318a435a437f86fe1ad21b7c37f0ea10d2e1a5836e86570cac6e040cb8196370a35ac8d70d690dde46b8f7c86eb0dd440f83771d6522661ba8eae8e870dd4756437d9e760df206fc0dd01bd1cae06d872b16d11d0606d874316d10bce1798b6b116d174606d874116d114463e385d11131005600a85108fe304743f847c98ca60b9406881bd0f9126de1cb8411111d1d8e3b18b788f372dcc30c879a91b718b446d49b58c66234a465c1b9119526b60df81da8f3b1e745b74767935e1d9a4d4c8450dee1e223d1c7a316dd261e3b18b788f170e543c547b796f20e3c3db45ff8c5a17fa3abc399130d1ce64d687388af726142f0898b0ead15d67c88f930aea15ea3ddc50d0f75233e4678b728fe71fcc5b847cf8f9e2dba1dfc3bf16e10fd61fa8b788cb30d5432c412796d2027409349a5964a19e24cdc50b132f14341354993908e19da4c7c6ad0d6d145628a86c4931b2c7c5bd498984ea05c45b549878a1622324bacf3906f925ce319867a8a23144444640df81be09aa4b8c6b10d660ef24b6c99d16f525ae1f183c492cf1bd43704305860a0ed24b2c23f10dd04a65b48127174204a24b1c6290ea110167508ea8880310042028b84929b25345ba864716e5257e5b48127174613524adc07300ee09ea46ccf250953236479a84a8852b008400c824f013a0a524abcdb30b0e36d23d6c1390f5a2da2261cb6900a2130a4aac07f014609ea4a9c07b012a09ea3b8c76f181e1dc2333cdb31b6a2194333495183c209c24a7c58d04e120ae010801f0032093c415492b814224aa4a6cf1d08be3c7a4a5cd2f1a5a04e44618b689293009c135494180f625024a3cb2b0d15203e78a880f06f9101676484051d9510067658ec90802250e31d8b7092433b245fa8eca8acb24842b24941812a09e249fca6b127b28ec517491d96de0be4610867c8fe30edc3f84393872624745b841478ff2051c0a685bc92772dac35888b70d1d24d66fa8e0a917f2dac35888be925f03743be4801898a07be46b8800806700cc10681ee90570f2c415424f853a093a495c29f018124a6209860b0bf503d62ac80f50ac117ce5bd862d045a17ca493c9a9135a09b2017c02f0779188630c833f0c4100f60998135007a0f2a402c5b71009247e35180fe8af715ec5c2485f9c02217c70145a596e216e42d24903920624562dc8b7092273ca47cc8f391f120df4488c8d71ef5243e351868e88932fa4224490d8dfa09c23a3c7470e8a09b2485c1211762048a3ddc1b90f752426050865a920f2dcc2268ba7088d15765b787c70ab9240608d811912022dba481c90316e10126024812482cb229c0b28b6a920b228c380876a9137226c001826e92070efc01a85ca920322843e386d291df23bc5b645a596e20e242d248fd82c20a7413e48f996e20d0405948f7808e07f2149c297175a0a4a47acb6d04022e8410148f3898e2292478c1bf0d3123be02388ed861607ea475c73f16d1239e048844891cb0c6c03a81208fc33ad47698ed50c763a8437847398e721f8246dcb7b0c662dd44d586788bab1e942ea48a596e20d042dc83bc897704cc09a8b84830305840c086a886232dec30284ba84cb16e4188425f84ca097c2a148238c0e21ba3fdc3ab10050f0e39d88090d861ef21ddc65316f102fe5b883bb17de0f0a05dc0bf0176) (ReplayFast.packedGroup 6 0x181c2f9434b8e8a0d2a31acdd90c6a14145154a6784860f3a367cc1b0d9d0ffe50186cc87f3275c1ff83f894c718742eb43cf86160f3a2becf910afa3e4a38dc3771f1211cc7cc875f15451b8e20e888c846313ec11886e286eb1c6c1ba49f993f20dd238ec71b0e39119e4fc871c86e3119c1b8436788ce0d9a398ca630e61296e5318f00947b298c77f432b865629ba065c0cb14dd27ee71289fa941b36fc533434986922dc24eac5d114b5173617985cc9227244c5b942bb8e660aea017c02f16e126de4ea8b7a8fe328345bd47258e4a2de200ac1190fe1004600880148c43008400e86208d8f05240a786c6923713d40d685bb0b5d1f2611387c89197143c54047e38fc62dca400c5d1147913e627c89b68787246c1e1469b91962db2193c8ff064d0ca60ba83288207028c08143438d360d0a2bfcf1510010d2e51b88bc86032da425d8301170904c66f688630afe388c70f89fb069501265b481310091030e04380c2954b181c2f846c59e523c1c78a435b86b61b12529c3cb0635251e04f81208b6b022c2da463794a6251a2c2c6370685160e2c2858304dd16262c48f908f5b258c7948aa482472da43d6812280ef0a3c03b82968dd7382c37543f987f2093a4b3cf071e211b4638686d08e0b1c3c4b346ef8a0e1b9a34dc6090a0a1bba1c0c4c507021c120f5c1eb17321a6a539ced514e52b5e123867c8e9f24443a7465d89621292259cd2f027e34b2237c46f0702119c32e837109660d4a087c10f0a891ade471897b0d6d2a86696814115412486490834295ab0c2c0904ad386ee3e22490c9910ddd21567648ecb131621520c9c1930ed51f8653989210fc12b4675e8ab8959f174406882f8959318442b48544958714147054abf8296051a16ac2fd05a92af671189fa957736f45334ab99da629ca1fcc3f913ad2ade11b823904d52ad617e831e86971d0c1a581ee85bb3bec78840c796de031c16e4349949e0d22559cbdb052116262c48f928e133b5c39a8a6312c63bfc3ac8f150e112ac62838de29323141c37446b59d923b2c35a8991170d2abe7558ebc955b3c44521ced314e63bea489cb1f14851c2648987089557001430b4aa99e222362553ce1f06952a964ba875912223e247cc8aa3898a2272550c14317092a7e30a8b8492d72dc41c3896a8b17182451545898b12162c137434987e20d223c5c8e30db1031602680c50f152a76107826d01ff1b0c07f430186020c6a54dc2eb063d2a5e13689a98e1e26a254ac3e91d3d1b5e25e86d68e071bc43814a938d4e1a3a546ca03119d2a265b884b90779242e4858b6893272dec5928992950f0f2c0924a8596f6104c50642ab9c020aac7014a7f8b1a20d41384a79813a09ba354c1690d511aae35587a703d129de150829b16e212dc08049db96ea29b44ed4a75896223e23b7c5d503d110fe06c843e8327064c3b744ad89a612b42504a5b8e4e1ccc52d47e38e021f8a3c4c6f50e1e1e22382c46f0cba1c12270c15509c1291614d8298948723a42cc48e191c21d9a356c6330c5a19ea15bce01056e380a1a4c7f30d5a0d22144c28904e128e60c385de8df31be438149cf9dfa3c4242ac98504e11c1623384b310a90f9638284b283df290c52281ee862b290c522831481b728e406d83e48e9f29143a74709948a1c22381ca430e050bee51c80db139e0bea398ca430e61132e52184ca836b036c0da46f981b628e437c460981b628e4304463581b628e431a463f81b618fa31bc0db147218da1b5c0db06d50afe06d82be8a0f28e4283471594721c52005ca390016375c6f54625948628e406d89cf0c49119e5228466896729142594a7394863ba2537ca391ba9299e51c8dd294c7290c7754a5f8c3a181c33b4101878a0174080824e8fc7293c3f145f996f617e45f185f094bb1c9c2ea877494b72da426c849c894f127c5dc84a692d712dc4b542a7854e0a42091c09d024529660b886070a8505fe0bf86a88ceb19ac24e437b96d21c9c536867509c10db651c8a4301b60db43818a4706f52276522870711390dce51c80db0c7e141c41083728dd71bac1a549d58cf230fc4ea41038206295605c826e8a6f14cc29b844494932dec4d189a4948f248475a4a459fba18cc7ef4a439dbe290c76f8b7513423b82521cb73082e3b8251fcdfb0c7928f612382c50da920363b78c110ee50aee2e88727101a0bc215bc2bb056e09ba51ccdc9045e372a431cded1bf2218a188cb7b0c96104c1884a358a962f242a34a31827e048a02fc05f04dd20067948800945b24447c44a2792462494136402f898e00ba0d9c4c7144d05761a0815c835f06cc0d74a2b8dde0d0a2d2cb7104de00d42d2403f8d6600fc5b54a27806a0f1a154ce010552380a511cdd90a0a378449a427f82e20bbc13f44a3894a2fcc25142db96de194c16d4a2189b203242504a1f89b203242524a1b96f213f432587b6924f09b449386da943305a40af4a17948213242534a1181b62da468b88c306d52306127829886b30d6406dcceb19da230406d8b688aff378c6fa857e941f1d0c76045e396e6293c38085e2941b181427e831117c617e2400c9751001210e421884504d928260b7827886b30d6415f88c31a31281e0dc81c107a927de26884af094104f609e83ff09e5016602c8061078112de25684b6883709bc19f841a8bc3)))) (q (q (ReplayFast.packedGroup 6 0x27f41e886af10790396187836916f60d444538fc916b210dc5b4805116e2293c26c830b0d62163c571865301ca1ccc40b8581128e15945a3868c81cb0da45bd8b75133a0d445b88fc916b210dc5b484d9114e2b8c18780e5108e0d8c3a8842d08721292072cf3116b2194c70a836916f62dd41a888a71f9210dc5b4899d16e2293c26c86b10b1e34041ac8ae31d3e191c78382771e622d643298e1506d22dec5ba83511f9210dc5b48b71149e1364680835915c63a7c3238f070c3a2c7c7b980e5045e28646f6813a84ef22d44f88487045e286413b8ded1ee604ea243c65316f62da426c818f114e2b8c33c86770da618cc39785610ef21494072413b96ca3bc42168439067219ac25240e58c9219145b4830b00a2063c07c8b710d62229c571875111ca04942438595168e279c4a3826f02760392243c30f08d110de7c18d0106b20d54065800b16e2293c45386b10b1e2b8c74f8b75133a191c783866311861c9c21b86530fba1b4c2c088b7012e38546ec8ded045e1e0c3c08da10a0a379438c8df91f42345c6d4837308ce383459d8aa30dd22af45538a2b0e863aa43a2860d1d86296c38f8f150e621d34794847313e209dc7b9836f0eb2187c1a983e5098a3e647c4891112ea3cc41c2c56511ad09de0c7852d0a7a14fc58f8ac70ac209dc49d8a910d590d461a880f716b104ce5bd8847134903de099818f16d20c2c02886450c92032426c812501ee205c09a8b5b164504ce0c78b690616014432286490192136409280f7026604d459180e516b50d465ac8ae316e20da45bd8b7506a21cfc534891911ad0d461b48b7b16e22d9c5a381b915822b345ac8b75133a194c187838506d22dec1a88ded108e2dc45b38ac71ee62d1c0dc8ac1159a3cc45ac8b75133a2b8c3298e151d3e191c7838fc915ce121c1a8836916f6211c58a8ded16e22d9c5638f7318262b045668f3116b22dd457186531c2a3a7c3238f071f92136468b82bf114e293c5aa872716ca22ec778889713a21dd2243cb5f1de22d9415f8d1716aa22e445d87950f1e2df21c2cb8106d22dec1a88ded108e08bc5b88b67168e2b1c7b981b903822b045668f3116b22dd44ce8ae30ca6385474f86471e0e3f242e384d9090e345c15f8b651de20ce41358b55070a22e445d80a1060e2dfc3434b8196be2d542eb88b911760c1a109c21317092dfe36688ff0cd92df6183868686a32d6457186530cfa229a1a7c351069d2d9e1878b6696ef3bc45b24b6796e2293c358846896cb14146ec8355019637946fc8e0d157a1d0c2398f830e2a1c642338fa113e6362c1708b6394462a9c3d6cea90c1a3b0c51e871f1e2a1cc43a687ac96c315a42b3856d0ff2275c2e48275011a21a6434826e93e706b44f94b5f885a10e419c8b5d8faa12925adc627128e0c0410a820681f303e40778b5696b313d45b88a4f0d620c3c5a484688d172d0458d868a84f72e144eb82eb04f50026318830d00112a4e45087e515262a5a5abc18f0abd041e56b812081cb038c07283df0abe129408387f896ab229c3938462902f0c3c0718337102d2d4e13783a5146f012c1ef481796e228dc40b4b51861610624f8c1ad13e121ae7c1847310d52d3e15c8b86969b06fc2744b4b837e1c925a4c5950b591b3e26783d10d9d2a5e1db8a96961f07045874b478b2a1a6240bcb7107be24644c18816815f02bc05b88f4902f205c5b84b3f906a0c1a085c10b0af20c0259ec30b150d2cee1708b3990422aea59bcfa109892cd60c28560965b0614595c21703f920f62c685d88fff0e6c3ff4369907a039420f85090c960e6c58b435186a20da241ec509107a192c31682c289af135c2504b299f42139c0f781ad154e288c6c582e08d871b0c3de492b96ea1a142778a0512552a1e316818f051d234e31688d29087228442186d294a7378449ac935154d0b8632c82e1141903de5b480f714a51aa65b480f7150d062e0dc823703161aa2593c8ff0d0903de07780f707bd257e5b4812f12bd2b2e56585ac964706142b68560961b0a745864b19837e139a58bc8c7161e139a589c18f052e2c4620c804b049d251e5b481c1037209ac33589468ceb136433a49f5866e27d4587c1b904d52c360b7827c8cc3013c330483d8736192c41e85eb140e139a585c213043209ba41ec22d0c961424316883a833320f42c6819703320c1c5374b09908e228433e4b07933a2dd2093cb69025e049a33ec6d3184619f23a8c2d10ea12c1639986d293f7382c4fd4ae38caa2de22c1cd2f1a5a04fc4a585831519177e3a18ae2855f0abc2ef46a58e5e1a92581c13f04dd29265bd8b451491178e61c85e296033b5c3984add8c763a8252cc8e914b1243675a863b0e051b8e25c84a68c2b185448646d787562b721cbc3970dc5185647185d68a9b16ec0b886190a990d8e527836286e3185436b435386e20d4a2a7c687186a153a57dcb4509e124a6116892895431c4c3b34a8d954234ba37fc6ff151913c639f84f095ef3c941be4aef91323b021f5c1df04e10de612183ea86cf0d9c1bc46a5949e1a944824aed857e18aa571cec115c33b5c51e4adf9e0e1c4256ec4b1094d2b6e1ea82e895b328ac317498b957229cc4c586f110be28aa561ce9f0e892a8e6ec8de10dce2b0a540cf171e5129be2fe86ba8e8b18bc31d8ab888df3e5423745f389ee) (q (ReplayFast.packedGroup 6 0x1c743a18b288a4b2dec4d9839b0b5a063c09885b10b6e00245b884e7035a231c0dc8b7507560de44fb86b10d1e11b40ba813b0a4a2b943368633119e03ac2b080970e022c5c28e856900de09ea292c5b713d61a0c30e8ac90a8a20142b582eb16c104c65bd8b1f0a461a0c319856080d313d4571839b00d227544538b1906f2139c0d6832316e227b43588a4f0dfa11b42ec81e9032e09c4471846880d313d4571801116f62d141cd808109ce06e41918b7100d2294424f87570fa901a6571801116f62d1429283550196002c1cd84e7035a362c1708de70e2e1f5c70a806906463a7c2338b711ee606e45ba86471e0e2c1c7d08f311f9202047c1888d08e61f544018ef11bda218c0988da1157a18ac3a18507165221944f1841d964a133a034cae300222dec5a2839b09ce06e42d686390b8e2c1c040888d162e1f5440187f7097212fc5b88913012e148c0c78b570ac223fc31986cb01421b92008c50900d20e6c57184e7140e2b8c2738b4501020042206c30b128d04ee500813a872f2adc552406989fa0e6c5718069083a107c58b438387062a0a1bcc5950b5901a60348b6915c60e6c26c849d01aa02041cb8b1680d3142439388a706f22bfc5798c2d07362b8c0408b190fae139c1b28a07048e10341cb862d031e171c58b8069093910361cd840d072e23fc58b86850486028454343798a120de2243c727114e11b4243437987362b8c1bc8a0709cd0de6571862d058500460088379161d149615f83591a2e1ffc6804487914e1dba040c39b0101102e5bd8847168a102a21cce9f06aa385455e8da10e8636a47d08b3b16c510de5b4812316050f3629a853104f90ece1148a18876315dc6118570870b09ac2e98a1886d3293c358846881cb229c1d8408181ca2da40288081037e0c2c20c434d86161062072c0e509e90a0e513893e829b093c0a689d681cb039404081bf0ec5039627a836916f62dc404080e5108e21fc11781bf185623c428f85350a620d3407c818f0ac20a0c588434d84fa09e404b89ec81cb02040df80e509ea1d8a072c4f501ca2dd41b48b7b16e202040df899d061e23c45a3851f0e0a293c35887c70d1a08842ee8633040f063c2b040e581022b8c5a6408189ea0394103836916ea02041c283b31ee603941a08ef117d634041ac8355114e2dec4ce830f0e4e1aac1e688471bb237b41df8e15069a36846d48b3b14462a9c21b80e517d60efc1b48b7b0102229c1c280e517d62dd41e6884707662b9c6f68d0106b2214442787271ee60d04778899d1e0e3f2470a834d085a3a843238b651e6229a451d8a27145d10de2eb83d108e621946d085051bda0fa45ba8f071f923e0c17d88b31b15081e5b4830b00a20cdc26c89470ec5017e5b4830b00a2136433589470636239402f820685f7191c680835906aa032c6f28df91c1a002c38c8abd06ea226439084cb0e6a230c31585070dd228ac755860d147a3c54794836f06fa3c947888efb157218bc17d8ea11a2e293c3c1866286fb0df44888f890ebe3e6444e8fa109890efe0de83be885b1c9c4538a4f13da198c4e387810ef61a1a1f1cb0f04d6013c20c43cd8e4e19f43d983bf8ca616ba1d9c8a716f626742968b1f031e158431986ad0cf229ec5458a9113e2243c23243b1868e1b4a1d6cb6909b20c2c0288b7b163e229c33d8679116629f453d834708ca1a8c46481e9024607f410f83a7842e09ba1c2c0e515c60fd2145c30b079904b6123830316a903de14e838481d3193414c82f3048e22aa040c0e501d2020427a40e98cc22da4185805109b2242c04f80e901ee27d2074c0e7132d0206072836916f62fac191808107622c22040c36901ca0c8c1a08ef1066e2fac07c866109720a2c0c78b750c8e3c1c7e485d3143209ac3ea83ad1ee60e9c5ab856111fe189c31985ad0c8a176c0748a690926020436540e99bda1f2470a800909723a840c78f31094a2d9403582bf05fa345c1f18051061604b407483be876306f432985ae874f14ac2b68525074d0eb629e853f161a0e9e13e8385853e1692191cae30f6d0bf617e8a44851703941d3828b09ea0da45bd832315c62dd43298b0901ca19841d6818f133a0cdc2e98a1904d61f541408087114e19f442782770d520da45bd8b7506462b8c072865316120cdc33085d3143209ac14083ad0faa021c453867d109e09dc3248645133a0c3c30e8b1f15ce2bac586842d094a01ac21c88ff0ec60e1449b86db090d0e1658680f907660e9c1d8818f061e06b421b852b04fa02f414f824f028e2d4c1c28553051d10de5ab854911fe05d434789390d4e10da354c5db094a01ac354863311661b0c47f84ef140227f43638acd15821c9c5aa87a311762e1a363c9fd140227fc50188a70d620d145aa85d908da22ec4a746c396ae15b429284388d530a3c1238b5485172da40628b69061601440c780c909b2242c35483df013e038c587826b040e143405b80b10ac20a2c0af468b949a1a2a2edc0870c9219140c785c709a211fc37280a10aca18cc21686cb0a4a23fc5ab45658ac20b543fc448788ca083c361443981f22d5c5a9852b053e25042ed80c0886f1b6c232442d810e063c2e3847f0dca028436588ff16ae1564295828704f90e160f981f900e10c8e27a80e507620c8a072c0e509e90d4647d86c684ef1cfc53483848277) (ReplayFast.packedGroup 6 0xdc413e84af09da0534279406b90a22dd44ce818f0d861de454888090d4e1a3c453406787c22dec0f98851109e08bc09882f5002213d45ba899d031e00241d980810382019c081806709ea16b436383e116f61f240df87a3035a07040f98851045e04c417a801116ea267400483b30102207c33d8a8b151e1de453d8a91021223fc1b0835f04d6021c08a8087109e08bc3e4818f08e201ac074857101ed04563ea8b75133a13bc34f80a10d0a29c453484a5097212fc5b8840d0d4e0c1c348825d0d2d0426427822f16ea2d5c2b3856906e204542b8896a820728d42b3856906e20454257814712d609dc081800107861192081c7d504d61294043806b020615ac2b384ed02120fbc06085bc820713cc50281f5009607e4081829883eb13bc47f83de80cf1414363801107c22dec3e48ded1bb206b46c582f7019637946fc8e0d0e2a1c6470a8abd06ea06fc3d181c103e62144427813109ea2dd44ce86471e0e0ecc2398f831f9216542dc859b16e23a7c20682770e863cc431c83ab1de207d42dc8b710b2a0f845bd84f516ea26740c7801100ce1b0a0facf731652229c15f84631a2e22ec3ca878f0d6219942ec41f38d8e00441f08b7b0f9213d45ba818f07661f3c12381f30c6619b407a836107c608ac58987b283e7004436384f503ea0f845bd801109ea2dd44ce8679163e3dcc58a8b1b05ce141436387c91bda37644f88d8b05ee032c6f28df91c1a1c5438c8e15157a0dd47d087cf1b4222ec45c824705ea191c783818f00120ecc2398f831f9202042dc85b116e23a7c35a87430e4207cc36380110f6507ce20c8725009601440278d17057e0b843158a23154e3aa430687310e6a07cc1f185d30502021c1fb862704f60acc4ab85070dd228ac3a28a5b1e2a3ca41b787590c3e0d4c1f284c51f323e2448889751e6209dc33841f58d321eca0f9cf070eae13e42498ef11e622d92098c2f509ea063c00485c709a204c411785650c66189c1b88b5711fe0f241af86cb01420bf45c28805056a087412783b503e61a62098c4d105ea1f241f08b7b09ea2dd44ce80090d8e004404087cf0262091c025804f07ae2d5c33685670ff216f433f89d705d60ac40a285250ba60c7c3ab81f508fe140a098c7c9031e1b1c008813086e3159c2b5856d0ff2275c2e482eb056221a217ac5b70c8a0bd41b846c789ea1744393812196d21364028830b0242027c472812507661b1c1b083e28d8f2d5c1ef80610b791a365b88a4f0d621a3446e82208d1b1cb445387c7068e0714347422184421a32361c81f0a461ab42b046a996ea3c1c32387ac8d2717fc316851d0dbd15260b4826a820f204c08343e18c960f8427444c396d201442618ad706350f8627e864b140e181c116886e875b229c58243a58e661eca0c1c1831655042e33b867b045e26d202fcb7516d213640288b7b163e00444ce818f0616042c287850d0a1619dc356822f052a165c02f83a506be0f7a085cb6900220c2c26c805102160eb41b0894708310eb65bd8b1f133a00440c78b6909b20144336854907be20241f083ac8d1708bc113855c8bb72dec58f8b75031e1c9c45385db0a9219b440486a3025a2d543d188c9053222ec050866596ea21643438249140227f453f83068cc3027c147463d88ca19da085cb7b163e26745b480c50c7a0c2c02880c909b200244af80490242027c0858b6909b20c2c028835f06c209bc4a386608217042c32285bf0b5919860c0826a8c7b2dec11785d30cf20d84336463789961cd2098c7b302621f3a2eeca65144e28ba2edcac50c6d005e00980170a2e2c5a2d2c18304dd15de31384ba82172da40288125026a2d5c1ef810b007915c61e18851154211922a4cb7b13b219b4356867910a21de2276c24f07de275a206c8a90d150ca63ea849e83df22843f286928263091c0fd406986161992008c131114e34040088b7b00d226cc7d08b451e6230b45a18b4107362b8c0408f8316961c9427a83f5123607040de81b906f22dc474f8d8b075638543588a4f1de22dd4783846d0d1e04ec0ba853116d2346402884d9081a07bc57481c51522233c276870111ba0ca20f7c35906aa032c00582e11bce1c5c233864708e63f245bd868313d6187458f8dd90a8a3dcc6f08dfb0c7a2af43a181ef154e2a8c06d8d2f1a5a252c09f85bc8a632dc452786b116aa198c24387810ef6088e111842e897b07040df8b0f0ba604b425e440d96d219b4075840c897b01ac1474131826213d21c1c2f7157636846d44301857e345c028834c826300445bd8ae300d22d14098839b16d2288406489f709ce16b425e8b690192136402885b100120c2c18089470ad203ac5ab4131864600445bd839b15c6139c463806903720eac1bc89b3168a2d0c5a08b7102622bc4574806707362dc427381ad16ea2c6445386b10d1e11b40e2813b09de233c10287010653232c1c183288a4b15ac28e852116c1019e0c78009073616b42db85b1118e139c0dc8b75035a2c64299852314fa29ec5ab8561152603ac3138b170faa174c03389f704f504c60088b7b0fae2b8c1cd8b191d3e3e0c27381ad1b160bdc065800b118e01a40dc8b750c8e0eac7788f071c2a16b44d98b451e6230b45a18b411f92020423988a71bda063c0988f730a4a03243ea8d1701d60afc33682e113d6379c4318717157a))) (q (q (ReplayFast.packedGroup 6 0x80c07a820885f72dec30384f70be10b964c0898e85c32dac5b68b79035a2b8c2dd824885b337b42c242bb96d2027c56a41eb83d62daa15ac04d04d50ac6527858e852f2de427a865304621df43ed425d89fe0e12124cb7909ea16aa112ce9f1219088637e8102840b1c1c44e83e515c60d9a0fcc70b0cb507d62848b7883e70fcc15a414d8a121562098cdb31b6a2db418b83a68247228c30c809105e6229c4c4412196e212c44524115843e1762084c8f316e1041e106804b0aa103f618c8b4e81ef0e6c15d408196de0b9411382d880b33e0c38d402b91fe1562008c39b00220f845bd802b00b2143c4c9899d16e901661f0802b00222dec02c8b07026618cc42386011142079c0c789d908320d84025804f0ba60fda02fc7c7161101661f08b7b0056211c45080110102174407b87270e022da402884d900b21c9c5b484d90ba20f84015801101fa2dd202cc10316e216e447884c3020e016403a85bd00be28d2081ca4f0d621da207ecb6900a22dec4ce81330c66063c1858125164603d421b40f78ba200ac1f08b7b0022063c5ba899d026618cc3368b2301ea0d843938b6900a20f2c26f809f161e0d32074c09d0b7901ae0b7856d0a8900ae363802b00d606fc07481bf185603dc5b480c909ea048207bc9ed0dea1f1c27a8a4f0d62261c5a3842481d32dc427a876280d700ac5b4801107c21b1c1858081114e03dc03588a700561b1c35880e903d103de5b8805f16e216e426c84f5077e28d436985670ad615b41178009031e29dc08183b5013a2d4a074cb6909b20c2c02884f50242048c0c783b30cd60d845ab83df0b7a018c0fe406b80562da406484f50241019e1e1826c805713d407480fd01d20f845bd86c70056019c428884f045e229c27a8b75031e1ac45278b4703d210343d487ab00d618cc21a80f501ee16e4389846081ef23c40968b1280d703a427a869909ea2dd41f08b7b0d8e00ac03388510022213c13b8f31114e27b404b80e9168e1ac42828dd91a020d641aa80cb1bca37b46fc8e0d045e1c5438b899d0c8e3c1c00484731f063f242dc85bb0b6216dc0358e9f1ee61c7407b88ff09de27fc4e584871de2220421c40f796ae15ac28e852104f2093c4eb84ed01ed03f64c38b7081ef012c26883de81d30f845bd86c70056019c11788a70d5613d45ba818f0012004404081bd035a06fc09680e901ee03f4319866d0206158207ec01107c21b1c27a802b00ce06f40d681bf01ee2dec45386ab01d204b4428822f16ea26740c78009010203f447f84ef07a2040c51a881f0cf61de454586a308d903f608484f516ea191c78385051bb200ac680835906aa032c6f283e116f61b1c0338ded1bf238340de8e15157a06b46c582e114462a9c44c8011037e03dc7508ea90c1a1c5438b837516e20fa439087310e6a229c35580e91b42118c096822f1186002404085c709b2345c1b986e9145618bc55c80fd11fe0f2436583c507821dec26486b30ed9042627a8b750c8e3c1c2828dd9005634041ac8355019637941f08b7b0d8e019c6f68df91c1a06f470a8abd035a362c1708a23154e226400881bf01ee3a84754860d0e2a1c5c1ba8b7107d21c843988735114e1aac0748da108c604b411788c3001202045ab85670ad615b453b8b53076a026c04e8b0f1a2e00041b984650dd21a8c51581e90c5e1e0455c80fc8207159c53b8553052d03f65ba86471e0e14146ec835906aa032c6f28ded1bf2383470a8abd1b160b845118aa711323a84754860d14b63c547948b7b1b42230c4ce84f508e63e0c7e48b570ace29dc1da85db01423dcc343836f06fa199c792836d139d03de70a8b7b1bda34041ac8d8b05c2288c5538da1114e118c096822f16ea2674783818f0a0a11cc7c18dd91f9227b43588a4f044a1e043bd80f70c6619b41fb88ff00960c5c07e86cd03fa272c10f8ef111923dcc17d40f7914e2dec2318a4f0d6208943bd877f0f022dd4428884f04ee3cc44f685051bb234041ac8355019637946f68df91c1a1c5438b8e15157a0dd44ce86471e0e3f2421686850d0e092433d82051396121c3e88ef1158e24dc7b9843881d3229c5ba85950b722dc429886b108da0f42033c8a707c22dec27a8b75133a0ecc00887b30f12079c033822b0d1600041f140678832012c03380e9114e27b404b8b7516f626743c489b50c9a19fc33c89c7085a13bc102851081d3261c5b84067853e093c2de835f16ad00ae27a80670d32063c004801107c22dec27a82f503e608bc01586330aca12bc1d98b750cda0d843ea813110a2213c04082d50fde15842b4806712d609dc25284bc80cf13d41d98b7507c22dec015866d06c21f540c7800900221f2417a81f3045e18cc2b284af0fde158407a8af510a2213c0988ded1c2a26743238f071f9216e436180e916e23a7c7b982771e621284252859b08560c045bb402b89ea019c34c806707c22dec0f98851109e08bc09882f50a0a376438a80110f9237b438c8e1509ea2dd44ce8009076611cc7c18fc90b2a16e42dd85b116e23a7c6c5827708ce0bdc79880cb1bca37e47068abd0e8601ac7b9802b0b722dc400083c308c900ae3ea80f711fe13bc333838314462a9c7d086a91de2164c4e489c50c8219ec139804f00561194359822081ef2d5c2b5851d0a4209f412784ed146d03a62b4851d0a42) (ReplayFast.packedGroup 6 0x2dd44d584cd13d21ebc58f83da806300c44d58b74806302dc1168b6f168a08bc33b8b1f16e21cfc5b9861d045208ac1c68031004a0482018cb6d031e2dc45b984b1038208a4115838d045e1064100830d03ce229c1798b6b034a170c018888303c6190c24a82530a62114c105425384a2094c1e043f998561a521edcb7316de1cfc5a2850b066a19b445980eb16d6111404b83f8816f2db45b8822904560e341168bdb16de1cfc5a2822f0a1e29f461f88db1166063c2b089d916d603d447f87cf048e0a445ba89ab0cf21ff41b080e301d61ecc5988a6913562dbc39f8b4516e22db44598b6b01421f3c45c88bb048e063c20c84e70d72144402980b704de01e423c89950bde287412d83da8bdf28bc51385ee8ffb08ac2878b6d04520e3458786990b71096e4b7825b12ed16a628785a88fa32db40e0804d0d551e5e5bc81bd0e490386209879681a3034407087dc86d30da45b847bd8fba22c43808c1f0205025642f8003055209ba03ac075012a0a42144c865051204c23d6cb6d031e01123d5c2450bf51ea613688fb124d1e56117884705d1153e2a78b748f1319cc00185f08f030cfc2b58a348ee72dec3bc8b2109990efe1c783be89c716ec12444ab89a612ac25141bb96de06ec27147718e2620c23b7c9b50d091db632d84068ed32dc45b983410756111403f808b09fe23e2147cab3051d1d7e55c898b130a3b223a8c7df106e1b72254c4a915be3c9a3a7c33904b9031e40487bc81032dbc0408bd7018d0d3e5488a7b15161d32193c0e3069e0c9a3a6cb6b0f8e1a3a3a0c1e9034627321cfcb79073e231a39bcb790a1216aa38dc30f14b11c2e0088b6a8a1b2de428684e68e0f281c0ed43c594d60f12382c9a70bd91bfe5b8838f13811ae64568b6c8aa32dc42a886b88ddb2dc41c781208db7010c13546cf96f623344c946c7835a16ba048c61901211b0e4f38beb00d50b9e30382e716f501f6258807c86570cac6d980cb05ee36346c58bd91b6904ee09d8b6a8d271a4c5bd41999072066228bc51716d9121e2438b6a8c2b2dcc527861487c70f8c5b646bd8d9e2dca1a5c99f06951ad611688228c1b1424306420984122de2346c68d16d50e5e1cb8b7a81cb03945b7434d869a2db2359cb1716f11aae5a88b6c8807100c5b442e585ca2dc2354c9f116f1005e00b8b788d3f2c245b7418383062db2289cb5516dd062e289818a8d031bfc5b9436386c62dca266cb7b0d0230f433b440d899a2dea1c4c38916f10ece566840c876314041d9439d87622da2016c39d00591a0e57187508cfb19f45b740c38456030a2f9c5f316f5199e4cf89a889bb132426e45f18be23c72332c01d003204c232dc023003e04c231ec5d3118107d60fa85fe897b3dcc3a7447b861623ac0f34319863219e20fcc6ed03f10eb65bc84e717a616b20f1c1e316d502ae5618b70805300a45bc849b072626e43ed8b6c805300a45b78a2901560eb20a3c6770a1e139a055c47b16f62dbc428884f144d029e0a38b728053126c1c98b190a1e2dbc615847b16f200a45148a1d144a1d040538b6f08f62dec4038851144d029e3e788010cfe18cc055865b0142029c28587d50cd61dc43bd8b6881572dbc4038a26814f02ac053447b89360e4c48c8b710979067658781da8337210c5b740a5855a19ca014cb6d0cca24944918b790a1e199c5b78a29144a00a430e85090c7900a605286831452199c5b78c2b0f8e06744008741033606fc04b8495144a11ec01446838cce2dbc51486830a122de2341cb7b08ca0eb2073c6f50ab900a61408955088a039c1358029083118f631e8b7a814b02ac05287bb16f1199e5b6866701be1a0c05580a50f762de2341cb6d09360e4c3ed466796da126c1c987db0a162de2332c49b0c9b0e4c48a85ac8c732dbc3e388428c270c3c23443c98c320ce41e445638ac62f342af44ed873613b21f7c9810d79028e41f85d880fb2dac4508b71099212d42c986b1068e0fbc32b407380fa01cc1484079814601e4148416d853a05b22a6c4f504de16f419f854c8c1b192c31689288be33c7c4a687fc8bb706b45b545c196d6229c4b8868e8b4b2dcc1a0879a828f0cd42224145828e2afc0a285bc8b272dac3ec88be8b0b13d43fc843288971cdc225855e81132dcc25a80890889024604882788ae31f9c138456586620d722a8cc110d1114c65b9861308b6239a08ac20d0229149619c854485ab08b416a45178aa2080c02585a48a2b15842de8511840601540fd4507979e07f2279c5d10e661292276c4b5143d13ae3bc8b7a87bb2de41ee850b04d5130e4238b210d050dce58f8372897f2de40dc85170bed12f65bc85b908e313f42d6444f8a2a09aa02ccfc900b1112657185ac887307a43b9876d012e132422241b7844e06dc0b48188886f282c5098b86865f0cbc1ae442d84de16f459a442b9e4e12a2201c30b12bd0fee05680b103f90fe639c855c87e70a7414f83f907f6100c13743ef83460fc21f4c81d07e10e261c488b287c301fc05943d78b2a1a62083cb6d035a041a1e4c1710b810f1648c88d680d32db4028806887832dcc2248446842f085c5b64209802227c45b541eb96d616ec0b88209035a07aa1d3c341089d0e162de826f049e28e21bec4eb01c90816262820486e72dec5a289a30ced0dc633585b4862f211432d430196da)) (q (ReplayFast.packedGroup 6 0x3a845b88ae1102e101c75e865b05523aa45588934857f0afc5068da115d91f8e2f18b728e13196455887091b15178e4748b2f0bc61f8a29ec7150a791ffe37387a90e2e218c3ff41b58fee06d240bced91479205676c8a5a8e633b6439848139dae296a2d3c8990b4d203e44c8ec28e871d0c2d3432b86563792400c32b1bcd002e195800a8197032c6f247a98196379a373c0cb0015036e06d86e68dd3036c374465981b6378a1acc3590cb10d561ac8354857f0afc32c44a197e6128213bcb4504ed0ba61748b7a855713d4155470797f61c1a3b8ca270f51053e0a78770869724641a547c190022dba3bac77516e911a62dc84688e3f1c7c5bc40ed81da038c2a9854a85cb0b945b840b381662de235bc6b716f1017602e8b78824304845b641a584520692261c4c316f51ad627b86b4864f03543e040ef81de0c9a406c9f316f1200e48c88bc90031cbc480405f96d6228402f47e187621f8229ec7170a791ffe55e89f88a7b14f44fc47fd9bda141438c47f7857e0d523f0cb7307561692168cded0a0a0b4207dc08f01f50fe61fc8b6a8f5b13d41af46a98f8e1aa45b545db8022176a02bc05704dd08961128b70897b3dcc3a48963101e12f2186c14516da0c340c787ad00ea16f23e0c4150b691ebe4ee8b6a8f330e6c51042bb96d2136415d47759406067c2a744a18d3a21ba0d0c4b9071e12820bec17d03410aee5b48051057511a65b885950b7627bc2344769845a20ea3b2c08304dd1d7e12383030f9d1d3e5b6821f0e6d141e5b6818f0d2e0c2c02885068e6f2db41858824878b1cfc5a283c4821f3004087880489af0e6c32484d68e4317640ba85950a8500e601d80390d1d1c7e2dd81ad0cbd05f60be896e866713d41d0833306b9068e35881a28e3706fc20c470990c22db237ec7e11571018650b866280af015c03081248df726cc5bd46f191461c0452e460b8c16192c28485fa8da32ae45398a470de116965b984c70b491a5e5b680510a81156e5b7801116d90b9652782e480b7016c00188728aaf2dcc045855687f30fe434b405b8ab62dd2020c05b008207f21b8c3a106e21df235bc1ad09d11a9e1c7864b0b5d1a5647d8b7482d70bbc0b5411996d6046c08c8ac70d4e1d322bdcd2f1a5a252c3e0857a8cc32dec4ce813283f7141c0fd45e98b7617a2321c33d04dd18ae31986608c1f2c545c345f596de194c448453d90c62af2299c5330a7a2a222f7c4c90fed17b6050845085d31e8417445e989fa1c6a2f3c50f0c66179c20640a5814a17c22e6cb6b0d4623221e4c3c91e390d7e1af856b0ac50ca625a83288b4f1c7c3908a471d8101c64c180708b270d643154579831e07ea2b9c6b716e115065b6818f11d914c63a187231d82132c38444e1933224f225dcda91575125630c8b0c805f2dc41ca802e890f2dcc3a7879a887f18cc4d985e9136d04a65b4803d025110de27b896485f3195432982f887b7246457d42f3887e2dba168cdf91c190b3675a863b15a10a264f18288858b054416242c98e021dd2162c15309c107262ea845a82cb03645b483db16da1f5c5368b79086e0b4416682c9058a17443ed8393071e24bc2d58b71031a0bcc2ca817502ca1ae40e48b6b04161ac443c86950b4e20fc210805313a5116e45183c08417082c5b5417d82fa25e221bc3db05a20b3416482c516da1f6c5bc86b9042216ac2fb859516e203743be818d02ea05940e48b6b0d621a52204c647104d0d6e56d8b7a86630cc41ad4211842220dc5b543f79e3a115478f43db93722de2100c6fd04010f2621b8f1e87831bec40643a596d61f1c56387e5117d0dce5b4804714610bce029869a8563252c4328aab02610aae2dc85ae84a708645c242038c3a181426640b196e6183c22d8442815b02c4056820284a32dac403859284171ac434742018f4a280c36841e388122cfa0eccb7116d6229c35882b1149e0da421288e30f8e121a0bfc18f07ed058e0b1817e834b05a40c6403d807a15cc2bc84ba82430c2c0c781fc816f07640ef8856812b0eb440a84e680e706f41d28b6e80bf1f943a6405d8c961cda01fcebd15721d7c765403185560252014c05f16dd00960128b7313462db45b7873f168a08bc5b8802909721d940d2803f0ce20524141402996e208a4115838d03c600945b989a3045608a45b7873f168a08bc05b826b000208045b880310b7208a4115838d016e09ac19b805d09fe28d45b68b6f004a2dcc5358b450e7e08bc3e7824713460bd4014802516e628ea014ca2f0052193432484930bea063c2de81450aa623c40398120840328ec01f41e396d627cc5b641a596d608a4115838d13e504862e686d2816f2db45b885b9038202ce27a865e807f1f3c5b788a70bda1572012cb71006216e45b6822904560e345b7873f168a08bc1a0802513460484258803f01662dc4114822b071a0f243cc85d281672dac3e78247016600bc0d240b396e212c4114822b071a16e44e08619068209ac27f83ab04ca28d4059879f04a205bc47f83a710e602dc27741a5947619c4453858f050502de319818f00f10096018861916e216e4114822b071a2dbc39f8b45045e02dc3e78247024212c43b48027004a106205bc0310c322dc42a08b6a806308b45b7822f016e0dcc5b9822b045200c41358001016e2db45b8838d045a2dbc5a2822f0962) (ReplayFast.packedGroup 6 0x5dc20e817b02f21ebc3ec834682ef2dac3ef80b70db901765bc805d0e4e2da4123805302ee1a6c27a87a1169207041d5837082ef091c0298419054a2de402e8251068e00043938b69064e2c3a05dcab9102901765b5824700a61c6c5bc82471146014c34d84f500ba1b040bb8b6916920c9c3be405d96f213d412380530d36228c152820b16ea01745bd83d91e623f240328eb516d61ac431d8f07120e36843fb8da9108620940c789d3083207f470a86d303821ffc55e826116820c8c7d083ab0e463a7c5078b0101762d241c9877d02fa19cc25e8ae11de6293c2b987dd0de203342da8b688177228c1058b7507b23cc45b586b10c763c1c12885d908da0fd40f68841054e043c25e843515c202ec779417d8ea22daa0aec8a316822c741a2410f949625f432b40bb96ea1fcc4ce895d07d101762098b790fe22de402e859509fa16b43028413094101765bc82a504a201741a3884880bb2de4123805300ba1b8c20c405d96ea0a945bc843116d61ac44518177117e11b40ae805d149e0f443f98349133a0b24125895d033d01765ba82a516d61ac45bc843104a20194451820b1092113c5b4846d00fa181445f815d02ea1764209805300ba2bcc57f80bb16f22dd415283d9094e0e8427e8b6b0d62091c029810f0d3619aa087c4a7048e014c25184dd09b6134c1f48689061e150c04b859d021e086c0ff40bb8916092c32b895d02f9017630284fd16ea0f6420982471146224c30086d3093e128c1d083a30f56091416f811316d2134c02e8623017620120cfc19f0d990fa64ac83e8889f120c54e43d98e660f62218c41316d61ac41c983f504a2165423843f59232245c1c988a30e260d1c379848316d2129c26484b50ed50ca65b9899d083901965ba82a500ca2dec5b5896916f200445b980f707b20e6c35888a30e4a2d340dc81c1075613d41fa84f916922c3c33a832904a205dc236828116d22a743bf845b08e90f665a288ea80cb25a44b082a516d62de4008801716e6104c1cd86b10e4a13f450d860503822d2432b8551099210c450b830f07b21114032844e912717440b286d2902f194c33e438b871606aa03acb69013a01d426a42a7854e19ca2d0caef102d13ce432861688033aa444942b195620ac432c417782f605dc2ec42a9813a10b2152c2a915c60a945bc8b75048e014c2008b790c960aa2200cb7b1642133453e8a7b068e180420c42539e3a3c7c052845d08aa094a167cab1118d0aa65bc84f516e21eda039cb4500e50a9e41a83c8854b2de47508b711e0e2dd46d0800b120e1fdc6d4884310021c5c1238f730b72242c57182a5035a0b3c2d0859f0372070445286011b1638545b48aed08ce286c3228649054e12c41a086ff075613cc26982a916f6198451a86330cda155448685bc855318641f042a796e22de40398a1b1f922dec4528b691e6206b45b58fa11d42228c5b98ef10c8e176c3308f831d6a18cc2398ded104a081c0c78abd0ada15a43a18a0f09961cd44b18759040a3e647c4891112ea3ca478a8ae10552178420087df013a0a9c19242a596f22dc42dc80b281d3186c319818f040e03a4152490d813a0a92485cb7916e213d43db49079a321e4c68b41fb831e07ea449c80f1125240e3ef87ae91f3094413642c9949e0b22479c77d09d10b9646e82e480f701ec240460996f2266c45944278ca61eda0d1c46d0345082e1058b6a87fb3b24765857b0c120ff44c2828886272de4284831284171f94105417982f205dc16443db9482109c1ed48ed922e1d9a475c9ab1005239e5b685db0d2d1db63748a2b1d422dc4381876d06d90e9e30c83a691bf16f443f405791ca015a466cded0a0a248244fc64b1509205e570889f102d232e2828a52918f37d445ec505137d11360e08b6c888f279c20d4097889a241c22380970992228c3b5441d883a2dca45cc9d7153522de4a58130802f2de41cd80168593228c16448b58c0a17e2019c2ef02e216ec0d680329093192c0008849083e14845b648498c961ad2290c18b0efa067224bc84916e5063634e851d0a42063424b47a18b2a092229dc9ad0a25003e00787a102bd068e5b881a30a75200e520880291633aac317439595e62be433e42ab872a0704155435d84d60eac1ae476791be1d9a456ca7911811b8e0e18b6c8b870e3c37141db8c96076a01bcb6b035a170c01b46a78b861a9a2f0c5e1128522a658088910e61229639387b316d9227606687fa91330a74504489785122642449cae1102e22465238ebc80932da426c80488edf093c46080a10edd22364028b850c8a16b202acb6d037a22bc02a89d282bb05d43f2860502b9082e5b58ac70415076e5bc877d03b515060df8540910704740a4885101c9220648183f316e118463088a9e90ff13d451a479796f2194c3cb435986b228346d0859283f707ec5b648739b422bb2434c53f04f9028e35780a290bf28ac098899090af1bbc28289be909312d43cd484596d2345c461863e90872aec41082be907b12d42648892906f29845198a2e9063264441086e890371864424470d8a160d842ac43ff96ea1c341ff470b958e206a1c4cb7907121c2a1d4c3a90c1507be0f78b6a904b1ea4431460b8c5a08b430542ff96ea29b436542a785fe0a9a411cded0a0a37d44fd44c38c6618b4261481f908e192c57187728553))))) (q (q (q (ReplayFast.packedGroup 6 0x22843f28119001e2da41c983a314da1d9c122841707560a140dc826d0cbe0b943878668848b2dcc5b58093096a228416481f083df16b42738537038206e41d541a196e21eda037ca6d12ed003e15d826316d601bc0078b7b0172143c131800f16f62dac3f288a100de04645ba884701721de437b8ac7165e06845bd8b6b0fca228408c80b90ef20a041d183a104b9068658c84e70f5e065431180b7048902e65ba899d0fca2cbc2618344801f13f40078707045a02e2007c62d031e1a741d183a101720f540078430817307d431685fb0a5101be1318b2f16ea2dc406280b916f626740c783dd0342266c2f3806f051506865b8838f0192098c05c8315095a0b045b5830b0b5a025456585bf0b6607bc0d088ff0ac6276401e86270b9e086c45c41a181722dec423826316e22dd42fb8b6b071e2b2c04a81ef11421f940ca85ad0b6616fc1ee80c9062a06842e384ad05822674597830b13ae10fc58780eb0cda20743f58701016d10fe04f806f07690c565ba8b7b133a211c5978315168a051a1eec26316ea2dec4ce85c3062a18ba05ccb7101720c4a131c2bb16e6195c20a82630fa2266a131cb6b11421f945ba85e316e613043118657082a0f745b88119082e10445bd84e707260e8c3be8767050a09b45b58ac70fca22840c7830b0ba61ed41318293076a1ac421f80a10d1e22143f446698a4619763198b270ac50f7606283dd0bed195e27a8b73096a178c3118093031e139c22583a10746063c18583710ba6060447788ac8c5f13d42fb4623896a03240e081b90756188c1b8849e8c472dec5ba89ab0629178e5b984130c15177e1c98919094d16ae75482cd1df5066e3e383c3033516665b586af0fe915460c78a66879f01e441540af91de02bc13740b98a1218b40c780f50bfe2dc411681b916d606fc185862d031e14241e7829300ee0e3405c8acb04de1d3c0f7453181362302297c8650ed90e1e1c3865c8a372dec20988b4805f2dc41a0802e89cb16c42d544e18b7216542dd88bf16e108163258fc91f42081226ec809123d0efe2dc83be89ab172435c400b80161ff225ec87302f9122e74f8b711d6a18ec2ef4471912e28aa235cea905990a96029841884cf0d0c1fd417b8b7202ca04cc3551b520a9431f817b0131067e43289e304cd055e3938157033d116e40988911029113e69787c31a590b3e75a8aef059d019632780648863146c297441d905e1b6a1fdceab1d7a1bf21facadd0df10fa670182a31c010ede01180210bc105460a8815310a90e5e0ac815b10a90d6e00c801b0bc10d463c2878d0f7109165b983d104890d16385856f09ea081a18dc8bd1d510c565bc8b7b1642211c5a286010cee19a453e874685f719e427a863301e90b9612484f50a46081a16fcb7b13621dca167cae115ba1002164c53704910aee5bc84f50e3d0a9659c835884cf226c09842619d3e02ac317881484972d1434f42118a1208420c5c2fb0316107c3be8706848b1bdc4cf88ce842306b4353420b87aa1ad2032c4f700c9080e592899d13bd07fe1d8837083fb1bbc45e41f18dc606b410541ed948217ba0e4c6d11df507166d48842833f05640e44183842209c20becded059d05ee32c8821156103a63fb882501d221846c58659104505e641287ff157a14c20b2cae30ca61b52095c30302ca0b7a074cab1104500560298247002a08bc4238b790d3610640e08b7b0a12192c1ad40d394ca289c27040999bea22f203dcb690cd60aec1354015848e014c5bc80150dc6106203ac32704b9005604c8b7b16ea0a9400a8ae316f2194c45186d30e5e1cb440f881716d21a0c324864517e6091c029869b083220340c787d10b362dac0be83ab0d6203a4069807500f618cc33040e98d362b8c5b487d107562dac20c859b16f6194c45186d30e5e1cb440f84f50d0613341018b2500f605e43d781750fb2150c21e8351068d034e0c78b69048e014c06981c50dba18640bc40d396d2048427a84190e5e2dec21e83470002251c58784d3013e135409580d301d216141fd841a82f313d40c1874f083501ee5b4809d11ca1354235807a813300543258b7880f7026403d4015802a091c0298b79035a10620b9c39b075901962098064826f3bcc57040658c0a259202ec30f0682154200ac2a516ea091c0298b6b0d622de402e8b73149e019443b887502e6201c27287dd05920edc0f8877f16d2032409b84d5063602842e384f5002a1edc3e3871308c223ec36586cd04ce0c1a032cb7500ba0a945b98a4f16d6228c0be8b7b00ca05ec0bc87af0e5a1f6450d83470e260b92032cb7500ba0a945b985e316f205f45bd84fd1f963dcc3238ef100ca3ad46d089071b162bb431d8f070fee36a442181ed0e6621ec7988e15033e2dac6d088010016206443284731f42286c5588e9f1f060c520cfc19f050a09442ca85ad07420e8c1ea839683db2dd402e82a516e62de40be8b7b09fa2dac35882471146014c3ee82c90efe2da40648137063607b45bd84fd16d61ac423685950b5a0e841d1847d072d07b61e881ed0b2a16b41d083a308fa0e5a0f6c2470efe014c5b480c9026e0c6c2e384d5014201741528b7316f22dec27e8a4f16d61ac450d8b7504961b2c366863313420b0a0cfc72f16e6293c1a383b711ba1af20becb73149e1c045b586b111462c944ce859911ba) (q (ReplayFast.packedGroup 6 0x2dd45bc828b04c6192c412899d026618cc2608b25031e0bec5f986451e0e191c75a8b6b08e63e0c7d08f311ee638543ff8abd03662dc474f863b0e86283c580873512c61d6420b835307ca13147cc8a2d12ea204440982cd1d52293c25e808902a62dd45bc828b04c6192c5b484c10c8a2fcc4ce8b25031e0bec099863309ea15842b487ef058203240e081b90c82134c1ee851b008e086409044bd816611a44718289097906ce5bc8b69058203240bd85b9068203140dc864109a606cc28dc30b031e13d4486842c81132de43e48b75001e2de4783851b05762dac0a9828b0a4e2dc41e1863b1d3e29b47798eb51b160bdc2398f831f423cc47b98e150d3e02245bc82bb16d60a2c0a9851b0d3e12d406485410fa2047c251841100e9022640381bf0af2345c21e80b31b420afc57685b10b6e1ffc4128723157a132c24580890c921632044c18f09ea2c641d083a301260ec430c825d0faa0eac37280890142147c107458d8942121c4b18efb0eb20b341028ea91f3205f45168db30cca25d410988108af3192c302841307aa26b2109cf1d1e3e17c422e84550425149e15d8b6b16f213d40bd83bf037e1a7a0d9cb690366011c03181208a372de45b484b50fa20ec41d581f483fb3a7c5b888631bc22af424584a1090e258c77d8759059a105c754835303fa0f94332865b098a17c44de44e596e23a7c2d5448789423c444b1848708d71d644ba81cd882e28b40bcc35302ab3e640bc41539d6a2de400782bb1b160bdc23984f51f063e847988f7316ea2b8c3db8b711d3e18ec0a9866502aa191c7838ded0f9218340e685051c2a0e0c68b846b08ce146c3918abd141e2c0439a89630eb2105c1b383e5098a3e6451689751022204c1668ea902fa36845764263839a2da20aac1530cca000c0078b7909ea2b8c3db8b710c763a7c1318b4116863ad415d8d8b05ee2dac45084731f063e847988f7316ea3bcc0c78f070f920bd430681cd1c2a0e0c3d4843308ce1c8c265851b157a122c25089630eb2105c1b383e5098a3e64516897510223c7478f815508ba11540df84e50b92144228dc2f70f52345c51f8ab11b422bb228bc96312ea1d6451684fb882e3e6427bc36702f313141f2415596d619cc02f890282a7003c5bc84f515c61edc5b8863b1d3e098c75a82bb1b160bdc2398f831f423cc47b98b7502a605e44ce864714da063c7838ded0f9218340e685051c2a345c2358467057e1c8c4128abd141e2c0439a89630eb2105c1b383e5098a3e6451689751022204c1668ea909ee13ec5b581550d5e293c37844fb87a2276c319866d0ac223fc2b783ff07e21e2c13844f79b160afc5b5886509790dde1bb875a89c70ddc7c544dd92221d6a261c9111f1512b678b8f2a89433c543a544879e2a3caa235c6e70e3110fe38a871888671b9c38b44179f92187a1f2cfc907c90fae5a28b7a87bb22345bc43d78f8e0b820cec19d16f1004e009889c83b7076c5bc43d58a1212821c5cb2d16d902e605c8b6e82f705ec5bc4345835a138a087c10f16e10ac615f82b082e705cc5bc424b84962dba18ac57916d907ee0fd8b6c8147028c5b5430191062dba0a7c70716f105260a4814e85cb1cbc26e42c988220e2a145c89f16f5036e14580da834b13ec0d242a78b420b3a145c3590cb105e657181cd16d1054e5bc87c9051617cc5a08b43001e2de427a8ae30f6e2dc415d8b6b11422dd40c78179014a26040a94179801e2de47838e15054e3f2415d84f515c61edc5b88ef30c763a7c75a8d8b05ee11cc7c18fa11e623dcc0bc82bf039a345a0a9ca6d16f213d44a680a502a616f4360809507260d5a153cb7909ea12d420986050bfe12842de84490a3e01fa145cae3039a2da20a9cb6b014a1abc0a941cd81922de41d883270efa13a40e087fa82a72dac27a8f1d1e3e253405285f1141616f40a981cd0bb205bc2ca843284c72dec5bc889e841f19742b041f58186121a0f7c4f5077d062620f862d09ee081c503851d0a4e16bc0c4877c83a316ec3be86c6824f011c09385bc839b3c7478f867314261632007c00f16f106d60da8aba8387132c3a4416791f601ba07dc1511571017e3398833054d00f65b88e9f08d5003e0078b750c962dec42386551642133453d8a7d0a1e017c3308633040e00f410786010cbe148a01ecb75001e192c5bd88470caa2c84266850f00be19843198207031e2fcc322864916d20c2c01e8167035a22cc32f8b710fc606b406484b511ea0c040e881cd01f5059e5b4830b16ea003c3258b7b108e195459084cd0a1e017c3308633040e063c4ce82fb079e02bc007865316ea192c32a8b7b1642211c2668b6b14f629f40e180e480bf0aec0078b750c962dec4238655164213345f9850f14fa29ec0b3820f0c020f5c32f865300be26c433c8633040e148a0b3cb73096a003c5ba864b16f6211c32a8b21099a29ec287865316d20aec545832700be024c4d886790c66081c291852d0a52197c2228411161d017e5b58847103e017c0b38900801f003c27a41a18b92145a007c00f057502e65a188bb0da9003e0d0800f16d207bc5ba866716d622843f2811901722dd43338b2f16d622843f2811903ea14a42b785230e161de412485f881732dec3bc80b88493281c12442458f5e06541f541ef96e612d404981ef16ea2dac5b9851b0342) (ReplayFast.packedGroup 6 0x1241d98129008e0f3c2de412996d20c2c5b588a116ea266438d812509be121424485ed169204a2093cb710f6e122409340b996d604a45608306815b08bc4238b7b0c9618b43ca81890dbd023e5bd8b310cc1003e00784f516f1003e0078b6b16f206b42dd865e801f003c27a8b78801f023c0a280490342211c5ba89ab168a22845b98b790136003c30d86330cda11ec0c78315040e1c3428a83d3009e147403b88f1105a092a007c1a1114205144238049168a2de404d808f001e2dd4534873f13562dcc32f84b50fae13e439287cf0926091c0c7835f062a144402780ad0a3e083c050863c815b01fc2de826f015a1512047c08f09ea2de2047c145108e01245a281a116f2073404787c916f1023e047861d0a3a236c103408f8b722dc4024891516ea05144d58b4503422284423809b08f6063c28882a514d22dcc25a873f04961e7405c8579036a25fc12d835711fe1a5428f85bd0cda066c047870f0886117c2a741cd9142211c0248b450136197a0dac9ab057a20dc21a8318824f049c09241b38fb21eba0d0c1a116e62de40248411091e124c20a8b0f09d106865bc8b6916e612d43e881f483333c1c24341958e922a041b7846a831b1d640e64179882e05e20bbc7491502145a0adc8210975000e1298003042505561cc888e82a70afc41081b4828b2dcc1458b7882771d7427d412996d604ec3ef81e30f5d03f67bb8377098621b420b84f6818328b40aa4089902211aa042c57f07c901265bc8b7505762dac0248b730112199c042865315c6192c5bd899d0a4e00a45b888dd06c50216024808916e62dd43338b7905762dac45084f50f6e2dc40618847133a03045bc804901122dcc5ba80c3133a0aec5b584f50f6e2dc433380850f8e23741b1408596f20aec5b5804916e6021405984f50f6e13a41c9887116e21e8404480c316862dd4592899d0d020ecc4238a6d114205dc3f5815b0fbe216c3d7824512a21f2435c8833106a091c18383650d0e0ae407e8777087629ba060c0c10f8e23741b140c18f9219f204dc1bd037e19f2042c0490112030c5a18b7909ea1edc5b88b7516e62c944ce868105762dac0df8177031a2de415d8049011213d43db8b7101862dac0df817703722d0c1c983a10efa0aec5b581bf16f2070427a87b716e22dd40248b730112030c592899d0d020ecc00883c3031e29b4450808505762dac0df8b79038213d43db8b7100922dcc04480c307662dd44ce8847031e004453688a10fbe1ebc17a85d303c2077c4198835060e03f434386c9056625f4050835111fe0d5c17e8128810b0fc44ed80030d821abc03783570fe623fc47d85690ad6159c2b785bd1582156454b824f0136021417a85d30c621f641da81450f5e17240608839056628140a980fc831b2d242d68b6b037e2dd44ce8b710cce22840c68b6b037e0ecc5928b75133a211c53688a102b61f7c3d7824512a220cc41a83070d0e0ae407e843b0bfa1aec3bd87770f7106361f889db105206543ec871282ef2d0c5ba8b73164a26743408b6b07660f0c53688a109ea18cc5788b310cda081c47f856f02922a5c3ec840f0f5e075c0cc83f1099e0f441388c2f0db1054e42988ce8253156431887f881872de427a80c316f62de427a83a1074604a412482e88187030c2d6408996f2003c15d8b6b00922dcc0088b750c8e3bc46c582f708e63e0c7d08f311ee62da468c82bf031e3c1c044865315c6192c70a8b7b0cc21ffc423899d164a18cc41282fb157a04cc265873512c61d6420b835307ca13147cc8a2d12ea2044245817b16e61c045928b75133a211c5b588a109ea06fc30087530eaa05dc35f83af140a000c415842c82673ad43918add0e8502265bc800f05762dac0248b73002213d43db8b710c763a7c7838d8b05ee346415f87a908663ad45ba86471de211cc7c18fa11e623dcc0998b79001e0aec5b5804916e6004427a87b716e218ec74f8f071b160bdc68c82bf0f5210cc75a8b750c8e3bc42398f831f423cc47b981bd1c2a119c39184cb0e6a258c3ac80890b3a054c5bc84f50c5a053c3b44153882e0d9c1f284c51f3228b44ba88110916218c55e4133816613a409981530e3a1c8c265873512c61d6420b836707ca13147cc8a2d12ea20442458abd0f9238520a9c2f7057e1ea44314133874613d4316818d0bfd04a627a8b7b0d3a1a4a061cb7909ea2dec2ff814f0a3a17e2044c00f16ea01245b98b7909ea1edc5b881b90b5a1df42f9899d164a2da404f82c101922dcc27a82f5018611f45278895025228d2024cb7516f2022400784f509f204cc324864505762dac02484c111421e5c571867d037e0e6c47885b106be054c70a87631d3e362c17b86971a2e0afc3d4843308ce36845768f070516004477984731f063cc47b98825157a1d0c265873512c61d641028f99145a25d4408840102fa0684098822b019a105404141a191420ec41f182c682a73c7478f815308ba115402587b082a73c7478f894d0426117422a81a082672de41cd839f00261aca024c08909f212d45bc84f516d2032426c805109da1e6426b84150c8a2c3c05985b100920d7c20181250aee10b2044cb790f92054c5bc828b0266149c5b8808916ea199c26082bb16d6228433e8029037e2374059859506d104ce5bc82630ca6003c15d8d8b1a320afc17b808902a6))) (q (ReplayFast.packedGroup 6 0x2db422a8b7316e2069c27a8b7b082618645b586b1114e0c4432582390f9a12645a68b490d1e05d40fe8520857b0c4432587cd123507f63cf85530a49069e5b682bb034e2dd20accdd91a02362c1ac8de116d6215c0ac847a834f3bcc74f8d0106aa37641fa80cb1b16218c38e84851c2a2af43a184cb08aa2dc41ec8f3116e62da42398b6d1ee63e840d38ae30c9607f40e08ded00ea0fa427c8f8302a107fe371830b16d6070445386b10c3213d43d9822f031e01d445683390e9e0e7a0acc159033d07f622a81a715c612145b48b7316e20f640ff864b1f4238547988d8b1de634642398f731a02368415e8f8303f907fe34b8b68834f3dcc23984851c2a11647838ef31d3e34041aa8dd907ea032c431871d157a1d0c2658b6d08aa13d45b98b7107b20e040ff8f3108be07040dc83ab034e3e842458f8307a1069e5b588a701ee17bc0d3445f96e62db45b484e907420e8c03a44598c1a2dca0ffc38108aa2dac4538b7316da13d45b48b710e562ee406b80d503fe06e4371877d07562d2422c41ff96da2dcc5b484e9091a07fa1c0cf071f423bcc74f8d0106aa37641fa80cb10c61c742428e15157a1d0c265845516e20f647988b6b114e1ac45b9861916da13d468c8b6908e63dcc1c98c370b5a2d342738b490b6216dc236868f038206e40ba83ab0bbe1324348830f00d62b243c4873512c60e045b98ef31d3e34041aa8dd907ea032c431871d1c2a2af43a184cb16d211cc7b9866b09f2122c7c1860b07a10e0622f84d909b6122c5468811037625d401e84dd1df63c4446c8f7709c621b44358380890b2db45b48b73064e0a5a23ec3930fb511ee6ec8d011b160d646f08b6b037613cc42b4189831228aa22acb6d08aa2da20fecd0106aa37641fa8e9f08ce032c1ac8863157a1d0c2658f0703f9083e272820e87df1e9c1f743db87861c9c5a2867107b50fbe36083ee88df1c9c45383c313da1194073446b837a1b8c289445f8726246424e4459942e068a22ac5f516f1113e527859508d211b42ec88e30e810f462508d1916d234041bb803d0a2e0f440dd41a787362d2404a81a396e22dac35881a2834b069c0d244478a6209ba0f9c21d03e5110e5bc8441961e05ea215cf0705bb0a9c16e44298b72237a205cd0106aa36840ad440985122332124cb790f2e156a0ddcdd91b16036c0dbc505137d037e5b785eb036e2dbc4f0841f01be06ea07dc39901f60922030c4d90f0601821d7c021003e006430c809112a605d449d435f96f206f41d7424586aa37640658d19057e218c6f08b6906be27ec122836a87d3376468c83e886bf3764377835e87d30afc6f08df507d226fa203c3ab074d0e1e26c8386880b2b8c35b839b16f10c6614188510631100e53a8b7087eb032c219436f89ea16e44a5844f09660bf446f830f06dd0f762dc82650cbe0b240b48948804f2dcc5b884b10dda0d0430c85b904ca197c1f08169004e0eaa16ecea910223af44ba8ab905ba09c21e9c76115022bdc13843d185162042111c61900d6110444c41a98352088a1e7c4b104950ebe33784e8873f1c843d7439988b60dde250851703ea1024408436f96e60ab436183d114c50db62148b7a857334045b48d17057109c63a488d912c609c21b4cd0110890d7e28289fa82ef05dc571819483433e0c0d040598c8e236402c43578e6628ec2ee435187f63bea1a5c30f0bad0c6637a87388507268c14142719eee09c218ac64702ed0bf62dc894b0966190c46f42fb87a2185207ecf7316ea3c1c323873510223c444b1897511b203f2048c29f01210ba630c85b910b90af627a86190b2618fc6c5894b096616ec223418d96e223a4563836882873e0c78384a11a02258c0a886eb132218fc0a0cd2f1a5a0a2c0a08143102225d40c642b991860db2159c8d915a611cc09d428b8966113c052427189c605e61bb817884c73ad41fa836c840b3dcc7c184730409094e20986b484972dcc20a85568493128477981f50a2e3bec4088ab906b60292122c4b3056d084e3a488d912c603f2107cf831ee637642508f1112c612b43ac8975145a3e641c0886b1eee0fa402442059de605420facf0709423c442568516831b3e0c2ba818c83c7200443141e195de04a2060c7491572258c0604089859e0222060c7591df6105c54080c083bf3c1c5ba865b10ca101c3c481de82a33ad4783815116e9077e570808882a33aa41678ebd0942121c042c9631df61d6455c841706b605441a980a5010907361b0855e81131cd404440c186a625d406041b59662161a0d0ca2d1f3213143a488d912c63ddc1bb8f8708dd056e0ad8358833728ac0554189932222dc418406f8d8201ba0a2c18f0c5a17fc07a8a54815b204c056845a82532c0445480ad8c761012024cef316e623642158f1d1e3e2534388845910be0892007c00f015a012439f8b7902522dec2058b45108e0f14287860116e216e41c7869882532de43258049001e02b450d8b71078a030a093c45b0113258c04440ad96f213d45b4804916ea003c4cc80c9015a0c2c0c7812716f213d40c78b690616003c15d8b6b114201245ba8a651436192c2ff862d16e2030c3268b451092235c1a587470f8e1f643d783cf0e9e16f2093cb7b14922d1459286330cda2ccc17d820711fe15b41e58127001e063c5b4830b16f20aec5b580c909ea) (q (ReplayFast.packedGroup 6 0x5ec0dc88f10616229c24884770cd6224c1968337066608bc43f818f0ada154c456804105260fcc1e3404596d613d41c785b911e20c2c45386b116e618641a084b10c420994361854b073e092c0bd85ad088607fc3248645082206ac2e8807f014e1554255842904be09a4174821f008a0c7a0cdc3d916e90626025832309ea2de20accdd91bda14140c4413f89620eac25241399a0204e207ec8e508fe01fa045cb6d16d217d45bc404b809617ca038c34516f1012e5b6804b0575017627a81a50c961ad420f81d0809714145b8815901fa012c1e28f31149e230c239863b1d3e2db47b98d0106aa37641fa80cb16d6362c0ec8b790cc60d642ca8ded05a23e0c27a8011076237847d0865f0e3a3ad46fa8823037a07042358723141e38543c18b01137e345c01e86e9015a28ac1128efd00ba2b8c325819880bb11cc7b9820b062a2dd2025c04b16da0aea025cb751de637646808d8b06b237841aa80cb10c62de407e8b710116194c0ac872716d62b8c4118e9f1c2a36846f68df5036e100475483f50e3a1d0c2658b6d031e14141ed8f3117e6192c27a8fa107862dcc30c88c308e63dcc0258595159a108c560862113ce23c40e0846b0f6607fc3d1812d117608bc2328d1707920004374825d1456111c3a286651df60ae41e9404b9ee62db45b88e9f01fa05645b58b791f42022c6ec8d011b160d646f083550196218c3298727114e2b8c4118e151bda37d40db8ef307ea1c743a184cb0096194c39388a715c60ec41ed8f310ce219143248bf30c9613d41e18ef316e611cc31d89170e2611941408301114a0b1c47886b90b62000c78382dd02aa3ad2025c18f0a0a0f6c79886450c92192c27a86b116e6186446184730c763c1c0cd86e30b361ecc236868f025a279c117813f02ea0ebc16e854311aa3ad402e8041008a0454025807083373bcc74f84011d520d541fa80cb1b16218c38e874309963e845bc8b7308e602cc2d881a105ba204475a89750d2e09c468b8f110dd2066c77d41a19e3a3c7c1fb800308ba13520aac4f907c5022e5ba8d0106aa3764065886316da03f40ac81a71c2a2af474f8b7916e2022c1cd8eb5141e3bcc1d183a107ea1c743a184cb16d60f6c7988fa116e6230c2398f731e0e094c03a8d1703763aa401e8f830731022e7798e9f1a020d546ec83f50196362c1ac88630e3a2db407e8159034e385455e874309962dac6d0859316e20f6c7988b7909ea3e846f088a70d622dcc30c88c308e60de42738b4d038206e4236868f075605d46f685050c1637d44df8ea908023c1c0458b7909ea3e845b9847302aa0682045cb0f0ba601d404583af1a2e2264374878911aa28ac40886650e8a25d415c8efb02871d840a141a796f213d45b98b710f2e0a5c3ed84150c062dd40508b6b037a1e8427a847d0462229c3588a6d06060a941b8839d08ae1e943d3887908da10820accb6f02b2194c5bc415996da2dbc5bc8159052d0686779820e82b32dbc0de80dd04660b4a0a1cf73042503f607e8b78827f1e24339806b061e0fb207ec5f316da0aec07e8b74827306ec4a5815881fb3e845b8863b08aa069c5b68b6b00223ad474f8d0106aa37641fa80cb1b16218c38e872303fa3bc426584731ee60f643238f3101fa04e405981bd1c2a2af409f8b6d1f4203f409c80b303720704325820a827f37b41f4842a827311545b883d91e62069c323899d0c762db45b580111d6a3a7c68083551bb20fd40658d8b10c61c7439181fd1de2132c3588a4f114e163c27a8d1908e63dcc2ca8469084a1d3418788e30f8e05d4227846d0e5e1a3430b846514be036c2a2856b05120914245813908aa069c5b68b6b002207f47788d011b162dc45278469061e229c358858f0b2a10943a6817509ea1f1c227872f08ca26743468a5f0a8a15ac6ec8d1911c611b430b80db0512091424585b707b23cc431d8eb51d3e0d541fa80cb10c61c7439184cb16d211cc7b9864b0c9237b46d08505028504e609c847d1c2a06ec01e8da11df618d4540822512ea1d840d04139933a2dc41d988a7057a0d245998775044103f67d084f5027211545a18ae316e20f647988fa10c76069c5b68b6b00223ad474f8d0106aa37641fa80cb10c61c7439181fd1de2132c3588a4f114e163c1d98d1908e61654234842511c60f5c227846d1116185c70a8abd0376122c01e8efb057a0e4c09f814f01f904fe23986b501f904e6059844903fa3bc422a81a716da2dac0088d011a3206f470a8b6916e20ecc5a186b1149e0e4c2308139037600f477d83551bb2032c4318abd091606e43be8ae307b23cc431d8eb51d3e0fd438e8723099611cc07e8b6d0aa22da209ccd2f1a5a267409c813f0f8a164446f8307162a0d2a15ec99d16e21ac4527846110e2043c1a482fb04421efc30741fd96ea07f422a8b7107b23cc47d0863b034e2db45b580111d6a3a7c68083551bb20fd40658d8b06b2218c38e87231bc22da42398f7315c637b4411860d064e3c1c5078297160238541f4803d015a3e0c1bb41fd88aa2dc41ec8f31034e191c7d0863b16da2dac0088eb51d3e34041aa8dd907ea032c6c5835910c61c743918de116d211cc7b98ded104618341938f07141e0a5c5808e150e6a0fa44b1803d015a20444ba84dd082e0d4c1f284c51f323e0c51641a796da2dcc0d38b7b057a) (ReplayFast.packedGroup 6 0xe6c5b680690d2e1f44452846b07562b8c03040d996da0aec0268b7b01ba00145b48b7116ea23b41e184651f4234041aa8b6d1b42056c3d484331d3e385423388c306d2345c3848a3f157a1d0c0c68ef309962dcc7988d8b1f06075c09c840100aa00f477d814901fa25d41bf8f071e2237641b4804d1bda14140d9405596f62da43938fa116da368470a8f0716ea229c798815915c60b1c04d855d08320a0402784f904b9014e1d888f2800b2db409580d90612270c1718b7501ba04ac0268b6d037a1f444e988af00aa014c5bd8b7111da06345b981bd0ca62b1c45386b1064e266c23e82e508ca1f6c1d081a70efa1ed404e8285030205d421e826d068e09bc1fc859903f200140c141a78742036418489c3064e266c3da8259060904ae3298b7516da06f45b480dd025622bc0e7818d034d075e241820a83a330fc33c41bb88221d5a044c6b1011106ce024819588e604ea0acc5051bb234041ac8de11bda37d44df83550196218c55e8ea9101e0fd423387431152100407e802716d2230c0ac8efb02923c444ba837f05663c7478f894d03222854098857d0572069409d418b92ea05e61bf813b95a604ec571817881f7191c7788efb15023c1c4ba8f1106fe016206ecb6f16da2de4329824d01ba03ea042cef31d52100475e80fd010a0662070ca0f1de63aa420080e082e73e0c7b982050c8e065207dc29716d9030657080c081c33af407d40658fba0b8202ecb790e4a05cc1cd86e316d62d243ef88be809b06cc026806516da0384451805d0ca22dc45bc818b185a2bf442481ff0e3e2dac35887df0f8e11b436e80df06f2075c1c9840f04da0d1c3e5801506c906ce27e8b7881c32dc4026805d00ca2de45ba865109fa228c0d981bb032618b407041bb83662de402e806516e201345ba84fd0ca21cb444281bb0826181443741bb832e0aec5b6419396e607a43808a4f032506ce02e865106d903460ab857080cb2dc4068804d16f201745b7865100ca06f45b6406596d62dbc1798b690f7a01945b940d196f20174068804d16e22bfc0e88b730bd20d8a068cb79036601345b58b6f00ba19445b8831116e61ef40688b6910162db20d9c2bb16d9037e0de87a080bb2dc402e81bb009a037c5b681b316f2192c5b587df0d62211c45181ff0a122124063874d0e4e0d1c5a48b69050a15443be41b3809a037c5b68b7500ba2dac0dd8b7116f2192c28481ff10921f1c0cb862d01c1031e5b5855d0fa6180423e80150f42031c47c419796d6228c5b981e90e02293c3528b25020623440cb81b2841723b41d241ff96ea211c39689b109061fa45b480a1167901765b68b7900b907f66808efb1dfa3bcc112818d1456363437441e996e6293c19440df83762db406f8b6e83b325ec1f885d507810746209860a837706ec3258b7883772de40c5c18b16d906963b084a88293259c25640fd9e0e1282026c04d16da0aea044c83f07dd01360138b6b009a18345bc404d831a2dca022c2fb16e5009e025802716f6286a013cb6d004e0aec5b54027804e2dd43238f071a020d546ec83f5008a3a840d28e1508ce032c5b6804d0816218c55e874300962dbc05385051bc237b46fa89bf1d52203c45488a70e4e19c40448f31031e36842398f7316f23e8415d8a1b02f609242dc84f5071e362c37188a51d6a164c096822f1d7a03f422d881112ea09c47888efb1de20d04310822313821bb40a48a35088e0f742a98076834b2db402581ef16f1066e6808d1706d220c20acc5051bda37646808d1714221ba456c80fc81bf181c32780df086d009e0228027009505261a085b90dfe10a2013cb7909ea0e3c01340899476022414140fd9bb22ae437e83b7072e1022044cb6f0e4e214438286d4809b013415d8b6c809b2dd402684f516f101365bc8d0106aa37640658d8b10c6052470a8abd008a3a845b5808916da01340088eb5141e012c053838f0b72191c23983f50e3a1d0c7b98fa1143605ec2d681c11bda066c1f48f071e623aa409487351d7a258c0ac80ad102225d426e841706a60f942628f991f0628b2053c32309ea2de2026cb6d009601145bc8b7309620d0430c8b690b7213d4053838f08060f840b4830b08220eac33582ab009a03f20accd1915721bf41db857b06d605620d0c001068d066e4ce838f0b72229c3998a3b08f216041ab82810b1e097419b89708293052427a8b788293012c2138b78811723fc3b7408996d22db42fa8b78808b011415d8b6c808b022c5b586b1011201140258b6d16f216e43298b6f0e4e229c1e1867116ea10f405981c108d622942328695000209740c481e902921dec57a82fe83132dcc1a083ce8117012c04540a789ea0992045cb7909ea1eda044c08909ea2de2044cae30f6e012a022cb7916da012c022838f101901fe319828e808b2de45b6804b16d2022c0c4819b008a2dd4323899d1e0e34041aa8dd90196218c27a83bf1c2a2af429e8b6b002204cc75a838f0b7223c42398f31114e1ac468c863b1ee63e8450d817b0b5a07040dc86490c8a01fc7c1808906aa37640658d8b10c613d41df8e15157a11cc7988f730c320d041d584ab05d21b0c1cf821b05fa36cc0dd8aef16021cd44b18759082e0d4c1f284c51f3228b44ba881110260fec6d0863481133bc41b784cb0376022203fc4f5071e16e42d686450c92)))) (q (q (ReplayFast.packedGroup 6 0x37d44df8ea901960b4455e880f1a2e2da44618369106228ac1308b710e8a0fd4233874311523cc45bc806915c63e8403a8b6d16f2017c02a8ef30ab62dac15d405596e2017c025802716f22dec4768f831d3e2db4002822f05762dac6c5805480eb2dcc323874901f501a6002822b16da012c39285db161e2dcc27c405f844e0012026cb7b03a219fa025c005044e2dba002c00516f1002e0c5847280133bcc0d28130800b0374002804d16f62dc41ec8b74800b2db415d8b6b000a012c6f68da11a02362c2c9805f1a320ac46fa80690ca6385445e8ae30c8a1924004835516da056c0f1882300163dcc798847309ea3e845b8863b1d6a3a7c680835516da36840ad87a90866078c38e8723141e2c04754803d08b63c1c2508963061637b406e8b75009a3e0c243808501b23bf433082250c660d0c332817e80d3013406e8005009600240348fa10e5a2db400587d109ea11cc5b8863b1d6a3a7c68083551b42056c3d4843303c61c743918d8b0b262dac02f8d190562208c5078b011bda37d43588b7511463dcc7988b7b1f06022445e8e1501be1f6c44383a108da01d40cb406980d22db400587d1000a13d45b8804b16d603740268b7b108e1f743dc8b7309ce0e8403a406996da00142398b71001218ec75a8e9f1a020d546d0815b0f5210cc0f1871d0e46362c2c98b6b00be34641588823141e2c046f68df501ba01347b98f3100d221ec70a88bd1f423e0c044ce9f1d523ad4507811516e101a65b880090c763ad474f8d0106aa2db46d0815b0f5210cc0f1871d0e46362c2c9800500962dac02f8d190562208c5078b010fba037478384731bda37d45ba804d1ee63cc47c1806910fa3e8470a88bd01c101a67c18b71001218ec75a8e9f1a020d545b68da102b61ea421981e30e3a1c8c6c58593000a012c5b5805f1a320ac44118a0f16021f745b98ef3091603f40058f070fa2063c27a8473061603745ba804d16f6211c7b98f310f661ae4477806916f6211c4d887e901420a6405a85f110223e8428b4069818e000403a405f96d6001402580dd16ea002c004804d16f6211c4518b710e4e120c53683c300be2b8c32981650f3a18e43c987830f1e26bc47d89170cc6096c52b8a4b086a1a1202fc00b16da1f440028b7100122dac02587bd16e601345bd80dd16ea120c4238089074201d2005c00b16da0aea005cb6d1b420da46f68b691186340468b81530e1237d45b880090c763ad474f800b03c61c743918005009603a45078b0116d61ef4779848b01ba01347b9815700d22b8c5bd80a507261ac45ba8a6d11463cc423980a3000a11cc0268b7b01ba3dcc025800916d22dc40ab8da106d22db46808d171186054c0748ded0e1237d431d8eb51d3e002c0f1871d0e46283c5808b6b0f7a3bcc0348fa116822d0c571848b0d62362c5ba8a6d09061c9c4518f31037e222443b87c70f42385416288bd08ea00f443281dd03aa071c3ef8efb06861a840a4822500be25d40a140a3825a028c7d08ae310fa385445e803d1df63e0c0fa40a388d60a9405140a596e22da4002804b001203745ba804d16f6120c423808996ea2dac5a683c30d621c9c45184f509d22d243dc825108da0054136871303b2059a034c48b01fa2dc45b58f3100d22fcc5bd884711461c9c5b681e7114a2dd47d08f8308e6063c35c85171e0e144404480a480d32dec42388a51e623a7c7d08f8308e613a40a8865300d1028e3d080a30d7102960528810814711b4051842080d3385445e400981ba0024034809996da176c028834c80d300242838b71009a2dec06e8005009600245b9884716d601960348b6d00c213e43e8807a80130e6c02680dd000a012c5b88b6900122dec5928727108e2db40328b75099a143c104400996da0aec7838b6b1b162db4004818f000a2dcc27a84731de63a7c6d0800b1a2e34045b488c302a6078c38e804b0c7e03a43a184cb009a2dec06e8b75090637b41cd884711463dcc7988f830f5a1e5c70a80991d52100440780ab15c60b1c01488a50a2226bc53688fb0edd02ae07e8fa11bda16b41cc85170b6e16c40558811000636cc1a141159e0e2dd4166839881b33c1c0a08b74812305c40b680910a9900165b6800516d60aea06bc14901fa25d41bf813b08e5001606c8005031a2dcc5b681ad06161f4435c81d303961eec1d5865f0a16266c33585b4800b03645ba8b6d01ba229c0268b7b16e200144238b210fca082c379872d13621fa41dc80a102b100160c68ef3009a2dd46d08d011b16164c06c8f0706aa2db40ad87a908663a7c0028e1508ce03747988dd910c62af43a184cb01ae06347798d0106aa2db46d0815b0f5210cc74f80051c2a119c6ec8863157a1d0c2658de116e62dc40268b7b01ba2dd44768d8b0b26036479883c308ca3e0c7d0850500c2122c6f6812a81af346409c840101ae06345b98b71158e229c3588b6d00a20e6c18587d1031e0c9c03481210a8201ec4cd83ab022a23242b2838b1159035e01e8efb1e223e8406b8f83026105d65b6830b064e01a41f1415986160ed2098cef3007a3bec0a480fd12ea0dfc0ca40d79de6340446c81a51e3a3c7c4a6828b044a064409882d881ab13641cd8b7105e2035406b899b0d6610440dd8a170c2504ae07e8dd91de63c1c6fa81b7007a3bec0a48f1108e625d4024817880c3) (q (ReplayFast.packedGroup 6 0xfc09340619246238202ec18f051d016e5bd884b09061dca01ec335037500c65b6800316f20e3c5b78653037a1f6c4dc830305ad00a60c781ab065e022a00bc8d9001500265bd8b1f0ca606f41908146800b3ad40f040038052000c3258b7880072de45b880170c763ad402e800500520b2c70a8e9f1a020d545b68da102b61ea421984670e4608bc00488a315c6015c0c78b7516f60f64798800317e611cc7d0880d16d6362c43287c10b2601ec5588a3f157a283c58080311b42340402e802917e62db44068d8b0b26000c5b5886506aa056c00282cb1c2a05f2018cea9007a116c0188b6b0fbe1ac43808b25064a02dc0e386dd037e108a018c82702e500a65bc8003001200145b6822b045213d41a2877d16d61f7c2d6809509c1000e5b6800500062de402e8b7116ea00a434e80090a12192c45180c3057602540c9872d032d00a65b6800308262de4325800517c61264002800317c62de40c7814d11fe142407a856100ba2dc4209864b0482090c11f8009114608bc2f283d503b606741d685ad012a00040718b6b0b2a1ac4128856d068e039422787b9012e10e45798aff048e016c03c84ef0a9e1b2413780a10b8e0dca001cb7116ea01745bd800911462db40328d0106aa2db46d0815b0f5210cc5bc818f16ea017400b8b7116f60f647988fa11f060024451863b1d6a00141178e9f00da2dac6c586b10b2601841658ae30c9219145f98e1500ae1f04233872309ea00c448b807b1ee611cc001811d100e09443ec8029159a2b0449689330dba34641588a3f157a01d450788bd16023aa401e845b03323bec7798701020619840478203166607da001c47316e2005c48b8005045e00245ba87c109ea18ec75a8d0106aa2db46d0815b0f5210cc74f8e1508ce1c8c02e88a300ae164c5bd83d91e623e0c072834704da078c0df88f10fba120c55e86b90b623bcc68c8a0f0006132c15880c100d20c6c75e403196e2005c31d8eb51a020d545b68da102b61ea42198e9f00ba001403082cb1c2a119c3918b7516f62de45f98ae300da362c2c98b6b0d620f647988fa11f060024451822f00de16545638b471ee6026c2398d19056228fc55e8a0f160201d445e8ea9007a116c0cc8efb1dfa3bcc1128a4f0ae61e0430b8031051237b42c5406f96e2005c31d8eb51a020d545b68da102b61ea42198e9f00ba001403082cb1c2a119c391806d16d600241178ae30f822dd45bd8b791b16164c358818f07b23cc47d08f8304a2043c037843d16d234641588a3f157a283c580807d16f605745b586b116da228c0f887e5009a23d41fc8b33036901f67b9847300d222f4754803d08b6066477d8ef3149e241434686ce80cb2dcc0c9899d0e5a0d8c15d88dd00ca2daa03dcb7b04160b7c026872d0de60c5c31980a1051d01d65b58da11a02362c2c982b100d337b46fa406196e201b45b586b116f22db45ba805d16f60024451800509ea01d41c9806909d21cb43798483015207043b58b690756018203acb79000a13d403a8b4907460e842e9407596f201b427a807516d901be5b886b116ea002402e88a3002e055c39384830786076413688fb00de11d203ac05d16e200241288b6b0d622de4451800504ae095411582290efa13a45a685ad03822c3c1d58001067201f41a3844f088901b65b682ba80d30e4c38985ad0b2a0942032c7c7032d018626485de80bf2db410688f680bb2dbc1138004802f2dc400b800900ba2dac3de8b6900be02645bc405f80be2dbc3298b7880bf2dc400b800900ba2dac3de8b6900be02645bc405f800a2dbc11e823b06be2db202ec2bb16d9005e00b8b7880af0c2c4ad81e6809f3e0c2398198802f013c325804f16e6015c5b780f7001200141178b6d002e1c943dc82470486055202bc04f046a0012027c05716f62b8c0308b7116d6017c5b6800916de228c5b98005045e13e40328b69058e19f438d804f0ba5015e5b98b7b00ae017c5b7806116d6002407b88a307362d342318b6d0e4a070400280a90756091c07b8b710d620e6c00484f509f20f8c02e8b4900f601b4178849f03da171c41e86630fce03443bd81a880c30aec5b6405f8f2e2db202bcb7b16e22dd41ec8b6f0f2e2db2004c00916e901566808b691a2e230c374404b9b422db45b488c3033500265bc8b6d009600245b883d916f6192c5bc8509000a08e411b8b7112321ccc52081db0f9a06b4371837916d6229c0d14009801208b40024009800a08a41158b790efa2db4004880c80a31f4413540099a020d546ec83f51d3e017c70a846701960b4455e87430a0a37b45b68da102b637846fa89bf1d52203c45480091f423cc40138b6b1b1606342c985051bda37d44df803d015a3e0c09540098012012c5bc805116da176c34b405196e62db40048051061607ec004804b16f6009c5b88b6b158e229c3588b6d16f2014426c8005045208ac417830b045e1f4403081750e36048406a83ab13360d844648683042e0cc402b83de80133e845b880550c7614146f6805f1c2a37640138d1716d2230c74f8b6d1a020d546d0815b1bc237d44df8ea906d220c4515874503fa089475a80cb05a22af4407826107ea119c3a188a91e620024323818d1f062dac6c688610c4a236406b40099e623e847c1800880ab3a7c02f8e150a0a37b46ec8b6d1a020d546d0815b1bc2) (ReplayFast.packedGroup 6 0x3bcc556804880b70854137405989fe06bc0b140159d6a2bbc00a4057948600fe1db8397007e11c202acad30eba00a41a983e5006300c4239404f937600c2025c975008328b4018403f876e0d6c15b4013902205243238012802b3ad400a801715ba219a003c8b10391001675a8350800700145bc864b000e00145bc800316da0c4c25f81c10751001e0028b790c96001c0028b790a1218b4001838f16da053c1614007800a08b401f8b6b16f2192c5b985090c5a001c5b48003071e01040028b790a12000c1c7864b0fb62db2020cb6f0a7626b44538b6d048e0e544ec8a8711fe028417f403f800a2de4001821116d9004e7798a42801b0034009403796da1fdc0e240319f322cda014cfa1082d009e58084a0804b132c250401796021cd200ac7310e69002e368881480130dd40994007800a001c0018b7900122db43e884bf07510026002864b16f1001e5ba80050c5a2dcc0018b6d0aa2063c185822d052a0b5414788d301420a845bc864b0a12156425f831305da051447f838d161e16b407585b30582173c25b84d3027a129c5028450800b000c053800516f6001c0138b73163e2dd4018899d16da002400a8b6b16d21c9c453818f00062de41c7800b14f6005c5bd8a7b16d6229c42884650d460d3a00bc6790f66079c3198147051e0eec05080e70dc21572005cb7b16da002400a8b6b16f22da4001800b048e11ac0bd400b800a2dcc0188b6d002a2dac5bc80111d6a2dec0038027163e2dd44ce8ded1bb234041aa8da102b637846fa85050012012c3758677109e2da4428803d1d423aa475e82831e6208bc35686471de2032c168882307ea0dd42d384cb059e1d247d08d8b031e000c08580770b2e0a8c2f08ab9002e38540f7400996f6001c013800516e62c7c5ba8031133a2db4185801516d6229c0c7800316f20e3c0058a7b14fa0d1c0048b7b14f62dac453885108ca1a8c1a740098cf2002431980e70aba2424147400b96da1f44185818f16f619dc33d86ad021608bc427862b00ee266c2b080f5015e093c58781a1001500565b682ba800b2de45b68003071e00143e88327006e00143e88007064e266c5b6830b031e0054001838f0962009c0188b7516f6229c012803f0dc606b40dc8b0f06020eac0008335065e0104000800313561ccc532868b00510106032859b12e22324020822f01ca0df453e81b1099a2a62020c38f115a23041c58117022204fa01fc00302f500de3048b6a804b0c2c00188ef00be01043a787370dc62c3c4648063066a1ac405f4015800a2db4001838f0ca61f44193899b0fb5002e18588ef00be1d3c3d986e3161e173442887ec800b001c6ec801516da34041aa8da102b6378406588631d6a0fd45ba8f8316d2345c461803f16d6362c06d8ded10461414025837502661bac0028aef00aa38545158eab07f6116c07e800b16d2230c0038031007e2dac2828d171bb2368402a8e15002a3ad46f68d010cca362c06d804b0dd628ac1fd82631dfa2db41aa815b1bc2032c431882307ea0dd409980051d562bbc22d80fd02922dec0c78fa100ae0094371803700821bb2012c00302f5002e7d0800b00622da43938b6b16f619c45ba8a6d16da000c1c784b11356200c0128319009e1b8c0dc81c1006e0eac1a084f5049600a4587404f800605ea005cf31001600c45b48b7b16ea001c01388a716da000c47683c308ca026c0bd400b809e3bf40a4897500160dfc0d28ef300b23c1c7884057800e009c0188b751f062dec1ec88ed1e6211bc0058ef3034901565b6800303dd013e75a8054807f2db415d403d91da019a01bc30b025a2da200ac003007a0e3c258800700622dec5b6834109ea16e43d68175031e0ec45b4801516da000c1f38037078e23c40968040802b093c00a8003007a05d45b48b6d076216e427a838f002223c40c4812d02a900565b5816d012209bc117822b0246015c0aa400796f601b45718031108e2dd47c180031a020d545b68da102b61ea4219805b1ee611cc0378b6b1b16164c5bc8fa109ea16e403a8f31016607bc3248645114a38545b48d19056228fc55e837500f234041aa8b6d1b42056c3d4806f1b16164c5b58b7916f601b45718031108e000c02d85b916ea13d403a80b3114a34641588a3f086607bc70a8abd06ea0e3c478891d002a2da44518683038206e432286491e623e842398f731f060d0409f83ab070e12ac2e38f07026637b46fa88bd000a013c77986470e021984047803f146a2ccc3368ea10ff223fc1d98a4f000e02e4101843b126225da027ceb515de11cc7c180031a020b3c0ef80fd009e258c77d80d904cd01e65b98ef10c8e19841c48ded0c663ad4099818f1bea1fbc10384cb117a160c57782cf02ee3bec1fd81df068501d65bc800300e60e3c34c406f96da0aea02dcb7b00da2b8c01888a3108e2dd40018b2116f213342878a7b14fa0d1c1c788b316d601bc5bd88471642133453d8a7d068e20243e382df00b61fa40268b690142063c185807e80df194c369406d800601a65bc84f50f6d019636b8327072101562978262802f2dd43238f831a022da468b805511860804515819f0e063bf45408625002d00fe75a80031a02164c1588df5117a001457787351d523af44b1803f0eb2105c1a983e5098a3e6451689751022116c1fe8ab8807f283c0948ea90e6a))) (q (q (ReplayFast.packedGroup 6 0xf3446280b108a609ea01acb7909ea000c5bc802d16d61f245b7801100762dcc0178415161e197a017c0170006003c5bc83b1005a2dac3e48b6f00222dcc25a803b07362d7426880930902125c01787d509ae186417a84f5007a000c27a800f05ea16c428f8535006a081a01ec9e70166070458785d3010600f420d852b009607cc0328206807b000c04980bd0b0900d639d82eb00c900be0018b79005a2dac3e48b6f002200ec00b800316f21f24007802d16de2dac1d8801116e612d4049803500c20e6c0068ae30c321f545ae86410186010c0c784f5016600bc2918539049e02d413c822f009900ee0378002806b000c5bc839b005a2dac3e48b6f002200345b9800f0c320ec40e0859f075601d424b825d0faa174c296853f0f2201c413e400d802e000c1d88b73001a00f4274402d880a000c5bc8107001e018c5b981ad073600b42dd85a9006a00ec05f8b7480c7003c02b406180062de41cd872508fe1e6c29b85190d3101165bc8b69008a239c5b9404596f2005c0018b6909da10440ba4025854e009201ac7ad006a09ba012c01d004a02b4022405780fa000a01ec1c101022c3a00ecf31002f2de4001801716de1f245b64017803a2db2003cf07002e001c022403b800605c4177827f00d608bc52f403589ea015c0c3856d039900c6117822b0ebe0f8a017c00316e60cfc2b588c501e6157a00ecb75003a2dc405540238c6e00540088ef2803b000c5bc8073045e0254018803516d2019c01e81e516ea01e4534818f003a13d40bd8069089a126c249802f0076008c00088fb04ba1dbc0418791051a10b2017c00300e600c405c8095006a2da45ba803d144e2de41c7807909e200bc03484930936007405185b900ce08bc54486ed00c2006c3b240618b720ec40598337089a09aa017c0030b721694031802f092609cc22689450a061dc2011c7c7004500f600181e516ea000c5bc800f05ea16e41c784b900ce00d45b4807300620254117803d005e01843e380690046192401d85cb077a14cc434402f800616e45b9802f00c501fe5b4811b10120264453406780e600d45b48031012a02e406a800316f2010c031404b80060bac10c814b0095018e3f08002806b000c01a807316ea299403c818f00c62dcc5bc80c5061608bc1c783271336019c001899b071e2dcc263809306760d7422581b909261432033c76f00ce23fc20881aa806b000c0398b7500f200c404a8a27017229945bc806316e600d4399838f145e29040844063800601cc018809501722de45ba806301a5019e001818f061608bc45688c100fe027c033826a80e72de427a85b90cbe01ca00ec021003a0cf4214405982d2140413240578006174c0b5808700b209aa002cdd900ae001200dc08b0035019e045806680c3022c0308b7a80ab022c02a403d811600f2026c08b00990356045828316f502ae04580aa80e7022c0398b7a8153022c05440d181161032051c08b0145031e045810a8187022c37d409981160262060c08b09d5025e0458096810b022c0424079811601e204ac08b012902fe045896c8177022c4c640b981160faa048c08b0cf100c6045809080532b4c3ae8031005100fe75a8b711d3e18ec43380068017376405d803f001502b60568b748057216401583fe816f13fc13282c90a9102d6319818f0ac102b632386c4802f2dd4783801680d702340354025804a27940e1402b8c6600aa020cb6b057500ce0018032804f25d43148040800f02ec0034017802e009c323813680833dcc7c18473008102967798f07004901de6f688ca80e3063c143856080df2dcc208807480d70a7c13a404b85362ad2022c963008901063ac8040808b1d640224041808200a2022c04b005302d404580288047289c03740138c5a25ca003c01316e900160038004803f12e4049840680372dcc011801f03d6004400d858902de3dcc156818509ea15b4216855f0c66011427a81850ada157c47f800f02de01dc011801f003610b45b9896d045e1eec1c28631161a0854308806b061604d4460876f013e171c53684af01921df42e2812501d60ad2035c01f0036008c27a842d045e06142b6855f11fe18cc5b9896d055a2da453684ef0ede27fc123837a808b01ac30e82e715c60c8c1f5807101de3cc42a38f071b160bdc0078dd9019610cc5b8863b1d3e3ad45b9896d0c8e3bc4431871d0e4618dc4b1804f072621c4022406b8d8603bc0354067801e05840af88fd0c3a0292027cf830fb61d6470a8029157a019c245804f015902d60568066815f36845b6800f1bb20caa036c06d000502b61f2808a807b00f45bd40ab87b22dea054c8ed16f502962f38b7a814709dc5bd409991562dea04bc42f16f502564288b7a8123213c5bd408f811e2dd2045c08b16f1023e78386471551022e5b6822d0c5a1424325883b0762281c20f81da8113134c092408588ca2dea031c7330e52018a040c3ab00e901fe117884c80fb05c440d4043819e010a03dcb6d16f21f24001407993562dea007c00f000501de011801f16160aba03acb730672125a037c26d0e7a03fa021c3a30382010a02fc5230165016e10e805a801f017c0078b6e80cb0434089806480db017c5b7800f16d9019e1b38ae306a5001e5578007152a290a02fc05f16d901960828b8480c702045b4405f8f922de2024cb710c76) (ReplayFast.packedGroup 5 0x2db43e48b7880032de45b6801108e63e0c00380011de238547b982bb1b160bdc065843305a200340078029157a0024012401580062da4064804b008e02245c2400796da000c0148505002200b4006801d09ea11cc00a8d1914da345c78380011de2385432380bf1ee60ec41858041031e006c003801900420234097882b013a28146f68043051e22b455e8633045e08ac495854f0efa10fc00488fb0e1e1e3c3c386a90c6e1f3c17c8963014e022c0274007805a0044014800309ea005468c8a6d017e063c01580010036010470a819f000e362c1c18076800f16ec0198006802b00d415d8b6c800f13d446f80f904dd00060368057000e2de40008b71002a00dc68c8034802b345c01a4007800e2de2000c06d00022de402b8d1700690006036802d16f2015c5b5803516da34641d883c30001001e0038b69002a2db40018017005201641c780c9064e02fc062830b003e04fc05b8a050b8e23fc04b86c9014218cc02e4015802201b4007800d0052015c6c580071a3200c45778f07007e191c70a82f7019610cc4fc85a7002a0074013400780da00b402b8b6b000e00dc5b883c316da0ec40004007807a00ec0368011001e345c70a80571b160bdc0658433006227e42d38aef1d3e219c7b98473003a3e0c5b8863b000d00060018017005a0c9c3be80c90fa219043fd826b023e2b8c00086ab010a229201bc003019201642dc8341006e21fa01ec3b116d900ee014800300da00b41a085b9071e29b402b8b6b0c3213d443f8037019a033c3ea801f016e000450288ff01da155404b844911e202841478247159e01fc0424037802e000c25a803700760eac23f82ab16d900ee00b806d000600b42b3856905ea186404984b5074e0c740828ae30c9209ec11788a502f500de2518415082211045b6402996da000c0088b790f92385401480771b4200dc68b87d10022000c5bc8b730f92385401480771b4200dc68b8327007900a6001800f001a1414008801d00da3e0c6f6843f16f21f2470a8043157a002477982a7014a2bbc7838b731b42011474f803f10ce25d41bf8029009200ec02b83b11b162bb468b832700a101165bc803b02f606245874043815e0b4201ecb790076097201ac0110006362c15f80771c2a1f245b6403180221fdc0658863157a01ec70a402f961e2b8c029402d80062dbc1138b6d05b62de2008c06d1bb1003e75a800d96da000c00b800f005a2dac5bc87c916de00445b984b507620bd401d87d509ae00bc20a8b0f083a00d42d8803d00062de41d8802d16d61f245b78011007601141cd800d15c600c4393403d8f5a000c5b984950c32024c25a824f04de)) (q (ReplayFast.packedGroup 4 0x2da4160800900520004016801700062dd40038b6905822db418580bf000a02a40c7801909ea0bd40638a91023202140488633016a1fbc18682910ad200541544009853a0a8414f824f07961cdc02d8014800f00b4014801700022dd400280a916d62db427a80bf07860214048809b00be02d2002c029002e000c036800116d62dd45b687c909ea02fc17a8b7109720e3c2dc80a711e20014003802d16d6229a003c67d045e006c318801311022a4454580390a6621a45444005801a004400b8001003a00a40078003005a01b47508da11b162db43e48b7516e2029c0038a0f05ee032c21980bf05a200246f684f516d60e3c2dc88f1097238547c186471e0e0bd45b48d1906160b0457680351102219c01180c700162a44545881112ea0dfc02a808f000a3bc41a085c080370004001806d16e216e41c784b916da063c27a8561086214b4294810104f9006600184f50ad600645b8838f0b720cf42d180f10ac5006600c83b116d9006600b802d0052000400c8b750ad613d405f801b05022db4103863301a22a4406082bb02322dac453401b800200b45ba80a90ad609ac139808516da00a400b8b7509ea02fc103802f0c66024200cc56b09ea0ccc0758562802f000405d8028800300045ba400780220bdc0658e1505a22af2000c0010006) (ReplayFast.packedGroup 1 0x16f213d45b6871f000200a427a8b6b00060c8c0c64003805a2dac453800316da063c00c82f5000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x440000080000040400020000000000040a00840000000a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x440000080000040400020000000000040a00840000000a0000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x440000080000040400020000000000040a00840000000a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 86, 91, 101, 103, 110, 157, 174, 182, 207, 230, 234] 0x440000080000040400020000000000040a00840000000a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j6.mp hpred)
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
