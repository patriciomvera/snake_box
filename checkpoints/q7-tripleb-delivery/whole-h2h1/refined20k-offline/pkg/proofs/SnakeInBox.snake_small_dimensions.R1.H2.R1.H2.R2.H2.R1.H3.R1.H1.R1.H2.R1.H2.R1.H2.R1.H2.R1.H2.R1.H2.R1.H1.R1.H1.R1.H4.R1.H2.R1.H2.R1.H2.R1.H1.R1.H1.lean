import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ce35c648c7)) (.fork (leaf 0xc217c2781f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023f47a8dd)) (.fork (leaf 0x17627c4d893) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021c434851) (leaf 0x125e44274))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xbbd702de)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b635c69853)) (.fork (leaf 0xf21a433849) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xea1942a845)) (.fork (leaf 0x1762bc5582b) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1da3ac6686d)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xe214427849) (leaf 0xd9dac248)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1da3346284d)) (.fork (leaf 0xda19422825) (leaf 0x1308b0))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x15222414809)) (.fork (leaf 0x16a2b452825) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1de3a4738a7)) (.fork (leaf 0xf21d439855) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xcad8e240)) (leaf 0x3d05e0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xda1ac3282d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1de2bc5582f) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15e27c4888f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xe5dc4250)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 7 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe619431843) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x6704e)) (.fork (leaf 0x13e25c4781f) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1e61dc39853) (leaf 0x12de54278))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc357f2fc)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea3746a855)) (.fork (leaf 0x1d61b43584b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x10813d) (leaf 0x1ea3545a895)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023c4768d1)) (.fork (leaf 0x15224444809) (leaf 0x145683286))) (.fork (.fork (leaf 0xba15429845) (leaf 0xdfdb824c)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e234466891)) (.fork (leaf 0x1ce1bc33827) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x15a29416825)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1de3ac718cb)) (.fork (leaf 0xfe1dc33837) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xd259d338)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23646b899)) (.fork (leaf 0xe21bc3382f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xb2d5e2ba)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12a8a4)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 13 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(prev h 9 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b232463889)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x7)) (.fork (leaf 0x1b626c4581b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba36c6685d)) (.fork (leaf 0xf61d439833) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb212422809) (leaf 0xbfd782ee)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1d21e434865) (leaf 0x134838))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xee1cc33863)) (.fork (leaf 0x1da2c4568a5) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e23bc738af)) (.fork (leaf 0x2022043c841) (leaf 0x14267d284))) (.fork (.fork (leaf 0x107151) (leaf 0xdcdb224a)) (leaf 0x1762cc5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xee1bc34867) (leaf 0x103e00260))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee39c53867)) (.fork (leaf 0xf21dc39867) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xced96242)) (leaf 0x17e2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1b43284d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1be36c6b8d3)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3545a875)) (.fork (leaf 0x1a228448889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x129822)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [69, 109, 13] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 8 6 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d636c6584b)) (.fork (leaf 0xe61ac31843) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15629c51883) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e639c718a3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13e84c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xc758723e)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d61ec3584b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1622bc5382f) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x15626c45883) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xe35bf24e)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b6354698c3)) (.fork (leaf 0xe21a433865) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1762b45588b) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x141852))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xd5da4346)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ba36c6989b)) (.fork (leaf 0xde19c2782f) (leaf 0x12263d272))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xb6d66234)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x12b8a6)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 6 5 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x10d1c7)) (.fork (leaf 0x1021842f85d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xee1d439853) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xa212423809) (leaf 0xbdd742e6)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e636c698c3)) (.fork (leaf 0xe21a432829) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xea1cc2a853)) (.fork (leaf 0x1d62ec5588b) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe214427811) (leaf 0xdbdb024a)) (leaf 0x17e2ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ba3344684d)) (.fork (leaf 0x390360680ca18822024) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xda1341680d)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ea1d439865) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x121892)) (leaf 0x2f05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xe21b43284d) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1de2bc5382f) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16224447889) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xe75c7250)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1b63346588b)) (.fork (leaf 0xd619c31823) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x2102202402803004)) (.fork (leaf 0x1822844f891) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1e61ec39853) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x11f80e)) (leaf 0x1722d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1622bc558a7) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1922a444809) (leaf 0x146685286))) (.fork (.fork (leaf 0xea15429815) (leaf 0x12789e)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ae354698c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d632c5586b)) (.fork (leaf 0x1021e43a869) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xd45a1246)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1b23544c859)) (.fork (leaf 0xde1ac3382f) (leaf 0x139842))) (.fork (.fork (leaf 0xca12422843) (leaf 0xb4d62234)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1478de))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xee5d5254)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 10 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 17 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d232462889)) (.fork (leaf 0xce19431823) (leaf 0x12e82c))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x5a034)) (.fork (leaf 0x17e27c4d897) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1e61d439833) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd216424809) (leaf 0x11e80c)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1b235462855)) (.fork (leaf 0x1d61b435863) (leaf 0x110619430))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023f44087d)) (.fork (leaf 0x1da2b44682d) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x14624c41803) (leaf 0x143856))) (.fork (.fork (leaf 0xb215429845) (leaf 0x12689c)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e2344668c9)) (.fork (leaf 0x1ce1dc34867) (leaf 0x105603262))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1722a453889) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23a473869)) (.fork (leaf 0xfe1dc39837) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xd0d9a244)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1c23646b899)) (.fork (leaf 0xfa1b42682d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xb0d5a2b2)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1a625449883) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xea5cd252)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 9 3 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 0 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 16 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1da374688cd)) (.fork (leaf 0xda1a432825) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x14620c11803)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d239c718c7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x120810)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xe21b435865) (leaf 0x11562326a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1622bc4782f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19a2b44688b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xe45c124e)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e635469893)) (.fork (leaf 0x1d21a433865) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762bc558a3) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e23b4758ad)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xd7da8248)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1021c437869) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xb8d6a236)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1b22644b889) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0xf1ddc256)) (leaf 0x10e1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(inc h 18 6 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ae31c61847)) (.fork (leaf 0x1be17c2781f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17627c4d88b) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x126e46274))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xbcd722e2)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e635c69893)) (.fork (leaf 0x1d21e434867) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xa213c2684b)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e23b4668ad)) (.fork (leaf 0x10a17b) (leaf 0x1428d4))) (.fork (.fork (leaf 0xc214427811) (leaf 0x12589a)) (leaf 0x17e2f45d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1da3746688d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ee39c71867)) (.fork (leaf 0xfa1d439855) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xcbd9031e)) (leaf 0x3d05e0b816a2c84a034)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xfa1b43582d) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ba354668c5)) (.fork (leaf 0x1de2fc578a7) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xea15422815) (leaf 0xe65c5388)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 7 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1d6334658c3)) (.fork (leaf 0xe61ac33863) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x72064)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023846f8dd)) (.fork (leaf 0xf61cc31833) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc4581300)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf61bc3584b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee35c5b897)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x2023c4688b1)) (.fork (leaf 0x15226444809) (leaf 0x145e84286))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xe05b9370)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1a233448851)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x132834))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xee19c1b827)) (.fork (leaf 0x1762bc568ab) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1d638c6586b)) (.fork (leaf 0x1021e43b869) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x123816)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1bc35867) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x11a804)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xed5d3254)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 17 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1a232462889)) (.fork (leaf 0xe619c32863) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x4e01c)) (.fork (leaf 0x14227c4d81f) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba3546685d)) (.fork (leaf 0xea1cc29833) (leaf 0x13c848))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc0d7a2f2)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ba3646a855)) (.fork (leaf 0x1d21a432829) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x2023c440871)) (.fork (leaf 0x1da2b45282d) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1de3ac738af)) (.fork (leaf 0x14622c41803) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe615429813) (leaf 0xdd5b324a)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1ce1bc34867) (leaf 0x131832))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x4207c0e81b)) (.fork (leaf 0x16e2bc53827) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e23a473869)) (.fork (leaf 0xf21dc33837) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x122814)) (leaf 0x1ee2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1b235c6a859)) (.fork (leaf 0xda1942682d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1de3ac738e3)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x10f1f5)) (.fork (leaf 0x340580a012223846010) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe95cb252)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x19a32c4684d)) (.fork (leaf 0xd219431845) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x11620c05803)) (.fork (leaf 0x1662ac51883) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xc7d8830e)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b235c69897)) (.fork (leaf 0x1d61ac2582b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1de2fc588af) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e638c59873)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x148689510))) (.fork (.fork (leaf 0xb215422815) (leaf 0xe3dc024e)) (leaf 0x17a2d45683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1b635469893)) (.fork (leaf 0xd219c32849) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xee1cc1b833)) (.fork (leaf 0x1762b45582b) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x124818)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1be36c6589b)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12363f272))) (.fork (.fork (leaf 0xca15424845) (leaf 0xb7d68236)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x2023e47b8b9)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x148860))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xf0dda256)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 6 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x19231c62889)) (.fork (leaf 0x1021842e851) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x5)) (.fork (leaf 0x1b626c4981b) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1e61dc3a873) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd212423809) (leaf 0x11d88a)) (leaf 0x16e2d459833)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1aa34c4a855)) (.fork (leaf 0xf21a432849) (leaf 0x10e615266))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xd219c32863)) (.fork (leaf 0x15a2ac5288d) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1021fc3b85f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xdc5b124a)) (leaf 0x17e2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1de39c63867)) (.fork (leaf 0xfa1d432855) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xcdd94242)) (leaf 0x17e2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1c23646b8d5)) (.fork (leaf 0xe21b42682d) (leaf 0x13783e))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1b235c6a8d3)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x16224446889) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe7dc8250)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [73, 109, 13] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 8 4 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1d636c658c3)) (.fork (leaf 0xe619c31823) (leaf 0x12f82e))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x2402803004003004)) (.fork (leaf 0x1822844f821) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1d639c718a3)) (.fork (leaf 0x1e61cc31833) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xda1342580d) (leaf 0xc658523e)) (leaf 0x17a2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1d61ac3182b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x13623445883) (leaf 0x144858))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xe2dbe24e)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ae35469893)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1762b4558a3) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1021e434839) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xd55a3246)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x10e1d9)) (.fork (leaf 0xde1ac2782f) (leaf 0x12163b272))) (.fork (.fork (leaf 0xca13422843) (leaf 0xb5d64234)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xeedd63aa)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(inc h 6 3 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 10 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d234464889)) (.fork (leaf 0xd619431843) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x5d03a)) (.fork (leaf 0x13e26c4781f) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xc2d7e23c)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b23544a855)) (.fork (leaf 0xf61b43582b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x1da3345688d)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x2023c4778d1)) (.fork (leaf 0x18628c41803) (leaf 0x144e82286))) (.fork (.fork (leaf 0xb215429815) (leaf 0xdf5b724c)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1c234466891)) (.fork (leaf 0x1ce1bc33863) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x14227c1081f)) (.fork (leaf 0x1722a452889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1ee1dc39867) (leaf 0x1408d0))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xd1d9c244)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f23646b8c9)) (.fork (leaf 0xe21bc3584f) (leaf 0x1388c0))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xb1d5c2b6)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16626c49883) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xeb5cf252)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 13 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 9 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(prev h 0 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 16 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1da374668c5)) (.fork (leaf 0xea1a432825) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x12222408809)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1d239c71867)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x133e604be))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xc9d8c240)) (leaf 0x1ea2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1be35c63897)) (.fork (leaf 0xfa1b435865) (leaf 0x13683c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x15e2ac5382f) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19a2b44680d) (leaf 0x14968b514))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x128820)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe21a433829) (leaf 0x1338b6))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xba15426845)) (.fork (leaf 0x1762bc5588b) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xd8daa248)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1021c436869) (leaf 0x125643274))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb9d6c236)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x10ea1b)) (.fork (leaf 0x1b22e44c889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x10815d) (leaf 0x12c828)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 7 3 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ce35c638c3)) (.fork (leaf 0xfe17c2781f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023f4768dd)) (.fork (leaf 0x1b627c4d893) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021c434831) (leaf 0x126645274))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xbc5712e0)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e635c698c3)) (.fork (leaf 0xf21a433829) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xde19c27847)) (.fork (leaf 0x1d62bc5588b) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1da3ac5686d)) (.fork (leaf 0x104a07) (leaf 0x142854))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x12581a)) (leaf 0x1f22e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x19a3144684d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x19222424809)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d239c638a7)) (.fork (leaf 0xfa1d439865) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xcb58f240)) (leaf 0x3d05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xfa1b43584d) (leaf 0x11762726c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x17e2bc5388f) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15e27c4788b) (leaf 0x14585a))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xe65c5250)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 7 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b6334658c3)) (.fork (leaf 0xe619431823) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x6a054)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1e61dc39833) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd613425843) (leaf 0xc3d802fe)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ba3544a855)) (.fork (leaf 0x1d61b43582b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1be35c4f897)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x2023c4768b1)) (.fork (leaf 0x19224444809) (leaf 0x145683504))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xe05b924c)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e234466851)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x107607262))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xde19c17827)) (.fork (leaf 0x15e2b4558a3) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1d638c658ab)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xd2d9e33a)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23646b859)) (.fork (leaf 0xe21bc2782f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xb355f2bc)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15069928c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xecdd2254)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 13 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(prev h 9 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 17 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d232463889)) (.fork (leaf 0xd619c32863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x87)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd212422809) (leaf 0xc05792f0)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ba3646a895)) (.fork (leaf 0x1d21a432849) (leaf 0x1348b8))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xf61cc35863)) (.fork (leaf 0x1da2c45682d) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x12622c41803) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xe615429843) (leaf 0xdcdb2362)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xde1a433827) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x104139) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xf21dc39837) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xcf597242)) (leaf 0x1722dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1b43282d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1a22c448889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1298a2)) (leaf 0x17e2dc5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(inc h 8 7 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x19a32c6288d)) (.fork (leaf 0xe61ac31823) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1c629c51883) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e63ac718c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xba14426845) (leaf 0xc758730c)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1d61ec3582b) (leaf 0x114621440))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1622bc568ab)) (.fork (leaf 0x17e2c45788f) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1e638c69873)) (.fork (leaf 0x19626c45883) (leaf 0x148689288))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xe35bf37c)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf21a433865) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d62ec568ab) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xd65a5348)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1de1bc3384f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xca13424845) (leaf 0x11b806)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf05d9256)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 6 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1101c7)) (.fork (leaf 0x1021842e859) (leaf 0x12d82a))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023fc60881)) (.fork (leaf 0x1b62ec4d893) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xee1d439833) (leaf 0x128649276))) (.fork (.fork (leaf 0xb212423809) (leaf 0x11d80a)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e636c69893)) (.fork (leaf 0x1d21c434865) (leaf 0x10de14426))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x20238440861)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x10e1ed)) (.fork (leaf 0x1021fc3d86f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xdbdb035e)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1da3344684d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee3bc73867)) (.fork (leaf 0xf21d432855) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xcd593242)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21b43282d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1da3ac668cb)) (.fork (leaf 0x17e2bc4782f) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1a224447889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xe75c738c)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 8 3 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1d63346588b)) (.fork (leaf 0xe619c31843) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x610a212422843084)) (.fork (leaf 0x1c22844f891) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d639c718c3)) (.fork (leaf 0x1e61ec39833) (leaf 0x13065927a))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x11f88e)) (leaf 0x1722d459895)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d61ec35863) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1de2c4578ab) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1ea3cc69873)) (.fork (leaf 0x11e23445883) (leaf 0x146685508))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xe25bd24e)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10960b264))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x15e2b45582b) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1021e434859) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xd4da2246)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1398c2))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb5563234)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16e27c4b893) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xee5d53a8)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 10 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 17 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b234464889)) (.fork (leaf 0xe61ac32863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x5b036)) (.fork (leaf 0x13e26c4b81f) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xf61dc39853) (leaf 0x12c651278))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x11e88c)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ea3646a855)) (.fork (leaf 0xf61b43584b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x2023fc4087f)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023c4778ed)) (.fork (leaf 0x18624c41803) (leaf 0x144681286))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xdedb624c)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1a233464851)) (.fork (leaf 0x1ce1a433847) (leaf 0x105e04262))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1622a452889) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1da3ac718cb)) (.fork (leaf 0xee1cc33837) (leaf 0x140850))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xd159b244)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1c23646b859)) (.fork (leaf 0xe21bc35867) (leaf 0x138840))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xb155b2b4)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f23dc738d7)) (.fork (leaf 0x13625c49883) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xeadce252)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 13 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 9 4 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 0 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 16 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ba3446688d)) (.fork (leaf 0xea1a432845) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x18620c21803)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1d239c718a7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x120890)) (leaf 0x1ea2f45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1be3646b897)) (.fork (leaf 0xe21b43584d) (leaf 0x115623444))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1de2c45782f) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19a2b44888d) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xe45c1380)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21a433849) (leaf 0x133836))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x20230440841)) (.fork (leaf 0x1d62bc558a3) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xd85a9248)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1021c437851) (leaf 0x124e42274))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xb956b236)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1722644a889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xf25dd256)) (leaf 0x10f1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(inc h 18 7 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0x10aa13) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf61dc3a873) (leaf 0x13b846))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xbd5732e4)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1e635c69853)) (.fork (leaf 0xe21a432849) (leaf 0x10d613424))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xda1ac2684b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1021f43d85d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xdb5af24a)) (leaf 0x17a2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1da3746684d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xba1340e80d)) (.fork (leaf 0x16e2bc548a7) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1ce38c63867)) (.fork (leaf 0xea1cc32855) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x121812)) (leaf 0x3d05e0b816a2c852034)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xda1ac2682d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x17e2bc5382f) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x10d18f) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xe6dc6250)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 12 3 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1d636c668cb)) (.fork (leaf 0xd619c31843) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x79072)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023846e8d9)) (.fork (leaf 0x1e61ec39863) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc4d82302)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf61bc3582b) (leaf 0x13583a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ee3d479873)) (.fork (leaf 0x19226444809) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xe0dba24c)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1328b4))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x620bc1682b)) (.fork (leaf 0x15e2b45588b) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1d638c5586b)) (.fork (leaf 0x1021e43b839) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x123896)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b235464859)) (.fork (leaf 0xde1ac3384f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb4561234)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14785e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xeddd4254)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 17 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b232462889)) (.fork (leaf 0xce19431843) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x5602c)) (.fork (leaf 0x14227c4781f) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61d439853) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd214424809) (leaf 0xc157b2f4)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xf61bc3686b) (leaf 0x110619268))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023e440879)) (.fork (leaf 0x1da2f45682d) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x18622c41803) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xdd5b3364)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1c2344668c9)) (.fork (leaf 0xee1a433847) (leaf 0x1318b2))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1622a453889) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23a4738a9)) (.fork (leaf 0xfe1dc39867) (leaf 0x13866927e))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x122894)) (leaf 0x1ee2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1da1b43284d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ee3cc738e3)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13625449883) (leaf 0x14685c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe9dcc252)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1da344668c5)) (.fork (leaf 0xea1b434865) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x12620c09803)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e63ac71863)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xc8589310)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x114e22442))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1da3ac568ab)) (.fork (leaf 0x17e2c45782f) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19a2444688b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xe3dc037e)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1b635469853)) (.fork (leaf 0xd219c32829) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xf61cc1d833)) (.fork (leaf 0x1d62b45588b) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e23b4758cd)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13de74282))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x124898)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1b634c6589b)) (.fork (leaf 0x108a0f) (leaf 0x13a844))) (.fork (.fork (leaf 0xca15426845) (leaf 0xb8569236)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x2023e47a8d9)) (.fork (leaf 0x110197) (leaf 0x1488e0))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xf15db256)) (leaf 0x388390660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 6 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 18 5 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a232463889)) (.fork (leaf 0x1021842c851) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x85)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xf61d439853) (leaf 0x12964b276))) (.fork (.fork (leaf 0xa212422809) (leaf 0xbf57723a)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xf21a432829) (leaf 0x10e615428))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xea1cc32863)) (.fork (leaf 0x1da2b4558a5) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e23bc758af)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xdc5b1360)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xba1540e815)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1de39c53867)) (.fork (leaf 0x1ea1d432855) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xce595242)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1da1c43684d) (leaf 0x1378be))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ba36c6a8d3)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1a224446889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe7dc838e)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 8 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1d636c6588b)) (.fork (leaf 0x1c61cc33863) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x640a813024043084)) (.fork (leaf 0x1c629451883) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e639c718c3)) (.fork (leaf 0x1e61cc29833) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xc6d8623e)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf61ac2582b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1de39c578a7)) (.fork (leaf 0x1622bc5388f) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x13623c45883) (leaf 0x1448d8))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xe2dbe37a)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ae35469853)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1622b41882d)) (.fork (leaf 0x1d62b4558a3) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1021e42c839) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xd5da4246)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1be3746d89b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xca15422843) (leaf 0xb6565234)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12b826)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 6 4 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d236464889)) (.fork (leaf 0xd619431823) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x6604c)) (.fork (leaf 0x17e27c4d81f) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1be36c6b85f)) (.fork (leaf 0xee1cc29833) (leaf 0x12d653278))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc357f23c)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ba35462895)) (.fork (leaf 0x1d61ec3686b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x10313d) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023c4778b1)) (.fork (leaf 0x13224444809) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xdf5b736c)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c234466851)) (.fork (leaf 0x1ce1dc37867) (leaf 0x106605262))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0xda19416825)) (.fork (leaf 0x1722c454889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1ee1dc39837) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xd1d9c336)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b235c64859)) (.fork (leaf 0xe21bc3384f) (leaf 0x11de34270))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xb255d2b8)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x12a824)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 1 (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(prev h 13 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 9 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ba3346288d)) (.fork (leaf 0xd219422825) (leaf 0x130830))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1322240c809)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1de3a4738c7)) (.fork (leaf 0xf21d439865) (leaf 0x13466127c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xca58d240)) (leaf 0x3d05e0b816a2904a034)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xda1ac3284d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17e2bc5588f) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15e2444788b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1288a0)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b635c69893)) (.fork (leaf 0x1d21c434867) (leaf 0x10c611266))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xda19426845)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1da3ac668ad)) (.fork (leaf 0xf61cc3583b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd95ab248)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1021c436851) (leaf 0x125643484))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xba56d236)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x110a1f)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x10915d) (leaf 0x12c8a8)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 7 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 4 (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa4617d8a24851f1dc43b5428b87a62a041ea42898dc21b62143c6e10dca28ca140ce3d08f238fa13ece890a9e3a2a0a7ce99029e3a6a07eca1b10fa08a44f3811f0ece03f409d427b8e461c8409a4279943a082c13142758cd225d2139ca170d3a2acc34d427188922a04225426d918e2b4c4604269850228720f7c1ef1445098e13e8a1c84c3222409a425d94420944541836c84a7209c4b7425186e2288204ac0950be6286a123c2871439091629a8a26812f286c2f98096847f0c8418e81328117022c2f28a22845f2894222844d00be11d409b41e7864a079a08fc8bf023e2312114ca1b13ce1d82113c1430e2e18f431b422582ba118a111ca270e2e08864e389b8843f1be437f81ea8433050c31e866f0c6d083e40188be840b0a1c53b82808407231c56388c4840327144c38a0483ff1ec43d98a3283fb24bc498813483f728742bf8213033e09f20fcc55b0a6107de48b891b146507d62af89f3143507ae46781ea83e7242c4828a3283df074445581eb91a604ea0f3c3230265079650d855b012608ca0f1c6db155e1b520f0c10d021e04da0efc9d1138e14e20eec86910da04d20ecca1b047a299411c41d58126279c50d41d19446229c09688aa81b328541f7808501b1073e1ca8393026507361bb837d026d072e75d8eca82ff05fc67a41c982fe33ca0e3c17f19e107160bf8cee838705fc67640f381e630220e0c0f3180d06fe0798c04837b03cc60141bb81e630020b3c16717f506e60b38bf8836f059c5fb41b582ce2fd20d9c16717e505a60b48bdc836305a45ed41af82d22f620d6c16917ad06ae0b48bd4835305ec5bf41a782f62df20d2c17b16f5068e0bd8b78833b033c5ae417582ea2d320c9c175169505de0bb8b3e82fb05dc59e416b965e05f40b58b20831f05f458e418d9426201a0c5ca0f0fed025e508809683130be451241878c921b620c2c6df0c7e1a8a0c1c6290c5628ca0c0c1410bc221d42ef417f99d20004675417997be19045f041738ede1dc43b98775027621744308a3282e324cc49a813482db285c35286a310960d140228a14804f287c1a38027069d05a65e8814317a5059e5f78bf102bf19540af8a1a82cb302c60681638cd6285a079cbfd028e2ffa073c0e71751002e0058bb91752058c005816f02f62ee40798b6f16fe2e440058bbb17322e8a0b1cb8314b62e12079cba916ca294c5b3400b82fe03cc0bd8b8102de2dcc0bc8b6302ea2d4c0b3816502d205b40b8816300163b247638ae28017002c578416382c62bfa0b8c171161105b60b68b1682d305a4593416582ca2cda0b3c173168903ce0bd816f019e05d40bb8b95172e2e0c5c28b7f16de2dc45b28b5f169a2cfc079816b02ce2c7c5908b1b161e035c58640f3965e03cc594417f97322e9a0bec17d161604fc586417d82ce2c3a0bdcb75028a2dda0b7c0cf02f22d82067c17b02fa05bc0b5816716622ccc5958b1f16422c6c58780cf161905f60bb8b4082f705d45a7417982f205dc0b98b4282f305d45a841779672000c59d4175968e05045a4417382ca05bc59a416582d20594592416982da05a458a416d82e205b4583417182e205cc7638ec515c105ce0058aee82e3058c57e416f82ca05ac591416582d20594589416982da05a4582416d82da05bc7628ec315bd05be0058aec82db058c57d416b82ca059c588416582d20594581416982d205ac7618ec115b905ae0058aea82d3058c57c416782ca2c040b381691d7e3af456c416980162b9a0b3c16315e905960b281671d823afc56d416780162ba20b2caf702c72844579400b941a2b92004c0091536002a0b0c0091532002a0a7c009152e002a0a6c009152a002a0a4c0091516002a003c00914f6002a002c0051486001a0a3c0051482001a0a2c005147e001a001c005147a001a000c0011476000a0a1c0011472000a0a0c001146e000a09fc001146a000a09dca13141e28ba09bca11141a28b209aca0f142628aa099ca0d142228a2098c81f000d04be40d8006825b205c003412b902a001a092c813000d047e4088006823b203c003411b901a001a08cc7e50005045e32f800681fb196400340f98cae001a07bc5fd000d03d62ed800281e3175c00140ef8ba6001a076c5cf000d03ae2e5800681d316c400140e38b5e000a06bc5ad0005033e2d580028197001c2d480048193001c2d380048183001c2d18004815b001c2d080048157001c2cf80048153000c2ce8000814f000c2cd8000814b000c2cc80008147000c2cb80008143000c2ca8000813f000c2c98000813b1634004409b8ada0022047c5010011021e18c800481030c5c002407d862a001203dc30f000901e6186800480ef0c24002407585c60002039c2e1000101be16f800080db0b74000406b85b60002034c2d90001019e16b800080cb0b4c0004063859e0022030c1770009017e0b8800480bb04cc000404782620002021c0ad000901060558004807f029c002403b8142001201cc09f000900d604e8004805f026c002402d80f20002015c075000100a60378004804f01a4002402580ce0012011c025000100860028023000d007e0028021000d0076002801f000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x63e0c781bf02ee2f9c0db418f82ca304a0bec17d037a06d40d68be482fb0594608405b83460d9c1b8819302fa063c02d44c3808a2852226cdd91bae11346eb83f11bb111364868a22880b1014510435f8dbe0d7a1d5ca251396271c1d5844c898325c42798a2089770504058809300fd0b36513854705990b9600082ed082e0b9209cc1430322056409c40098012282216bc00905ad12ce4f189e713d2089450d42178416085a0c2c185142d12c647d8aa912010a0e50e827f14d60a0a257ca190e922a843a344ad944e14ec53b853485830b04083427184e22892147c931051d02be0a280ae895714c451344a98a76289a253c769143512963b28a1a893f1d1450c449d8e86286224dc749143112663b38a1a892f1d8c50d4491800e1f72247c6a5142d0f3e1e78a22891b00043f54005800a2082245c1610b11037606e8a14891305142ff4487915a288a240c8a9144511fe00082e488f722ac511446f80061752230c855143d11162228a248823050c09c43cd879a288a1e8c3d114450f5e1eb8a228293052420843d587aa288a22fc1470cc111760a0807e81c3038450a40db81b6285206fc0df14290d1e1a38a1e88b704fc0184345868a287a18dc005063511662268a248887110c5124447888e28920a6c14d0a0901c6001807088ab050c31b4237846e286a11cc23914350b4600382d0847708ec50d434f869e287a1a6c34d143d0d261a48a1e88a71a8450b44518d36285a227c6a3142d112e34e8a168893213450f444182c2281221ec851143d0dce1b98a2086d30da4510443b937a289a21ac009141110ce4db8a2688631d0450c4429937e289a213c9bb144d107e4dc8a26881f14cc513440d85062872142c285143908161028a1c881705042ef44098012163a203c47b090228c20d7ca170cd225fc35041a5942e1b944c286a0808b011450f85bd142d05de0d78177178e2efc5de8115142905de0d28a1517322e740bb8b83016e2e121ffcdad05e236ba1fec327065204ca1fdc70303d50fe647c8ac911fd0fb661f86e718810f6e20f813287a700242be858e830f1b7c0c3433983c60ce4371813a80b7016c596427d84fa3a3a1e5c27d1d1906960d28bb286e30dc45ac436786ce2da21e4c98d12e10f1e4278a1e878b39a42798e6a878713bc26f8a3086ff356c1bf8d5c878332443bb8c92877f36b446a8dae80f7287c1a3807b06910ef600281368777333c0d38ccc876b327c6508c911926321453c8c7c87671d8450d434b8696287a1d7c15d08d50eb650f834f148e0d2a1d5c2f714450ea650d823b046611ac01c8316874f27144e18a32874b28944e389cb14460bdc22243a383e623fa1d0c8d1119a28ca0fcc86b10de07e4513439d8bca0e6650a80e1148e03721c6ca2505ee151c222436f905616e442642bb8cde19dc09a41a7857628720cec215042604ca0bdc6530da105be1f088d5144505a61b78a2082cf289420d84bf088903ce09f85b481cf1a0c33d813481cb21d44388134819f356c1c68d5c818b23f456788f880170e641ce80f302ce05d45f68169034e067400580cf02de05ec5e68bbd179e2e0c5cc80e517062ef45aa80c5142903965ae8b7101ce2e0c5de80e516c9039e5bf8b6d16fa2e4c5d180e7176906760ce8b8d17322e820d3cb99034e2e8c5db800b179d0e760b28c16873330a460c41b182ca30520bac1b1073206945db8175034e2e921cccbcb034a2ec45d48bc9177e29745de41a582ea2e645d0417782d62e220bac16b033a2e3a0b5c1a507320e740ba817700b605aa1cec37116b50e661b38b6a80b72ca402d8b2a872f336c0038cdc871334540028d16870b348c4188d24870337a448f8de68667289472f830d1cc109f6512827d1d160ccc744427d84fa289a1baceab02c23ab20d4ceb300123ad20d3c19d172606a41b3816f16dd06760d3837506e206721bac36716d90dc65aa8a1916ae022c50a436d944234241828d06846708cc50d436b944a104c117436796ca02545b3435f8c921b5a1aeca1f109e21542dd811b02750d6e3a38a1886ab057c04a875f04650d0671e847f1c7d0cfe39f8a1886731b4407c86d4866f32446498783143108f611e8a1a866b25b455d897286671524512432b8a6e289a191ca21039a04dc027825c86331a7c50b4081943e0d3c0138a25089a1114040805f026d0c5e23a8477026d0c5605c80bb02650c4e42d886502750c460e68348861f25fc4c18a2505ee0d1a186c4d71302287a0c5ca1f14460744453818903150c2e2368a6308cd08d650d8155049208d202dc05b1441093e648824f19250c266c188951b090c1e38086ff14650986445826085f7208c09a42f99112208c47d427d9d123a2c13e89c914450bc647288df02750ba6412893312d90b9e2f68170806700cc50a42e3925a24ac09a42e186da288216bc92105ad0b7e6228c5a85bb200c4648aa311850b6e4578a2285b3232455288c684ff09fc50e42d78fae282216ace73029a39d2169c2b102110b3e50e82af04f10b3620d853a85970af408442c982761fcc45742c7923a080a162c41514490b065288102855735fc6ca42a19bea05246fb42979d2a0a5a14fc2b502050a7654485388537106c2994299944213b41b6414f829e3a7a14bc14f1d390a2e1458a22851f198c3278226842f286c10b828f1431) (ReplayFast.packedGroup 6 0x182e50c87b10ede12ba304c54d091512766c68da11b6d072e50c849d1556127a0b5cb9902d5016e0e5804500b518166b286019a76353a2ffcc3f0dfa31022e4c1710b9117f62b1855b084d17ee2338a8308d503be2dd80ef0b2917e646985e7118917de70e8e308beb26a44b645f38b5a114a2d5c2950b5517960c781b88b4b053c1e585a48bbf319c63745dd856a09a22edc2a705721682104c295142e25fc0c24207840e082409940af812202ba2ecca190ee2172a2d3ce290502151471a8e490b4d175e67b829119f117566eb83f51bb1174e67b818919f1168623985a08ba30a4c1468a308b9f18e422a45c58ede17122e6c7f308c204bc16d45cb94320a541ad863f142d172609a863b08a9171e15a80fe8b8b1dd451945bf9b4a36ea2decdbb1b9d16de50e82b50b6b065c1314303860611fa228ca170b5a114450e45b3856209e22d8c5bb12fe1b8c2d7c1af0b5b2aac18c45ab942e16ec4bf86e3063116a60b781368b4f157c27e814f0a0216960c782970371168e4cb84348b4311c4518459f8416286c2c78aa5042d16763b9813a8b3725fc334899512dd166633186670269165e6378c8488a31144229829502c608122caca1f0b7625fc1e38ac50879164e2f0840a826304c446344e188e2138423545918ee617a424c40ef81de0c622c7ca1b0c8e1dc4253458d942e18fc2578771022e286c2278163059d03b622480ed08c10b2651181ef03d6178c16442178416085c50d458b8bda102a26ec4dd096d16263348a168b0f287414682a50409161650e828d0546103210bc647042d153e4e8854f144510be2dc80f28833106420b8132883b24dc2178a2686930d2453f834c87b7153c2a38426857f10741ed42a985520afc518458385de11fa2c0c157082115e6216842b026515ce21185718a8e14f22a7c54f144915be01b819b08b50fd61fa8915144515b641788f887e315b448683f1144515b64888a1e831306243fa8a1e8403360c6c64161921e05843d9820081c328540708a4f01b515ae0ad84628ad3022406e43679c820d9a2b3ce191c65159670c8e2c838b38246ee81c489f336cc6e344f78386368a27acd891b4513ae6c48d9c89cb35846bb44df8326352a26dcd371a950e5e69b8d50870b0e5c1c244d9992e32b226bcc97196513561ba8c8089a731ac64044cd98d6321a0ddc1bb18b505960b28c368997307c61b43bb82ca30c21c4cc1f18610e061c084f91c5d0e061c0838909ea382a1c0c3811c350e261c481c509d6377a1c4c36d09ca37221b6c36d09be36d21b6c1c309b6367a0e1c1c309b2362a0e1c1b509ae35e20dac1b50776358a0dac193071235320c9c36d032606d40e18cfe86db0db469c4193898e064c26a8cc4898f13142698cae898b0e442668c9887230dd42658c8286eb0dd42638c6c86eb06ec2628c5c837706cc0dd8c46836705940d98c3282cb06ac0b28c208063003c006813f00aa08fc018407f828202e4042820900fd0cce3d981611226261c4e78a0485ab27fc405417d89ee0e420b5c16b175a05f41ba8bc4835705ac0d58333175d09f616a827c89ff13fc13e450385aa140a2afc4ff0a05157671d8e4e8aa738e472745499c7639322a2ce391c9915067088e268a77384471245399ba6072229bcdab1b8114d66d48dc08a6736ac6df45319b5236fa293cd7f1b2d14966ab8d6c8a2735646b74511837e350a0bfccb902fd143665d817e8a17323c6514509991a328a283cc8f194907066318c768017002c629416b838205ac5c541c1970e2e7a0d4cea3035106e675081a883633a8c753418f9d423a9a0bac1751875002e0ba800b187905de0c78c2282eb141c0d881c1037205dc0ba8bea8a0f063c6134505831e30920d4cea50351053e74b814e84fb3a1c13e45039d0a09f21e5ce830795140674083ca85ab397416a44ff9cb60b521b8ce5906e113f672b837086cf39541b344fb9ca60d9a27cce17070313d470341c99bca07220e3cde3038d0a866f082a1070237ba150c2a11bf913d627584f51bb60e046f544f5854237e2275cdc509cb36c426fcd9b09b7361c26ccd7509af357c1ddcd4907130db469a41bf9a0a06fa0decd03037906de68081b6870b33f40da436d83860e141c48cfb06da342a1c4c3891a310e161c28d2682ff332c0bf41ad999206b20d1ccc703450e5e6618192838713540e1839719820eec6684397872e337a26accab09a73254266cc7f099731a4263cc59098b310c0ddcc2f0367059460e41ab978605f20b2c37502ca06ec0d98be3178206aa0b2c165181d0dd65d58333970e2e6a02dcb1b00b5072e58c805a8353072c0d483751d6106a60d48eb88397072c19983751d5d0cce0d48eb685ab0b5473883331ccd0b5616a8e7a86e30dc473783331cc90dc616a8e7886cf0d9c73683331cc50d9e16a8e76839307241c08df283930a8470041c7838e0e046f841c7854237fa0e2c1c5070237b20e2c2a11bf506fe0df81c506da344a0e2c3891a4106fe1c28d2e837b06f40df836d1a2106fe1c48d1e837b0e1469641b7836e06f41b68d0e837b0e2468e41b7870a34aa0dac1b5036e0db468641b78712346a0dac3851a5105fe0bf81b5077633620dac39719cd06b60e481ad0776335a0d6c39719c9068e0e381a3077633520d1c39719c5064e0e281930776334a0c9c39719c1))) (q (ReplayFast.packedGroup 6 0x11c11f8a208893037450b8295051a0a4c15d85a10e8903e610a872d1449008e02280370046287c0848a17121225fc0d38669089216bc09d8a1714361dc431f80f9094d1d263948a248de3050407a80f10b16231437880dd13e6008c195825502111d1e32084448e8b111c22c8641061a112a318c20b0c611d0e4e3873c8e83286c1698705149a288239fc0bd01bd1cf638586c48e77103c548832a8e73028409a473385a61c145268a208e5f219c47c472d8842108c09945738ae215cc21081328253286409484308e5327cc4f384ad082a289a378c8c50af21952328c5e10de1028605280a10e0e1942393c4c3089502de05b8a148e4b14e429d47158e2a1c6c518471d8e3a0efc51147218e0a2934169471f820a293408446a79b6e0a863538dcb05410a7e02c829e8c5b1b8c316465d943e20c41a78681144117fe202865d123a0a7a1fdcc3f188217fc1fd471d9b5a0f9c6d745bd9b4a16f40e3471b9ab60e2c6ae47159aba356c1c38a2087170e2c51044f989f20712389c88111f10bee41482fa8e23126455684a48a9f153c50c470f89e6139c4bf866904a51c3623b81550bf51c161588104867f2654073896a83bb07742c94129957a0cfa091c5a1024604a418b407d80fa04da381ca1b18f60f046428c9a8e032e0c0618b848dfb28545cc81aa8def05c4416848c80131f5c00440af83c202ba03cc46300f211aa37aca190ee2072a0face9303ea3a42114ca1b0bde1c8c11446f390f621fc09a46f190fe17bc20546ef87260bae175831d0c6d1bb60d0800d064a00dc374467f806e0d1a203c1110226101c0f0407b81a2034c03d81e0876b32841da8c7b19090be648488730cfe0be409a4285850a295c13146eb90fa24741fc467d90e619f2374c133062a116a242c485146116ae6488695192507f60fe85aa8db3287c25f83108c83190450b46d385223882368c15b0bf51b36274846a8d97288c17a83d08d8f025445f46c593ce27021e8ca2307ae293c1e846c394461b0c17b8a248d87288c1f783d68533016414c42c1809e0b02045c08b14291b0601e8311943e0c7c18846bf943e289417b80808d7b286c11d8a51046d1aae1f786aa8d73265435ac8270c951ace02282728d5f00f409b426184c22702356c823091916ae4f189c0806b040c01a80fe88c304141608091009e0c5a076c46101da04bc09d458b8c06162a26eca270ac621f4213420d8b56083450d44b989721372355ca1f05ee12fc1a345d58222044c51845a7810e04da14dca270a8e0a6a182c305144106ae32f81aa89ff0fc42028900878b0f142d3444d878a13fa1c0c44d0baa016c2e98179070114e62268538838b175422681c486cf0f141b344fb878a13ea150c44d054114160bc8504870b174c1c2419382f2174c02d81931aa106de2e981b6898b05e402d84c5196506f62e981bc8a23174c288417782f205da0b2c05b02f205920bac17902e9070e02d85d302f2070c6ce44df80b605e42e984de89ab05e402d84d4872305e402d8390836b016c0bc85d3036a35da1ddc05b02f20eea263c17900b6131a354c05b02f2131465641bb82f2016c0dd41b382f2016c0d941ab82f2016c0d5416b82f2016c0b5437582f2016c1ba8c868383002c0e044f782f2174c02d84f68abf0f142af427d878a09f2281c3c50a050dc61e2837089fb0f1427e45418baa150229dc5d50a75071e22681c6839311346ea81c88d4f175470642918baa383a0c4c1890522288a351c4a3061a25ba350c603111623e234fc191032a04ca34eca25026e0c5c17984468d37057411d4699833e06840994697876a319463746958f021df409d46938d020524518448189022b1423d4691943e00dc1a4468f943e0df401e834c8117022c50c468d8bd2230a345ca1d032e0abc1424689943a0ac405a840c8d0f016c0bc81b307da0b7a340c37906f628c233fc8290cfb242447d467b9a8e28846b48d6b0cf30dfc6a78d311a7517ae6b28d6706fe34c426d45d7878a38dc313855d0a0613f424bc14f0a020a5c2f543b3892e2af41d945ab8e1a2862005c179183216ac00545d59c0610747024179942e05e450c43c5878a288202dc05b1429174e2e985d71445113650a844d0baa287a2f5cea9035116ae0bb8174878f180c2f5840a86df16ac3348a16805f00d401780dc8257287c2dc836f02560f1a33ac4e7096d19ce30385c3085d19c61f68c1a8097047409788c68067012c019845a8cdf04b408d88c68cdb351c6a740f981f2114a335c3e907e628c2332c197033225b2331c3f1096119864f28929138103ce09a80e70c0e170c079465f977e04545de465d80ae288232dc0f101ae04d232cc0bd11f5195e30186070269173651185cd143d16be50b86e30cd216ba328c13505c6194410c40cd81a603341e745918b22286a32ac9e713e612a2098ca2710fa193a092c1250261193e51389e7084d0126019804908b5192e4bf82748c930c345124643861a285c15d896e8c770bbc31b4449878e04ac2244639942e19a431745c9826a039c32185c88c6f0c0423f4635810e18ce1f3813687070e0c09b46318ab614f203fc09300fd18be50b86df0c7e061454e848e8b6b287415785b48c5b1b7c09d462993ce17c445f462785023922312c7ef091918560f885d08c2738c4722460f87da3122304c4d10c11) (q (ReplayFast.packedGroup 6 0x2862186ca25088a059c186853a86e7209c33e40bf817e19a450b40bf817e2852094c70b0cc102fe000807500de01ac0338393110214a429785170a4202fc511812914310be61a783730c96128c19f896e845b181c2b44129943a0ec40b8882f0e16077c5128661126a04a441789e70e16077c5128661016e181c06b82b10a72167c07a8a1709ba11d423b81e1045a1a8c222864106b6112c30587750ea225e44be81f7086a07cc480412985f215b447d85691442287c20283f10e1a02d415881290772134419f822d08da10242034129944a1164040810d08c102fe5118723142a197449489a9144a286406183b30bc2287405b859f056214e407a85d9025219042228447061a128c23a847703c208b44b7882711e6288450f80bf03de000c34e465d87622862116c33f08c608b438f8a208ca313c4112464b861a2892265ccbf01ea32f20bac4cb02ea190c61a417582ea3132321cc3f188229c4616463b9c7a11e471f42258ab6089231bc8bf159a2302308c973156e25aa307ca19138e1c2c0e5460d833a1cb420846099c92369471a8dbb02b61b4a2d9c9ed0869167e2d98a1c8b1b069c15784988b17265431686690db915be0f5813b100223220bdc7cf02f515a643e891d11f1142e416882f04f5141e28585071922324c6448c7d14f231ea2a0c72d0a8e12b229dc82f12d914e6105868889e7163450c44dd8e8a2892267c8270cb90a4629c82908393072414841b7839214ea0d1c1a3036d132e0ba8c4e85230a442a041bf8522388a0dec1bd0ba606fc6a244a7837a3502242c1bd1a7d071e6e881c68903130c352444993e6158c50d433f89e6288207aca170f6a286200ac01501e9027e051809f105e0cfa0eec0a503b902be00f80ae885b2654494864a877312fc32143b7841a167a1d9c8670bc2162a1d8c86b0e8500264cb8008875f153c361439f8ab613721a6c6670ce50d2620b863a864b0c942b743418ab60eba050c0a901410cb621586ee854f21fc2c542859c7a38fc1a0848484d70a1450e42678902288a12bc349143d041630781018a0a132a07cc569142902fe04880f8808302440824023817e008c1d8803f00760104202891d020103a6512830d01d109564138a1f047a1972080c10104ae09ac06e4101820a02d450a40c38e12194205fc023076e0ec41dc83dd007e00ec020839f1442095450c8a2514422474202810100aa02fc20c840f04ce24cc202891d142e19a415380c30e3e285c50a80dd01be1ed414980450bb61d12169c1a705620ae61d98a1a854f285405a871f0e0a037c15c8a1b008a1124385865084cf219c3a18a1b0e0a02d450a425b905e20b409a410793c610a2080c10714b2040212ac0230076010448e826704b6095438f4267876200fc02082a704ce0372153c023080a00ec020891d020a02d450a423d89a213245184237938e109a05fc0bf08b9088e513857f081d056e6e781c68263289c49a822281731074494840e811f21b42f682028047023c50d8023076e0ec41dc83e707ba0f8c01f8043007601041cf8867105e20b451080f90262082c2ad81d9046e0acc1518a1902b602e411e82570bda17842c5832b1362231205cc827143e02e42ba8609144902e64138a1f144220c4340834d142a037405c8315006e03d211ec82f105a04d44138a1f144220c450b87b5057618f411e829314290a560ca805780ae116a11eca310d0219741a684cf0e4d04c64338a270262289c50d80f9047a1c6450c423d8c06219c2c588a311fd04c609a81710446286207cc1310e41023e01183b707620ee41f383dd07c600fc01d8041073e219c417882d011e03e4418882f105a28844138a1f047a04c422e85ef026a050c4338aa511920b4c18182a70265023e51389e7011e09ec2f7829485a71054512423d90ce023c46289f3095a10b4215823d08ba15e4153ca15006e037a11ec315142903e650c8831105e20b44138a21143e04c443380bd14ee0b4c55285ef0be2232409a823d041a107432680f8847b0c0c0ce8055020e042420182a704aa08f2169c867118a1ca45124295944e20bc0b88432826302d450a40f98432285a011c3b707620ee41f383dd07c600fc021803b00820e7c0a2802281eb15e431b40e988e2116205eca2710d6271c04ec70b0c9d023e43589e71189011e435808e8047219c3978131142a1cbc43380bd0e7e2864011857b14ee240422e80dd1212228445182570ba2287c01b8a25052a1cb4023402394321cfc0118a19017a219c04e8a19138e011405e8867027e181c074874101ba279c3a1870b052a0a3414988c9083a289418287450b42155c2b8819d1202160c48488a3143e10c41968746813b027438c80f501e2162c46289e70e81027643381710e86286c1058a250ab610542b8402385a6219c3a488c50be2008c106840f15220caa011c73b10ce02f437887490e66008c0ce8001144a03e425680e7094e011414a828d052609543a28105013a1682253c0bd01b90b4e50d820b0ab60caa098ca270262286c253820d1432271c20f861101e2162c30682d30e0a2934510461182e2181c30882d30e0a293451044a78262286c15881d88263289c098870b143104c65138131138e2862220c9cf088108f65128609146216842648458811f05c43a14047943e132422284590c82023c094834f047a) (ReplayFast.packedGroup 6 0x1a0c1c843bb8ade0eea354c56f0d061aa20ddc56f0d0606ea0b5c56f02d50b7e34182de86eb1a0c2b7837483831a0c0e0400b8d06002c6318c7889ef0ed4341856f099613da0a7c697029d0a5e34b82968de30ed46bd46ef8d063182372c68318bd1b661da8d7c8d8b289c2548a75081d16763b8859c836b1a0c1da856f1a8e06d224bc6970a06125a361c00714611ab626984d789ae068a352ca850689021e04386a380c204da15fc1e7057d1a762dd813a846f289c43982368d2f3a442248e92876b35c44408d72831b322c1da4119860a04640c6429985322882345c777049a286a341cc55041a315a33fca1b18fa322434b44dd944e137425543f587ea287a247cda11c6236dc24744c38da638d21a3c4c3068d19ce1f7867e8b8f0fbc2e3466789b20e12320ca1f026e00f436c460b944a0bdc2a384588bbf0bdc1a745c7807a0d42221c2f70885170e6488249192516d649085a2836715bc5d4865f036516964618ad11181123609a86f30919162637e856f970602dc5c241dd98e232140ee420d841a287228bc0e5096114362428d5289bf21ec35644dd951e0caa263ca2312120b6a1a6c829069904e62bc81388983289409b82f5045d127e0d18c9b1961123e1508e1c87730ee4219403f879e00fc1eb41a38996068a1c2c4cb070906b626581ac88cf132c286417f899605fa230c4cb09bd06d626581b4886328942a3841508b110b64f3870b08650ee65608428857f0afc25f84b687072874157826283eb28742bf81f486b721f4362430d889221f44e04221944e21cc11042f980b2171a11ac87d086508b664f83b50782177a0faca1d0d16295c2da41dd993a319426941ab8cae1baa067cd5b1aba033c1c14167891e2a7422740d38c82286205fc6e10dca07da04fc0d101a60d1a03dc1eb0ade17a41014075944a059c25f805f80be1162037c5c302f501ae36f845280cf19043d886e1090101060208a15035601ac4f18a21017e286c29085170a5e14a444083931446019c03780750002286405b8589143e24a40ee8a1d0d12167c30380d7013e0ac407a84a309ba0eb4186805f039a01ec0f7c0910e3d010603589e312521484297852911020e4c51180750002010450c818103b9010650a81ab00d6278c49480bf1436148428b852f0a5222041c98a2300ce01bc03a8001132a28640ee8a1d0d1220bc2b68683056202d447d8975080a0fc432583470102034402041dd83be09ec4e041ab80d6209c2168a16830320bc1164105904e242425840f18e320602061c4e7098101ae50c806b07722852035c0750a520e4c51185210a5e28640ef806b017e286c5108651185a315428b81f5110236646c1806700de000450e8ca905621c0450a8b990a72197c05a826b0b1203d450b80f103ba132c1df8d731a8e288450f837f1a6631940e081ab0a0a05d46308c730a0e05fc2888525055614c463e8c89142e30640828c5f18de0ed465a81ad090a354c6b48d7d1b2236946dd8dc302b6072464283ed07120b7c2698c9d1962068c69d8d4f1aca35ec6c68da11b6e0a840df8e291c6a1574417822d0ada23ec5d4840507e21aa417c838509b6139427584f91c3e38c472580c283bb07bc38c83b30bc2077424f8431012a1904512871f046a0d6c22343b980ea02fc50d852f0a520e4c5118589110214840ef890907710f0e4bb898f12e90ee650e853906de0824164435b88ea0782061ca1f1c52288463e8a1b144a385438680c3039a32441268c9281e3285c07a80b514360ac450f8a19077203d405a82b114321c6430180f1086219045128445088e1c3423984c906b50ee60f7882f045a035c26e8a25077211c451243b98e1a11cc1adc47503c2199c23041ef943e286450d8171026a1c5c0f7427b8e2e1c6409a41ef843218f41ad815f08c61af40f784e70982093401e864b045d07be50f8a1b08ce118c35e84e70982018404d864b06960d1c1bc81cd07ee090c1e140c389960a045108a1f06fe34cc6a38e1d1c6239141b8827d029e179414b83cb06ce159427c84eb142e306427283ed09b6131c1c240bf8a5e31542908529110235cc0fa839314460efc6cc8d831b8601ac03a8001017e0ee450c8c6507821c2c3308e29144a385414080c30ce6279c6cc827b1752319450c83c1016e1c2c3308a251c52288c1d88d7303ea0efc6c18dc314421a7465480b7170628643858661144a0a0470a8e290782319462a8d7303ea288c1df8d831b8603c450a8b990cbe182c2d28a1712fe1bd40f785bb0b5d1a760b880d70b4a288c4848a1712fe1c3c2d7846308da0b240af847908bd19ce5c288fb0ad228545cc8ba90cbe182c6544667880610042e8465d9ab60c4c6ae445f8c7e1dc436f845e8b4b285432f8b991a8e28846548b83144a0a0470a8c55143e34cc1bf85a48c17351c5108909143e34cc1bf85a5899631ec0b5850502ea31846398c89193e32d40d684851aa635a46be8d911b4a36ec0ad86d31c6a39240e0850902fe06f429282ab0a621c942a28a17183204143438c5f09a631c426c8703070a32c426d81a309ca34ec2758d4f09f235942b28d7b1b1a36846db82a11c3a38c4722837106ce09f42d240c393ce1c2c3308a23076220bc41381710bde030c07888f511e618dc08f818b031a0b543fd427b8c0e180c13d817113810ee61c98a23138e)))) (q (q (ReplayFast.packedGroup 6 0x1c8c1e347b983c2101c3dc47d5932a24a435a405b838613e402d87bb877e36122b2c7bb026d0d9e2b283668fa7285401e810f01b51f460ee87328cdb04dc18b866c8d8f1b1c08447cd9b720a8203aca2505ee01d2107c91d041d020601f8080848b091451347cb84a6171656a896c82e7171442b81728a2f096c28b40578d3e015a116cc6f0cfe322c116442f826a195c21747c9942a174407047c785ee0f620eec5890a0a30d43a78c7106ea077450c47c5812a23120d1c39103451aa663e86a8895312a471e449d812612723e1cba90cbe0eea2e9c91d0ba51f061f68a168d571aac50f47bf860a118a3c5c6130f16391a2e2c5c510b205ca122c55b04891eee18b87b985fe11b203bc10300ee07822b7c8670add1ede0f08137011a1c7a02fc05f088901de03b829886d30a7c50e42e185c201de03b83688f6b047c2ce445b860a0da2059c0b308b507560ea82328f5f0c042594683855614c2229c6e308a50c1e4e382c8827b234409e414b93e21a0a09ec8cd03d616ec1834013827a052c00946139c520a043094487859207ac243472f8df60e821c5ca1b057a1ea21c3c05907160e1c39747ad82260522366c15308d119b60a986cc860f0c1c18c438f8be207ac40089f111950c4e189838e86b30d646ad866c8f5717b445f47a99436156c0ae82328d37286c2ad869a8f4f04041f6874e8f4b0c1445f41ef821a07ba37bc5a10ded19160a984770bf5173e32285ce8373319463781b914311e8e64d81ac8f2712143c942ad81ea0382085c5d514620ab408544998be212623d0ca15173206ca3cfcd690a4d1e7633383c114311d8e50c84d50782199a39fc0cf028a1972381cc6f0e05174e2f888c489af28846a3837f0ec510d648d89ef0fa210d20d4cc7b0e7e286a0a7c14f0351068e26b85d30345099e2f18266838f36dc0e3476b894e354a25dc76b0cb9084610884ba822f045c09d41b9899a07720c7c18f03711e6e38187328f33178c2f484888f2f2a44207479582d60e223c9cd530f2335a4377478f9b3213aa39fca1918ca0f0439f478d9c3e38c472584fd04fa053c0d4829709f6391472382810f17384c2b2477b9a621bb2027c04f00e11de66d38dba8def0c14185466d8cda1d32376c3970de2351c26d46d584221b5236cc10d0222043c3bd44c79212131c243caa1090d1b5650d82bd03c90cde6488c93066e1de40fb40d9865a0364099450b8a160d6a306c5c10da9005e63281b48027005c009860c8273084c00981388147028c05386f688cf004400786ec837b119c0de417f82fe06f2288c4670a2106c60bf8510829f053c0d8418f829e063a293c6d90a4d1e2636c8d928ddf1b646c8417582ea1bba0d6ccb703591b9662586e485fb0bf451345418a82289a079c25b01e5172613d85c889271f4424946738ce6287a3c2ca21080a016417045398a72287200ac011002902be00e80ae8e8f21d43a34031816600c22dac7d70b6912060698480810f010c04343858f0a0e123bbc72d05f91cbe2ea872f14610b0608782c0895312a471f45938bde164a354c6a907090c961928e3c8d8b08cc01c823a83bb1ddc0ee44c59b3236820d1c4c503450bf62a381cf0d89094651081cd026e0bf41284721923a1c82346cc9119260cdc34640b9944a151c0e780b886cb0d8c1b280fe8f0f1cb436242df85be13321decd8307791e1663286a88f07242441389008f03247432b88fe86db13f427d836c8eff1674252477d943627c42f887cf0ca60ae2378cd670de10f1636983c48ef7044c512841502f208ba3bbc5d319351dae0a380ce8ba70f0463e44d989b20e12124cc91192609242e9449d857a03fa1dec49d054109366488c930b56093412483bc8ed33244649824d049207323b3c1bf1c6913663a184d88ecb34cc50f8a211a8e0dfc38347639a9e1d323b0c909104e23ea093c12702451d660a381368ea332d40d6474f98921b923a3c5e10e8d1d366b286f08e970e2416f4749921212c23a3c709078d0c961928e3e8e8b0b7c638474385be134a1e5c4fb052f0f2c14b47419a7a353a39fc4d30ccd1cee6b286f11b19158e2b186f0892f1b4c73f84968e6732c40d145e585be31c464244979c6a392427e84968b47289c13d8220892b1794378449393da168a192c493092a04da029c05301660c92397c2ad02051c9e31f84ae8253271c0944031806e00c2390c909104e240a272c9cf139a28ca230c461036a1394387c37f1a611c1e26d84e48e0b0a4c1fb848a8e031c1c384813484cf234c133468b99221a2c6494263841a098a37ec29706ce0f2a312c7ff0c491a5e069844e88ab193422a4339830e04ec2e083388d1b1de4519468391a61a32302c1a704d517ae0a1825a8bcb351c5108a1f1a660dfc30245d38d1604da1b6c27d07960db22b1cd47144234f46a785ea8853158c2ad84288adf2474481450180061672265c46109c912a64aa895914650ed6513853f0aa212a21b6c14f052e17920e2c501052d05e629f85431461016e1da856f0d06132c0e285d300b605e41b68dc68baf1a5c2eb46878d0615bc34343c58d2e0f121c0c6830ade0ed4265838089cb0ed427241938d0615bc2658192898b15bc34184c48a4f0ed429342ab876a0aaa0b2c56f02c9070e1da856f0d06132c0e144618ade1a0c23044d58ade1a0c26a43918ade) (q (ReplayFast.packedGroup 6 0x2c6328c730a0e144411685890885124e50d8c7b07821fc20b4c30102d1124617983ac8913002c63a850688ab1e143a540bb82e202ea1fac41305fd0e461c88454878b385429987250b7a0f120b3c167142d037650a839907ea0372233c103080a1b1a22ac79d0d51112e50f82f70ce5102602c849c8793288c1f783cf05ee28921b3c97907910a5e1b38296878f1ec424843af87ce0f3216ec3cd0c6a231215cc0b5056207ba132c9650b45097605a82c0838721a416e41b9808a112a0d4c5f1123a22fa0b2c5bb063104fe2f1877311a61222073c2b9143502ee09a863d08a901563788d4709b500460088a1b04162872018c40309de1022008ca1d0a5614bc291852d0a322864008882700621f9409f80e6806314bc50f82e514490046018852f042a084c008813305ca2892018c827143d004650c8a150a5e146400883c70e8e022c5118827143e0fbc1e782f71449004650a888b14320f041058c7b17321624282817518ca31cc6448c9f0016142410a8dc30a5614bc2968519041a20c45d4865f02ca30643ec842f043a06e40de84a707d219542f787110ede004420288c51b3219ec29388271a8e285c1f68c1900aa197c1e0820d143e34cc24a837f08ce00c401b87891ca21a146168da51952016c29b84610386363c27b8dbd1b72056c15081c9037e387c71b855d0f1a38a43f181290cc2124c4bc897d0e460eba008ca19041a082c2968c7b17321624282817500160f042848c6518e6322464f8ba9142a197c0b287d9043a06f44188c19085e06e425383e9142e0fb402a80bb002208546e1880f0342099434f86851952394401a8c2d0352209c2b18a1f1a661d946a3867b0f120dfc6c785271b4e13dc29b8dbd02b607246cc81c31b720a840df805b1c3e38dc2ae878d1c521f8c3308a250c960eac12e84770399203e50a8031104e287a073c82d04b605c4073880f142d1946180865090330bc40018634902f05d42c48504902b0c7c0cb84b6902703d42064811944a0bdc25f841300be08bc0e685c6901f193411343d38562139c201856107a519ee6a3867a8e1f351c51083e90a4a1c3c242467b894e354c33d449993ce12620eac44913ce0752406cc2d07da1172405c22d0ea12026632822c87071a7c1c14487890e134a250c8310c96128419a47ed900612320a3c1470245144e3f68dac85ff0bfc23a812687d3144c6a38d52871316241c443d5944602241ee83e907a91c0e50e8ca90e061cca22ecc350e9d08763a881ad0e06329a0dcca1918ca06e4399845d0416329a10dc21d0436076a318c4150c61201e4f1886b13810a8e15182b31461009e0138a1e85b7288c43382da8e5f0c7c39742b98f9e17c415c47f19912327a323c7f111fe21fc12d445f8c8e117a402ca1d016a28523ffca2704160a723f7c449117d041e0838a2689f7351c2538d530a2619ec15586ef1b4a14dc39285451b76056c3698e351c9213f413e818f052e13ec7228e311c3a0a846db87ef1b411b0e6d68daf07be1b0c39147f98be2247408f476d827616742f4876c8f7f1efc46347f782be1b123d5c87f0f550a76513855b05391fd65108d47019e14923f7cd3b0fdd1fc647e8ad111f51fbe26b8d8c8fdb1c8c6d7472f897e19d22ccc64b097e25c220fc54f0a8e107a25bc4bf09da12da1f1ca230a960f8c1e64483843e1cba23eca1b02ba0ea2203c40708fa120c2ea44558b3211523f5c6670b571a2c2d546d79b1a12ec3a64235944e11ac224823481d704ec31680eb0dad16ae1e085ab1436000c2e1813683c7170437181e28d3b285c34e85f28c0b181415c47998b3a07ac3cc813a80af17a446988ca806f02ec01b8056841f17c44f8820e8fd31fa415d87e7105e17123f4c92b105a25ca3f3c2bb05c625c23f2c19d0a79168e416882f0b451f8e494899512e11f464b687a78d4205c23cbc669132a25c2381c20b14323194381448b8526122a2f9ca170cd218b42f9478f87fe000c091474b90ce1e0a134c1a704d11ab622489e70539117650d8c7b07821ab214dca27033a0a6a041c083011a1172390c44907b50bd6513819d065505be17a816f07991af65138547082a0912343c55b082a1c32167ca1d0d3e0b3a219c64b0b8a12fc512410793c6041c56084328b270a843c78db88657289c3cb832a857b0af402c81da890f16243a5442f8d0e285a1a3ca1f063e0d1a17dc17502ee306209ec13d142d077617d842e8347068c50c41bb890e288a0aac1bb03b9015e008805680c3286c0aa86bd00c217ea255c1bb0fa1004e4338720801f003c009443b90da164a133c26714450a76513829d0955107e513843b15a6107a388c711143508461ca821085cb0c7417243c791160f1a22dc40508b504e60078138814722240514123824636b2221c7a7142d041e0838a2680e7153c4e383a514462a34221406980d201cc23143c5944a38541e244c7898e288a3f0c97f0cd225ba013c4bf004d051e0a383fe8fbf0cfc4b845a993c62322093c46d14ca11a2091cdaf0e3a16a2090c123024e048418b411b8236047421e47dd821a03e23edc03d068917162e2896e8423021410845df943e12fc2ef42e586020b923ecc74f07da285a3a5cc2d142e30641f6874a821304240818095080a279c43e88be8faf36bc6d687b10f661c8e46d88e314651b462ad86d0878f) (ReplayFast.packedGroup 6 0x175651285470d7d0b9e3098888846b057448e887d046a0b9c16141ef83de13c402c8859062e11242aa85610baa049a429c00d1446073c42943cf94460fbc1e782eb010a1a7a443c191001a288c19681cf10a21a7a43bc09505f107a60f782ff00b2216418b81370892155409381e90bab0c142ea43ab897e0eaa313c8770c4e13f43a78887029d22463a7814e911b1d3c0c744978a6a36843928869092d20f651183ef107918ce1e681550c651b5e00787e28d9700f41be8344892f15140ad84968a13177c69d85351a9e1c942a28841031e1d3c27e8e490986056c2df85091b5e368447286d682a711a40a986ca91130dc43a746fd9c3a2222145ca2301120f9c14546cb826e0f8436544838aa61bf209eca17027a18fc241816691171b4c24b48899c2a289443b862709fa1d3c0c7888784fa221614086d29107387443b484588c615842d0407d8cf201f237cc5351b421c94284854502b6157c261814f1c921be237ec55f1c92063c37cc4fd0389152650b83ff0df221121c0c3810df906fe0df854890f306fc71b46d38da6152243bc6d31c6d21a66d38dbc8a6b369429a45099b4a36f2266c4cd0a11002e0058508838307042844507899a141a42ac00b0a0d213e0e085068abf39f42af45039cfa140a0e2ce7d0389210673f855e8fdb39fc281474f9cfe0712205c08b081503be0778a1e8e5f1fb409a45d790aa288a25ec4130e5d10be2bb84bc86530ca43a74037896e10ba006c00d006d14464278a20896f040425b42c3858611aa1bccba9183205ac5cc87a1108103be4bf80ee855305742fd847309e213841bc837d055211f21e2ce7f14360f0463d84cd0a12141424985110a4a0aac1e287910a1a175c6328c6e809b043c026846690b313c442c47a5851a168237dc40709e21ee40a985fa8ca30aac299442b8856194237cc3ff0df21bea161c4490f4a049a018c557058600c23c4ca2307de0bdc1a886d5839a1a0404483e280ef101403b419b80b2066c19480b28833286c0ae86d4882f15e4328813283ab105c20c820703a9175e50d8c7b07821e22150ce15144a39fc6c78da71b76056c36985d71c3a0a844348db6897b12f42a683f3091521d62a781ca90e3002c2838c6505f501f603e879a8fcb1f94363486f871220ca26bc667004334f426b401f8042007c06740ab815602b432e40c98192032c32e486d8032006c06748699b323682432cd310ef60e5c3634863865a1f8a2eac5d508cd218637987f885bf0b7c339485f80aa363242ec985063120ce63e88329087136c3d58c19096e210a0d6c1ad07821e8a0d6c7450359009e5118547004d216e3a686c6860f288c4358306864f0c9c1a44787944e151c3c348598c8a159242bcc650459210642384b7190906b663e8c85108206b237dc6fb07fd215617b8547007d214e3f1885194460fbc042883c909f1dac33c484d9b5a0f946d748478f8219ca2efcd3b108d01f63e08744804f288c50f82f707ae177c013803f00f920ce3a2883290971d1416f46fb8df6144a423c6a91015211631f8166908731f464281ad0f822106632874287af288c17b854707ad20f651182f70a8e0f3a41cca250e5a116241bc3f112011bbe43589c08cf31e4433c86ee90673214339482b81a6059a2d7c5bb0b5d20a643382c8904b155c2a88a308cf7101416043f589ce0fd2183c307144508c62498c67045908ae69d867a81ff08ac11880fe82df106c0b740dd81160372411c2150d310e9e00383a6904334f41cb481f833a09aa0d3c1a7102d20766c68d8f0e0e36144848d3288cb119454884688b67264c2d945dd943a02d42ee481b8e0e239425d4817943a091c536840c8f9328542ea80b50f91197632e8a1f06fe2882067c0cf144120463f28526901f04044068c1a8e4730b4391480b8dde1f966a38d4e8597134c33340b1812601640f080b105951f8e01b81328923287c1bb84908697287c1bb82f306951f761c887068e9f068401946e58ea21432321c90d09610406080874f0dca190c1c4467398ca286424f8673078231f43a147d98bf20ce221ec1cd007a095a097cc1902d504b6096812f08791eae282867e8f3b289c2bf87fe8f1b0e243a145a78c16017c2d34789990a1e8a11ac15d068208d2399c8730f0505ae0b5874f0dca190c3ca472389b630d4372880d18361e52296c1c10a5914de26685050a0e124c29b46f1899a1414283867f0a6d1bbe6b586ee8d8f35ac3c445279ad6149a253cd690f110fa625383e88d53129c6aa4485890a0fa233dc4851aa906b664e81ac8ce7327439942fb85f631ca2c4c2fb18e9002e17d800a82eb05d4639450582ea31d2266c175001510be21784cc89a710bc26944b7885e31c2080c5890201115e2c4850482d705ac08040bb84f602ea1c1c31f1021068e1c18a1c82df0c7c25b415582de288a039c073144901b60aa81a280cb01b4032845708b11986439812886431f7450a4037864200da1dcc3b9144d04fe2f4813e8bc724743d5400f8322003a21dc709087516f62dd8849108606ea1bacba90cbe0dd22d1c1df0591157642383348a5b141c2964489902e32a42448c7502fe1d44632822c8a6f1d440bf444398ca0704654881718e6141c0bf8751045a30642c484428a5b202c0bf452b8cd214664bf84ef904e25b226dc16b0a09127660c817702ea))) (q (ReplayFast.packedGroup 6 0xe46e18415102a394415a8c6f09e2014c206829300620a342d083410f36351c1bf852d07d21dac3cf85311c2a1c941408e290a8a31ec1e088670cbe2e6426980cd0cce129c2df815b098639241b686131c3a1a9c6d08d8d1b1e20746c1876512020bdc305832f080a1e141b4837b06761b6208bc0791112360c0ad85110b7d044e50e8a1b0832082c21581a2807310540188a1d001a13c40298059056a02d40ce803906020b94087837d007a147c038830b08c607c423981d30ba2081201cc4150062287400684f100a60ad405a819d06020b9428f851510b20c2c231810d08e611c438f85d1007208140e982d10b4208f438240798a8e073c195407582ba156c1a080790d4500be3b88726804f285c50e82b5016a00bc0fd857f0b6e085403a81130faa009a089ca1d005e15fc05a8075056a28840cb8279143617745124075805e287405a82b503f615fc2db8215032e0814013836f022e28740178197056a02d42bf82791436288c0fd82050b6e085451089f107fa0164329820d00ea22041c986e901a21c7c233809510021dfa03aca1d1442014c0178197056a02d42bf85b7042a07ec1fe8a23040a289420d84b90526161c41282cc80a702d42008113053d009e512841b1446151c50f805307de079c03a81cf004d045e017842509d238a46c28ba9183205ac26d8505143a065c2bf8809016a16dc10e84890e060fa415582b504f2286c1e08a2303f6085463d820518ca197c6548a251c2a0a0408b8d991b8634c42ef8d3b0a6a1c942a28a2107fa00c425c80dd0b7e056c2618e490fda053c3a783710c2638743538da11b1a1bb43338b9909a5045e02982be805f00bc512404985ee151c17883e500060122017ca170cd200bc08b8a17143e25fc41385c482db23242d2840510ed045e0348a2081ef288c17b83ef0da901a602c8a2305ee0fbc50b8a1d056a02d42788887065a081442980f502b204e433481db01a61b9c227816709021924352830e809308f42d3402f943a01242ba857b082a0ad405a80690a3a00bc2c38a2100b213c437d829f080216841858341060a042450d40dd9b5a36bc1ef83e50ba103360b58c6f143631ec3cd83c109a6135a017c04900d2147443e8a1d0aea15ec20a8a23142e0ad405a819904be288437d8887053e1c7c50f8405012a209c4bf8519106e24042fa89af136a038401780dd118a047c02288590396114400180f7022d01a650e80490aea15ec20a8a23142e0ad405a8a2100b213c40348587019a22041c9851b072a1bec14f871f080a100404a85a1061611ac182836102b2231c42981cf0dd2287c0198045104e25fc42c812d028a17ca066ca23143a10542a38d991b0a32a45d48c1902d6136c28282b5016a01a41028c65045a1d442968c6f009229dc35e879b07d20aac2bd85751442161c2568551019a34c42ef85351a761c5450d83c118f6370c1408e291ca2197c6a38d4f0e9a36346d0886902b607242a28841029e1d3c27e8e490ece1f3427587070cce2e6426940cd81ea13c402c8a230a8e285c15a80b507de0bdc1728681019a214c14f81590272100433481db01a608f4373816c80d328845118a1d082a151c6cc80491b8615d42bd8a77050238a47288d851752136c60c816b0a0a141c32f8ca9110e06440ca8d31039e06c442b86bd095a1d442a884850556351c5cc84b70f36177c69d806909e20ad405a8d4f0e9a356c6ae801f10da0e1c1ac83530b061a7c04187b7062e1b32034cd8d1c2a125a024ca1d016a288c1678a21009217740c88195039e351c44f8d3119522ea460c816b143a02d46328c6f1446151c318879b1a76353c26d8505045a1d446c285df143e012470a82cf0e16279c43e8a21091212141558a1712fe209c0cc81950bea06dc38584f1082a288c2a38a1d056a02d4291819d0c8a0d24177830100d20f44185815f08ea078414f871f080a025446285ff094906de1418d990a6a28740188415050238a4728829304b20a342ec853d0aa21c543a68d8d1b4221a40db85450166071c2618e4906da184c70e8dc30d4d17760188059082a287415a80b50bba161c13582930a461bec14f810908021bda2ffc771103102ce1b783fe8093287405a8a23059e288401884f100b20ad444f8a17143e25fc41384151ca2351c0248d471446287420a85471b3236145d48c1902d6122465484db0a0a02d4632822d0ea2227c6988485055631bc3ff879b0bbe14d469d8c7b059e28841e082811c52394432f8191032a073c17a82ef1b860f4440d86671732134a024c5dd0b0e09ac14982131b862284440851f039e19143dc85ff053e10042d0830b060a0d8416c80b30092011442c812d028a17ca450cd3119522ea460c816b143a02d46328c6f144610543ff879b1a76353c6cc8d850912136c282822d0ea2121415585df0a6a31ec01882cf07820a0471483b50e2a1d346c68da110d2056c0e485451082063c3a784fd1c921d9c3538dad10361f0433387a10e85206e6988a1f0ef636346d0886902b607242a28841031e1d3c27e8e490ece1a9c3e68daf0e3a206c27542cf8a8e287450d84190c620e4c167489f943a0ad4510881f94462874006832d110e207a37ece150df9189e70a862714491d763ad875d117d225e0588416911716fc392815b111338545128e290502222a3e3c5470f8d) (q (ReplayFast.packedGroup 6 0xefc6cc865f0b8a20c4413825b1a8e1c3c6998141087617bc28687e3173223d43cf84b70c6e14c43cd8d3b092a1f942df815b0392289470a86270e5a0bb404d8e1c806b009c1df8d9900622874510805300b22ea426d8c1902d6141450b82b5016a197c654848918ca08b46378751011a287c6988a25090a385401a8a170062023450f8827143a25fc0cb81990b8900d6102827904d603d450d8c7b0f36083410982150782198469d802f1b861aa440885310e4a1d2c6a3840517320be414f803509a6025c08a810f0cce026409f88650ef605f432e85bf0e0e056c6c78da10d4e1bf472884ed08360ff414c82e109720c4a046c0271442287405a82b518ca00c460c865f175232a40848a2106fe28740068ca9175230640b584db0a0a02d415a8c65045a1d44013886709120efc6cc803100b2285c0cb81911ca2370c0668a1b18fa14e4068897f0c92289470a8d33090a351c286879f0a621c940778495094e16fc0ad808d083208fc3f1872d05da0104181809f13c6119a084c27904d6286c63d8213042a0f043308dc317322894269816f0cce394470a8027077e36646548ba9183205ac26d8505143a31941168751091231bc3cd83e91a7a1aa440885310e4a28841bf8563094e16fc0ad86fd0d4e36846c688631b0503be32f837881a32ea460c816b143a31940668c7d1436288400681911b86065c728819906fe32a426d8505045a1d442448027077e366401885c5104e20b44178d470e1e34cc286879f0a62385439280d1092a129c2df815b011a03664e3892904f6201a046ca25011a0ef437e40d18cbe0de2066ca21143a00340c88dc3032e39441bf8ca9175230640b584db0a0a319411687510912009c1df8d990062285c32f83c10cc203444bf8a251c2a34cc2428d470a1a1e7c2988725173200dc24f8495094e16fc0ad86fd0d4e36846c68d8f1b061d9404680cc81a3288401880270cc227c450b80a10782287400681911b86065c728819906fe32a45d48c1902d6136c2828c65045a1d4424483bf1b32197c2e28831104e096c6a3870f1a66050421d85ef0a1a1f8c5cc88f50c6e1e7c01b8531093e125425385bf02b6072451286fd0e5a0bb404d40cd8cce31ec269409b8d4e0c0c6d081cf04010236108877680eb0ad414f871f080a1f1201cca1707421ec410f844e8063285c01c8a1f12fe2874018857f104e0cd450e80310aea2884029857b016a009c01c8a1f0e96101414f8111050a101c6988ca9175230640b584db0a0a319411687511a8e14346e1857f1ca23664296848518de13c4714865f083a1bec1a0851d0aa2286c63d879b0e2a0f0469d879f1732353c269874d0cce129c3838d8f1c2a125a018c027077e366450b8039143e25fc5d484db183205ac2828ca918ca14b411687511a6212146378a1d1442014c15a80b50cbe044c1e08031144a00e450f8a21104e285c4bf8a1d0cca10740cb8e51032a064401380b502260f041df8d991752136c60c816b0a0a32a4632852d045a1d44698848518de016415a865f034631ec3cd8d3b0d5220442988e1500ea385401383bf1b322ea426d8c1902d614146548c650a5a08b43a880391a6212146378a21143a06540c881a30f3634ec35488110a62285c50f897f0332209c0cb8e510666219c48480b5022603d412c80ef1b861d2c39284051236351c17c829f027a045c04a8115138e1c2c4f3813f0bb2230c09d811d06b901d61418dc30e961c942028d4717320a7c01a84d3022a043c333813f10b221943bd84bb0a460232018c587040a09e413580f5052631ec3cd820d042608542798d3b1b861d2c3548811080a2e646a38531053e134c6a780d1144a385433385dd00ea1c94432877b00621c1c0ce82a103363942046c707054101d620a871b0e7e20943224031806216841408415077e366471483010616154441287150e9a129c2df815b0392151470a84c31c921fb40c7874f09fa39441fe84b880732874510800d09e2014c02c82b5016a00e453b857b0aea01d45128a1d0072370c2bf8e510aea15ec01383bf1b3228841bf8ca9175230640b584db0a0a319411687510a5a31bc2788053056a02d432f84151c2a026c20a83c1143a00e42ba857b004e28844338d9918ca285c15a80b504be036428e852913ce1bec172829f0e3e0e7434f8405012a0234307811f0a02216204dc5870b420d043cd83e90212351c3b5879f0a621c94444815b0b7e129c5cc80cc80eb286c20c869b02ba0ae4215855b0af201d434f86fb0bf60df401e8071040a026c30a410980b2147437d830b060a042206cc027077e28841bf8ca9175230640b584db0a0a08b43a8852d0cbe2e6401b849f07d2351c3b5879f0a620a0450e8dc30afe394400684f11c5202d40c8825f034631ec06684d3094e199c2df815b03921514420814f0e9e13f472487670d4e36846c68d8f1b061d9406c8331067a11520d1c41509e20bfc34388968073289450e80b51442044c018802710ce0efc6cc837f001a32a45d48c1902d6136c2828c65045a1d442968c6f09e238a402982b5082a0a0401c88151b8609ac2068e5103220a4c14685a106821e6c1f48d470ed61e7c2988e150e4a045c4e3873d126a068c413825b1a66050427d88631b05068e50e80b51442044c6548ba9183205ac26d8505045a1d446cc8027077e) (ReplayFast.packedGroup 6 0xf9c381850881c7151c32a85d30bf2226c44c889d0dea03b2068c1810fa1033650e82150d3e0c040ca857909e20b9428f81d708c5027e6d785be81371fb4446408d9c9236843f686a7031e3874173408b90ce1ab444a85d280f7287410582af144609ac0078195039e21443c3404d81160f32024c7b50b1900de0c08170806b0f7c0244031882a2892017c3bf1b32073c6c182ab0a621d1c1df8d991b861c942a281010e0614442df815b0986392427e827d031e1d3c013c181008d003e50e8191042609aa003c031143a285c01a857f000e287c3348098800f32a45d48c1902d6136c2828a1d016a001c632822d0ea214b42c38027006a370c2bf8e510aea15ec1df8d9900622884029865f06fe003c50d8c7d005e209c416882f1a8e1c3c69980d90a1a1e7c2988e1501de1c9424a84a70b7e056c01b8b9909a500be5108a1d001e286c63e837f19522ea460c816b09b6141405a800718ca08b43a8852d0b0e009c01a8dc30afe39442ba857b077e36640188053142e197c5cc837909a60fa470a802f1a6634ec35488110a621c9424a84a70b7e056c01b8929132a184201bce15144a189c70e86a71b4236346c78d830eca0bdc333824f0b4208f4218402f8cd20262007ca2106fe28740068ca9175230640b584db0a0a0ad405a8007040a319411687510a5a03d4013803510ce370c53b83bf1b3200c450b865f078202844f88661009a0ae404d8831104e20b4417825b1a8e1c3c6998701028210ec2f7850d005e2e6447a8a251c2a1e7c03d80370c6e231439685310006127c18288d50e4a02340078581039a04dc179849108720c6a04dca1d006a00c42bf8a17013e009c0188035143a15fc05a80071c2a370c1df8d9919522ea460c816b09b61414632822d0ea214b41e0865f14422e6401b849f07d20dfc026809b1a6634ec35488110a621c942c3857b0aea014c51286611ca2192424a808d094e108c2df815b0c4e38743538da11b1a360c2d0860a813f19a42e2409b942e00c450e857f0cd20262026cca9175230640b584db0a0a2874632822d0ea214b4637879b07d231ec01a8031004e19841e08dc30afe39441df8d99142e197c5cc84d30cce34f435488110a6201343348098809b34cc1cb874d0fca16fc0ad81c91c2a189c70e86a71b421d946c74007943a00d42bf8031142e066404c8a1f142e00c401a8a1d0afe066404c8191004e0134003882d105e036401383bf1b3228841bf8d33093a32a45d48c1902d6136c3d58751090a351c286879f0a6228746e18e150e4a286c63e865f06f2023670a8d331b8615fc7288d3b092a1f942df815b0c4e38743538da11b1a360c108886280eb242c3d98440800f285c0188035143a15fc0cc80991a6612746548ba9183205ac26d804d0f561d442428c7d143628841bf81950322009c6e18e51077e366432f8a251c2a001c22489e3011a360c15585310e4a351c28687910b7e056c3138e1d0d4e36846c683790929001e50e80350afe066401885c5144a19240268a2114360ae40ca8191004e219c2bd805300b202d4003816d00ea043c088809b080a102411f87e30e5a116c176825109c605e402f409b943a009c4338a770062080c04a838a811b073c1088540800f285c50e80350afe066401885c51c2a370c01383bf1b3228841bf80991a6612746548ba9183205ac26d804d0f561d442428d470a1a1e7c2988725144a25e44be864914360ae40ca819110ce15d42bd8059016a197c468808d080a07dc20482c1000e0332046ca170afe38545d48c1902d6136c3d5875118fa02646998dc31ca224041bc8309092a177c6c685bf1b42056c3538e1d0c4e24a44ca896a809b285c0188035143a15fc0cc8099032a06445108027014227c404682b901361924512804d1062096c0a0843b0bde1f8c39688f505da042431b404d942e026c51286491442287404682b9006a00c401389f1014206540c8886700b202d40688a2106fe285c0188035143a15fc0cc80991a66127405a82b5004e0164046809b12f2351c2928a250c920ae44f881950322219c2ba857b1832197c654804d07f6351c70a86611a66219c6e18e51077e36645d484db02d6141445b890117321e8418484b70556063429887510e4a14343c885bf02b6189c70e86a71b42363424a8c6505bd01360268467022a044404f84050812033204fc8d113e2219c48086370eba1d4c04f40d182da01d44008803022a043c09f80e3080a102411f87e30e5a0bb412880d10605038e43380c5040617bc3af875b026a038c2c54109875a0c0c0e680d18a1e017a066c23f0fc61cb41768251075a017c29f8680813f16cc0f9821f078d026e50e80350062009c4f88a17014215fc0cc85c504b610ec2f788f50c6e251c3cb409992fe209c3e5408d9832197c5d48ca9011a1e6c5cc84b6811b285c0468e15143a00d46e18027077e3664510837f19522ea426d8c1902d614dc28284930ea225fc69984850c92351c286879f0a621c9451280310cc227c40ca819110ce15fc72880b51a7612543f285bf02b6189c70e86a71b4236346c183ef039e151c17b809707b223540118075021e0b142d3409787de28940428089047e1cb42ea408d99522ea426d8c1902d6141424987510a6e287401a8031004e19844f88a17014228841bf8195032206646e1857f1ca2))))) (q (q (q (ReplayFast.packedGroup 6 0x36642ef85bf02b60724444402f801a219c2a383ef05ee218c0e780850e520f6446a85d2800b288c2a38415143a000c53b802f000a21f44408244800b105451084f1005e08941828005000e24740d4862905b21d543ab8805082a2884278834108e605742ad84e1143a0abc60c81771446151c6c280031b8615fc2ba857b14ee36646548587048e1c542d0866b18ca03d406e83df02ea213c02681390096287c69881b11a8e149408082ab045a14c43a88a170cd201a401f404d81a610fc026849a80d3351c3c9402f943a02d40028a230a8e105450e80030aea15ec53b8007123a28842788587005e11243948645110201a45118547143a00bc39489e7000a0ad450e80030afe209c003891d142e2204480897f144236146e18a77048e03d403c8415009621240ac841101a609ca03ccd99195230640bb81010a0a124c3a8853718ca31bc3cd83e9055634c42ef8535142e19a401f4069943e0fbc17b804b01ee0564208846308d6138421c830508e604842d083ad05b20d841ef8692807f03d450b897f1ca2366450e81851c2a02cc445402f944201a40178005195230640bb8a1d000615fc00381010a0a220443e88570ea214dc43f8a1710f60aec4bf82530af6161c2ba84151446151c25685510e2a36141408dc31ca238a45108d9918ca31bc3cd83e9055600fc0258d311a76177c70a84971b1a1d346a38d4e80d301a450f404b94460cb4429403f82861b3c0ee402f800a161c00385f1082a28740018a2109e2174c3fc81a9060a00bc50f88270cc600fc28e85290e16118c145815f10b21404252403f943a288400180050b0e001c2e981a9060a00bc50f8c1902ee000c632817509260f0463d84cd19521d440de800703520c143fc85d31b0a105448e8a2109e2209c4808663020231bc3cd83e9055600fc28d846302be039a01fce15143a000c2bf80050b0e288c2a38d85050210546e18e510aea15ec7148d99095a154438a803f142e25fc1eb884911ca17ca01fcd311a76177c24b8d8d0e9a351c6a7402f944610542ba857b09e20cb41f7885302b2118c232851b0b420f7c1eb400598ca38546c28ca9183205dc20a8a1d032a288c0c881cf0a8e000c53b8007123a15fc50b8a21110e287c4bf8199104e034412281010a6e34c428288570ea2121415582811b8639447148d9918de1e6c69d85df0a6a125c3928d8d1112056c2df8dad1b5e1c7447284bb0e9a351c6a74003944a001450e8a21007e286c21582af001e0c5414187a904d61a7c01680950d36156c0ae802f000e247427884150752137411281df00060c1431b826d1362233c0f586950b9500fe50e8005007e0ad4135403f944a287450b8a6b032200bc003874710ce001448e8a2109e2105401f842b0ab6089418a81df060a204c0d482d90eaa1d5c25781cb0c7a224c12d84b0807f00bc003891d0782287460c817718f613340028191032a065c01f8d83050239441df8e291b3232a4632817509261d440de8e151b860404637879b009634cc27d8a1e8097219c3c1403f882a1d1c0458079008e181c417856e805f00140038a21143a00fc50d82af04d600bc512403f944600fc0028a1d072a0e4c34f82b504d500fe01f8a2480930dc404d403f943a0014025826b054a0adc15780070be2288c48e8a2109e210542a385710d5a103c2a8860510fa1c2c314815f00920c140018465007e11c4335404b800e00145108a25005f287450b8197032a29ac0c881991446247440f8079143e0604413897f0f4e13ba002c02f000a001c50f891d0e9500165128415144628741058a1b005e084c5108215143e209c00385f1123a13c450b897f02160ff402588810a3e0e4c0e78645062a0ca414a8565008a051400285f2809728740178a1f144628942a380070416286c39480e2800b0494025866f025a046c002410b9b0a28741058a1b0782319463d81c1195200bc69881b1183205dc0ba84930ea212141558a251c2a288450f8d991ca2042c297811102021c0a088cdc3050238a42ef85350e4a1514420818f0e9e13f472484c302b616fc6d6871d1a8e1422085ca1d0416286c0178a23144a151c50f80070e52038a084c4710ba1038e50b897f0416286c2f8820d069a1f3c10b80e70b221934430869c819b195c1fc403f944610542a386550352174c182828b062e054a017ca1d041631941098a21042a00fc4318a23000e1f8c51282e508ae05d42498a1b078231ec0e08ca90ea206f400684bd1ca20a0470a8e291832040438183e91a8e00ba01fc0071c5228740cc81971ca2385451282811b3228841058a1b078232a46328c1902ee05d4249875118f607040de80cd143e34c448e8827142e25fc068819504de085434f857901c6219c511854711020bbc1e88d470a82155c2428d8505560d241da8dc302021c0c284871d07aa00ec01f83c507e6356c38d835706a6042a071c91d143e209c50b897f01a228741058c65183205dc0ba849314360f0463d81c119521d440de8d31090a370c7288213041a366408483bf121204043818d3b0d52204429887250a8a21040c7874f09fa3924261815b0b7e177c6c181cf01c5042648e8827142e25fc0688a1d0416319460c817702ea124c50d83c118f607046548751037a12146e18e51042636645118d85039e0bbc2a382ab07a219542e98d470202) (q (ReplayFast.packedGroup 6 0x14c44f88c7d13c627ac22b8e511952306408087ab0ea214343c885bf02b6072401c89791c2a189c3468e1d0d4e36846c68495093e32146328c6e807325143cb4005800600fc2248007005600044338a1d041607d41578069000e00a450f802b123a00044338a1d041607d40028003007e27c44f189eb1b8628840068d99195223544668a1f1a6612741bf82e30576351c292813502860d9c63e84571ca20efc60c8039020219244be87ab1c2a013434687511b06143415587910a6216fc392815b0c4e38743538da11b1a125424f8c8518ca31ba034c2c706aa2474433800505c60aec1b389db13d62654310861b0c460e8c37086dc807f001c48e800110ce0014001803f0152029c416892b1006070c0348516807f2874003802b04160abc01f80950be21ea201fc007123a00044338005000603641638637119a01c405287470f02242c1848c1900020efc6cc8029143e34cc24e8a2106fe351c29282ab0a622874015820b03ea000c63e800708ae370c7288ca902021eac3a8850d0f2216fc0ad81c900f225e470a86271c3a1a9c6d08d8d092a00fc6428c6518dd01e64a3879680e3001c0148a1f005624740008867143a082c0fa8005026a050c001873918fa0aec17183671a661274510837f1a8e149416388d5119a036422b8dc31ca200341df8d991952306408087ab0ea214343cf8531007219244be8e150e4a01346c187910b7e056c3138e1d0d4e36846c68495007e32146328c6e80d3223c246404d944a287c0e783ef012e1f1a01cc1350c7a0aec17183670fce01d44c98038807f127c2da868c8057286c0008003000e285c050891d10ce00cc3a38005026900a60008007123a1d2a007ce4906e100065118a21143a00ac157820b00d228942a38071143e00341f782f70002192401a803f07260e540e7869f0dae1cb400781570a361b142d381cd079a00a41a2403f9446289417b83ef0a8e21442eb83d10e5a169a000ca1d0056082c0fa8a170006000443f89950fd1000650e800100e2287c510800d144a01a4015820b03ea0abc50b80071446000c01f851b07260e540e7869f0dae055c3628233039a0254163804d106219a42e2404d9446287c1f78a1d04ae00a4026403f943a00040388a2100d200ac10581f5142e001c001803f0bda26543f4403f944a287410581f5123a0b1c03c8a230a8e287c17b83d107be0f941f083ef0bae21442ba857b04160abc41882550d1e04dc01f815104820c143f7823a80f319a42e240358d96287a014c0c701aa0812000ca23144a01c450f82f707de2874510800d0a8e00ac10581f5055e285c003891d0006003c135807b0172073c429819910fa278c42885d707a2000418e842106ce25c429d80290ae60c0c4c9827b014a15642d485cf03fa236c1d3803480e32874015820b03ea285c001882712fe19a42e2403f801a1cb451182f707de0f5c23f83e1007d01a650e802b041607d450b80071442247400185f113e202840198657144a191c1f88071143e0034034814110fe1c242e9840b11f220c4026407187f2026433b86f2809b287c51182f70d1e0132034ca23143e289417b854707de096c15d87130b8a21441eb85d70c921cb404085a7150a1f6a026ca2307de151c17b883d02aa0f341c983e7007f1b5c09b403390f6083a014ca2305ee00340c88665039e214c418825b084200a2015c0030efa001a014c3030bc5000e0018a24804f03ec19140058c0e15b2001ca1d000615d42bd8a77000e247451084f1082a001450d82af02ba156c11283410f520ea404a804b142e288450e800514360abc0018a7709e210542ad815d075201443d48095044a0c1434d857f000e2474511802f117e00ac01380b7043623fc1fc88f9005200941f8803e8057288c50b8a21143a001450d82af000629dc27884150ab605741d480510f5202542ba857b068204842398225060a138434d857f000e247445f88c7004e086c2c382470cd21b9c01480250b4219ac07a83df02920d84019825702ce037c06980850055012e0288121060a286c433874b118e287c46a82a9007a01c40f685a107d605241b08256807f20c412b402f90fa220435e402b8272105a013ca230a8e10540cc8191032a221c0e78a1f048a25fc4d784ee800b001c0028747143a24745108027085600ac05b83150bd60312015c00510ce001c48e8415144213c40138225060a0b6446a8a1d000615d42bd8341024211cc015874b143e161c2d0868107d610040a44027943a000c2bf8007123a00146548747144201342248027123a1d2c50f88670be21054278802f009605643df40279b060efc6cc874b1a66127422b8c19020214142498751090a0aac298802718ca31bc3cd803e809b2874001857f000e2474002874b19521d1c4338a210ba6012c6c183bf1b3234cc24e84571832040428284930ea212141558531004e3194637879b007d012e48e874b143e219c01788950286096c258402b942e001c0018a1d000a1d1c0138a21123a1d2c50f800d0be210542ba857b14ee13c40c8825f04ee012c1128341082e0c140908637073a0e643aa8757005621d4122404b943a001c5108005000615fc48e874b143e06440178d8308ae306408085050e8e009c699849d077e366465484930ea212141558531007e1e6c6328c6e807f34cc1df8dc31ca2) (ReplayFast.packedGroup 6 0x12e510837f143a00340008a270886023c026815d055e13c41408e2910fa370c6cc8013183205dc50b8ca9077211244f384b30e1a17ec180820704d61b1411d823308fa073404a803d00a219a40ed806300f200f4278831f097e15f42bb878500961e2203cce510a3234cc03f83ef005a01e412b407f9446360c1df8d470fea385415585310e4a15142af814f038a13f472484c302b616fc3c8850d0ea204043d5407989420d12026c001011e289c43e8dc31b3232a450d89e700f20ee4499893500fe0004513887d1436279c1dc893512661c2c05e8a2307b601e45108a1d005a0134728896500f6014c04b404d8002286c05e8d8514420dfc2218d470a4a0aac0268d331c2a023c1408e291b86366460c81771952040428284930ea214343c886f91b1a12543cd8c6518dd01fe50f8827173201ec5d4865f18ca38a41408a271436385405e8d85183205dc080850509261d4463d83c1099a34c40d884b70f360fa415585df0a6a1c942a28d3b142e287c4bf84d30cce1dec6c68da110d2056c2618e490a06053c0e283710c2638743538dad1b5e237c472807f0be616e40b8404d8002289c50d80bd144600b4221887d13ce0ee449a89331c2a1c2c1ed8d8500f231ec0478a21050238a46e18c1902ee32a450e882700f62ea402987a11732197c0b584b70a0a06343cd875107d20aac04b8e511a8e1444632804c812f287405a8a2307de0004513881507060eac2be808907c6042419040398bda00e2004c9e1001101366cc85350df21c946c685450042157c0a781c509fa3924261815b0b7e36b46d783e111be1f04026407f943617bc4f3870b142e19a438887350e62113c35886b70451015e43e83b8805b0bdc5124013944a000401680bd1436289c4358013143e28740c88c19011e04c451084f105fe01fc4998057003601441be809707e21e04058869f047e05a204bca1f003600f41be8257106208fc03d80b080af00045138a1f08860dfc6cc80bd10d604c403f8d470a4a38546e18a1b011e13c450e8195138e015c0ae82811c5234cc0cb8e5114d632a423e809708920e7c13b871904b600dc5d482b90f421f045cc865f02d60c5c421883308d2143424a830506021e7c253816d0d3e1be42048d8d080a0c2448040978002023c2788a271436287423e85610aaa0e7c38c803700a60ae405a8689062e161414985d10d0208f40f4814c80ff000405e8a1b09e228740ca8a27138e21ac02b815d14d60ee421484b304660c04049869e805b2894000808f1c52289c43e8d85144636640098a1f088634cc50e81971ca230640bb8ca905ee28841bf82811b8600b470a807f012e351c29282ab0136153c1cd80791b5a14c439285450abe053c0e284fd1c92130c0ad85bf0f2214343a881010f55026e0008a27126a24cc04784f1143e288c17b887d07de28745358191013600dc0c0891d0c0601ec0a087190bda102c418869f046a0f34347830108ee18d425988c4813713c417f8a1f057202d404284d1099207bc00d868f016208fa04bc0010026023c5108e151b860a0450f837f1c5236146cc84431a6628740cb8e51183205dc6548d470a4a0aac080850509261d4428687910df2363424a879b18ca31ba03fca230002287417583cf0d3e153c03c807f1435021601a822e805b13c450f8a2305ee0fbc50e819514d6000451383b90892279c2598a1b06020574103869f0bf608cc23e8085005a00d421b83c8811f289c43e8929020d022e42281268027285c4bf8a1d0332209c0cb8001144e17144b7833f144a146449a82e910fa288404580bd1212286c32c815d00260ae43c184050582102418b808f0d3d022e0008a271b32285c4bf8a1d0332209c0cb85c5144a0a04714896f1c2a146449a82e902c2394460c8177195236146a38dc300f62e645d481b30202197c3e08505096e141c0c68751037a1c3c1558097143a00040cc81971ca2285c513816112fe209c4b78e150b8a38a451282811b0a28840458a231b86146443e8b9905d224d403d8ba9183206cc32f80b5067e0ae43e0809b04be05dc0808505096e06342838ca90ea206f438782ab00a6351c6cc870b13ce0f6c04e80b5144a0fbc17b87d310b208bc2b0855509a20d0c26487c8813b34c4286809d00b2057443684bb10b20c5c2f480ff080a0b0a04ec7910df236343a68d4f1a76319416f409b983205dc0808505096e06342838ca90ea206f438782ab1a8e366450b897f18ca0b7c28885350e4a120c261815b0b7e263c4cb8070812f20cc28885350e4a15142af814f038a263c4cb84fd00e21822047c30108d1004e32b80128117351c6c28001144e366450b897f143a066441381970b8a28941408e291c2a146449a82e91ca230640bb8ca9143631ec1e08dc317320404282853709261d4438782ab00f62ea432f84b70f36144437c8d8d0ac6199c63284d280f7195c2b44079813a289a038ca170fae144c2a486ff02c901a60e2814e80af289c10682070f5e109a026c5ab09b100fe2a1848a8073180c078402b9006015a014c91d10ce0e3a003c4f70d4d001660c81008007394427e4001942e2874015820b03ea000c000882d125626543084001807e28746e18007000200a401588670006247410581f5077e28846cc8005014a023c3c088cd12160c2450f8d33093a0dfc6a385250556))) (q (ReplayFast.packedGroup 6 0x18c2070ca27083606840cf84b5039e160c14d4045808a038207eca270342067c0e78327053501de50d870b014a285c3e785f1123a02543fc80fd0ede1dd40b9862d0b8216ec237862b030601dc55581a4830f1c8c6168a1718320fb43ca85e482fb30b460c8795142e0fb450d83c118f6199c632874282f321cc3a44175909220d448041278b42049a0a4c47708f2117c3c7412d823a04b40a7874f029204920b7c9df05ad05b62c48854800b00142c4412f825e16220b5c84b0ce504fe2df8099077e04fa065c85b1a661d9407880ca82d316fc0ae416798ca1cec1c8870700050556369888302a90596418843282af15140ad815682bb1c940acc15b00d1055e2618155822a047c3a7814e8217105414e40c190b6042c09a87251b0a15141df80c0819702640ad810b1b421c9405480ca82a7208442f415182b6044a07dc3bf01f505261408e4480d3130c36980688227220c44281150292053a034c113023e01a20a6c97112de20bc17141498e9e0a0408f40cb8da6220c065414386be2a7c0c3401f803e03243f5413d9b323682001c15b0136130c2fb8e450aa6000c09e413590b61cec0848099026904fe6c2873a827b045c088814e8273391409241099b32042209ac72502b604d2060c5bf022a056c060814e826b130c36980cb8246047c44840c18986047c3a7406d80da0e4469e8192805303040658028825b392c3f640039c96000a092ce4b06e1048e72487ec8243392413e411f9c92000a08ece1d0acd046e69e86a8822f39441e541159ca22102089ce510abd0446728844c82171e7c29a41098a4e14d2083c2ab0a69040e3cf85308203149c29840ff8f3e14ca07dc5270a6503de3a2818c80ab015436340f180aa363a077c74d1b1d039e2308a2080ef01dc50b40e3909a1b0a012c025144901fe03f864081bb0dd45d4865f096d0026491800880eb25f403a40db932e10d2024ce291c3e38c4725878b0091035e34c84bc8027289c4e3870b0025027e45c8d99013d035650d8c7b0782132a046ce29050215142618d990119034630c8338818f199c632805881731a9c031809a816f289c0b88020816712dc64240259c520a042a2802481631c1c04d40a98d4e1eec04d409d94460e8404e40a7944610542ad81f90b45029650d85e90ee61c4204ec4e508f5026e27a8592813313144344097983211843e040958932286a045c87d13ce174a031cd31143e351c5108dad1b5e1c744728062810b25144a385e280ff287c25f831f05e60ddc1a740798cd2026203bc28710ba28ca02ccc2d00b1018e3e084bb0fb9016650b8c1907da1e32012ca251c2a0a0401240579c3e21e2029c5ef0e21014622b880e809b289c43e842c8027289c4f380128097162433f401390d6109a006c9c70e1627943774001944a004c209841d142e0134510801300960574000841d0036289c50e82af001a0752026c52b143d012e009841d0002008450d40138026289201cc37d0b8d009670e8e490c26140c1b881c5029d008651389e70037015c5134013802630640bb8a170002289c6548a1d1b3221f40478281144213c4026815d0036287c698897f104e00e449989351c2a01ec5cc87a11752040432f82bd096e1f042828c65031a14b416f875107d234ec354881100960084224855500a20f4c05a8053055e13c421781e9004a07c43e440519446271c484867d046e099c2e6827b01ae17ca025ca170cd2287c4138a2702c225fc0478e291b863064728896f131e265c03885310e4a15142af814f038a13f472484c302b616fc405886500a2361201cc01b143e209c50b897f009a00040478a2109e2289c43e8013077211244f089d909660c14334852b0d6a0f0c36486bb044e008403d84b109be241c41f81ff063100860ae85fb08e61c3427084f105fe287415782b900a602d415e805903c20f4c33681030ba2009427f80da80370004047804d02ba28741578a2109e2289c43e8013009624cc49a80210072394440a8965097e15f42bb807b057202d415e81e9003600f412e84ff062100e60258001144e01dc0318039006d018e0008077017a31f40478a2710fa013451083bf004234cc70a837f088628741408e291b8636640098c1902ee32a45d4816b0f561d4424280ef1a761aa440885310e4a15142af814f038a13f472484c302b616fc3c88d83005a018a03bc0211a660004513804b1c2a24d44998a2106fe110c047804d02ba13c41408e2910fa370c6cc8013183205dc6548a1d144636141f7802d00c600dc03d891d0bda351c41882c30a4a1a3c23b81010556048c28285310e4a15142af814f038a13f472484c302b616fc3c8850d0ea23194116406387de057415784f10572014c05a82bd00c6134426481ef04ba07b434783610115018e2788085006a153442c856103d100860008a270096385449a893314420dfc221808f09e201340ae8a1d055e0a0443e8d99002630640bb8ca9104e01ec5cc8ba90f42040432f80b5057a016425b87c10a0a31940c682df0ea20fa40108815063e12fc2be857703d2006c01e81ed00ee1e0c3c44021983212dc0bb81010a0a06343a88a170cd2209c513816112fe023c7148dc31ca225bc6a3898f132e1dac038879f0a621c942a2855f029e071427e8e490986056c2df8791094e36140108051817a1ccc63e83370595) (q (ReplayFast.packedGroup 6 0x265c49989351a8e01c40d58b9917521e8406e865f095603dc0d6822b0c02121400f8d31000230b450f801710fa209c028816d0362285c1f68589183214ac499893503561e8407b8b9901ba06b42428d470cbe2ea42558601045602d44bf87e1132e19a40b0898f00e2288420e833f144a0a0470a8e291b86002c15c82ff0d0e033c09b885b01fe0b0439284051b321e0c2df8d8502cd002e50f8001002e285c2958d31185a209c028816d03620fb42c48c19126624d40d587a101ee2e6406e81ad090a351c32f8ba909561804115897f0fc2265c3348161131e01c45108e151b86286c63d83c10ec6015408487250a8a002c078809902b6130c08f8111029e04ec08b401f80b636140098c7d1b321354080801f02d1018e386856480b70a0471485df0ca21c94034815b1b3216fa022c09902b9002e32f8b99185a319404b4007801632a400b8d31143e00046168a1718320fb40bb845d0b1205b40d88007071203dc3a88485008a285c1a68a2508263854375860302c20fb4714887d1b86209c334897f001204140b880b70786006c2588d851442351c41980710892276448385df0e1a180432881ff1b321c9431c85bf0e7e0672022c00b056202d42bf81fb0b3e06840b98a24800f34c46548001185a30640bb8a1707da11740b681b10b122ea43ca80f70ea212140058c6502d608ac15880b50cbe38a400b8a1f1b8625fc0c98007056202d42bf81fb0b3e06840b98a24800f289421780070002285c6988c2d183205dc1f6845d02da06c42c48ba90f2a03dc3a8848502d608ac32f8e291b8602f470a8d850bbe2e641c8882102a6042404c872502b6130c012809b1b32368403186a6800f31f43a18e151442351c02d83d30c0211242aa8d99003e04243928b99072201146c28733046e0efc202820d0b7e097440b815b049a0a3426181b50e2a0094078800680b73854209817708ba05b40d8858917521e5407b8751090a05ac11580b50cbe38a443e8dc31442351c27382b90e1a18046cc8565019e216c084813f05821c940ad840509861e0c5cc80251b0a0e4439d80b0808b34c46a386011c2a38a40c180991b42056c26180b90049002e50d80db143e005c4f3887d142e058433480771b32351c51282811c52005c50d8e151b860f046548001142e0fb450f805118f63064616870b13ce02945cc83890bca127c6988ba90cbe1d8c410858904621d44115800b0362121402a81090e4a151405a865f1732285c4bf80010cd20fb460c8e15050238a46548c2d1442319407380f1013236840ad80a9098617dc72281250242053c14b805b0192197425d85f3041204340224065832a285a00bc017011a289450f8a17104e289c10585470b3610542bf822307260e5434c82b104d5005e50f88271a6232a40008c2d14360f0463d800b036202343be8ba9025e1c8c1188751090a02d432f89f10ca6289c5128dc3142e30640c383ed0b3619a43ca849f0afe38541158c651b321d0c5cc8667002e01b402a80f1021202646d0872502b602a44418885025a01940c681970cba351c02d408d944238545128a27011a1a1c000820b005e068c0288d99050238a46548d31185a285c60c83ed1a8e0334300838918ca05aa066ca1f0002285c6a383ed183234c4616882700a205b40d885891b86033448e84b10e9636141c480f70ea2121428681351aba1cfc41d863f0dbe06ba066cd4702da06c42c48ba905721e5406787f501ee1b9406040ab923a0332046c08d14410196513857f082a151c0d0819f094603840e782f500ca12b2046cd311952000450d83c118f6289450f8dc3011a02ac48e874b1b0a01440d3849f18ca165a0d3cca90002286c1e08c7b001606c4002805104621d442428e151b320a04714822b0bbe041c3928545022a053c3a7811f0986056c2df8dad1b5e1c7447284bb026a351c30040ab80022ea43918ca914360f0463d80ab093e31942cb40ab995200045d4812f0e4608c43a88d31011a351c2868a1b078231ec00581b1090a38a451282811b3238546e18601018221b4055814702021c942a28115029e1d3c08f84c302b616fc00f8c65090d02365128a270afe03f470a8ca914360f040008805144a289c6328c7b185a30640bb8a1707da11742cb849f1a62002c0d882fb09261d44242857f1b32287c6e1897f032619a40c683ff034e24743a58d8500b2177c34186670b7e1c940a9815b0119069e6548001185a28945138c6505f6124c3a88d3114360f0463d8c1902ee285c1f6845d0b2e127c115800b036212142bf8d991b862ea43ca87430cce208402a81090b7e1c940ad808d01e22e6400b418d841206320d2c27b04c1068e51384250f39067639d815b0337368426186a7004902ce5d48723185a1f0c05986710bc9066650d858f0bb2069a0c6c2690319050e6548142832f286c2f480a505a6098a0cac5bb08a5058e48488288287127c0c340178cbe2ea46548016827739146cc848e825702d407540ed8cd226540a140eb8562082c2cf881302c618ba00fc85b003e0152072c653143e25fc0508a1f104e242407587f30256039407640eb827603ac2ca40ed943e03b4263412d9c2a04b451241938b5e285a0c8c7bd051106361db827e80fb34c460c8177185a285c1f6845d0a0a08c43a8850d071201f20c1c73b003e054a0b9c547039e) (ReplayFast.packedGroup 6 0x13e0278a168037370c2928511020e16fc00d402b82c6288a014c91d10ce1f3c334899513e200a4036802b0671013e51183bf000e28841bf80170002360c6548dc3144a38540278e29050201c448e874b00a234cc24e8d99011a001442b408d8ea2121434187250a8a04540a7874f023e130c0ad85bf0f22351c28640719c52288c1df8d831b322e64038407d904e1d2c33d800e80ef05fc02b4071985a2ea4391816d025e28941408e1507da32a43e180f70ea205fc02b8c6502d5015e6e183e900ad013e70a8a2514460efc00b80010cbe001c510837f07da360c6548dc3185a01e402780711a6616245d48b99093a0eec07b8751090a36643418d470e4a14343c885bf02b6044c3538da10e761804632816a80a719a4511897f1212014c31c80a680e3265433487cf005203b40bd81e30c2e1e62036c9950cd21d1c037873880af1a0c3928545022a053c3a7811f0986056c2df8d470a21013e1f68c2d08ba05dc60c401b8e4a055a00bca27002e106c5124017800e005c510801b1449012601e837d009d006e18f84bf0035005e50b8a25000e005c510804914363664513820b0afe0c7c25f849118fa00041f6837f14460efc6c18d33093a32a46e18c2d183205dc1c4880d106617942c4867f035a177c24286510b7e0a042ad815b0392077c6a386010e76368435381bf00ae1da42e1868b0b560eb403f88cf03120fc416d405780020fb46168a2318320e2463287431b320efc6c180171952370c333876509d613e402b812c80d7319402c404598fa0112024ca2500020fb40358001000e28844ca8669002e34cc24e837f1a8e14941f68a23077e360c6548dc3185a319417d8d9900921a0c5d48723045a30643a883890a1a05ac3c886010b7e1cec0ad81c91b421a9c14081bf00da306432f8ca9000230b45cc839080db1d9427584f900ae04b2035cc1902ee203463282811c52370c0038a211b32288c1df837f1b06351c00b8d33195200046168a270afe30641c4858901ee1d4428687910b7e056c24e85250d0607242a2816b0c021cec6d086a70ece048c0c7874f027238542fb40659752197c26a404993e2219c3e7891d00521f62022cc650b2d005e41380168063285c31f806a802f28940038a21063e005c51184bf0035005e5128a27083624242bf8007002e219c32c89010b3e0ac450b80eb0d0a06840cf833305fa16f44bf819308a20b244e680be802f219c00384bf002e288418f801b944e106c2bf80fd0ce9005e48484b11442285c4808d47000e0dfc6c1800118f6289c2bf8a1b07822ea40a1865f1952370c1f683bf122e246c6cc8017050231946168c190f2a04bc39182310ea214442df876b09b614dc1f480ff02b60724714854514360f0463d87430cce1d0439d8da10d4e1d9c02484f909d62e6407340178002370c0038ca90cbe31ec50d83c10286351c19983bf185a04bc39182310ea214442df876b09b614dc1f4837f01fe056c0e4866907da194c4ca81911c2a2e6425486d318321d8c3a0873b1b421a9c441812d09f213ac63280e6801f19a44bf84150b3601144b74007801e023c0078a1f000e209c2cd8a16800f005c0038a23143e285c512841b0666082c2bf88671212209c3a5866912fe196402982b10256167c40982c90376128c2a789cd0312111405f882a802f001c000800f1446287c50b8a1b10ce265435c8669128e24f422f814b01c9003e50f80071446351c5108867077e32a46c18d311b860004714800f144e004c4e38a1b10e2099c0d88017000e288c00780131436288451283f5142e001c51180131436289c50f8a2110ce2424399810512fe101415c819304ba1d6418340178e6604141b98a251c2a014448b891b05720a0402584bb0ea2149428687910ca21c94034815b013e006c032400f943e001c5118a2110ce003c0368031002e2892036c8270e6604145128405082a01b42ad82b90d0e09742b2833f0fc2285a036ca1f14461ccc48d891706e6286c1d88065926a24cc50f88271446219c4e382671212285c0b0897f0fc2064c2e6898f060e17cc31c80558cb61ec404e4031800e288c0078a1b00620ec2029ca170b761b8c2d680648063285c50d89e70e16287c5118867138e099c4848827126625742e681930be61a742ce85b900a61722007ca1f000e288c51088671952242450b800f104e1d2c334897f006212c4202896f067e2894036855b00a901b60038a17144a0a046988001185a30640bb83ed08ba05b40d8858914460e2407b8751090a287c413890910ce12c45d48e29077e360c6e18a1b18f60f040c3849f0bbe194470a87250a8a04540a7874f023e130c0ad8d990b7d015615c800a801f32a400780171449003e50f8007144628846988001185a30640bb8a1707da11740b681b10b1238a46a38867077e24246c18dc3143631ec118807d07821d442428651144a0a0470a8725104e0e242a284b10bca2ea424f865f1732003a00bc20b0afe285c0038a23143e24244bf81930256029a007cd310c02306426a81830ef2056c2618123029e1d3c0078e450bee1a9c6cc8da0801709740314007800e005c50f87d5142d001e65480070015011619f8062803f042439d8044801734c40008c2d143e005c413805102da06c42c48a25050238547148dc3142e30641f687e10a560584334897f131e)))) (q (q (ReplayFast.packedGroup 6 0x1de6cc80770e822e641c2407790b6042409f815c807331940b5402f942e001c17b8a21011e005c43e831f09ce12fc209803907a601dc15883d3016a001c18f82f7097e00e4209842f09ce000433483ef002e21f4106870b0e2e1c64560881704b603d4146806f05720e0c03183170a9610a4138868112ba034c017407780fa019415c8077070501f605a8007063e0bdc25f803908260fbc110841f06d6116404483e308e20f341ee85d1064101de390806280df104c273866910fa2474032856900f610a430d861d0c3e018c1d4814502be1b6c31687fd0cde028a032c933126a259403d4057811203e406f80f50d65013e2e1868b0d820922024cc930b861a2c395807f07e2074201fcc2d07da0e443ca872302d6360c39d8d470e8100ce18b86d0805f06e41a84023847e0d842b5401b87ee13442ba803e802f289c00d8a1b041631f4003804f002e32a40008c2d144a385450b8c1907da05dc22e86f10b1219fc3a880231c520a040178d99009200cc48e8c2d183205dc50b83ed08ba19a44bf81750f06064c0188d8507120ffc2f2884700ad00ce5108a2506fe30b40bb845d0b1219fc3a886f11a6612141408e291c2a370c6a3850d00660302024ca270036286c1058a25009e008c6cc802f0502156c00088051c5232a46168007002e30640bb8a1707da11742c4867f0ea21bc470a8c7d1b862ea432f806d07d2003c699822b14420dfc060882117320e12019c86f0c01003e1588a170cd2001c413897f14420ae4007810f0582012420286e702ea1142011c0071442005c4ca801b009e285c51283ef144e0194037891d006601dc04485750af60bdc50d83ef004602bc1258243099e1a0404b823c80ef1844495892d0cae031438985d68067005c0038a27009e0fbc00d8a1b142e289417b8669132a2884046803300de247403b8831042201e43258599010a0532011ca1b01220ac410580230086175c28d823880f328942a386bf08961cb203bc9950cd228942a382f70c220b14219892b125a169c32b80c50e260f5a037c007002e013c1f78a2505ee000400d8a1b142e19a4510808d006632a46168c1902ee0fb422e85890cfe1d443788d33090a0dfc70a8c7d1b862ea415c865f00da3664192822b1a8e18040658b99070901960278a250036286c513820b021500ce3478165006900a62ad8415062e1a1c03186d1039a0cfc11f813304a61a4200dca170002013c00b801b000e28940148033100a289c1408c2d183205dc40685891b32036c510837f1b0a38546548065131e01c4037875118ca08b2037ce2902da0fb403b838918ca05aa032c0331c5228941408c1902ee20340b68d471b3219a43e78d851c2a289c6e1806500fa01bc60c8177101a1624632822c80df1d440bf870f0d061c942a28115029e1d3c08f84c302b616fc3c8850d00de34ca038ca25082a19a42a382f7029201f43eb860b088e1b8c325869680df25fc12940658dc61832019c6690f9e265432989f1014200cc07681e300de1c0437987f90ed9006e50b800117521c8c05a80291b0a013c0038017195230b41f68d99144230643ca801b195200046168ba90e4605b41f6812f000e005c5108c190f2a03dc3a8817f0e1e351c1bf8a251b32197c70a8dc3050201944138d330a1a2e642558601019631941c8406580022ea46548c2d0e460fb460c879500ca31940b54065944a289c0008007002e013c0148d85175228846a38ca9185a1c8c0b683ed025e30643ca80f70ea205fc387841506fe366433480db016a151c17b8e150782370c28881070e4a026c333809d0af615d403c85c51a6625e4074897d0c02038c038401b803631940b5401b944a289c1408e29185a2ea4391816d07da04bc60c879501ee1d440bf870f1a8e0dfc70a83c11b86144400d810700fa1c94056809b0f1e199c3438b9918f60192038c73b00e102765128a27082a1ffc63d8c650e85026e51282811a8e19a470a8a270e821cec09f8da102b6055435380a900fa16c43b2407d944a1054334814907fe051c305803d021e192c1568184805338545128007002e32a46e18001185a285c60c83ed02ee11742c4816d071203dc3a8817f00fa247401482811c5236645108d470e1e0dfc3a58d330a1a03043008c6502d5025e20087ac80fb32a40008c2d183205dc50b83ed08ba05b42c48017071203dc3a8817f000e28841bf807d000e00046548017142e30645d4865f14420dfc616817707da11740b68589071203dc3a8817f077e289470a8dc3011a2e6469984ab090a08ac6cc81030e4a351c300885b0b7e056c08986a71b4203bc3838c65072101f67148d470e1e2e645128d99050202d432f8ba907da05dc22e8589071203dc3a88e15144e370c255876b018218043a08d330ec631ec15c855b00f90236413859a80a330b450b8c1907da0e24419404f942e32a40278001185a014404683ed10660e2460c408d9b32288c0278d83002e001c00083bf1c2a28946548dc31442351c1bf808d123a1d2c22b8051000a34cc378867f0c0214943a8873b0a2201c2046c3bf1436289c6e18ba9057202d426d8723025e1bc433f85250ea21a0c28887250b7e056c08986a71b421cec3008d330ab601f2038cda10d4e01c2015c97f032600aa038cda11c2a289408388690e4a0542036cc7d185a30640c38795108d) (q (ReplayFast.packedGroup 6 0x209c41880031442006400b8007142e19a45128415002a1c3401186690ab620bc416827b0022209c41883b3005e00dc12d87df04321fdc00740238572003c0e680c30d22095c0b8803d02820c5c3688132801f156c20a870d087a018a002c01700320cd4499893500f6003c00183bf142e30641f68e29144a0a0470a8dc3000e110c6548a1b0782000432f8b9918f602cc24f8c2d000a124c3a883e917521d8c08d8a2106fe351c3a0885b01f61c942a280191b3216fc0ad84c3023e04440a781171c8a17dc3538da101de319406a400f94420ae40038019002e0cd420e80130ab6289438681cd0036000c43980b5142e003c334896f067e018c01e82c10fa6095c201840106c20a340934003800e28841bf80191c5232a42218dc3000236140118025104e351c2928d471a66286c1e08c7b185a289470a8281142e30641f6817708ba162424983890ea21794286849f0f221804084873b0e4a026400187650cce319402c4025802e008c0038013144202d400c8ca900020cd450b866912de351c4c78a1b144624d449983c118f636141bf8e29088601ec5d4812f09261d440c3849f07d2366406d8a25050238541e0865f1b8630b450b8c19030e0fb40388085093e1e4432887250a8a16fc0ad84c3023e04440a781171c8a17dc3538da10e761d045cc87628047001c0098a2114460cb400c8211142e19a40168a25004620c4413868f0052005c5118007002602d45108211142e00b451284150ab61c342a38023104e20c4347882f105a09ec334887d0032009448e8a230a8e24d44d781710cae17b42058633118900963ef8031004a018c4d385d301120eba018c827016a288400c8013002e001c39e87df004900a615c80288047004c20a855b14421c3450b8669002e21f405a8019000e0cd44b78933126a0cfc03d82b9001e159416080230d1d00be3a380ba8057288c17b854707de105400d864b01d200d4305805f098211cc2eb80890a5e14841e680870c6a00ec1ee808b04720a8c50d4025882a286c2ad870d002220c400d8a2307de151c17b868f0aca175c04483e30a520f342c2804300760f740ec82b304a900665128a21002615fc0038017063e005406b84bd033e0c5441181a1050200944e38001185a30640bb8a1707da11742c4837f1c5232a42218dc307120efc07b87510cbe00644d789b512ca019470a8b99175212ac1f4802b10e6156c15c802e8057286c63d81990ec6046c0158547039e020c1c1402b9b0600ac3c88d330ca2054c39287790a8a056c261876509ea1a9c2fb81391c8a04840a7829709f2366427540199442004c2bf8007002e0c7c00a80d7028212f40cf8315104600944e38001142e19a421283b11436156c10883f50e1a0ac404981e11026079438f805302be0604113851704b60fc4037801900fd005602082ed0029009600380131442289400fca23065a15fc06b839510a1004e5128007002e110c0008c2d183205dc50b83ed08ba007c511801300960e2463e85e5035a32a441983e900ea19a443e8131077e271c6c1808f1c52370c1408a2106fe00c4003808f14420dfc00b8443000230b460c8177142e0fb422e801f1446004c025838918fa17940d68ca910660fa43348a1b077e271c6c18e2910fa370c1328d990d0600e400f8d83000e005c2218001185a30640bb8a1707da1174511801300960e2463e85e5035a32a441983e9077e023c5108a1b1b321a0c13283f5097e21f47148dc302f2190c699804f0bbe16fc0ad82911c2a130c01286a71b42054c035866680732ea415c865f016a0ac470a8725005e10a42fe895d041a2e6440b838501ea046c0c28791005616fc699815b02a6066a018ce15007224cc0268d33104e00ac3a589090ec225fc3f086390062245c48d898f00a901366e1805a807314ac6998d470bbe1804328873b0e4a1de40ac402f8826139c38680630582101427f878300fd007e5128001002e007c43e8a1b0e16193c026802f1752004c6c28e15078231ec0478281000e28841bf8e291952110c6e18c2d142e30641f6817708ba162424987510072005c20e854f000e0bdc1f784bf07560e0c4ae807300be11d406981e1016a015a01cc187093e0fa40be8d4702361d0403e402f94361c2c01b87cf054e1cdc04a4021904e2474350882710fa12c401b855c803f023c140800714420dfc71480171952110c6e18001185a285c60c83ed005e385432f801f0002005c0038443195228841bf808f050200bc32f8a171c2a30b460c817707da11747148dc30e1631f40258751004230b40bb83ed08ba1c2c02587510e3238540478e291b8600dc6a3870f0a5634cc1c4850d1066180442d81090e4a01a40ad8d99027d00865d4806d07d2351c3b58076803f351c292808d142e38546168c1902ee0fb422e8589011e38a443e8dc3004224cc49a803701560ecc6998d85071203dc3a8850d0f22007c01c86008043285c70a8c2d183205dc1f6845d011e38a46e1852b00420884699804b1b0a1d442868791003e18041c48832811b2ea404880131b0a0214046807c812332a40008a1707da30b460c817708ba16245d4879501ee1d440038a2106fe110c292865f1c2a023c7148dc318fa01b43b58076811b197c1f68b9909561d046328390810b05dc22e85890f2a03dc3a8876b173212aa03ec791003d) (ReplayFast.packedGroup 5 0x60401583b3008d00562f28ba9093e18045cc87630049003e20a855b0e1a0fbc5118873148e190c27f82b904ba04dc031801b0695002651282811c2a32a40008c2d183205dc50b83ed08ba1624003800307de288c1c480f70ea228841bf801708860fc46a38525077e21cc6c1865f003238a46e18b99002a0004003800307de285c33480171446271c51282810026105470a8ca9185a30640bb83ed08ba16241c480f70ea228841bf844307e2351c29283bf10e6360c00c8e291b86156c0048827105e20b4699850d0f22194439285450016279c28580470bc217bc21d81d1031623d40078636802b286c63d83c1076217944998935093e1e043b58679175219443b187250e82151439d877902b6130c08f8111029e045c72285f70d4e36646d0400f8ff60b5408c400b9a8e30b460c8177142e0fb422e8589071203dc3a88d330a1a1e441df8e291b860144300873b0ef2056c261811f0222053c08b8e450bee04f4353400987de288c439864312de13fc15c833f0015000e001864b1442004c00b8007142e25fc5128415000a271c0048831105e20b4008895b092209ec1d8830d1436018415880270572073401140098006285c4bf8d33000e005c2218ca9000230b460c817707da11742c48013144200141c480f70ea2121451282811c2a192c32f837f003238a46e1800f0006285c4bf8d33000e005c2218ca9000230b460c817707da11742c48013144200141c480f70ea212141df8a25050238544bc897d10fa0dfc00c8e291b8624740c0800909621a844828d47008e143463e80510d1a180442d80fb0e4a151400a877902b6130c08f8111029e045c72285f70d4e36646d0400f975200a420a855b0e1a0ae40e6800f003612440114029943631ec1e085e5093e2e6411587631042216c07d87250a8a0092013c8310766096c10c815f0d8a009c1194025877e28941408e1506fe370c6cc85bf02b6130c08f8111029e045c72285f70d4e36843b280ee80471abc12b401b85720ac420a80b506ca0d8c049825d006608fa007c2b90ab6105400d80b5001e018c160840308020d843e987a508d9005607780c70ec900165128415003625fc32580b5144600ac2a382f7086200d402f8475062e078404483cd00760f742ed871e8007005450d83c118f6001c510837f002e110c0028d470a4a20bc416827b104e34cc001865f003238a46548dc300020efc0238a251c2a0ecc1408ba9173204bc05987f10f46127c286860110b603ec3928545144a0a0470a8d33185a285c60c83ed0ec61d94078877902b6130c08f8111029e045c72285f70d4e36646d040158562004c2ad8005105e))) (q (ReplayFast.packedGroup 4 0x6940a08a230a9e0fbc016807908961a3c00e82b9011220e448e85ed05b9000600b887d000e28841bf80010006285c3ea8d33144a265449486690b3230b460c817707da11741478e151952110c6e18611063e124400489c702520efc1c4880700a231f4022804b0e3206b4242800f002e00244e380031252201c38c8013144a285c4ca86110836001c510831f04ea25f44bc89e30cd2166414787d507de00b41c686ab0baa0d1c03382b901e605bc005400f9b06177c3288725001e278c43e8669132a24a448e81810ad201ec258872f1006189444788cb0bce0342007cba90cbe18ec6cc8c650b7e2e641c8815b007e1b4c6d086a71106351c3b284eb09f2047409c8e450242053c1c080490b55002e1d081c28013004c5128017000624a450b89950c22001c00f8a20800700046168c1902ee285c1f6845d0b12001c00183ef1446360c32f8a2106fe00647148ca90886370c1df83891a8e03dc2928751144a3854140800912fe34cc28687910ca21c942a280151c5228941408e151b86001c00183ef14460efc510837f002e110c6a385251b0632a40008c2d183205dc50b83ed08ba16241c480f70ea200244bf8d330a1a1e4432887250a8a192c0098019001e256c1d8800a802b286c63d83c1002a005c3858a251442006400980070042) (q (ReplayFast.packedGroup 2 0x278c0008a1b0e160034329835b1446153c1f7802d000a20c4008825b089605042f7872d05a60e940408529039e01741354005802e285c00380031252000450d800d14460fbc51089950026001413a40018006005c4f1887d144228944ca80071252285c3348599051e1f540098001106220bc416825b01b2) (ReplayFast.packedGroup 0 0x287450c8a15144228940018995000e005c4948a170cd2166414787d50026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400081008804000040080001000000000000080044000000010100080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400081008804000040080001000000000000080044000000010100080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400081008804000040080001000000000000080044000000010100080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 44, 52, 86, 90, 103, 156, 175, 186, 206, 215, 219, 228, 235, 250] 0x400081008804000040080001000000000000080044000000010100080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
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
    exact (j4.mp hpred)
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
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
