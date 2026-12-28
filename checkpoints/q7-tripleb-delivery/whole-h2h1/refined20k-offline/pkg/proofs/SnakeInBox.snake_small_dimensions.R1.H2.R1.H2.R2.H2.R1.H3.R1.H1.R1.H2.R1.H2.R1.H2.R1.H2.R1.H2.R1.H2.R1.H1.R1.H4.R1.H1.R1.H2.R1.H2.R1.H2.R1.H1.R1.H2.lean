import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xfa1742a81d) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1f23a472869)) (.fork (leaf 0x15226444809) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ee3646b897)) (.fork (leaf 0xe21bc3384f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023c470881)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b234464889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x2023846c8a1)) (.fork (leaf 0xf21d432855) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xda1ac2684b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ca334628c3)) (.fork (leaf 0xd219431825) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1da3ac5686d)) (.fork (leaf 0x16224447889) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf61dc39853) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xda13425845) (leaf 0xba1340e80d)) (.fork (leaf 0x1da2b44682d) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d61b43582b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1c22844f899) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1be35c678c7)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xd619431843) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1d638c6586b)) (.fork (leaf 0x10f18d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23646b899)) (.fork (leaf 0x1021c43786d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd212423809) (leaf 0x79072)) (.fork (leaf 0x1d22c454889) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d636c658c3)) (.fork (leaf 0xf21a433829) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b627c4d81b) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1e639c718c3)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1be35c4f897)) (.fork (leaf 0x17e2e45b897) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x19e31c61847)) (.fork (leaf 0x1ca1b432825) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x10d1ef)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x107607262))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ba35462855)) (.fork (leaf 0xda1ac3282d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023e47b8e9)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1388c0))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xb2d5e2ba)) (leaf 0x17a2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3783f0600bd1742d04e03c)) (.fork (leaf 0x1021842c851) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1da3ac718cb)) (.fork (leaf 0x19623c45883) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1de1bc3584f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x5602c)) (.fork (leaf 0x1161a7) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d636c668cb)) (.fork (leaf 0xf21a433865) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1722844c889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d6394718c3)) (.fork (leaf 0x1ea1d432835) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1d239434865)) (.fork (leaf 0x1ea2e45a895) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1111c5)) (.fork (leaf 0xda1a432845) (leaf 0xced96242))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e23bc758cf)) (.fork (leaf 0x13625c49883) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x10e1dd)) (.fork (leaf 0x1e61ec39853) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xda19416825)) (.fork (leaf 0x1822c4568a9) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x10e1a1) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ee39c71867)) (.fork (leaf 0x1021f43d86d) (leaf 0x13783e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1da3ac728e3)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 94 [93, 96, 90, 78, 126, 30] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(filled h 21 (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x202304588a1)) (.fork (leaf 0x1c61ac33863) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xf61d439853) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x12620c09803)) (.fork (leaf 0x1d62b45588b) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be33c6384f)) (.fork (leaf 0x2d03a03c0700d219832048) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1d239462865)) (.fork (leaf 0x1021e434839) (leaf 0x114621440))) (.fork (.fork (leaf 0x101153) (leaf 0x17a2ec568ab)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1101c7)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023c4748b1)) (.fork (leaf 0x16e2644b893) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xfa1d439865) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1722d41c835)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x106121) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xda1942682d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c728a9)) (.fork (leaf 0x14622c41803) (leaf 0x12163b272))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xb6d66234)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 52 [51, 50, 56, 60, 36, 116] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 2 (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 1 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17a2ec5683d)) (.fork (leaf 0x10aa13) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x10e1e9)) (.fork (leaf 0x13623445883) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xde1ac3382f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x107145) (leaf 0x7)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b633c668cb)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b22644b889) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ce394718c3)) (.fork (leaf 0xfa1d432835) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xd219c32863)) (.fork (leaf 0x17a2d459835) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ca1d432863) (leaf 0x121892))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1da3945686d)) (.fork (leaf 0x16228448889) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1e61dc39853) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xba14426845) (leaf 0xba1540e815)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1a233c48851)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14227c48821) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ee3a473867)) (.fork (leaf 0x102a03) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x2023045f8b1)) (.fork (leaf 0xe619431823) (leaf 0x11f80e))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x19e27c4888f) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b23544c859)) (.fork (leaf 0xf61dc3a873) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x640a813024043084)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba3346288d)) (.fork (leaf 0x1d21c434865) (leaf 0x12781e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17e2844f897) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1e63ac71863)) (.fork (leaf 0x1021e43b869) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ae33c63847)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023c4778b1)) (.fork (leaf 0x111195) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10960b264))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xea1cc1a833)) (.fork (leaf 0x16e2d459893) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1aa3144a855)) (.fork (leaf 0xe21b43284d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x10ea1b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x2022043e879) (leaf 0x11f637270))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xb4d62234)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 1 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1822fc5b89f)) (.fork (leaf 0xe619c32863) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1de3ac718cb)) (.fork (leaf 0x19a2b44688b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1b235c6a859)) (.fork (leaf 0x1de1bc3382f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x104147) (leaf 0x6704e)) (.fork (leaf 0x1d22a453889) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1d633c658c3)) (.fork (leaf 0xe21a433849) (leaf 0x12689c))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b627c4d893) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e63ac738e3)) (.fork (leaf 0xfe1dc39837) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ea2f45a835) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ce33c648c7)) (.fork (leaf 0xea1a432825) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x16a2644a893) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1181dd)) (.fork (leaf 0x1e61cc31833) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xde19c17827)) (.fork (leaf 0x1822c456831) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d61ec3582b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ee39c6b877)) (.fork (leaf 0x16629451883) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1de39c53867)) (.fork (leaf 0x1021fc3d85f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb0d5a2b2)) (leaf 0x3703e0600b91682a04c038))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(filled h 38 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 0 2 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1c632c61883)) (.fork (leaf 0xe61ac31843) (leaf 0x120810))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1da3ac728cd)) (.fork (leaf 0x11518f) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1e61d439863) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1322240c809)) (.fork (leaf 0x1622b4558a5) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d61b435863) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1161f5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfa1ec3983b) (leaf 0x115623444))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b232463889)) (.fork (leaf 0x1ce1bc34867) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x116a2b)) (.fork (leaf 0xea1cc32835) (leaf 0x133836))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xda19426845)) (.fork (leaf 0x1762dc598a3) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1da1b42682d) (leaf 0x12c828))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023fc778bf)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1d239c64869)) (.fork (leaf 0x18628c41803) (leaf 0x12363f272))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xb8d6a236)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 2 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x2bc3783f0600be1682b01e) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1d239454869)) (.fork (leaf 0x1922a444809) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xe21bc2782f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x102145) (leaf 0x5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12589a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13225c4a889) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1d639c728e3)) (.fork (leaf 0xf21d42a835) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xea1cc2a853)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ca31461845)) (.fork (leaf 0xda19431825) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x14224446889) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xee1cc31853) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xda1342580d) (leaf 0xde13c1780f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1a233c66851)) (.fork (leaf 0xf61bc3584b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1822844f891) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1de3a4738a7)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1822e45b8a9) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(low h 47 [48, 45, 43, 63, 15, 111] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1c61ac32863) (leaf 0xc4581300))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x11318d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021c436851) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x610a212422843084)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d636c6584b)) (.fork (leaf 0x1d21a433849) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e63ac718c3)) (.fork (leaf 0x106a0b) (leaf 0x13583a))) (.fork (.fork (leaf 0xe214426811) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17e2dc53837) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ae31c61847)) (.fork (leaf 0x1ca1d432825) (leaf 0x123816))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x114a27)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1622b41882d)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3746a855)) (.fork (leaf 0xda1ac2682d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023e47a8d9)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x2022043f861) (leaf 0x11e635270))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x11a804)) (leaf 0x17e2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1da3ac6586b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12e82c))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x5b036)) (.fork (leaf 0x1622a453889) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1d63346588b)) (.fork (leaf 0xd219c32829) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1b22e44c889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21dc39837) (leaf 0x110619268))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2023e440879)) (.fork (leaf 0x1ea2f45a895) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1ae324638c3)) (.fork (leaf 0x1ca1b434865) (leaf 0x122814))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1de3ac738cf)) (.fork (leaf 0x16626c49883) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1141dd)) (.fork (leaf 0xe618c29833) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xea1941a825)) (.fork (leaf 0x1622b454831) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ba3646a855)) (.fork (leaf 0xf61ac2582b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x14e29451883) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1021fc3d877) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1de3ac738e3)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x19631c61883)) (.fork (leaf 0xe619c31823) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e23b4758ad)) (.fork (leaf 0x11018f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xea1cc31853) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x18620c21803)) (.fork (leaf 0x1d62ec5588b) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x19e31c4784f)) (.fork (leaf 0xf61bc3686b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3e83f07c0f51e43505a074)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x114e22442))) (.fork (.fork (leaf 0x108153) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x19231c62889)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x124818))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ee3d479873)) (.fork (leaf 0x16e27c4c897) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfa1d439835) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x20230440841)) (.fork (leaf 0x1e62d4598a3) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1b42682d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e23a473869)) (.fork (leaf 0x14624c41803) (leaf 0x12263d272))) (.fork (.fork (leaf 0x109159) (leaf 0xb7d68236)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 122 [121, 124, 126, 106, 90, 58] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(inc h 2 2 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1021842f859) (leaf 0x11d88a))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1111e9)) (.fork (leaf 0x13623c45883) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x4e01c)) (.fork (leaf 0x10d1a7) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1b6334658c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1722644a889) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ce39471863)) (.fork (leaf 0xea1942a835) (leaf 0x10e615428))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xee1cc33863)) (.fork (leaf 0x1ea2d459835) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1ca19431825) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1181ed)) (.fork (leaf 0x1a22c448889) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e61ec39863) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1a233448851)) (.fork (leaf 0x1d61bc3582b) (leaf 0x129822))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1c22844f821) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d239c63867)) (.fork (leaf 0x10817b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1de3ac678cb)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(filled h 13 (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x2023045e8b9)) (.fork (leaf 0xd619c31843) (leaf 0xc658523e))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19e27c4780f) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x10e1d9)) (.fork (leaf 0x1e61dc3a873) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d21a432849) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1021e43a869) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1ee2dc53837) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x2023c4768d1)) (.fork (leaf 0x117195) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be36c6789f)) (.fork (leaf 0xf21d439855) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1762d4598a3) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1da1c43684d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xca12422843) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1f23a4738e5)) (.fork (leaf 0x2022043c861) (leaf 0x139842))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xb5d64234)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 1 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xce19431823) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1de3ac6586b)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1de1bc2782f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xa212423809) (leaf 0x72064)) (.fork (leaf 0x1722a452889) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d21c434867) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1b627c4d88b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1d639c718a3)) (.fork (leaf 0x1ee1dc39837) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ea2d44a835) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ca1a432845) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1de39c6786f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x106605262))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x620bc1682b)) (.fork (leaf 0x1622b448831) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xe21b43584d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1662ac51883) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ce31c53867)) (.fork (leaf 0x1021fc3b86f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb1d5c2b6)) (leaf 0x17e2f45d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 0 4 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ca324628c3)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x12223c46889) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61d439833) (leaf 0x130830))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x19222424809)) (.fork (leaf 0x1da2f4568a5) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf61b43582b) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f23dc798d7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b232462889)) (.fork (leaf 0x1ce19c31847) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x2023846e8d9)) (.fork (leaf 0xea1cc2a835) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xde19c27847)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x10716d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x2023fc70881)) (.fork (leaf 0x1161a5) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1e23a4728a9)) (.fork (leaf 0x15224444809) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xb9d6c236)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 2 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xfa1742681d) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1d239464869)) (.fork (leaf 0x19226444809) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xe21bc3382f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x20238460881)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1d236464889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12581a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf21d432835) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e62dc59893) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ca354628c3)) (.fork (leaf 0xea1b432863) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1a224447889) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xda1341680d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1a233c66891)) (.fork (leaf 0x1d61bc35863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x14227c4c821) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1de3a4738c7)) (.fork (leaf 0xf61cc3583b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1de39c678c7)) (.fork (leaf 0x1722dc5a839) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xd619431823) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1d632c5586b)) (.fork (leaf 0x11218d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f23646b859)) (.fork (leaf 0x1021c437851) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2102202402803004)) (.fork (leaf 0x1d22e454889) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d21e434867) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1b62ec4d893) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1e639c718a3)) (.fork (leaf 0x104177) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x16e2cc4b837) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ca1d432845) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1121ef)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1101b1) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ea3746a895)) (.fork (leaf 0xfa1b43584d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2023e47a8e9)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x2022043f879) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xb355f2bc)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1171bd)) (.fork (leaf 0x1021842c821) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1da3ac658ab)) (.fork (leaf 0x15626c45883) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x5702e)) (.fork (leaf 0x15229c52889) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1b63346588b)) (.fork (leaf 0xd219c32849) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b22844c889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d6394718a3)) (.fork (leaf 0xf21dc39867) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2023c440871)) (.fork (leaf 0x17a2d452895) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1131c5)) (.fork (leaf 0xda1a432825) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16625c49883) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1121dd)) (.fork (leaf 0x1e61ec39833) (leaf 0x131832))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x15a29416825)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba3646a895)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1101a1) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1378be))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ea3cc728e3)) (leaf 0x1f22e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(bitC h 29 1 5 (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(bitC h 45 1 2 (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x18e31461883)) (.fork (leaf 0xe619c31843) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23b4758e5)) (.fork (leaf 0x10d18f) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1e61ec3a873) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x14620c11803)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1de33c6384f)) (.fork (leaf 0x10a169) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ea3545a875)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021e42c839) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x103153) (leaf 0x1da3ac568ab)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1181c7)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ae2644b893) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1be35c6789f)) (.fork (leaf 0xfa1d439855) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762d459833) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1da1b43284d) (leaf 0xf15db256))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1d239c72869)) (.fork (leaf 0x18622c41803) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x104159) (leaf 0x11b806)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(pinD h 2 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1021842f85d) (leaf 0x11d80a))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1101e9)) (.fork (leaf 0x19623445883) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1de1bc35867) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x87)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d633c668cb)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1422644a889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ce394718a3)) (.fork (leaf 0xfa1d42a835) (leaf 0x10e615266))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xea1cc32863)) (.fork (leaf 0x16a2cc52835) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ca35462845)) (.fork (leaf 0xca18c22825) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1a228448889) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf61cc31853) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xda14426845) (leaf 0xea1541a815)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1a233464851)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1822844f821) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d239c638a7)) (.fork (leaf 0x104a07) (leaf 0x118629450))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1be36c678cb)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x2023045f8a1)) (.fork (leaf 0xe61ac33863) (leaf 0x11f88e))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x19e27c4788b) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0xee1d439863) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762b45588b) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba3344684d)) (.fork (leaf 0x1d21e434865) (leaf 0x12789e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17e2844f88f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1da39471865)) (.fork (leaf 0x1021e43b839) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1da394568a5)) (.fork (leaf 0x16e29c4b837) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ce35c63847)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x2023c4768e9)) (.fork (leaf 0x115195) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xf21d439865) (leaf 0x10960b414))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea3544a855)) (.fork (leaf 0xe21b42682d) (leaf 0x12b826))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x110a1f)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e23a4738e5)) (.fork (leaf 0x2022043c871) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xb5563234)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 1 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xce19431843) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1de3ac658ab)) (.fork (leaf 0x19a2b44888d) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1c23646b859)) (.fork (leaf 0xfe1bc2782f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x6a054)) (.fork (leaf 0x1622a452889) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1d636c678cb)) (.fork (leaf 0xe21a433829) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1d639c718c3)) (.fork (leaf 0xee1cc33837) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1da3345688d)) (.fork (leaf 0x1ea2d452835) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ce35c648c7)) (.fork (leaf 0xd219422825) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1aa2644a893) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61cc29833) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xee19c1b827)) (.fork (leaf 0x1e22c456891) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ea3646a855)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12a824))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ee39c5b877)) (.fork (leaf 0x15629c51883) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ee39c53867)) (.fork (leaf 0x1021fc3d83f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb155b2b4)) (leaf 0x1161b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 0 3 (by decide))⟩,(bitC h 27 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe61ac31823) (leaf 0x120890))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1da3ac728ad)) (.fork (leaf 0x11718f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1e61d439853) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x15222414809)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf61b43584b) (leaf 0x128820))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13683c))) (.fork (.fork (leaf 0xb215429815) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d232463889)) (.fork (leaf 0x1ce1bc33863) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x16e27c4b893) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x2023846f8dd)) (.fork (leaf 0x1ea1d439865) (leaf 0x1338b6))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xea1942a845)) (.fork (leaf 0x1762dc59893) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1be3646b897)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x10f1a5) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1d239c54869)) (.fork (leaf 0x13224444809) (leaf 0x13a844))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xb956b236)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 2 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x10815f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x11e23445883) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xde1ac3384f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x103145) (leaf 0x85)) (.fork (leaf 0x1ce2dc53827) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x19e334658c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1422644b889) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e639c728e3)) (.fork (leaf 0xfa1d432855) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x20238440861)) (.fork (leaf 0x1e62ec59893) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ca1b432863) (leaf 0x121812))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1da394668ad)) (.fork (leaf 0x16224446889) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1e61dc39863) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x7a0d40e815)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1a233c64851)) (.fork (leaf 0xf61bc3582b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1c22844f891) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1de3a473867)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1822e45b839) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x118a2f)) (.fork (leaf 0xe619431843) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13e2444788b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235464859)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2402803004003004)) (.fork (leaf 0x1762b4558a3) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d21a433829) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14227c4d897) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e63ac718a3)) (.fork (leaf 0x10a177) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1be36c4f89b)) (.fork (leaf 0x17e2dc4b837) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ca19422825) (leaf 0x123896))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x2023c4778e9)) (.fork (leaf 0x10e195) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x720dc1a833)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba3544a855)) (.fork (leaf 0x1da1b43584d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x2022043f841) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb4561234)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1822fc5d89f)) (.fork (leaf 0xd619c32863) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1da3ac5586b)) (.fork (leaf 0x15a2444688b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1b235c6a899)) (.fork (leaf 0xde19c2782f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x5d03a)) (.fork (leaf 0x1722a453889) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d21a433865) (leaf 0x12681c))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17627c4d893) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e6394718a3)) (.fork (leaf 0xfe1dc39867) (leaf 0x110619430))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2d44a835) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xea1a432845) (leaf 0x122894))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1151dd)) (.fork (leaf 0x1e61cc31853) (leaf 0x105603262))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822c456891) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b235462855)) (.fork (leaf 0x1d61ec3584b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15629451883) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1de39c63867)) (.fork (leaf 0x1021fc3d86f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ee3cc738e3)) (leaf 0x1f22e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1c631c61883)) (.fork (leaf 0x1c61cc33863) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x11218f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xea1cc31833) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x12222408809)) (.fork (leaf 0x1d62ec5582b) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1de33c4784f)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x10f1f5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb215429845) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1a232463889)) (.fork (leaf 0xde1a433827) (leaf 0x124898))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1be35c4f85f)) (.fork (leaf 0xea1cc32855) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xba15426845)) (.fork (leaf 0x1e62d459893) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1da1f43684d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ca2b452825) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1f23a473869)) (.fork (leaf 0x18624c41803) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xb8569236)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 54 [62, 38, 118] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 2 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17a2d45683d)) (.fork (leaf 0x1021842f821) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1de3b47586b)) (.fork (leaf 0x15623c45883) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xde1ac2782f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x4f01e)) (.fork (leaf 0x1111a7) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1d6334658c3)) (.fork (leaf 0xe21a433865) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1b22644a889) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1ea1d432855) (leaf 0x134838))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xf61cc35863)) (.fork (leaf 0x17a2e45a835) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x10e1c5)) (.fork (leaf 0xea1b434865) (leaf 0xce595242))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e23bc758e7)) (.fork (leaf 0x16625449883) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xf61cc29833) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x7a0d416825)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1d61ec35863) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x340380600a113826048020) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1d239c53867)) (.fork (leaf 0x10c17b) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1d239c728e3)) (leaf 0x1f22e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(filled h 14 (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x2023045e8a1)) (.fork (leaf 0xd619c31823) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba36c6589b)) (.fork (leaf 0xf61d439863) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x11620c05803)) (.fork (leaf 0x1762b45582b) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x19e32c6384f)) (.fork (leaf 0x1d21a432829) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1021e434859) (leaf 0x11462126a))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x10d1c7)) (.fork (leaf 0x390360680ca18822024) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x2023c4768b1)) (.fork (leaf 0x13e2644b893) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xf21d439835) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xf61cc1d833)) (.fork (leaf 0x1762d459893) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfa1b43284d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023f4768dd)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239c728c9)) (.fork (leaf 0x12622c41803) (leaf 0x1398c2))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xb6565234)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 1 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xe61ac32863) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1d638c658ab)) (.fork (leaf 0x10e18d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1b235c64859)) (.fork (leaf 0x108a0f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x73066)) (.fork (leaf 0x1d22a452889) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d633c6588b)) (.fork (leaf 0xf21a433849) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1d639c71863)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ca1a432825) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1aa25449815) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1e22c456831) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba35462895)) (.fork (leaf 0xda1ac3284d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x112a23)) (.fork (leaf 0x1c62cc51883) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1021fc2f83f) (leaf 0x138840))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb255d2b8)) (leaf 0x17e2f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1aa334628c3)) (.fork (leaf 0x10a163) (leaf 0xca58d240))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1da3ac668ad)) (.fork (leaf 0x14224447889) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf61dc39863) (leaf 0x1308b0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17a2b45282d) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1822844f899) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1ec3983b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1722dc5a899) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d232462889)) (.fork (leaf 0x1ce19c23827) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e638c59873)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x2023846e8a1)) (.fork (leaf 0x1ea1d439835) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xa213c2684b)) (.fork (leaf 0x1762dc59833) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b235c63897)) (.fork (leaf 0xe21bc3584f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x2023e470881)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1e23a472869)) (.fork (leaf 0x19224444809) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xba56d236)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcae562881f15f50ca63968a2c864f2c642878382864b15f40eb856286472b2417882fb027207a2190cb130a1e06ba18fcf97043a3e6218ec7870f0a07820dac7830f02078204bc72d1459006600c8096829306d4589413b827605240f4431b90d62c7a09ec13d03d10c5e4b1893a86272c641868b7d07010c361c28b18860b08742da43038ac22c82180c3350662073a17fcb13026614240d542dd86720b7217dc90302de242217cc13309010bde58a812704710bce431890285e3242c5e28908835f06bc58942ed8012296c5628afa85cf166c2ae42e592b6259459642e38b3a2b7458a42df92260b7a170c945127e2cb216fc91703d10b7619b81ce85b7211c4f789b685b32c341fe808101a5023e58683fd011e034a16bc3ad0756073a169c389071e079a168cfb91f9108ae1158df8859f08ac6fb42cd845637d2165c22b1be50b061158df0821f043c68242bf821e340a15ec10f1a010ade0878cfe856b043c67e4137826e33da151c13719e90a8609b8cf2853f04dc678429d826e33ba113c22719b10a661138cd6852f089c66a4291844e334a147c22719a10a361308c7e8513098463e428784c231ea142c26118f10a0e0858c5c849f093c6264281849e312a12ec25d187d099612e8c3c845b30bc132822d184109fe1328c1c84f72c2c4364277960e1be2137cb0b0c6109ae585862e84cf2c2418b4263960a0c0a04acb090129097e4258b1c849724cc5e589368493258c498423b9c1e21ac708422b9bda00046f741ab83562c4a114c9a5134e0782113cccd03f6333a09bcceb19da04d65898135026e2c543838b1e8447336c5a98cdc821f33e41058cfa8017002c6548cb88017099c08782611902091c639825f18c6093c6298229044e08ac11d82490446002c7e38fc517c5002e0058bf08447088c5ff42498492302211dc23b182d08ae1158c26844f089c61b422984963112087c261048e042c127825d192632546428c7f18de31c46338c5f189a30fc131822d0452307c6108c1b181e043c6064263985e098c61542679932329a132c265181607b460642658452303a131c6af161d098663a81ff18ed091e085825f18c1042e1308263048e08b41148c31186630ac60f8c211836303c0858c0c84c709746204261849e313a12fc25f04ba092c621425f849e314212ecc39000630ea127cc4703ea3122125c227048e30d2113c22b044e3092115c23b0456305211dc2490476301a124c24904963f147e18be08497002c5f7424984462ff2123c227045a308a113c22b044e304a115c23b0456301211dc23b048e3f0c7e08bde848f002c5f6423b84462fea116c22704523042113c22b044e300a115c22b045a3f047df8bdc845b002c5f5422b84462fe2114c227180208a41158fbd1f762f62115c00b17cd08a61118bf4844f089c1148fbf1f7a2f6a114c00b17d1089e5fb822396122fca005cb0517c900260048b99001508860048b97001508760048b950015083e0048b93001508360048b870015001e0048b75001500160028b3d000d082e0028b3b000d07fe0028b39000d000e0028b37000d00060008b35000507ee0008b33000507d60008b31000507b60008b2f000507a65858b071651079e5848b05164d07865838b0b1649073e5828b091645072e0058b01001107260058aff0011071e57c800a83872bc400541a995da002a0d3cae300150696570800a834729b4005419f94ce002a0cec97f0015066e4be800a831325ec00541779106001a0bac881000d05ce43e800682e321ec003416f90f2001a0b5c877000d058643a800682bf20bc005415d905a002a0acc723000d052e38f800682931c7400341478e32001a0a2c717000d050e389800682831b5c001413f8daa000a09ec693000d04ee348800682731a3c00341258d1a001a091c68b000d047e3428006823b190c003411b8c82001a08cc63f000d045e31e80068227184400141118c1e000a087c6090005042e30380028213001c3028004820f001c30080048207001c2ff80048203001c2fe800481ff001c2fd800481f7000c2fb800081f3000c2f9800081ef000c2f8800081eb000c2f7800081e7177c00440f18bb60022077c5b3001103b6196800481d70cac00240e5864e001206fc3250009033e1918004819b0c8400240cb863e0012064c31d0009031e18d8004818b0b9c00040bf85ca000205ec2df000102e616e800081630b6c00040af85b20002056c2d7000102ae16980088153052c00240a782920012052c1470009028e0a280048143050c002409f8282001204dc13f0009026609e8004812704e4002407d81f6000203cc0f7000101de07a800080eb03cc000407381620012038c0af000901be056800480db02ac002406981520012033c0a700090196052800480c7028c00240618142001202fc09f0009017603c800080b701dc000405980ea000202bc07300010156037800080a701b4000404980d2001201cc067000900de03280048067018c002403180be0012017c05d000900b602d800480570164002402980ae0012013c031000100960028025000d008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xa7e167829f08ce376a14fc44b1bd10a46166829108ce3762148c44b1bcd0a16165828508ce375a142c44b1bc90a0614082bd04ba338c1504281884e343a13fc27f056e0a7c1488ce084ff109c6864265850a107c214828104ca09fc2264047808e2c32218c431163e263458e453f9dba3b6c29f8edb07fe3b7229fc947163505ee4bb8b0e82f305e40bd80a507850ee61dc8b1481fb07ec0b2812d01f914d60fa865b0cad14be0fa865f0cad08861108af280f707d403f807a87cb08fc08683e507c10f6e5668b1515922b3c1ed8b1e824707ec09143ef87de2c821ddcb15024e0eea293c1fb02c604bc07e432b95922c7c5668acf05f22c52004c00906550b1614482c48a4b24cc5d3893a832706445a78192823f047c58740b383fe02ca291c565164114862ae8b208903120458f45158f6e2c52289c7b5162914463d88b1487a70f4c58d450b800220ea107c20f14e5140e4db8b1c8a03278458f44fd93d22c7a10ec21d15cd13ee002888489ef277c58f44f393ce2c7a278c8b9163113be11085d281af035c58644ed91de2c6a176c96b05d902561a8809485d3000417444e9917a2c62270c1fb01f90f461e88b1a87ab0f5458d43d787ae2c6a1ecc3d9163503460688b0c81b7036c58640d381a62c3206ac0d51619036606c8b0c806b07b401a41b183622c4a26fc483163d122e2458b1e8913122458f4487890e2c7a0a6c20b029906b60d68b1280d7000c03544dd83f61b82119c233162908d611a8b14846308c458a42d5800e0b5211bc2371629135e4dc8b1c89ab26ec58e44cf937a2c72265c22115e50e1e1c38b1886fb0df458c44c1950e2c8225ec00915f512ee5408b20896b26cc58e44af95122c82256ca85164112ae5418b208953157c59044a18d722c3a24fc1f50cad126e3598b0e89331aec58744978d6a2c3a14bc6b7161d0a1e00485e084bb0a5c1438cc519322c3c6548caf193a097464186a119090a1e6548286892b3acc1bf8eb4867f0cf419f81ce892724c45e38936892300e40f3448f945a2f24512444d889a30b2143c287196511062208f8c891b11047c544298852316220fc41f18d112160e08b1288ff293c5164479808601241af44778a26140459544759ece295c7b444739cc60e4473244719b1e1f0c6c8446f9d66246475a446d9b1e1f1c6c8446b92ce2c3a234c35d019e0d7a233cdd305123742232cd9d1b3e363c6c88d8316e635ea231ce63118a3992230c7af1629117e4a3894306660d7222ec69f0fdd116e2888b1914ba142c58f44598266122222bc36516820d8222ac62d161d114e51d8416836706cc589445185c224da227c91512222cb2173c2e716410f9e58680db1682035a1cccb15047a08da1c1c50f02aa136a144c821161d0a0e34086b284c304541cb4247822a0a9c0c7422787ce246458d422387062c6209bc7330e6a0782087c485163d042e0f686148177398c1cc8e648017088c227810f026e093c674822705120a0c005810b048e09846648ccb193211446418cbb18aa02ec586445198ba31c42288c85197a319c3538b0e88a331fc6368c7d1922328c6548cb485070a0c6468c9919410a2664c8289194632dc0058cca889f109c68942239a4e349422782231a2d113e1278ce505460afc14cc4271a21093e14c844f050e32dc12782891949113e6638287195232ca143c24f1932328212ec22d1911093e1168283191d08b6143844f08a2093c12e844d045911462148c5a889f107c635444d889a2c3c614862d1855113658c8b1318560144614444b9bbe001c6f044499c3a001470f44479c56229471644459dda25a477544439eba13e47af4441963a3e241f98f86885f3ea41108faa851b3ec40048fb285130a0c648828d083e091c6374283851210bc2148282885f107c636442998aa2c340468c56884f341c39b8d088477109c7088e0f04760c5458f44279632383c4348e10884b090410b8423810a2c32117c22f162910860f088971261107e632835118cd107672e8e711ce6398c7328e571706393220dc1e903fe079a20ccb1d02e205844d94417945a2f345134415963a26e45df89ba88270ea41cf81e6847308e458a441187e62c72207c563164110365908ac913322a02205c991132607821f9ca9d0afe2c820eac1d303aa073a1f7ca99130e2a221f5c805161a011406a43e5969608621f1c155021a06e40ca43e1847e043410d43df8b0a090c10b43db826208ba0e1c899113e07820afc19d02be070c59643cf816a02dc0e743cb887610e40e743c996320e1c4bb8b0e878f2c6c424894315320efa1e2cb1f013202a424343c385a60d7a1dfc8ed16350ef64da8b1c877708fc11b43b9845e08d404c83b18482079a1d3ca3b16390e8e04580d2873b3cf44f98f3e872f08545a38218872b3a2446a8e8a870b2234499438190361df43fa437f924a247c0f4437b96ae06c21bcc99d133607821bac38116310dce6a18d58848b363c1228d9086df24345d0890686db23d458d436b921a2e8c4854359962605245ac81ae86af278c5e189e682471bac370411f823e048c35c43559ee2083c7b9435392ce0bc21a8c683161d0d3e7428e9a841b3be41068efa86733e4c19c4347930a2c721a2cb850ac90cee3dc8b14863f0c7c7ce4339863e3e6a19bc9ed13d62cb2197cac515762cb2196c9e5163d)) (q (ReplayFast.packedGroup 6 0x2c4a132c265008e0b42339cfa7051919b634c867b093d035e030805f01ad05d6283848082d705ac0ba890a8cd7281450181e88cd32c3c34c869d03c118863108b148ccf263c54546238942046424d417182e2188a332c31105d10e4e1c981e68cc32b3432fc6811205073669e81cd1a7d196e69584268caf3a4c7538ebc845b326411646559cda194e7208e568ca334f43aa8d3e8c9f3cf45028f3e8063035c01880d28c9b34f40e08d3e89d313a458c464b85be0dbc178885b0cee07a2087cb1f021e2df424446499e3e3cc2323cd651ad914666c787cd1b210516289814508c104e61b68139077d077628c8b1283b7076c0ee81ce8c8b2b242cf8b1e8c372c543de861a8c8732f465d864181c618fe07481e68c7b3aac760463b9bf6097c6fe4639946a28f459646359e6a3d1a274c86714aa13a2113c22703cd18c67b385191ed118be2dd8445063e15dc14c8339057d18b63df81e88c4b35b46c1462382ee242a09ecb0f0d02242417d813d094118863df86790a25052e1de814b099d187e2be84a88c0719f424f42fd8c062c5212fc25f05fa2c6a30ec4e5008a0d7211ac23316ae08d230dc7030a291866586803f01d2035230ac4690bbe0642309c7ef17621fd21abc357163d184615d828a8c1f073c0ea860a886f26a45908437133e2c7a306c105025e1382305c105029e1382091c727024518264c4898b03c1181e420850a8c0b200439687fa8c0719d43df860186762ebc28945ff839e075407e45fd93de27c40f44431886210ac58e8a9b095517ee14482bb0fe917e60de804303250dee589837b035d0fce2be83f3095517de3968a3b14610e8e58682a7074517d615c82c3165517ce40b87ff0fe517c6590857d03ca103a192c325164117be3f887fb03d617b640d8b148bd707c40f781ce8bd30a2415d87ee8bcf05440ab87ee85670a6c15987f48bcb04b427045e3886a10cc0e745e1831a2d740c745df837206f40f345dd85760a6c0a8828a87e70fcc58e44538e5a114a2edc2a7020a063a2eccb211532263c25545d78d2e127a2eac995132e07822e9c85d0a151746451893087ff251c1ff8b1a8b9b251c4a18b0d09ca01141af40db961a036c5a480d48b973c6c79742cd9e1a3b8416645c99d723b322b5ce8f1d5115a67478ea28acf39a473e423b8476394a2b2ce3d1ca5112e71e8e58888f112c22345639b2a36aa2afcd951b61157615a8d7e8a9735a46bf45499ad2361214ec29d1ab10a3e1478d348a8b346c69a4541851e34ba213cd1b1a5d0b06160856b1d490b0616085691d210b0615085671cfd0a8614285651cd50a1611d85631ca908ee11d828505420b04701423b847638fa142c427050a157c6e14427883615746d6441b880a152c6cb4405856a15246c042b5856a15146b542b5853a15046ad429d853a109c6a2429d851e0ad4698428f853a0a3c68e43a982f610121cfc3a9118e23241cf841a8b8f209c33645c1904e18ea28fc9790cd5110e56f866888832bac505442f95d2213a204cae90da10fd6574866685932ba44a842c785920b1a18cc40907e90276204809c8613147c184427f8b960c62116c22d195e09fc2218cc2853b08b414e842f19610d561aa84408ae315c4220457986aa15e22ddc5710af116e679d8f4c8b6b3ce47a645b39e763d2a2d8cf391e9516be78a8f288b5b3c5479345ab9dae107a2d4ceb11d8d169e7578ec68b4b3ac476245a39d5e3b122d0ce851d39167672f8e748b2f398473a45939cc239da2c8c2cb1c9111262248e48845736dc115458f9b7208aa2b0cdb90ac116366c68da08b13362c6d045879b1a368a2c1cd611ae916066b18d768017002c6a8457f8016353a116c57f045a322a2bfcc87193d0a367d0828c857f3e7c14642a39f423e9214ccf9f1f49093e1278d388503093c69b400b849e002c69d425d8502347a127c57f05320afc151825d049e339a2bfc2811a4515ee1408d20851b3e8c146431f9f2a0c7a220cf85088115e67c18440891b3e0424645779efe12321aacf5b06a915c67ac8354889b3d5c22644459eaa1132214cf510851107e774841e859f3b9c167420d9dca08342228ef2841b0834780456b9d1a15a673d85679cce15967288563847638ea165ce0b0595112670682ca857b382415e42b79c0a0ada223ce01054108ee1608447089237fc11d8e12889311247104447888e38ba115cdcd045515866e7822a853f372c14f44679b920a7a148cdc50521112e6e082848583157c160844b1b7e119c6ea444b8896378a2afcda90abb364c2a5cd7d0a93359c2a2cd570a833504213cd2d056b0a3c68c429d998209fa147c443084e0ad414e8cdf197e0a3a213c4271a15110e656842f990e326a132cc1b04c90b4660c8264851b0b44146842f1f5d0a361468fb685a30b44221842f1f59110e1468fb486ab0d547b784431ec90d561aa8f78889b11347b684431ec511361aa8f76885310a47b584431ec110a61aa8f74883f107c2228ef6883f083478242cf859e111477a42cf841a3c0a166c2cd088a3bc2166c20d1dfd0b2e16582cd0476386a166c4491c510b2e2238e36857b0af4165823b1c310b2e2248e26857b111c71a42b7856e0af411d8e16857b112471242b7888e38ca150c2a1056e08ec70a42b78892388a150c4471c6108ae11582a108ce3772150c44b1bd5) (q (ReplayFast.packedGroup 6 0x18ee4518a268b5f0a540ef828a834f0ef40d384d68b5b2c7419b8b2d154e140a29fc53f0b5d107e20f85ae856f107c2d6429185220ada140c2811a95093e1278d4c8b5f1aec2d742cb8d763c9215ec2bd0c760b2c7254773857a391a2cfc2bd1c890b3e76a82ce8a3b1474589445b95ba167c58a42af855e2c32189c31308b517be3b9872d100217ba393c0150f3d11d607d84748dab197434c450b81f6142a35cc59b0da919965668b151592191435c460d8ede19742eb4483829e183222ccb1f0b36116216dc2db16390cf619e8664866310cc19840eb8ed21964338849e81932c7c06480eb09051ba63b686e90e4e13723d7c76f0cde19642eb4663811a2c1c331426384be098a3d6c25f160e21322a2c4470a891dae3b4876a8f57228c3d4c8a103c1199621686648f4f3b4c16747a58cfa0bc201ac04f00691e8627a84ee8f3f178c33244af931e2a64257479d959a24223cdc6ed09b9142e07c88630a151e660ef8295042d1dae32e87448a9f14fc2d64423884624dc4b38b0e8847153c298876b169e019c1ff84230e990fb61f6846f163501460288b128f23017c031821687cf2c3404283e68f1f261452a85f68d7b3af4106c6bd1da2083211ac235162901b60368073042d1e3605e81ce80cf019c03782168f171dec3bc81e08e97238447283bc8d2b0d44340874a87db3acc1f68eb48ce7008c0108643161916e658e8f171e3e3cdc2dc85bb063e19cc19c85770d2a11123c4c89b12da24c23c0caab09950aae15587778fe62eec3f8450b8816210c28545c99cc62e0c73242cd8b920b323bacb2b0a0a06fc0d7476b8846153c2988213054e2c323b1c8a1026d1d8635286a306f11d7e399899d144906560cb8b4303291d6e0f088a112611d66109806904311d5e58a8d7908e21d566c18d98883b10743424753807e06f40cc47518452228428543b1847e0ec23a6cb0d008a0a9c068474b8166090458a4749890203342444747962a188c0a2813c8e8b19fc24f446d9b1e364423687cf16590cc61d582ef066219923a1c69f0e7111966cf84651af2360a39ec5fd09e51ce64b3849286370a6c0c84315862a0c6a39bc36116ee0d7a398c919060900ce019803901a1012602489368e5f11a423c81e68e570ffc49b47298d763c8a392c7fd066d0e161c2893311260c721e3c08b078d1c8e5bb83d68e4319ac2fe8b1f0e3f04c408740499266092c0bd80488e3b2c7c28484808e3712944f98b1e8e331a9435181e08e1f045425a47098efa15365668a8a8093229402444e1912e181a230c81b08c10c863878b1c80932c64589804d0a1e0dd4024832082b72c7454c89870e1d03f60ad87090b86138403a854d0aa62c4c07e8b150d4e2c3a046c08d16191c5e272870a82b7056c586804509ca176a38ac66b0e27000c0f3445b963e0dd4186845b10d613da270c54d0aa60414270816516251c4649b824b07911c3e2818bab099d1c363be8acb15151c2e022818e87870ccc1e147098d3e2c3a383c8630a151bf62878b18884309244b1889d08411be608282a704251bde1fe861c8ba324c42e888a106391bbe15782128dc72024068804116191b8634f8b0e8dbf261c5648a8a8dbb1a7c58746db900220140c846a18d422c3a36cce4d163239b473784631c72159236bc04509d60d7234cc6990c051b56590864509591b4e069806701a91b460c7809f03211b365878297173e1262050c2130142085a365c2f506c9115644d860680a3014422a8b18862b21a418a8b188c6332a4116462f8afa0f4a303c96d0bab1a7c49845ab87fe05ec49d41b1962604a40dc81b088eb175430342d1963a0b4479b85b90d2a18ba12ec4751a562c4c68b864d04ba34cc6a3457b85a218ba2b8c2d10ae114fe29f85aa859b18c429f82cc88530b44214420d8a7e0832223c4750af5106e31d8446856f18ec15b426588ea099420d8db0857b18ec15e45918c761642140c47505011b0623a825c851f099423a828e849f11d4127428588ea18ec13282848477099423a863b0475157623a82650ab9101623a826508090b06132863b08ea0b02150c26508ea18ec1508e7c8a83099423a8540853b11d4132829c845b11d4132822c856b11d413282b51b09160e00585828b03002c2c045bb85a216ea1aac2d106a915e61688578889b0b44226444585a211122d7c6310b5d16b631885ac859f14fc167441f8a7e3b6420f46bd8c623c4235dc6311e25059e09884e082c7058c0b381ce8d732c7c35bc133046d1ad61228d9c8d6728cc51b8b2c8d5f037c0f3439f9cc60e7c73246ab8076034a2b0cd8f04b63642224c38f00820d8a14fc63b0a7e18c41688b151af609142a58d990abe36d414f8561057a1124722859d1cb60d3c73885a31d0616ac74b85ad1d5616c476085bb1da60c7c16786731e260ce479185771e6a3d1c22246a78efa0e0440d8bb10fdd1a567a38f49073a3cb479846939e7a19ac79f469187160e34595468f85a60c3c1c3468d811602341df40d9961a03545a380d88c2f189c30b810a8d170214120821a87472c3402283fd07451a2658982bb0d0f04cc0d94685963211cc7384683863e15dc19c86728cf327cc2538b1e8ceb28e4517457f963a2a6442183bc801711d42bf800b1a521932005c281001518c678384371e1111d666d811519b90b4623a8b1f0c62) (ReplayFast.packedGroup 6 0x23366d9846691973cf438d8f3e91930ffc1b448c7826e102c51648c59a8e1ef21b4c36906b91da65148bd114491b2e1c486ca8cbb19743b446719cda221218dc04506350da61b4835a8a6b19c429a439b8736090a461c42706e523060f181e5039d1da63b4866c917f2d9c1184215842a2d3c10b48bd86e635ba133c31504cd22ee1b9854a891b10a419cc48d067122e67218e56916739b44428e92905f21244174293852605440ca48b1821a0b4a3abcd6f0ead21d61488d6f1b5e1d5e6bc87571b0621d2457cea70d7922b66d782909157010c1c7836091531e9c2d887291e6a3d1c22286828cab195444248a786ca2d0c1b1489f930a2c7231ac5b10e5218d42bd42a5854a064244ec7050f351b96589850f1632226c3038b0e8a031b9438088248807258c44d893a855b0ab42018500913307640ef87ee912b250c448893c8c1b07842b3c67d0c1908ee11d84730acd224e2ca856f0a4520fe2b285668c5720fc383416f8d421e24587416182de05841b642cd81fe0b7c33b83528387070c31542c1858211bc166488b8dd61eaa444c289046d221e39687f08bef26142fb46559c9e2c6471c84730ca9174e0e188431322174a42cc975097911367a38f31089a1a0a426cb1d108e213212dcd8f04b636421abcb1f0bfa13f41ab885910bb1c0c0f448378476159a3f5c8c703d11dfe43389730d022b5c48145778aee0ce2318c2af05261fc22dcc8370c610b4642e82cb05a21faa2d0c85d0b710a7e73c885d053d15ee42e857a8acf39e42b34265906e1dfc132455d9cf216821a7ce79069d0a3e41b828e847720dc3bf823a8a3b20dc3bf855c880b20dc3bf8404858339e43bf88370a3a0b022a0c8370a810a7641b877f053908b641b822c86e71dfc1b942b58efe20dc15a45838efe160a005c77f001635846bb431f90ba0c7a19cc85d0671221673c8e8091071dfc6af47bd8efe35723a0ce791d05063e0238741031d18b63e382d48c572c644b9862b09e10a863de862c850b1dfc73c8837050a159c42f82a08d0721742bc8682910309146bc487f821a065443ec0a5043121ee38d81ff0cd521e602280d090ef04542818bd10e1d21d66cd8d650a95202e437880a90e328ec3968a268e1713e451d870a90df2a640458b1a90db1dfc41b854106e619322afc55f052121ae5bf835a90d3079c16982eb06c5219651c898f144d218605481e68c0b206c3b286048ceb263c33a40a7814e028c0cb485f9c9a1724727485d90ba2c7c7c78ad91f2121767c7845b1f2116063bf8d5f0b0111966c4846484b7096c12b81e690af055c589477f9aa607646aa46b5962a35ec6c386b483b31dfc0ec8b1490ab010c1c7873690a7010c1e148518e523cd2427c897113a0782426cb1d13de133a425c3330d222cac27f8386908b35941228d6d0ea92106153868a907b177c086819886fb2c64287833306f920ee1d88238907318c441bcc830d4232123f6cd6f1b061fb241ac9430a4920ce2cf8e5a9063223c44a81e0905f2c7451c84ce905b1db43b781e084a70b4c12986909057045438b48298d02243a413c08d011613b2293c5e30a4d209639984dc89e70cb45e284f2904304541de44139cc6104c732481d852236646d74819814a079a1bbc06f03cd0dc61bb837106c10a4628e82908837147420d44678a3a119a2c7c51d0b1d08ae28e822a850b1474142423b8a3a08ea150c51d054115ce1fe8b1a8adb15b42b987c6902715cc277481180ae016c117480f92ce24c2308c2930c21107672e841c901b264c3cd46479b3a119423886469017104454d82128e371c6c33c81e690130ffc499480595ae19fc481475d9a7a1d7469f47f99cc6232473247ed848a36623f5cf171e3d1c5633c87148a0315d427744f7963e13dc5e785008727250c444893a8177398c73280bb07251f9e54c86de870b0e143c287188fc31ffc4038b2c8c3b0ffc4a1861c8fbf03dc07a86a508411f7600281e88e2b1c6c38a43e780ce0f9a04dc09b09151f5e18e86de82eb05d458f479d96320b4c193471d963e04cc38e4243848608f459542298452226c3038b0e84530eac58d800104522c3c4cc8ac901860c745458a99163908a611480bd018a2c5458c869d1625030e45180c284531f5c56683ab163600043ee8229036a16340618b0e84532a2c3ef88a3045219fc24f8b0f12ce1e7449b47df8f622c3a3cec8d30f391f763528001159a1f5c0da8a8b134e1c623ebc7d7161e1a7a3ebc3ab16362c3c4b38681126e23443ce47d38d4604da34ec7d3163d0c5e44d831681871a743d840c1818603041b144b783ba12dc51647d5913609223e9c51705f11e6612080850f3114766de82af1b75093e1278d2b1a65077628e81dd1632295458f47d1896a2f3c1de46c988222a641eb46c38d861b240f447cd81160a9c1098b67042100a601481968f970fcc4c78b1c8d371a0431143d9810e034403883d885f32c7c2cd82f88c3f2c8416b861e8d2f1a5c34d81e08f8f06fc0dd8b2a8f87079c1d880890f7f019c0368791016500ae015803703591ee656984bc8c23074430847b788de3af23acc2190eb2029416947b58116084a3d9c2df03d2216c486444d9e8611323d8c96712611e7e6c782571b21163645088a303690876553821c8b0f16342c38d8f1b22361c6bd8b731af11aee58e8a9b0779)))) (q (q (ReplayFast.packedGroup 6 0x2c3434f833313e22a642a385590a7210dc1dd82ed01f210ac58f8b1d0dfe15642a3825f02b627b44f58b0d0d3e0ccc4f88a990aae10dc2878051009a013c1e5831302f624dc4a2807b0d3e02d42e8832e80f701ec166835115921ecc24c849b0d8a1ab2189c69f062607d434f80b500ae0cbc1dc8785084223fa189c07b059a0d442358ac90f66126424d89370d8a251435642ed900e0cbc2f9831314fa1dc426582e102f6207c17687f3055e109432543138d3e0ccc37f8b1513d62a644f6832f0be629f43b884cb05c225bc40f84bd05da1fcc4e28313055e1094169464b8f3a031c389864a91ff031c0678386900f05a447f40f981f22c3a384c0c70f39132e4f589ed0d3e24dc4af896f066e1f84265432f8d3e17cc3f887ef1516201c40f832f0443257c22840f9963a088458a869f163a263c12f8a3b15320ef437580f9163a2a6434f87b1018622843eb40f98d3a0c5407c87b10186259c38a87ab063a1a6433e88d31215002612f8b1d0012056a110c98f15321c22004c9eb13da28ec54c800912be25bc19b87e105c20882004c69f1262114450e800882cb05940e744cb948a132a49ac77110021fde3f88ba50fed24be6cc846691ef13e447b8a2e840b07dc1028302865b13f45d7832c89e32c5456b84f0925704dc32b81e08c03180458a49058d02144a47fc3cf0b5d23be738855c88c7118c71c48e78372065246fc2a70e2d00f619a803c85472c64727847311cd0a36151828c91bb1a7c47f489f8cf6126a409c7731cb51c3601f81928d7f1afc0f4438592860e12158c2b110250cee5d1833a8dff2a64386460983c2182437683bc8dcb1b9437f47df8fbe1f5a352c6a50d461c64304870790861c1a373c69f161d0afe37384dc85330a6415f489995321532449ccbd0d8632ea446c41109d1220e5c684a890ef08b421348639ce220c22b4ce9f0ad11bfe0ee88630faa1a8c37f48639632068c28b8b12904b15f404582168dff174c477447593261de437386ff10490e163f38385111a218c23a470d930e1c321c9c963072513de58f8ad710ce13da2a4cd651ada152446e47519d5a3b023a0cad510b11c564b3869f126d0e6e48b890a84a7090c1d0839a84a3094c12886908ba71ccc2e981368b233cf438a8f3e8b1f2b3433342d986620b640e74527859616821eccb0d07b22c6a009c1f30026149a07cc0f901f61d42280c99d0eda140215ec58f057908ae11582bc863f163c2c842a3863e0a8a14cc31f053115763a0855c90971d0474c48318e823a5a140c2811105093e127888288cf36d423347bd9a921ef23f6c84b16311d9e39688988ebf224c590418f89f2063a3abc967161d1c9e008872688eb03e423a443d886e10f232bc98b0ecd16e643b8b1c89e713cc58f44b789f212da091c77913161c14091426b80a209aa13dc31504f509de08a82768b03195c3ab45638fda1d5a0d1c1dd163e068c2dc85808837158c20d4611841a15ac75e45b991221d8435286a30ebe20c22c0c8d7034514d62be87cc89e31c141b844e983ca01fc1094461997a32ec478864287df04544874371962a1a04230430b963e13cc09f841485d32c7c4f8870109e509be18582e884bb0abc14d87f08347068c58f889e83472c7c0d18b2115920fbc58e41a384ba2c341b88535163e0774433840308aa226c4b186a50d462514517892f09d213c427c81a300a20474525826f0b82293229ac7d504b90da60a785da86c30544308429f82a6053c0e7425d84ba1a7c587425d963a2c64586804506c2229445188a11d9211cc7278d170d82093c2c0888304ba1ef46b985871c723cac58f846f1e9e0e7449589131aca3df41538d6d1e2e119414f8b19008a2c3c1b088a111461e2c58f881b0d02259c49b83ff06d2241427c81370a6a1d1447188df125a133a14fcb151af6075c6c18b0f12ce16e449b86d907fe1124453838912023a2414f492f944a142e2858136853f3a7c14f492d8c4617f21b0c1dd06c124ae0228b0f163e159c4b38763126e0ffc48249298b2a1f1a356c6ad103e1aa422782f09153153c76088a8924f226c5124371808a07741b884f9113628ba492c3b1046d248e3b287fa924308bc0318236923f090c10a491d9b32157a32bc6570fd90e6e1cd83b092333a7c75344fb85be17f427d81e892270c743f3429192260bc2132c2650521241e3508906921f2c7451c88490779241e4a18967126d070e58c8867038524160ee8a2511f222941ae490187ca15f43e143ab875612a247fc967112918d67958b1f163a3c5c1ce8634906320c431581e091fb0dcc2a442cd820e0b322b1c51d048a158a47dc2d306c523e627c84b711ef261458e44fb90b6211c27d48f584ba1ef2442ce6f110923ce35187aa8caf23cc6cc42d19d82395c3d38e6d083e195c168426d84da1fba30dc2fd0c3607a2479c4711af5230e461841a91e3001436148c9832e04541de4361945e24cc27c88c8807b00f41b04657910a195c106405580aa034a477c89b0ed10a9640d845c837706ec15248ed85963cd2461c8bb0ac5227638186c28ecf1d9c44e47f99c722c647278473107d1fae7318e650ff21faa36ccd17162634ac32688c28b9322142e486d891cf395c33848dd8eae09146cc48d98aa614cc10948d792862244499425784ae053246ac03f032d0e6658a82b90731) (ReplayFast.packedGroup 6 0x1d34019837684df2e3c2a8853305ba154c58e826f16190b7600b80150aa22c7c19e8b19161a0b7430e840284df1bfc58a8a99002e000400a83850fbe0df458c84e505ba09bc455866b854e0ec40ac810d072d196e5ea8a2686272c7445187ab08160c4a070cb0d010e0fdc07080d08c972c341fe86d287bb022403683dc82c7073c180803582c600d21eacb1b0e460f522c0cb1b00e61c8c2c04327888e2c4c6958d33064d191e6b686b51b12191a302cb0d053621e22c0c07300d20f5215ac82f1639099641c84471a6623146b782b50b0209922ffcf47088a1a0a2fbca3b144d17ce0de803f1191024658a81d5076202422f3c85d0f7507363b285e6838b34f469f8b13039a07122f6c77d097516be16987368ab32c8456484ba880b06f4026837a8333043443e819886e725143c042659072111c69988c5084e0dcc2a48d65080a0994440855e8aaf07640ef86128a8f0c54240400986660022269c69f09a514c6199800889cf32a42a043a99d3e11bc1d444e3862a0be212cc28904b1136e0998b1489a7206c49144bf8d3e181225ec967027912e64c38b1e895f013c0e74255963a28ec4c282548947075c6bc449d869e168a004c009161903e62db80f880130024587425187120e3c128400980121a7c4b389370c39094e1c68252892f206c24b413d8c4604f2048c091046906de2ef81b6892f1dec3094255963a1bc44f8841484a30954128449393121c1a241cb150f160dc2212c30f03cd10763d585f682b30ec40ac81e6878312645d2849684870ec4073824282cb05940e7804f05fd07160e281e681cb03941e04407809a0dd2004cb0f12ce002434f8b1d164217442ec43cd81ce079a1e4c4a3093a2caa1e0c0c709bd0ea6720841d1cba20c42c98eab0aba16a44544383895e2c82051c0a304210df63b887e686f31a8c3b5416d92ce1a7c249416582da059212cc1350355095612c825503cd0d2e0f18482864f19344624009961e002458642ed963a1bc44f884d685731eac49e40cf818e033c1114159810a1efa0a3c14702b21442130c67d120503ce44d878e80130024144869f04be143c19982ed086e02e42158b1f163a0b344b382610efe2b5c340816906a6240c18a83c106fa033c1c580f30752188c20385fd06120c9c1904261962a002415d82b90586075c4b382ed171e03e4144869f092624dc49886130e5a134c25c88a311421fcc41682af04c10c9e46d826285db0ccc17682048617039c03542ed92ce0bb439683cc85db1a7c2e182ed00120a242db85bd162a0ae44b38493126e24c439684bf09b2228c45087f3065e0abc130c3ff0666173413086910ade1092130c333008a11a441e83c280130ccc004896701722e3c21d880708562c7c34f893104c2206c3408ad70c260bcc3c5811300f509864b3869f092624dc1ff8945127e24c400480b9171e10ec40382ed01f210ac58f8b1d086e2c5413089670d3e124c00480b9171e10ec4038b15126e0ffc49882ed163a10dc12f81f500fe1cb425c8a3b1142228c3d5832f0dd60ef420882a7008a0f8421283c284c30f2c0f6803b14761cb425c88a1143a0cbc1af8469071e0e341c583b106f216542cc852b05c62cac1308007070610520b4c05109350026199872d0012259c18583cd10361a7c12f850f126224dc4a28681097a05a42d784db0c4605bc50a88a1143a228c1a587410f160c9c58e87fb062a1ffc1b5844f05be27f41e444bd854a1de43bd87aa879b1a7c2e18931054a1de43bd87aa86170c2c10243c1862a219c1114383897a0cda1b7c3cd078212a2185c9670d3e124c49b83ff12622c540eb825f0a1e0dbc001838f00820d7c58e84e706162c7c22c869d096a0c541a8890b122e138a1b7c9670d3e24dc498800904be11541b7802500461c221b7c69f0b862284451832f1442285458a81d707620de429482e304c20e5c1de88d106de0c54153810d0705138e33583c886172c740018b1503ae097c16685fd07921e941a98351096a0c2c58e44b5962a166c099822e87932c7446882df0de212d21c1c4250f390de61ff83bb0772079c03080850e990d1e58a859b0d6d0cbe400882d0fe10026396800885db07640eb85ed0c250026028869f00122c544b3807a855b031c06783c8850735b43aa88ac80130134028869f0a1e075c141800904090a0e58f84590b3604cc072896700f62492102c4e5070503e627182ac8013075c34f8b1d001214a44b38931126e03e406785cc81f31a7c028896700f6013412f83b101f20bdc1a8832e81f301341d8869f00a2259c03d825f03ce021419783510cfa08e409a87ab11460de4374821480132c742e181d7009e0134028869f0012097c4b3893707fe0a0c1dd80f90a620bb4175820508221a7c49881f514761eac1a38312840b073c2ff812d040a08da07cc30301620f042a380f9019e17322a3c1cf075e04b41d9822f046e00641208094897b207c25e44cb8a8a196c3de430b94761eac50e88a306f20c2a197c945127e259c34f83530936234440b881f089e0cdc521870f096a1bd41cb43138dd60ef2176c1e707720214030874c85071a7c40d82a50f46126a07cc30300b20ee203dc81b05050026587872d01f22c742158b1f0dfe2c5434f807b057617cc004407b81f202e45c7843b163a097c2158b1f02b627b44f586ff162a)) (q (ReplayFast.packedGroup 6 0x178c02b84b48dff0e241c787c28dfb29544934027817e009c0e746b7947e1ada04fc0e3010e0342049c09f012605220d7cb13037a06ba1b8cb150efa0dc2374c45b159a148a370c08505a603021bbc89b06ed1b7658982048217228c08546bb8cfa2c5440d8ad70ef6051235cc89110c910c62188b1e8bff3cd42d985fe8baf0bd41b143939e6a0e4a2e3c44d0b8e2562191c67d0646175a315c99b0c551ade448868e806b02dc01d803482932c4c0d98b4502910cbe396868f0d3e2284451832e8d5b075c1cb468f8e5a0d22019c68115ae00ca344c99b114228ba2dfcb210b322c842df81eb0a451a1e3c488d71c9e38e44194683961e1a044b3881b0d3e1282337c72d054908c6030806f0461197e046849e865b0cb458f4631931e18c2113c4950006089a32dc3bf0252079a32cc45b159a0d12322c08b01f918c654d84aa8c3b139402284688c2b3cac4e38f2c836b2c540da8acd0e8d08ce1a88681046515ee34781e684cf3a4c75685a90a9e16c4133857a8c13018411a45fb917e08ba2f6c20d0ad315a475f440f9642220c20740918b3602422edcb130a121a1a2d7c6590cde127a2c0c1d1052a1a2a22dc45b15b22c7a290c25f06b91466122851916291456401837285030a0469e824f0d82345c5b28d3e89632c7458f89f30961113658d8b0d07fa253a048c44d1641005600a8090839b206c0e6416582ca2c4a14ec6091639099614e8264806b004401a4043853a010a0e1c77d113103d607a81c2880b101458940d581aa2c4a03dc07b161d081619982048803139447b42b188020ac21e0c43503de059a1a2cb21068a148219dcb1506761452009c3c1161d003e0078012844f089c7594553803e006c0e24543804a00840e24531808a176a27fcb1302a21a2226ec289103608ba25cc6e10bf50e161c28b1a85c70b8c2cd84b91515131e2f68b20898b2b5c32f44c1954a2aac596445d83ba28b2226c6450d722f4c25d442180561b8a201c62303d10efe0d9802d10310ee658c830d168a0e1a1d2cb1f09162d6c2434393963a3c5c1c9406580e60194118414d847e06e40a643a187b2079a113ceb507da089a1c9cf1f163e3cac1ce844c870b0bbc1e941af809a06ba014c5df03ce00a40d741c3963229540e1437d89ca1cda16ec2dd163d0d6e1c4836306b6229419a84f906920bca016c1b3005a06aa1bbc69f12da24c21b3ca550ec2249a1a6c7f3176e1fba1a4c65b1451096612c81ad96ba06b219fc1d90efa1dc41f08b14867b1a841d14317931e21c2183c83b16290bce58f85e305bb0c3c34e427f81120852137cead0b52153c2d885bb051a15dc22282679e8e3cd439487a704a724647614199882215f4260409b813612020c1c2950afa077c3da40fd83be15f40504083963e166c38f40818f0619b202fc987163901262378e8a80870994456403d8ac2071201cc2f506cd00ce4b382f2805f2c7412984e50102012429985430aa6170c2db85bd171e2c3c34f803d098e131402f801f008603f45868083161a010c00f801d00361a7c27283ff06be0d7439783c3005e00cc0c98b19011601fc131896d1636073c183893103da09fc44b831d0072184c133828906b1020e04184e51532092c58c82d509fe141c45583f9163e097c37f868d123e2c52041cb1b0e6e0ff4045803280bf2c3c02f869f12ce24da02fcb0f007a1314263825309ca0204299855307fe017c234835f161a00cc15380850332079a02fc045161900f634f87b10b861a7c12984e5010214cc2a185530b6e16f4452889b1632017c01e87870f0a1eaa01ec4e5114a170c44d8b1910aa1a7c04080490aa62c4c0aa8a231442117431882a505122c5407e890107120bd416e803d039e07d404188d9030609bc0d942dd8046009444d88910b5e2c6202fcb1b00be1e1c3c287aa80bf2c4c0aa8531144617e422e8631054a0a2443f82dd0712094416983b900be085216ec5cd0e290b56272801b003a214a137c8a3022a04d426e87a884a71d0c58742038e1a079a0adc2a70f6901a6034858081032c4c2e18081161a2c3c0aa825f0ee21a7c3d88a211446285449a825d10561aea06ac1b90405020606a8b1902b6020458d8253161902060ad83ff01aa2c642a88533161a094c1e9808101fa0cfc37b816d161d094e199861c8407049c0d9415b82b624dc4b38b0e82b71a7c58740d581aa22943038b0e81ab2c340ad80d50ded056e58d8b0d0c3a0c5a06acb0d0aa214cc1c983fd01160f4a057ca9b0dbd01260248b1b015e022c58640af80922c6c2a88533015e0bbc58d40af87a60ff458640ad9626055428784048093000429985430aa6170c2db85bd171e09bc12f80ad015e0bbc1758b1d1532012458e898f04de2c741be8771015a150c5c78899162a1c74589404980720efc0468215162601240228b0c809301243c2877d0e322c5419e815b04a62c62024cb1300920d2436e815a80932c4c0aa84e5161a1d34153806705ba034c2ef81e70d42064406a804882b7092c37e871081ab0a243094039963a2a64272825f128e250c2e68b0d069a0a9c0198827010a0b740f3872f078600e41d0802f074a2c6406a86a1067a2c4c0aa86150ea6184c101828905aa0d645958b1f0e6227cc0ad433d8f0e1e1421042dd833204342638219047e0f1437f8b1480672c3415380a1042a) (q (ReplayFast.packedGroup 6 0xbb426b831b022a1bcc02288410e5d059e0b3820b163a27c44c284cf09aa097c08a86f306ca1a2c1694167963e0b9c2cd816704be02c40a183ce82cf2c341ff835d0089050e390870f02cd020e590810113e221ec58f8083074a1e34173410b90d6068207dcb0f02da08e45878967004e09f413c827504e21a8413480fb04722c6428b8b1281f724c458e8b1f130a2c640ee89f109e604d40a48b1302860ba40858b0f0352259c58681070202229445187ab0cfa1c541ff82870fca1fa407d8a1309361a6420a826b0cc6110c31b42878a362c840ee8b1d096e28b438581a1008a097c1af85b90716104429184ef125106a60628b1f0a2e2c4a062c7b11142259c2e880c3131e24dc3a1810715921f5c48980af0352066c3ad87630189066e33e86031212198c0cd85c684731a843ea41879642166c1a2416f8b161e8209ec12d0c15042e2878b12818b1c0415f40c1830e345a05ccb1905a6145c203857a81670b4c1878222814b0094010810d0bbe0a4a049c217043610441f740898b32146c143407d963601b40448069016501ce04981e680c313e451d85f8808f0e242eb40279626011c21b8b1d04f209d413886a104d22c3405b80b5161e259c08583cb0bc62c7c384802703f601e403e870b03062c6c0b687d51262229445088a30f561c5433e83ff128a24fc039825f04a2238c34c87e30fd2126c0308a2c80e72c3c33e8b1902922c3435080a50a5615d403982090a5e1e2c11b4073840e01cc10d40a5872e084c05286e0804f2c3405b80b5039e02e40628001004e2c3c13486a104ea2c7408585e3163e0f2c7a780471aca160c64c8839088e093c6b8858712ce32a47648b13086e3c5c13e827904e205b40b78715126238e458c8e4f07fe228c239818f122611bc7be81a11a560c9c323831f0b3a0304208857d109a3a241a7813d022a10544f8889310da152423386871ce220c42d2854f0c6a1e9c7608e9f1d5504f6134827104ea09e40238b0d02de2c6405b80b50d422c74587810b0bc62c7c1e58027039e02e40b6871507fe09f421b8b13193232a47a780c5031e259c49888a30002244c060852b0aea08e405b80b5039e02e401385e3163e2c3c4b38b1304ea09c435086e104160eec40d868115ae04f211cc207043601cc09a835b05a6160411c8b1486b72c3c0b6871507fe229a128cb0f163a2134267814b066e205c31186bf094108e656b848280e72c645878967114e0b4c128806f00e6018c34a851b09ba05a40d542078126086c04c80a50291030641c83271a562c6411c86e10182024c3ac8207072d08e658c84731c9e35942c18839088e093c6b885871c72191c18f859d163a0ffc0d08f7d08de2c7c7648f170426045411c80a108920f74022886884733a2420a89f113de224c4368549069e119c3438e71106216942a786350f4e3b0474f8eaa840f02640a441a189f201141ae418f9636022c2be83848217259c21b8b210e2a17441ff85d909561044437880b00f2073c062838481772c6472780bb0b3902fe75983ed092a0edc10588fa808f011c589406180a207740d54047961e01843b6876f008e1a844b3875a80af133c5d684d6808f0d6c030876f0eda1fa421b83d900c20d6c3f48437163a011c51d863a808f0d6c138827500c21d943b88b2103da015c13c876f0eda1fa43f184370d4209a4023827104ea01843b28771164207b402b8051022602fa023c7ab0c76042c27c8047031e064405f81a1161e259c24d8351040e08e21ecc7ab144902fe1ad8b1f00c21fa41a481dd04f209c40d5807d0d4224cc1ec80bf079e2c321ecc3ff163a28e427c8b0d079e011438843a19c821c1a1adc0610ee22c8421d8439079e2c3206ac6f50e9d018606a8b0d161e0f6440d8b1d016e02d421886310bc61a841388279086e03ec4b386d50d3224dc498808d07fe229458d8b1516262c7458680b5016e178c58f8713086e1bf458c827904ea09c413480450c0a0d6c030807d024e0f3c16b80b908920e82030cb130292177c030806f04710d6e17a835a87b32c3405a80b7163a18c42f18b1f161e259c35080d50f5e19f44968b0d016e02d421886a104e209e421b8b1d0c62178c07d87fb163e1bf458c8b0f12ce09a40b6893712620ffc452804507b21e543c9850309aa097c21743d98d321eac0fd84f10f361bb41e781351626031405c814906ba0d6c27c85df082a0f6206acb0d163a02dc05a84310c62178c58f86a104e209e421b80fb0e260114587896704d2035427c870b00f2009c1e780b90e560d7206acb1d161a02dc05a84310c62178c58f86a104e209e421b80fb0e26289c51687ab03f61e6c37683cf138a105406280d48e27224451c834881ab2c6c58680b5163a09e413483fd008a035427c87130e150356586804516360ff421b86fd16322c3c13c827104d2289c51688a50f5607740fd84f1035e03541e7886901720f62389c079004e0f3c388c0b906b910be27c835c81f72c7c5878967161a2c743f287330e6a1d6c589816d08aa24dc49880fb0daa1ebc34c867d16320ffc5098a1b011a188c250849b0c0a17f40ce826b01c613cc3198135059210bc0a4844d0bbe2ab400287ad099d10c61e5843716421564218470d8a3a09142af46578e66195a384cad1103e294c42c4485890a0652318c63116411c1e1518e9280af) (ReplayFast.packedGroup 6 0x4cc04141fd91ea094441c86d881cb04cc07241f983fa07e42f042759a662312138cb0f0d2e227c0f04269919a077c6d2405780ae2c72128c1df03ae369443a423996560c144f983c9163d08de04683c6845f1f4458e42199b0e3672103c40b0bed06a6452885480c728e4031407380e62c720d0c8150ff5066e1ff893682e3104443783d282c317f4196415f94aa226c517412f8cba195c3d540979476025a085ca3b0651042654c85d10ccd03ee58e8a99056902f6587829709320d4426e40b7828614c2058c8a506661da2039c1150e1e2f4c26b402d83ba143c1944029824e06e40a4402781f600a4013827d04f209d413886a104d22c3464c80b7161e32a40168073161e259c35089311146228422a8b1902da38e458e802d163e26141ce8f2b193220e4223824f001632a476480fb1af62c5401480271e2e09f441680af1efa02c458e8b0d005a2c7c07d8b1504fa09d458789670d4224c445088a3105a02bc01380b7162604ba058cb1b1d12159c3068ab10dda2c4c695832705b608146b986b511263d3c0b08587063e21b468b85630c9a1c34233810880e711547278b1902da11cc41c8447049e002c6bd8b15048a162471c8d651ae2361c6ce831f0b3a259c49888a311423b2478b8b1d162634ac193884508ce167c72d8e710aba02c40458207044e1184436854b0abe01cc589812e81632c7c78b8b1d16363a242378913040a20c47be8f4f0b4a153c31a87a71d823a7c75540739e562c7c1ce8ec908aa2c640b68839088e093c00582450b1238e46b28d711b0e367418f89671262228c45088a50e2a0ffc4c285d112261f2c2ac8e8b0f323a7c0af8f4f023d018e02284f9021500b65898b0d161e259c05a80b701f62c540148027163a09f413c827504e21a84134802d01f62c540998b0d161e02d40148027163a09f413c827504e21a84483806306a212d4039822e80c71f5458c8517162a2c740318b0f12ce1f8c2e8862316420b7c17884e31215018e2ec8091068e12d4031809500320ecc05887e705ba059a058cb0f0e2a24fc4a283ff12ce24c445287d516322c740c382e70a460ebc20880b1017a068434e898506a61c244678250805b2c6c0c387430f62115438a85d11632145c0168331039e07ec3d58167061e0b7419586df064602bc54980ff033500b658a81330122263c28b85590e9200b2039c45b070500b628b8b15026600b40b386310956104418383b10f2201cc10c4167962a04cc0168347096a018c32d4161826e2c744c28a3b0dea21c4516863b09aa1eac4e2882d1019057e72787731cb6164c342834f10623aac2d4854f0b623b043d387291e6a3d1c222835505320ce42148f431e623c7c1068ebd07423a9a0a2c5b90642133c27c85e0828713e42728a2c823f0f9427282d50d96079a07dc143163600a43508b0f10361a044b3862305be0d4c350827504fa2c74013802902862c3458d8b0f0d02206c4b3862305be01ec34180fb04f209a409d836b0dd22b0c56a8411023e2c6c58e884702d605c40b08145163a211c2dc8bd11262106450f8a190ff6057c107873b0909047e0f4811f09da210c0b388b504f621cc2e08931114609aa0b3c7d51631051658e84cf0a060454385408381062c4a09fcb1d132604fc281414384ea09f4013865900521a8409dcb0f10361a0425e41318d02259c17d412f827a187a084c773075103ee3bc877b0f561a844988967161d031658a881b0d020512014c02916321a844b1889b126100a65868029162a009c13e827904ea09c435080b7016a2c3c4b3868300f62c5458e80fb00a2259c0fd80c5163e1aec3d5893081f7073c23a8b130002014458a881b12ce082c083810101f62c54340881b0212040458e89f1130a1c2435d8ad70e061eac288837112661f1409d87c9033a1acc14940fb963e0c4428b81ab026a24c4452889b1146088c135878b05a618cc38a833b01c610240ce87c50d9d0316589812f0107145c0d54029804e2c7413c827504e21a845868b0f12ce08e458c80fb1262228c01480c50ba22c7c0488083163e0c4424081331625020e1e781fb02621d6c24087490cfa0c54481866107b608dc03183be805309a4350827104ea09e413e8027161a02d411c8b1901f62c3c4b38931114a1c541ff816d016e082c58e816709f200a4350827504f209f40138b0d016a08e458c80fb02ce13e45908b0f12ce24c44518715016e061c2cd8b1b0a4610440a188cf050e09d413e8b1d004e2c3405b80b504722c6407d82690d4209e458789671262229438a83ff02da2c840b384f90b36148c208814304be11240418311035213544c282f916250a1e1e781fb02621d6c33e87a5050d00a658f89f1130a2c4c0148b13025a17940d981848053073c14981150de61bc40d4868b003e00a215fc0e901a10a4e59084d5082a10441d58b1a850f151c48541a984160454379868b008a21a20a1c59b163a052c4c28143039e0c4417c8b128287041c08081431639059e59082690d4209d413c827d004e2c3405a8239163203ec58789671262229438a83ff02da02dc0838101163a059c59088a5163a284451d870b008a068418d811506be097c23c838b0106140c20885230b7e13bc2ca87c71625059e0b38b21163a09f413c82750822148c2cd8b1f130a06a412f835d008906a658e89f10416))))) (q (q (q (ReplayFast.packedGroup 6 0x1141fe850f06660dec37b81b90e5e097c0ff85fd00ae283c50b84f304b20d320e1c19116362c3c0b9cb1515ae1d944c28b0d008a070c25f8967018a17f40f4800510b6038c27c817285932c3c19184e3032202bc164889b0c0d0b26586896709ba1a7c09980511636061c23d81ab05120d343998111163209ac31982c90eb624c43b7844c86472c6c0c88985038617f458a84bf10361d94586804512ce2b5c30d800510b6038c27c817380ae05cc191419183222c3a113c42b040906460c886290c4e014434f8b1f16322c344b3822709ba0eac1448623069a19f4399875a844f02a458a4191961e064458c889b0d3e2e74498419192ce1a7c22a8191022624c20c8cec909c62c6c58f84ed1e9e259c34f80511d3e0d1449888a5114209ac31982c9032220b422641919a563a2c586838108e6393c2ce834f0d3e2c7c28b8b1b07fa38e464c8297162a35e423884c5097e07347be8d170c9a0114185839306e2011c0d882510c8622f426c8d831066218c1138e9309ce1952071c69f161a0ff43b2881b039a0acc0c885df010e03440718682889b259c34f83ab051212e42f488030ec624dc33e844d033a12821a2c34508b6166c25e8b1489db10ac10244e7923a32a428e44e382da2c3a26ec0270bb90d5e58f8ad709ee0d5c38284a289b3193464c82971a6623144978d8309ce22f2265cb150eca206c098861a878f1a8c1e340d590021cb406a44c58eca2a6c2a644bd8eca206c0628621026207a21a2c437131e0d12168ce410b3a0d3c41984390b463aac168429b80a207740d541b7924206da145c2bb0536009c0f5828a894703ac0f044999a660f72242c135035510d66bd8435162902be3b880ae89071cb41a643b7917a0eda1d4c6710751120635080270fe10bfe26c82fe88f32a6c2c7446b902610e21d0ce41074110d645e843488cf22f447e405b9ada016a225c15702a21fda1d5c1330a2e06aa0c6c72903190e861d083aa85d3369417442679d16099a223c0271b49110e58a83b10cc910ee58a8d7b048a230a21cc47310c50a0e1228282886b360c174c245103907de2b581f71d860b3c15b82e88863022c317406f80de1822217c733144d10b628b8b1280d706f4026806a88530a7c589439f9c820e7a19cc9730989051e71c8d7b162a345c326841b028e0994721844a83ef0ce40fb4427963e137c5c6848681532c3c4b3869f10361a6a051c0a90145106652987b884ff1fac2398b188483090413f43ab90c60eac42f8e5688131a7c58744078bee2c721f7ce8911ca3a2a1f2c69f0f610f8601a81ce870b19c448e8652845f2c7437a8aad148a08ba136c1d9051209b2185c3850f7a34ac12842538bbe0c2c0f342279e2e3aac2d4854f163a3cb4753825304de1e9c79e8f3f0c9e149c33c8226835706ac589405380a612d21efc5950b321a421dfc245077d089e10682271d790f76462864c85970b2c2d043db917619321ecc1dd0a1e28b20bac42d062205d21cdc67707350f4e3418b14879711ac0b443c987261ad21e3c96312610efe6bc88ba876f2c546bd824500b7360c497405580b60152116c22d0f7a34ac43b422b8b0608aa147c327051d0eae7398830875339cc42543a59ce615721d0c7731cb909ee2cf827a873f167c72e43979b36119a140c2811ae1093e1278d708727093c6b943859072151214bc839088d08b61168544819b033458a416782ce2c4a132c2650e19005600d8014852700841494171953205c2085c98f021500d619a803483a701441448296827b074c09e426192ce09821c1c88f0c5503d607b80f487032c3c005816d1c710ad62ef837a8457161c15a822a864f08b4223431f962a35ec122821880170c9c5878ca9045a132c360824f1ae6002c18f86b50c8e35942328d6f097e1b621b8cb151af211c410c400b801635cc2c343279a2e20e4223824f00160c9c6b98587063e191c35a8d65097e2c3a1b5c9670eb50d961408d65001635c42c3435b855e0a6c3fb41478ce2051c1cf8543083509665898289026a09621aac08b0afa078c37c434b8d3e2c3a19dca3508fd0b8617082e512750ce62b587b685fb045404687930ddd0a8e3408967120507de745856b0ad106863b287fd0341070e58a876510360bf20c7c2a30b9219c20aec73d163d051e338888510be1592092c08b014100ee01d81d7162900ee0f1833903ea2c342ad803b039e020458e898f038502060c78b1a80772c744c781df06722c4c3518b0d03b200ec58782a50702020433d881b0d4e284c0a981c30f2e02341578b1d03ae2c342ad853d03b22c6c1ea83fd07a6034412f80df00e2177c0cb88c903ee01cc53a8a8d028e144c092815d0fb2198c28f87da8673077c0ec8763054a2c3a196cb1b031e2302195c57307090ca658f83110d390c8e56b8828841f27ac10743218f160a9218dcb0d01160ff414a86aa860f0a9c1f0430581160f7a17dc45b15920d1217cc6a1004e1fba0d6c5550a6e0f520d5c1ad03550bb67278b1908e61672174c7290bfd063679585b1072505e60bc818c85b70434356418f87fa063a16acacd12090ad632388cc80532c4c0a8802882c3058458f42938036008c3e1428780522c4a066cb13163e116417c80cd02cd09f621a834a84af06e4086825684f7164c2cb885f1cb509e66ce84a31b0d094641c84268107) (ReplayFast.packedGroup 6 0x4c58f850908560554113819d0b860d34144881b019a2c540f881ef06520592041cb150106059c02785ea80af2c64587869f0fa9004e0578b21002607dc4c283330a1e2c3c4b3869f02aa0114113819d0b860d34144881b162a0bfc0fe804f055e20045db8717022a021c58d8ab100ae24c43cd8a15139e1352043cb1507fa0cc402385eb02cd01c61bc80f480af259c34f85670f5624c2009c0af16422c3c4b3819d03fe02bc59081f7161e0674384869f12ce2614272804502aa004c2de85b70b860d34144881b102e0a1c0fe82af10022edc40186db037601c40df84e5008a0ccc1fe86f706fa0f0c12f838b07be1a44043856d049a0fa406882390462015c09a8a0f09e501c658d8ab10ace24c449b87ab08be24fc3cd825f066e04fa009c0af164207dc587819d0e121a7c4b384e5008a055408d828b039a0d340098289102e06ec143820f055e200c36d87170382045410e820506662614272804507fa1bdc1be81010786097c1c883df010e045c06885ad00de01c40e484510359087658d8ab10ace24c449b88a1114628540fc845e841f2c3c0ce80af164205541458b0f0d3e259c3fb876d0ede1eac49841ff962a1d940e682a50b86010a0fecb0f033a1a7c4b387f70eda1dbc3d5893083f3097c14e419d8d3e259c5118930802707dc58787090d3e259c1998985100200243968a3b0906221c58d88170eda1dbc37b89370f5610743ad825f149e185c58786f5045e16b402b819d002617f20fbcb19161e226c30341f39d7a3a7c75341cd961e1a7c03d40138cee004a0e1cf3d1e7e193c253846083571d9440d82b2822319443ae8110825f393458c8813025d06a620281dd096e289424781a883430b4c03581e68323206c138418f9c86395c0c7417388c620da0b1c0250046104a098c01b003a104a097c86308c60e8208ec09f0bbd046e021811996421dc431841118fba0712071cb1b03c60b5c19640438086075c58a8b0f161a011402184bf01c613940fc40e3962a2c3c0718111163602a40b9411181c6035432b898515ae0de407a87ab144e28943528a3314a6068422782e113da1f0410e410189ea0ac2071c0430232010c0718b1b02022c3458c8b0f0d3e2c7c19883fd008a076440d82b300aa046c0718e8b0202393c0218381163211cc2ce834f161e1a7c2f781fd1a2e0c2c14b839308e209e413488130872076458f82271e9e3cb4088873308f23df44b3869f1d9205b43ad86550b5e3c5c13380a90d25046e15282f903e6058a08cc1d71629027e04f8b0c8203115458740e3963e010c0288119008611c414b8b0f097e345c185839304f209a40fe81d9161a206c34f82b30cba2c7c0718b19044e3d3c2398e4f008a0e047648e9f08de05b44b384790e2a38e44988f7d07fe0b4408988a10f561d8c02a8e89064207ec0804119962a2c3c34f837716320eac136811116321a7c58f83ab04da1ccc2b3836a82030cc41f040e386ee2c3a06ac803146e0dca021c0e3023a046c58780d5022e2c340218101162a04c434f85670e1203d41a688170d620d4c4888915089e1acc28a4117949e28cc10741018c4e0404097849281ab038c587862916322c3434f8043163e035407181190d05035658a856712ce0352071c0e3161d040632e892a81c7010c2b380e301ea1a7c58681010d3e1d940e68ad7054a0a2c2654101962a04c41a688170d621c244c289670ace1a7c55882f1059a244448a82df0bfa1acc3798501137e233c15c40f58ec6142a071c377163e259c02185670d3e2c340288b190a2e038c58f804300a21a0c3b28b0d0d3e206c15981cd1632145c4b38567008a24c438a87ab0ec60ffc23a84d305f206c41f586d30c3223c40f340e3962a04c409981ab05120d3408887330eb50356098805107560a241a681110e661d6a021c0f5008618a45874043961e06440578f7d1d1603d407f810104fe138c71c8e4f19320a5c08b811b01aa345c18583931a7e070c45e8465161a07fc58c81311b4a23344198863070216741a78f17023232f41ce80510c4e1a7c4b38d2b01c63d3c021813107560a241a686230e6619f43ad40439e56393c07f810104fe38e465480a9008635ec32a841b1d2620fc75685a903ed038e5868b19163601141fe815509ca081419982b5056206ec365837d010e038c1ef806f0e9907fe07a80a91629070e695825081ab28ec06a418d892a1af207ac0f5161d04c601385dc81eb03d444d860681eb2c340e184dd1a56064407a81471a2e3d3c3268da5015e3df416484e3031a2c3434f81c309ba06443b2865710360a940888130831b3a2c58c84731c72393c14b8d33118a0f24466883310c63c5c1c0859d069e3cac1ce8251086a19547648266828f28ec19741318d022b5c019813109460a842f340f5852e193434f8b0d038613746958d33118a0e4c6d28191015e3df4164898509c62c6c74583811c7201440ff8b1901ea295407988671a2e094445e8465119a09ec1a7814714aa1a7c4c284e106ad051e21a83a104b227c424a85a51d3e32a47458c99052e19346958d33118a0e4c68b8251117a11944668e39086a0e847558f17073a27bc4f884951126051c7608e93056e3a9c75e82cf031a3b24106425989e613f417d84d109861bdc12c825f069a285c02b42b582aa1344261861d056907fe2728155130a)) (q (ReplayFast.packedGroup 6 0x153c0ab411b8e9624da07fcf170a9e2c740f9811b1d4e04bc08380ff031909362378750841f150410742279e2e1922098c1630262096a0dfc1bf1d4d05d631e81f308de0932097c7a7025d04fe78b8043027d04be20f8174823b393458c8227045e118c3294119825e047408c426988fa3caa0abc5b10f4e055a09fc54f027d06b62a787a7035906ee58e8f17073a04bc0abc8510233036c12c80cd051903561d4811902ae153c74585b108de06ea024c1f30f4e0464753854f0092035210ec46f043904fe31e87a7027d06b6428812f0359063e726818e835b040412c81ac84cb393c32940d5825e047406a413f963a3c5c1ce813e83d72c540f582bb096907fe4198653075204640ff854f1d1616c4237826483ff22cc11c81f303fd08ee2da81a90475055e1d488b3047207cc0ab424d9d1622ca11dc24d04760a3211cce9f047107fe2a781fe827f16c409f41ff8b6207fa0abc54f0f4e055a133c85104b105d647685b501b60a340668175035106ee31e80db0f4e06ec146415790a204bc06ac0d504b2055a132c63d03ff036c3d382990377214412c80cc82373a9c08d87a710a206ec06d8299019a09640d4859103fe19220b7c3fb055205ba12ecb13064e12620d4cf49035103567a380d484b33d1c0d4424d9e9e123206dcf4f01b504067a7810084773d3c2b8411991de046211cc3a5023108c61a78118845f23bc2d14227874a168a10ec3a50b4905ce11d817282cf10ac0b3420f87b62c4a006c023001908364b1884f126103b626f80ed07a1015602a8b1283ff0fb435e41fd964207f425d414d824e05320fecbd30959012635e804903ed07e64c9842e83ef15ac2f641f39232046a0a6c10d029906460c88b0e83e336942238360839315840e441ef85aa2c52059cb190166079a0e4c5190221070649783bf072d063e0c78e92837f0e1474941739c9a2c640b98284837704bc2da81b1873a3cb20d6c0eb051904fe4288f4f027d06ae411896f083106a67a7844483130ffc018400f801e023a0bacf170c91059e21b840682c32c7c099859b08b21d24430401380262c720aec8670671055e066828c828f23cc3a287aa80ab193402a413f81b63d1c14c84450199047678f811c826b172c7a2412f8e5216ca08ec7291e6d046e7568ec282333aac2d341178b061622080cf7b0b7503ae7bd857681b73df42dd40d59efa15e2066cf7d0aed02be4988189126501f63ba8b1280cf1e44033807c81130b0c044408788622c6a00ac3ab162500360068014810717ec58a407182ea2c7a01ac00d0069015e235812e80ab0a3c462405389f20d7a021c34f0b4900e658f84330651004e009816d161d00a61c480388027014c399873500262c3c4b3869f0ace1d6a009c05508e6010c00980530e5a345c36088f507261ad40ab80450c9a1cd43998d2b1af62c5408c8f4f1c72002c7648b1b1d160ff478b8057163e3cac1ce80af1efa2c3c4b3869f08aa24c472788a50b3a3264023834f04a232a445e83b71b0620cc431826f1d26195413282e90c860aec014405787fa011458a851706622c3c4b3869f0eb624c43b7867d114a011c0418289056605a4250811d06f5015658c8455161d014e0218b150232015c45288a11146226c4168b19161e1a7c2f4804506b6021c55885670c1a1c540fd880d07fe04d40298055071211a445384f903f1015600980571136393c71c800b163211cc2ce8043162a229445088a3105a2c3c34f808701aa1c542b3840b0c1a1bb41ff893f023217a4022835b03f6203409a805300aa1c24558835b008a238402385030e4a01c202ace89069e02bc7be846f0c9a32a41938d2b1a660f741c986b51e9e3b2402a8027088e051c4668d17106621dc43184350b4a19547498ead1d821e9c29f82cb03e6083202ace4f1c72002c58c84730b3a3a241a7846f008a19341938d2b1a660f741c986b51e9e3b2436985df029205446d28147119a345c419887710c610d42d286551d263ab476087a70a7e0b2c0f9820c80a72c5458f859b0756013c047881100aa014c069408f963e178c19481ce810f2c3c00980571142228c416835b008a010c58a869f0bd232a444d8b19114a04647648b1b1d160ff40238087162a04cc2cd851707560cc4041804f029e0a7c40882d8810f2c7c795839d015e26147be8b191e2e393c71c800b08e616741a7835b008a19341938d2b1a660f741c986b5162a17a46bd8f4f193201c44008d1710ee22f41db8d831066218c1378e930caa099417480290c8501c62f484810fe2112c32580290352079a02bcb0f12ce1a7c4984043808601c4021873302ae01143b28057114a1d8c44d88f306f21d1433f8b191636023428b83fd008e2c3c3418967103606ac04f816901a206c431f4071963e01c458d83fd15ae261439980450eca015c3b18a1b11e61d14075808d161e1a0c05481ab02c20574068885b1139015e58789670ba9010e04387650232015c1bc8b0f12ce1a7c1bb82a5039a24c458c805100861eac28b8273090a2032043cb1f0cae01143b280870f5623cc1bc874504ba2c6c0478027054a2c3a043cb0f12ce1a7c498405780ae01143b2811916362c3c34189670d3e0a940d581cd004e192c0288043011e036c139869906b2177c00286c3126211d43d540578eca05441528b0e8027046402b8b0f0d3e) (q (ReplayFast.packedGroup 6 0x75c3458b1d005a2c6c54c898f112208dc33a8a39109209e407d809304262c4c0ee89c10be614e40b04089961e259c20485d0806300b458d8b1d0062084203bc29500fe02d40694031806222941f28b0e80632c540168b1b163a263c03b84f9082a00c458e8679029a2c4a018c031005a2c6c58e898f1532243c03b84f9077a097c45381bf09d613d458a82ab161a2c4c0618b19054214b42b78533161a0a9c58a81d7005a2c6c58e838f07160b4c1c483b10bea1b9c04440c3805e2c744c7889b082e07e43e9821880ef01dc3508b1d005a2c6c54c898f161a243c022803106ba097c1de835f08d20aac1538b1503ae059458c838f05420e2c1c683b10a5a14cc2ba856f01862c3408682571625030e1698b130bea0226044844302f60422044c38d07162c542fa808900de18b43484077963a00b458d8a99005e263c586890f008a00c41ae825f077a0a9c03b8b1d005a2c6c54c898f161a243c022803106ba097c281835f162a0e3c5868045054e1b4c169871b029a2c4a03bcb1916261b4c06c40738d3e1f843ff81ca80db2c7c38d810f04b6122a035cb1908e6393c71c8d65064e093c18f88cd1066218c58a82451af608b4312881d0ca622cc12687a710a22c340d4821d0a9e21dc035864904763d0c0e1813480d72c642398e4f1c722c54122881d0ca622cc6b2843b0ff211bc3084063959a1634545405f9d3e11bc4574031805a2c6c4a38715161d00b658782ab005a2c744c78a99161a084458a8535022a243c19e83fd03ae0a9c2be82930062022c02f815906ee2c64031825f1042066445287b080c72c341fe8b1d0892018c452874b1265017e155802d163a263c5868211162a14d419e82f512ce00dc1bb8b18806f2c341fe8115163a018c08d4031805a0aac586808b0afa2c7405081d7044100b658683fd005a075c062402d85562c342be80e101160a9c050805f005a2c6444d8248805b2c341fe8b0d055615f4070802d03be0a5404580fd00be047c1eb806d03ce0104155802d03be15f45868295011603841eb806d01fa0cac0438183023e079c587803101a20f3c01b81fb00ea01dc06189670f621d6c450867d162606d40a4405f85561a84125402d805a075c062402d805a0f94587402d961e1a7c02f80e1055600bc586808b0afa2c744c788a51122226c45188a1063a2c4c1fe83d5054e03bc043811f00da084c10b825f03ce06641698115077a01cc0d38041009a0d7c53a806b009a263c08588870c2600b40cf81c706ea088c3f0817b062a246c486406b80d6094c0be84f501560a1c28d84050189017e1558b0d0116017c58a81d7060d03861558b0d011615f42ad80e101420a9a070c3ad0ab608a42a882ab0afa2c3458780c507ca1d0c22a83fd114a2c641538b0d0116085c11e86ff060a084c58980450f4210a4023835f02b203840c584050a360a1a0dac289057606d2125cb1b01160a62110c2111629072e0e58220805f00bc062cb150efa2b34062411f853a0f5a062cb0f0d3e0312017c02f16322c3c1a58788805f2c3419982ab03ae00bc58d857d023e1d0c587402f96260d2c05688d705560024153815506960ccc28781d7005e237c2728205021a14e40ac82a10c3a115c0cd824b0559047e1fe82a7023d032e06583d08543075c1c783890541070e0e182c08557004c58642a9961e0b344b3867d0805064605488890c45059622a8b0e80e32c7c0388164827701440c840c5962a2c3c062813a85470a9c086833f07e61f32150c3b1054e0b6c0ac411f8482047a101c2a702aa0f8c101401b80360084011815881472c844c780a2850b0a54155421195322b34108425794760a12040cb1b05ae02020fec64d162505c64c28b1e81bf1b2406f817083a3077c59081d903a2095c0fe40ef9636161410b80ef07ad0a7606f8086853300c4043428f912220d45874257959a2c52070c3f701c20f34068403187ae00c403686ae84330f1c10642118efa199a107cca904ba1894193824f0c8e2c3c49783970f3e11841074131874204c4431420f9952083a098c131123907264c28871069213e4298419989f20862094c4670391028e5908acd098d016e58a82451af63594193824f063e016a02fcb1300be2c3a04cc0131619017e586877d0026022c40d869f051e2b34094805f021a084404c80a280bf017c0cc41ef858e173a051c013011604344cc819901461f3412b81ee82532c34009808b163e04a428b881b0efa2b3434f828f05460c5414c80a3163a15f40fe4299884e121c21b84ba851f0abc14a87f4851713e451c8219947601140bc41a99c7211cc005859c807b093c3238219007a09d202dc22d00b5040647685b5020206a4146427784ee281c22086fa83b70c6c01881db07ce079a0e4cd65125e07240e04285854e13e402285e0807f00fc15f40d989f20114234845301b20d7c14285e0850f2cac3e384eb03250a16086849084ff00040c8427990ae21920bcc35f05a6043436881790435014e51785ab00a509c602b885f10c508be239822e84df010c3a8854f0f4e16c442880db04b20334146424b928e092a136cad7044d08e645c84731165089e587869f027506a60758227035106fe58e89950afd06b635e88bb037d004e0098b1282eb0ea411c81750359096e0958424831b0d9c3ea41579d92167402b82310c7a) (ReplayFast.packedGroup 6 0x2843e180030dfe209423981c5005611cc58d8b151d3e09146bd839d07fa00447458075055632a46b28825162634ac1938225026609d401e8139016a03cc35b8f2b0c4a0f8405f8e4f1c7224bc78b8da5001604a2015c02b043e2c5474f82451af60e744c2857d011204e403c81cf1d923c5c02582ab195235945898d2b02360c9c15d8275007a03cc39686b71b4a18941ec8e4f1c72233406d881d044609a4084402b8116079c4c28b130e5a0f6401580d080bb345c360824f19520c7c02d822d057a189402e82ab16360d54008821f0272073c0258b1305860264045857d03ae0a7c120816f054208541838253047a0a1a02ec15f162634ac72782ed009a07c443b8015103a10ec7958057026a08c476480fe806f05b458740198032081402e8b0f08e6006458a82051c9e035c68b8099161a2c7478b8d650d82093c18f8d7b048a045c0f888cd057a0bb40648f2b130a075c46e869f12ce029c74480c3006e14d2094c81d021d032658a809903e23594360824f063e23341ce846f1d3e075c76482451af60324744849d0a9e2c3c65488dd0d3e1a1c1168e3910c6189431e881d0f4e194c01780fc81af2c54102801903ae035c3968f2b0b36022458e8411130a28ec51688710c2a275c4ea84d50dd61eac1308b0e81af0a3c72780d7161a026458a81d70afa0ff40618063075a011409e82a106020d8a06bce89014f06a471c846f00323a7c58a8ec908e607c401688cd1066218c07d40939aca1b04127831f08de3a7c7648b15048a35ec128809304ea04a445d810b0c4a20cc098863c80bb226c0c683c70ba62c7201ccec9162a09146bd846f1d3e3594360824f063e233441988630c7a042c02f88b30ca62074185862480332c540eb8b1f014e006402e8b0d02c200e4099859b05ba145c044857501920e6409f8b0f02ee09f4022829f0c1e0c0402783af02da06dc1da82c306121a44131836280332c341538175163e2c3458a81d7014e166c044816105ba00e40b280c9161e0ebc38a83b307fe006406b809482f31a7c3f94177928e1c520bacb1f162a075c2cd808902c20b7411a8b0f04120ec40c4871482cb2c542cd81d700fe016458782350e2a08040c483b082c32c641bb8b0e82af2c6c2be842300d1035615381bd11a9020633b8b0e802f022c1518b208023004400b808080ef01dc5864013852a004c322400f82ea003c06a414b8026076a0a2c1c916190506075817881bf02e406f8b20807f00fc586411d845e047209fc1d7001e1d7a09cc3ad001e17c209ac239031d04a66b2812881b708ac17640cd8b62218c06d863d051a1e9c13380cc825f16c406d8259019a0a32095cd2b01320d9208dcd2b01323594140401380262c32075c01316190336075800f01990466007826e81ff003c07f410f801e055a085c00f025d036e00780da8213003c0ff40fd801e0462024c00f009103ee007813e81c3003c0dd40d98d722c82064c00f030d0316007840e8187003c1b740b990de2c8205ac00f0649029e00782e68113003c291406d8f0e2c82035c98f1641018e00784a88077003c18140318f0a2c82017c8b300bd00b614b831f049e02646b2400f961a0a9c0178b1d131e00b458d8a9900d6003c01886eb00da1eac35187870c260a2451d872d08ba221c0318b1505c62c341558115113600ec34588a516260eec0448b1d005a2c6c54c806d114622843eb4089963e12d41a3813301720d440bd849f0cbe066c17e853908420582007cb0d00620454036889b16322c744c7802d16362a640318b1500d61bac3d581f50112003c58940938d8209d43128ec91d3e11bc12881ac801f2c7c01a800e811301b458e802d16362a6445088a30fad01b60178b1d062e01ae0178b1d131e00c408a8b0d054e01ac0ee8089113601b2044cb0d145e289442b870a80db00b458d8b1d1532022403686df163d01b658c806b0a2e2c4a035c02d16362c7454c898f01122a2c0498b0d05560a9c0188115159a2c540eb868b08b6011405a88a511362c64035825f00da2c7c053802d16362c3c4a38714814f0d8c16982a102560c1c29d8539091201fc3938429014d01b60168b1b163a2a6404486de80d700b458d8b1d1532022436f80b511362c64452802d16362c7454c898f01122a2c58682ab054e00c408a8acd162a075c345845b163e030c0a584cf019202d4155802f161a0a9c0168b1b163a2a644c780891516226c58c80c30296133c0628ec907fe3cb458f8093006204545668b1503ae1a2c22d8e891e2e14e4036800300d60b7c413406b8aa632645868045054e345c0698447161e32a4695806a8193084c27486ad104e08fc064806d0166178c0278b128193000c16f40c5961a0aac0188115159a2c540eb868b08b62c740168b1b153204e4346836d042605dc29c81e9000601b2061cb1d161a00c408a8257162502d60178b1d131e2c340188115016a215c5138257162502d60178b0d005a2c6c58e8a99131e0224545809305560a9c0188115159a2c540eb868b08b601143858197144e28bc5898141037a177c00280b504be210c36f8031005e2c744c78b0d05560a9c08a870b144e05045898b15163e0f040998749019210cc29c866909d220240e788a7066a030c58c40b5963a05140a5819f034a1c6c4e08276812700bc58682ab054e00c408a8acd162a)))) (q (q (ReplayFast.packedGroup 6 0x2c4c0268b2b00fa141413984050091012e58d833d007d012616281ef0b8900ee589851b01e206ba015c0eb163615f4586815b054e20945898355006e022c1fe8045075a0b5c19e8b0f005611540ab8b1905a60c040278737008e13ac27a8185007a06843418b150486146c1bd402b81d62c6c0b78b0d06aa0b5c1d68b1d0afa056c1538825162600dc04583fd008a2c3c22a8b190602013c023803d0d062c54015890105420904182823d163e1014129847680730cf40064037962605440a9814f10ae2c3407582a71636022c1fe833d001a15f400882d701c6047c0ad80a100ce073c0be817f03ce07d458e8039086e26144c9803b163e1eac2cd8933006e2c5201ccb0d1c72002c6d280eb1aca345c360824f1636022c153833d001a0ff42be811f008a0284654822d0c8e233413d8b0f1e2e2c7403384130c9a3a2c74f8967007e06840a0864101621a0c7648b151af60914312881d073e0e84025859b026600e414d88b70512393c69584a10ca621dc04088b3087616443fc804880972c7c795839d0dfa09940074039817a1b3426d4031846a0d441058127032207a2003cf2b0052001c587800d11ba05dc0188039082215f4294804b1626003415581d71082011458e89851d123a7c58c820500a60aac6b28d170d82093c58c81f1040a11cc72781a91c7211bc47a8647119a20cc4318ec901f5012e0068029055600e42ba8411006200145878595000e2c641d881d703ce012c08a820b163a261446e8177060e01fc589813d04ae053418089f3099e097c36b88a709620e2c25985f5013a025413682f680a728ec438818b10422294290404b9626043458e898504ae10544f9814c8073001400682ab03ae19aa018c00d000a0aac0eb852b0cd500a6002800d0556075c58d857d0cd5005e144881b068d001e1bb8b0e800b00540118017163600c44488b19000a2c74465800d0556359468b86c1049e0114025846f1d12393c0d48e9f093a001c1c48e390052058c0128b131a5623d4587864d0c8e05dc453886900ba014c07a867d0072145c795805904a2119a02ccf17048a24bc41988630c7a0adc0708ec90f4d00e60fa817b1c9e2c640b182ab019e0144027816900f6073c3f2827d1b4a3cac01c40539122011458c838902ee0d7c27c88a704be3c5c58e800d05560a9c0bd846f1c9e06a424e8163130a23e40a180cf00a2013c654807b00b6014c795861504fa10542678059039d017658f859b0a2e039202cc11511190016025817b002e2c6c0038b19006222441c480290046009400682ab0e5a2c4c02c8b0f02ee1c240328005054e0114453812d10d20d7c12f80c709f223e40c58223009e073c0fa805d09d100161668b1911220e240028045114e0d7c58e825504be13e447c80c1030226140f480cf02920cec14481d305521b1436384c10625019658c804b161e00340eb8017163600a40188891000e05ec589805900ca1cb458c8023004a166c28b813301662c3c028870900f602f458e8985012e0cec4eb89d5121a240c488891506a21aa43f081eb0fe501967958d2b08de3a2472781a91d3e127401182cd02221c24396817b112238e445088a302c600341558937012624fc4a2878b15ae206c34087fb12121ffc48a88d3089e18e40a3899d08fd0176208831280b32c640118025163e0b742cd830f0a2e04cc21b80b309be2c7402784a514760bcc20a81f51115014e4488e391066218c31e82b7025e214476487a680972c640188891071200a400b8b1b0096005c58d8007163200c444883890052014c5be80c7163e115c0d184f90e5a11744c28b1c80a72c641c4802907722c4a025c387018e229c0bb8b0e808724740fe88ba800f0034018889101f228545108b19071200a400b8b1b000e005c0218b1a800f187427285cd008a0fe422b8937163a097c063817b055a141c26184c90a1a133458f813f0fda237c1238007104210540d38aab13d60b92021cb1900122c4a018c029002e2c6c0188b190712173449940318052005c58d8b19006210b446b8b1f03ba2c6402183890e5a2c4c0d18b1d168a0114063898500a60c32018c017163600a401840438ed22c72018c0310eae2252018cb19071200c415689308063229c1ff8932805322944988967161d005e00b8b1907fa229444880470089005e4988967161d005644d896312610036006803100da1eac1f28b0e801b103408d8b13013201d418f8d7b00ba09140958d2b161a0a9c7648d650c9a012c7278b19163e3cb428b8133161e32a412e8625125e0af41768b1d00d6176404884ab16363a2c20880b907fa005c78b800d0e5a215c68b840510ee22ec48e881304e201e4321815903ce07441f68da5008610ec2a7813503e61e9c64c817303ee0674080400d81322c6c20887cd020a0ff405c8b1f02660a9c02285e9002a020c027804d00b22c7c0998155066613942ed8071005200342ef405981b2019402380df00b20c0203ccb1b163e0bd418780ec80cb2c6c1fe815903ce075403282ef07a101d60518b1c80bb2c540518b1c8097226c124403f9632226c124403d8c82034201bcb1b01160ffc01f86828057011458d83fd0056011c01b402b96360aac04583fd0afa2c54149828b1d3e35ec6b28245022e0c144c280a1104a3a2c3e181c500ba2c6c1fe83a7162a15f404580110556) (ReplayFast.packedGroup 6 0x732002c017000e000c00d80b304462c7c18a8805001d000608d8d2b0016001c58c80030556359400d8b0d11ea191c01680010e661cd401e802f0026215c50d800d05562c3478b864d008a0a9c68b8007163211cc72780031aca006c13e8355020a2c7c7958e8900560354025839d14a6293c2ef8e39035211bc764825108ce070402b8b0f0d3e149400280af128a35e42368042805f0c043ab8037008e007c0244001961a011400682a7002e001c58c8003003600040fd827d029e0da40828b1f007213e406a804b130a051416981e70c76229445088f3005e1d5c01888a680032c3400b800b000e2c64001801b060200fc0058007163200341558b0d1e2e046c6b288f50c8e0a9c2398e4f0036004c00e879f021a029401c88cb04ae369414f8153119a08ac00088a306922c7c796808f066235e474f8e890c4a11bc40e810e8003002c58682a700720a7c00080a500060c84587403f85a61d5c01b803f009a224445380310d3e2c3a026c9310d3e2c3a016cb0d001a002c0038b19000600b40268b0d001a001c58c800b005a011400b800300361ccc39a803d0eae00dc00f8049008e0da427c801b163200f416980130e661cd45868045054e09f40828b1f0056012c20086890bbe23cc01788a7128e1d5c49b404d8ed2224445088a3009a2c3413e814f02e202da026c04d014a0c84587404d802e002c0038b190006006c58682d30eae00dc01f8457114e13e446386a30061012600d800716320b4c00b8003002602cc1118b1f062a201407a404780a2013c13f81ce807f2c6417584af019d00de0228b19034201240f340318026251c49b402f819e0ab409d402d808a2294180827d06d2100458f40178016001c58c8013161a077400b830101621cb43728b1306860d041b44017962607740038b19001a145c58f8f2b073a261404b802f000e2c6428b8b1f130a012c5868045054e077400d801307fa011c01680170bbe23a44758a2d104200aa017ce89005e1a7c587402f85563c5c08d8d6511ea191c68b8b191c9e012c0d48d2b0c9a11cc128846703820174587402d83ba001c58c80030036145c58f804b130a005c3448a2d145e1ccc39a878b028d005e586804509f2095c458835e801f28ec09187ab0d1d002e587869f001622844b3893080172c3c34f81f500161eac4b38930801707d409b8003161e2c34022801301ee0c840bb8076800f1f5434f8b0e8007000c01f869f161d000e5898013161e0ddc727800f009638e400682ab162a091408d831f1aca35ec6958ca904ba1894497883300362c3400580070176005c01b801f0c8601040018985073a0b4c764847308de1c540bb8967193224c42a088a500860d8c1af865304be13e478b83a9043a3a7c166854f0c7a17f43d384cf01fa0fbc01740178d3e2c3a007c00f0d3e2c3a007cb0f161a004c58a801b000e0b4c58f80370faa393c46b81a91c723a7c00f8643009a003478b85171e5a3b2423982ab048a35ec6b2871512ce3264498802d114a088c18a8ca9073601542c88625125e01741ca800f121620741a881eb1b49001e239800d05562c541228d651af6045c0eb801b003a08fc01e88cb002e001c34f8b0e800f2c54093800d047e00740eb8013161e001c16689670b36016c018823302d5005e58f8f2d068e3c5c5878ca905760ddc34f83271b4a005c1278e89063e233415e82ed00bb3b240098e9f08de1274343854f0199016e58a8b0f04162c4c00681d70026001c16684fb0b36040c018403d961a1cb415388570071001e58a8b13024e004c5868b0f000e0b344b38233052200c201bc01b161a00140f3400d8812003200dcb0f00362374009400f9026003a00dce9f0ce60fb4011802100262c3471c80eb008a05dc6b28085054e32a4193824f1d920ddc02c86e71632393c64c80d3007a11cc0d48055088e1a0c32388cd162a00dc343801b0ca604742be8b1d1e2e0ea42a78e890c7a22cc3d3805f01fa06c4085401b83ae006a025c0130706012c09b8891069228e458e40578ca622cc02b811880b31a7c00640538afa056a025c0130d46235a024c0e90d0500ee04583fd01b9006604c82a705a61b9c0068085071e0e240228b0f009205dc00c8b0f01320a9c373800d010a01140bb803d0e9a1a0c58a81d702b214ac03740198e9a00f400c8683162a075c0ac852900dd00665878045054e0814009801902ee00ea024c2a70dce00340228b1b07fa15f41508b15013e1a0a01dc03d0d0500e608688e6801f194c0074037962a35ec1414017961a001404c81d7161a0ec45878825002e0abc0bc402b90ae1cb40cb401380260e8c58d401380262c3c35087388027004c58d8038802700dc58680eb054e2c6c045857d162600ac08681b90026028429a819503b22c543378b0e80572c340758b1b06aa0a9c04583fd008a00ac0eb81e5162a012418080470075012658d8b19067a005201dcb0d007a1a0a015c0eb163615f4586815b022a2c745898355002200dc153808b07fa0114015808707ae047c077806704be079c00180610076018c0628437087a2c7c26b843f13e20c641bf804b0342039c1f8403b961a2c6c075808b054e0ff42be802b023e019c07780370096079c58985df01d62c3458e82a7104a01140d0864101ce02ac01d84f50326215439680b103ba10141e9403b8076)) (q (ReplayFast.packedGroup 4 0xea005c009161e1a7c40d8681161a00341e5800a801b2c3c34f801480172c640018b1b0116008c012857d00022c4c1fe82f50666032c3ce40098016000458a8009163202b2005cb0d162a000c014869f161d002622a8b0e8007000c58c8377161d000e00188a5162600040048155161e1c5458685cd054e00e400c400380062c3a003c5df0405000658e8001162500162be812480071a7c4074001800228ec00580071632003400188a506021a3c13e8b1e8007000c34f8b0e80072c3c0068003000e2c6400580170002006c00285df161a00dc00f800f00562c7c00e88cb04161cb4009802d0ef21eac103816703da185c0e782df0d02259c188890908b6026a016cb0d0556043440d876700a63a2458f8f171e5a082c396812b023634ac58c84731aca0a9465484ff193209746bc820f0c8e0af4176805c80572c7c155810d161a0a9c351877b161e206c24b866d0ece00d41f0808d0bc60c441e2821a801f000c000800f0d462c3c4c2809714a61dec396833b1476004c40d87fb0e7e01cc4f68414803f00341558b0d0036000c00380170002001401b810d0bbe0a9c396801303c609f40a78121163e06cc4c2800f06762c3c14486a30ef619b433d81ab0bd21fec046860100e61f3c10d4005800e2c64001801f004a0e243ab800500a2) (q (ReplayFast.packedGroup 3 0x1a0440d849b000200cc0548b1d000e048c56b80030556057449882270226041c0f0878b04d6180c31983f50cc50006000869f161d00060008b0d00060aac58d83fd0116001c0058009161e1a0c40d8557000a1cb40034005850a00140f3864100821b8c006877680032c3400182ab1636001c004857d0022001c37380010556003c58c8b1f0856108c36e401180d2004434f8b0e80232c3c40d8557054e2092007c021161e002440d869f161a003c001801116360ff4045800b0afa009c14a814a801f184c24b87790419001e5868b1300021394005800900062c6c15383fd008a001c04f8682801b000c58d8027052a) (ReplayFast.packedGroup 0 0xb0f00b22c3c34f89670012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080008840000080040001000000000000010044020000020200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080008840000080040001000000000000010044020000020200040000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080008840000080040001000000000000010044020000020200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 53, 77, 86, 90, 100, 156, 174, 187, 210, 215, 219, 235, 250] 0x400080008840000080040001000000000000010044020000020200040000000 hsat ?_ (by rfl)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j6.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
