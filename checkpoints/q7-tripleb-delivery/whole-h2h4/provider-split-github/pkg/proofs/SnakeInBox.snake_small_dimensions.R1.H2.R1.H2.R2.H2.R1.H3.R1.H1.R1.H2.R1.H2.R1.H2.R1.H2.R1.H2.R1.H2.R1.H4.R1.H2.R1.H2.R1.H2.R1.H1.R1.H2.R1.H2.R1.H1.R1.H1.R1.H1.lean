import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x165ec4298)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1c61ac32863) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x10b139) (leaf 0x1e639c728e3)) (.fork (leaf 0x19e2bc4888f) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1de33c6384f)) (.fork (leaf 0x10a16f) (leaf 0xc4581300))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1de39c678af)) (.fork (leaf 0x15229c52889) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x10d1bf)) (.fork (leaf 0xe21a433829) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1b627c4d88b) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee35c63897)) (.fork (leaf 0x1021e434859) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x153876)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1ca19422825) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b635c69853)) (.fork (leaf 0xfa1d439855) (leaf 0x123896))) (.fork (.fork (leaf 0xe615429813) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1da2f4588ad) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ce33c638c3)) (.fork (leaf 0xda1ac2682d) (leaf 0x11a804))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1c22844f821) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f636c6985b)) (.fork (leaf 0x20220438841) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x2023f47a8dd)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 51 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(bitC h 27 0 5 (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(bitC h 30 1 0 (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1706d929e)) (leaf 0x1822e45a839)) (.fork (leaf 0x1ca19431845) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x340580a012223846010) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1a233c48851)) (.fork (leaf 0x1e61ec39863) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1762b4558a3) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1c632c61883)) (.fork (leaf 0x1d61b43582b) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1da3ac718cb)) (.fork (leaf 0x17e27c4b81f) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1f23646b899)) (.fork (leaf 0x1f61ec3985b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x188f0a2ac)) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1ce1dc37867) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1de39c638a7)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ba35462855)) (.fork (leaf 0x1ee1dc39837) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1622bc4782f) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1d633c658c3)) (.fork (leaf 0xe21bc3384f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1da3ac5686d)) (.fork (leaf 0x16a2b452825) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19623445883) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x10915f) (leaf 0x6604c)) (.fork (leaf 0x17e2e45b837) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 54 7 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 61 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(filled h 37 (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x14e86c)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1c61cc33863) (leaf 0x420740c815))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1e6394718c3)) (.fork (leaf 0x16224447889) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xea1cc31833) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x2023c4748b1)) (.fork (leaf 0x1d22c454889) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2023045c8a1)) (.fork (leaf 0x1d21c434865) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1f23a4728a9)) (.fork (leaf 0x17e2844f897) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x128820))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1822c4568a9) (leaf 0x1458da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x15587a)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xee1bc34867) (leaf 0x20238440861))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1aa34c4a855)) (.fork (leaf 0x10c175) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1a232462889)) (.fork (leaf 0x1da1b43284d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16a2a4528a3) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x13224444809) (leaf 0x12c828))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x5)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x176ee62a2)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xd219422825) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ea39471865)) (.fork (leaf 0x1a626c49883) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1b6354698c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x122814))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1d62ec578ab) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1111c5)) (.fork (leaf 0xe21b435865) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1de3ac7186b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be3746d85b)) (.fork (leaf 0x1021fc3d85f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1e62d459893) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x2b7)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b22644a889) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x10a177) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17e2bc4782f) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be344678cb)) (.fork (leaf 0xde1ac2782f) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fe37c6789f)) (.fork (leaf 0x10f18d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x640a813024043084)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 56 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(start h 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x168eca29a)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xd619c31843) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xc658523e))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x2023c4778d1)) (.fork (leaf 0x1622a452889) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x2023045f8a1)) (.fork (leaf 0x1d21e434867) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1e23a4728c9)) (.fork (leaf 0x3343685d09c1362484501a) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xfa1ec3983b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1622bc56891) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x154878)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x13e2644b893) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e636c698c3)) (.fork (leaf 0xfa1d432855) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1da2f45688d) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x19231c62889)) (.fork (leaf 0x1da1c43684d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1662ac51883) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1f636c4d85b)) (.fork (leaf 0x18622c41803) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 52 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 77 [78, 73, 69, 93, 109, 13] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1736df2a0)) (leaf 0x1722d44c839)) (.fork (leaf 0x1ca1b434865) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1d2394718c5)) (.fork (leaf 0x1a625449883) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e61cc31833) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1f63dc79873)) (.fork (leaf 0x1d62b45588b) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1da3ac6586b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x18c7112ae)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1722644b889) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1de2fc578a7) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d633c6584b)) (.fork (leaf 0xde1ac3384f) (leaf 0x11d88a))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1be35c6789f)) (.fork (leaf 0x1962ac45883) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x79072)) (.fork (leaf 0x1ee2e45b837) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 55 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x16ced229c)) (leaf 0x1722dc54839)) (.fork (leaf 0xd219431845) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1d639c718a3)) (.fork (leaf 0x1a224446889) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c234467891)) (.fork (leaf 0xf61dc39853) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ee3d479873)) (.fork (leaf 0x1762bc568ab) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x19631461883)) (.fork (leaf 0x1d21a432849) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de3b4758e3)) (.fork (leaf 0x17e27c4d897) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1e22c456891) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x185703604)) (leaf 0x17a2d45683d)) (.fork (leaf 0x1ce1dc34867) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b235462895)) (.fork (leaf 0xfe1dc39867) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1de2c4578a7) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1d234464889)) (.fork (leaf 0x10716d) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x19226444809) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x4e01c)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 53 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(prev h 60 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x152874)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1ca1b432825) (leaf 0xda19426845))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e635469893)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1e638c69873)) (.fork (leaf 0x1d62ec5588b) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xda1ac3284d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1822844f891) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1be36c6585b)) (.fork (leaf 0x2022043f879) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x2bf)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xd219c32849) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1d239c728a9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1021e43b839) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x19e32c6384f)) (.fork (leaf 0x1de1bc3382f) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1fe3bc758af)) (.fork (leaf 0x16e2bc53827) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023846c8d1)) (.fork (leaf 0x15e2444788b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x12620c09803)) (.fork (leaf 0x16e29c4b837) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(start h 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x14d86a)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xe619431823) (leaf 0x19222424809))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1ce394718a3)) (.fork (leaf 0x19e27c4788b) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021c437851) (leaf 0x11f80e))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1de33c5786f)) (.fork (leaf 0x1722a453889) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x2023045f8bd)) (.fork (leaf 0xf21a433849) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1d239c64869)) (.fork (leaf 0x1b62ec4d893) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1622bc568a9) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17def42a6)) (leaf 0x1762ac4d83b)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x111195) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e635c69893)) (.fork (leaf 0x1ea1d439865) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1da2c45682d) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe21b43284d) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1f63ac5586b)) (.fork (leaf 0x16629c51883) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f636c6585b)) (.fork (leaf 0x12622c41803) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 52 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 58 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1508f0)) (leaf 0x1722d454839)) (.fork (leaf 0xda1a432845) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e63ac71863)) (.fork (leaf 0x13625449883) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x10e1d1)) (.fork (leaf 0xe618c29833) (leaf 0x121892))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1762b45588b) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x105147) (leaf 0x1f63b4758cb)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b235c4c859)) (.fork (leaf 0x1f61ec3585b) (leaf 0x129822))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1762d4598a3) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1578fe)) (leaf 0x1822fc5789f)) (.fork (leaf 0x1ce1bc33827) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ce31c53867)) (.fork (leaf 0x13225c4a889) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ba3544a855)) (.fork (leaf 0x1ee1dc33837) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15e2ac5382f) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1b633c6588b)) (.fork (leaf 0xe21bc2782f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x15626c45883) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x10c15f) (leaf 0x72064)) (.fork (leaf 0x1722dc53837) (leaf 0x14b866)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(filled h 49 (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x16bed029c)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xe61ac31823) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x14224446889) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1e2344678c9)) (.fork (leaf 0x1e61d439853) (leaf 0x120810))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xf21a432829) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1d239464869)) (.fork (leaf 0x17e2844f81f) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1ec3585b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1622b454831) (leaf 0x14be9051e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x184f022aa)) (leaf 0x1822f45a8ad)) (.fork (leaf 0xde1a433827) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1d239c638a7)) (.fork (leaf 0x16e27c4b893) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba3646a855)) (.fork (leaf 0xf21dc39837) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1d232462889)) (.fork (leaf 0x1da1b42682d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19224444809) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x7)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 53 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 60 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1776e72a2)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xea1b432825) (leaf 0x20230440841))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1da3a4728a5)) (.fork (leaf 0x16a2644a893) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1b635469893)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x102151) (leaf 0x1f63cc59873)) (.fork (leaf 0x1d62bc5582b) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ae324638c3)) (.fork (leaf 0xe21b43582d) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1c22844f899) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f63746d85b)) (.fork (leaf 0x1021fc3785f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1762dc59893) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x2bb)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xe21a433865) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b22844c889) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235c698c7)) (.fork (leaf 0x1021e43b875) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1de2bc4782f) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1de344678c7)) (.fork (leaf 0xfe1bc3382f) (leaf 0x11e80c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x2023846e8d1)) (.fork (leaf 0x11318d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xce19431843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17e2dc4b837) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 56 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(start h 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1696cb29a)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xe619c31843) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1d6394718a3)) (.fork (leaf 0x12223c46889) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1e61dc3a873) (leaf 0xc758723e))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x2023c4768d1)) (.fork (leaf 0x1d22a452889) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2023045e8a1)) (.fork (leaf 0x1d21a433829) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e23a472869)) (.fork (leaf 0x14227c4d897) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xfa1ec3583b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1622bc56831) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1816fb2a8)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1ae2644b893) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1aa34c62895)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x124818))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b232463889)) (.fork (leaf 0xfa1b43282d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x10a133) (leaf 0x1c23746d8d5)) (.fork (leaf 0x18624c41803) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 52 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 59 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 4 (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x151872)) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0xea1a432825) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1d239471865)) (.fork (leaf 0x16625c49883) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1ae35469893)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xced96242))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca35462845)) (.fork (leaf 0x1d61ac2582b) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f63bc758e3)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23646a899)) (.fork (leaf 0x1021f43a83d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1e62d4598a3) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x2b3)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1422644a889) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x106a0b) (leaf 0x12689c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ea3545a875)) (.fork (leaf 0x1de2bc5388f) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d636c6588b)) (.fork (leaf 0xfe1bc3584f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x15a2444688b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x610a212422843084)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(pinD h 56 0 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(start h 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x16f6d729e)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1ca1d432863) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1a228448889) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1e234467891)) (.fork (leaf 0x1e61dc39853) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f63d479873)) (.fork (leaf 0x1d62bc568ab) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1c631c61883)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1de3b47586b)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1c23646b859)) (.fork (leaf 0xf61cc3583b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1568fc)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1ce1dc33863) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1ae27c4b817) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ea3646a855)) (.fork (leaf 0xee1cc33837) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x17e2c45782f) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe21bc3584f) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x11e23445883) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x5a034)) (.fork (leaf 0x17e2e45b897) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 54 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17a6ed2a4)) (leaf 0x1762cc5583b)) (.fork (leaf 0x1ca1d432845) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21d439855) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1da2c4568a5) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ce35c648c7)) (.fork (leaf 0xfa1b43584d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1d638c6586b)) (.fork (leaf 0x14227c48821) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1be36c4d85b)) (.fork (leaf 0x2022043e879) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x110a1f)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1d21a433865) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1b627c4d893) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee3646b897)) (.fork (leaf 0x1021e43a859) (leaf 0x12781e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de33c6584f)) (.fork (leaf 0x10116f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15e27c4888f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd619431843) (leaf 0x18620c21803)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 57 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x165ec4586)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xe619431843) (leaf 0x15222414809))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1ce394718c3)) (.fork (leaf 0x15e27c4788b) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1de37c6784f)) (.fork (leaf 0x1021c437869) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1622a453889) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1101bf)) (.fork (leaf 0x1d21c434867) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1021e42c839) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1538f6)) (leaf 0x1f62ec5983b)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x10613d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x10e195) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e635c698c3)) (.fork (leaf 0xea1cc32855) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1da2c45688d) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1da1b43584d) (leaf 0xb4561234))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f63ac6586b)) (.fork (leaf 0x14e29451883) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1b634c4d85b)) (.fork (leaf 0x20220430841) (leaf 0x12b826))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x2023f4768bd)) (.fork (leaf 0x1722d4598a5) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 51 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x150870)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xea1b434865) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e63ac718a3)) (.fork (leaf 0x12e25449883) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x1e61ec39853) (leaf 0x121812))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1d62b4558a3) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x101147) (leaf 0x1da3ac7186b)) (.fork (leaf 0x17e27c4781f) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1f23646b859)) (.fork (leaf 0xf61ac2d83b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x16e2d459833) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x15787e)) (leaf 0x1822fc5b89f)) (.fork (leaf 0xde19c23827) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee39c53867)) (.fork (leaf 0x10d197) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea3746a855)) (.fork (leaf 0xfe1dc33837) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1de2c45782f) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1d636c678cb)) (.fork (leaf 0xe21bc3382f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ca2d452825) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1be36c6789f)) (.fork (leaf 0x13623c45883) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x10aa13) (leaf 0x6a054)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(filled h 41 (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14e8ec)) (leaf 0x1722dc5a839)) (.fork (leaf 0xe61ac31843) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1e6394718a3)) (.fork (leaf 0x1a224447889) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1c2344678c9)) (.fork (leaf 0xea1cc29833) (leaf 0xc8589310))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x2023c4688b1)) (.fork (leaf 0x1d22e454889) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x202304588a1)) (.fork (leaf 0xf21a432849) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f23a472869)) (.fork (leaf 0x1be2fc5089f) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x112a23)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1558fa)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xde1a433847) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3a473867)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ba3646a895)) (.fork (leaf 0xf21dc39867) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xba15429845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1b232462889)) (.fork (leaf 0xfa1b42682d) (leaf 0xb8569236))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x16a2b4528a3) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x10f1dd)) (.fork (leaf 0x15224444809) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x85)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x14a864)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x176ee65ca)) (leaf 0x1f62f45d83b)) (.fork (leaf 0x1ca1a432845) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ca38c62865)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x122894))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x1f63cc69873)) (.fork (leaf 0x1d62bc5588b) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19e324638c3)) (.fork (leaf 0xe21b43584d) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1822844f899) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1021fc3b85f) (leaf 0x12a824))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1762dc598a3) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x2b9)) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1722844c889) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x10c177) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1de2fc5782f) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1a233c6584f)) (.fork (leaf 0xfe1bc3384f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2023846e8d9)) (.fork (leaf 0x11218d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(prev h 56 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(start h 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x168eca592)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1c61ac33863) (leaf 0xda1341680d))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1d6394718c3)) (.fork (leaf 0x19e2bc4780f) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xee1d439833) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x2023c4778b1)) (.fork (leaf 0x1722a452889) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x2023045e8b1)) (.fork (leaf 0x1d21a433849) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e23a4728a9)) (.fork (leaf 0x10d19b) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xfa1ec3585b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1548f8)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1de3a4738c7)) (.fork (leaf 0x16e2644b893) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e636c69893)) (.fork (leaf 0x1ea1d432855) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x108153) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1a232463889)) (.fork (leaf 0xfa1b43284d) (leaf 0xb6565234))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1c62cc51883) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x14624c41803) (leaf 0xf15db256))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 52 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x173ee02a0)) (leaf 0x1f22e45a839)) (.fork (leaf 0xea1a432845) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1d2394718a5)) (.fork (leaf 0x13625c49883) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61cc29833) (leaf 0xce595242))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1762bc558a3) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1da3ac5586b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1b235464859)) (.fork (leaf 0x102a03) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1762d459833) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x18ff1862e)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b22644b889) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x105177) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ea3945a875)) (.fork (leaf 0x17e2bc5382f) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d636c658c3)) (.fork (leaf 0xde1ac3382f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16e2bc548a7) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1be35c6785f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x2102202402803004)) (.fork (leaf 0x17e2dc59897) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 55 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(prev h 63 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x14f8ee)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1ca1b432863) (leaf 0xda19416825))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1d639c71863)) (.fork (leaf 0x16228448889) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1c234467851)) (.fork (leaf 0xee1cc29833) (leaf 0xca58d240))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1f63d4798d3)) (.fork (leaf 0x15e2b45588b) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1a631461883)) (.fork (leaf 0x1d21a432829) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f63bc768eb)) (.fork (leaf 0x17e27c4d81f) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1c23646b899)) (.fork (leaf 0xf61cc3585b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x15687c)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xd219c23827) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee39c71867)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3646a895)) (.fork (leaf 0xfe1dc39837) (leaf 0x12581a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1622bc5382f) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1d236464889)) (.fork (leaf 0xe21bc35867) (leaf 0xba56d236))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1922a444809) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x4f01e)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1528f4)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xea19422825) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16a25449815) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21d439865) (leaf 0xd259d338))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1e638c59873)) (.fork (leaf 0x1622b45288d) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ce33c648c7)) (.fork (leaf 0xda1ac3282d) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1c22844f891) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f637c6d85b)) (.fork (leaf 0x2022043f871) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x10ea1b)) (.fork (leaf 0x1e62dc59893) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x63e)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xd219c32829) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1d239c72869)) (.fork (leaf 0x17627c4d893) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b235c63897)) (.fork (leaf 0x1021e43a869) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be33c6584f)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x202384688a1)) (.fork (leaf 0x19e2444788b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x14620c11803)) (.fork (leaf 0x1ee2dc53837) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(finish h)⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1686c929a)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xe61ac33863) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1ce39471863)) (.fork (leaf 0x19e2bc4788b) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021c436869) (leaf 0x11f88e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x114a27)) (.fork (leaf 0x1d22a453889) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x2023045f8b9)) (.fork (leaf 0xf21a433829) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1d239c54869)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xfa1ec3985b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1822c4578ad) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17e6f52a6)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x114195) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e635c69853)) (.fork (leaf 0xf21d432855) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1da2b45288d) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ae33c63847)) (.fork (leaf 0xe21b42682d) (leaf 0xb5563234))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1d632c5586b)) (.fork (leaf 0x1c629c51883) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1b632c4d85b)) (.fork (leaf 0x14622c41803) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ea2d459895) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 52 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 58 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x172ede2a0)) (leaf 0x1f22e45a899)) (.fork (leaf 0xda1a432825) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1da3a4728e3)) (.fork (leaf 0x16625449883) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1e61cc31853) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1d62ec568ab) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ca324628c3)) (.fork (leaf 0x1d61ec35863) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x107147) (leaf 0x1f63b47586b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23646a899)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1762d459893) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x18bf102ae)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1422644b889) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1aa3144a855)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15e2ac4782f) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1d633c6588b)) (.fork (leaf 0xfe1bc35867) (leaf 0x11d80a))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x1da3945686d)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19626c45883) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x73066)) (.fork (leaf 0x1722dc4b837) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 55 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 62 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x16c6d129c)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1c61cc35863) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1d639c718c3)) (.fork (leaf 0x16224446889) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1a233c64851)) (.fork (leaf 0x1e61d439833) (leaf 0x120890))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x18e31461883)) (.fork (leaf 0x1d21e434865) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1d239454869)) (.fork (leaf 0x13e26c4b88f) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x2023e4748b9)) (.fork (leaf 0x1822c456891) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1857032aa)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xee1a433847) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1d239c53867)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xf21dc33837) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1622bc5388f) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1b234464889)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0xb956b236))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x15226444809) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x87)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 53 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 60 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1776e75cc)) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1ca1d436865) (leaf 0xba15426845))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1d239462865)) (.fork (leaf 0x1aa2644a893) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1e6354698c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xd159b244))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1e638c698b3)) (.fork (leaf 0x1d62ec558a3) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ce324638c3)) (.fork (leaf 0xfa1b435865) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1de3ac5586b)) (.fork (leaf 0x14227c4c821) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x2bd)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xf21a433865) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b22e44c889) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021e43b859) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x19e32c6388f)) (.fork (leaf 0xde19c2782f) (leaf 0x11e88c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x2023846e8a1)) (.fork (leaf 0x13e2444788b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xce19431823) (leaf 0x11620c05803)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 56 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(start h 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1696cb594)) (leaf 0x1722dc5a899)) (.fork (leaf 0xe619c31823) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1d639471863)) (.fork (leaf 0x14224447889) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61ec3a873) (leaf 0xc758730c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2023c4748d1)) (.fork (leaf 0x1722c454889) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x2023045c8b1)) (.fork (leaf 0xe21a432829) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14227c4b88f) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1822c457891) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x181efc2a8)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xee1a433863) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x16e27c4c897) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea35469855)) (.fork (leaf 0x102175) (leaf 0x124898))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d232463889)) (.fork (leaf 0xda1942682d) (leaf 0x11b806))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15a2a4528a3) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x18628c41803) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 52 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 59 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1518f2)) (leaf 0x10e1b9)) (.fork (leaf 0x1ca1d434865) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1da39471865)) (.fork (leaf 0x16626c49883) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ae35469853)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1762bc5588b) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1de3ac718ab)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1b23544c859)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xeadce252))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1f63cc758db)) (.fork (leaf 0x16a2cc51833) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x2b5)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1722644a889) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x108177) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1de2bc5382f) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1a233c658c7)) (.fork (leaf 0xfe1bc3582f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1be35c4f85f)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x2402803004003004)) (.fork (leaf 0x17e2dc59837) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 56 1 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(start h 2 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x16fed829e)) (leaf 0x1822e45a899)) (.fork (leaf 0xca18c22825) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1e639c718a3)) (.fork (leaf 0x1a22c448889) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e234467851)) (.fork (leaf 0x1e61dc39833) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ea3cc71873)) (.fork (leaf 0x15e2b45582b) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1a632c61883)) (.fork (leaf 0x1d61b435863) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1f63b4758e3)) (.fork (leaf 0x13e25c4781f) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1b235c64859)) (.fork (leaf 0xf61cc2d83b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1fa3ec758db)) (.fork (leaf 0x16e2d459893) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1887092ac)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ce19c31827) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b23544a855)) (.fork (leaf 0x1ee1dc39867) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1de2c45788f) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1b633c658c3)) (.fork (leaf 0xe21bc3582f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13623445883) (leaf 0x12d82a))) (.fork (.fork (leaf 0x10615f) (leaf 0x5b036)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 54 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 61 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(filled h 26 (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17aeee2a4)) (leaf 0x1f62ec5989b)) (.fork (leaf 0x1ca1d432825) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1aa2d44a815) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1d439865) (leaf 0x123816))) (.fork (.fork (leaf 0xe615429843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17a2c45688d) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfa1b43582d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1d638c5586b)) (.fork (leaf 0x1822844f821) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1b634c6585b)) (.fork (leaf 0x2022043c861) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1e62ec59893) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x37c3f8600bf1742d84f03e)) (.fork (leaf 0xe21a433849) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e23a4738a9)) (.fork (leaf 0x17627c4d88b) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ae34c63897)) (.fork (leaf 0x1021e43a839) (leaf 0x12789e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1de33c6388f)) (.fork (leaf 0x108a0f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1101a7) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x102139) (leaf 0x1d639c728e3)) (.fork (leaf 0x19e27c4888f) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd619431823) (leaf 0x12222408809)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 57 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(low h 95 [96, 93, 91, 79, 127, 31] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 27 0 0 (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa7e4a281d0853b2dfc37b87fc8237251408d429b974a2f3a149c11102d90a463dd87b902c10a3e45f816081b303640b0411b92860582086c10d023605b2143c10f02d909fe2248c3b089505260a48be284fb197c5ef427985860af40af4083810618fc5f1427797ca1114226806708f2058a11ec2cf047909d64c18143131109ce5ef8b810ff909c60c487ad0da61b32137c7ad16b22cfa135c1890da61c8c36642699186260a116c22d185e089a133c98b192a2622131c85510ae2fd2130cb5916ba0daa12fca1d143e058212ac59d038605fc111425391d22412127c98b131232541278be707e614e2128c9d513ba2fd2127cb9117bd08fe4c9823e849b0eec1d0824b86860d140af424597ce2dcc45e8a8114d105260a4896f047f265c0b6423197c2087c118823d858e057a03fc07f0f9d08de07a80f702c505265f1896b029225ba118cbe117b2087c1e2815f05020bba115c33b066e057a10fcbd9078a087603e80c484330b240f1421786820cfc0af4215863e0c940b14213a0d641ea0ecc1d91d8908460ec8ec2841f0764760420d83b23afa0d0c1a11bb9082e0d08dda840f06846ec42058342375a101c1a11ba906d60da8dce840306d46e641ff836a372a0fec1b51b9107ee0da8dc6836f06dc6d841f9836e36ba0fbc1b71b5907d60db8daa83e706dc6d441c18382355a0f8c1c11aa907be0e08d5283db07046a841b3836634e20dcc1b91a5107ae0dc8d26837706ec68d41af837634620d4cd0b035206bc67e41e9835233e20f3cbd5054104ce5e8813283cb0a445f241e387660e820f0c6ed0efd077e3c286d90ea5077635c86bb17e9076e0758bda83b33ae40008eba83af36cc3708db483ab2f7c12e86f70ffd074e03e807683a328845118160839f1d54176804117b106f65d78ac8830f061c3aa402597c20bbc01282f6836f36940c48da6836b370c6e281b18df22f7a0d6cdb3183a36d20d1cddf0e3e37820d0cdd10322374a005cd5b001606fc0e08d8d034235246ab8d670016363c6b68d76834335fc6be8d3f182e3502005c1cf03a207046ac81bf1a9606f469e81b91a5e06dc0d181ad036206d40d0800b20f241dc65f400b801633320d0c1a119b506d60da8ce4836306c467941ad835a340a0d1c1a31a2506de0db8d2083a3356c6b541cf9ada35ea0d4c1a919ce060c67441a9835233aa0e0cd4d031e353a0dfc1b3037a34ea0d9c1bf038206cc0d781a91a1a343c6838cfb19fa33dc67580af19d107060dd8d1c837f06e469541bd837a06ec0db8d1e837b06e469641bb9a2a000c68b41b99a46061469241b7834606cc68841a3835a068c68041ad836206b467841b1836a06c467141b5836a06dc83b9075197906de0058cca836b068466c41b3834606bc67f41a3835a068c67741ad836206b467041b1836206cc83a9073197506ce0058cc88363068466b41af834606a467641a3835a068c66f41ad835a06bc8399071197106be0058cc6835b068466a41a9834633740d481ad20de41b465a41ad8016330a0d4c1a119a1068e0d181a920e241bc65b41a9801633120d1ccd303432f54667400b97a23302004c00918c2002a0cfc00918be002a0cec00918ba002a0ccc00918b6002a0cac00918a2002a003c009186a002a002c005180a001a0c8c0051806001a0c7c0051802001a001c00517fe001a000c00117fa000a0c4c00117f6000a0c2c00117f2000a0c1c00117ee000a0b6cbd717a62fc20b1cbd517a22fba0b0cbd317ae2fb20afcbd117aa2faa0aecbc30015056e589800a82b32c34005415793f6002a0aac9f90015054e4fb800a82a327d4005414f91b2001a0a6c8d7000d052e46a80068293234c0034145919e001a0a1c8cd000d04fe46580068277227c0014139913a000a09ac89b000504c644c80028257225c00141278e26001a090c711000d047e3878006823b1c34003411b8e16001a08cc707000d045e3828006822b1c0c00341138d8e000a088c677000d043e33a8006821b19cc00340ff8cde001a077c66d000d039e335800681cb19a400340e18cce001a06ec665000d0366318800281af189400140d58c3e001a069c61d000d034630d80068183185c00340bf8c2a001a05dc613000d02e63088006816f183c00340b58c1a001a059c5e7000502c62ef8002815f177400140ad800e176c00240ab800e176400240a9800e175c00240a7800e175400240a5800e174c00240a3800e174400240a18006173c000409f80061734000409d8006172c000409b8006172400040998006171c00040978006171400040958b660022049c581001102461f48008811f0f9c004408985720012043c2b7000901ee15a800480eb0acc002407385620012038c2ad000901be154800480db09e4000406b84d60022034c15d0009019e0ac800480cb055c002406382aa0012030c1530009017e0a7800480bb0484000405b823a000202cc1190001015e05b800480a702cc002404b815e0012023c0ad0009010e0548004805f029c002402d80e20002015c06d000100a60328004804f018c002402580c20012011c059000900860028023000d007e0028021000d0076002801f000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x3ee2108c2bb1f89083e10783871f6d083e15d8fc2841b083410783791dc5083e1c58ef0841b0e2477f4207840e08341bc8ee0841b0e2c777420787123bf2102c205040e0de476f420787163bb2102c3891df507fe0ff820506f23b72102c38b1dd507fe1c48ef883b307640ff83eb1d5107fe1c88eb683fb08440fe83eb1d4d07f61c88eb483eb083c0fa83eb1d4907d61c88eb283db08340f683eb1d4507b61c88eb083d707ac10381bb1b7607fa0f5c1a31bcd07a60f4820503fa07d46dc41e9834637920d7c1ed06ee0df40f581af03d20e4a176c04117b1031e7d283bd1f4503165f08bd9007e031c06282ed18220d321afc00111d20d7c5f0447f82e20eba1b7c78506dd11365f28b5d16b20f94226431597ca11ec18a427b80020a0c1fa827a8537276c4f583a6824706240b9814702450026004829a88e70894612822888e32f743eb8c690fa909fe13f8be484e3287c138446788ce2f9a237c80517bd11b64008bde88d71f4c5ee44698fa22f72232c7d717b9118e4018bde88c31ffc5ef436b86d62f8a22fc001114511765348be688b729c45f3445994ce2f9a22bca6f17cd067e0cf85ae819303245ec4455831e19e2229c97117c511464b68be2889f000413d444b92de2f8a224c0030c4111162228be487df0624091436986d22f8a1b6c36d17c50dce1b98be2832b06541f7437186e22f8a223c1910e2901de0c28076819b03345ec4443818a2f62220c0c717b1032e0658bd885df0bbc5f0443f830600c221ec2ed17c110ee2268be48873110c5f2443788922f9221ac44717c910ce2258be4886311a45f3442f88e22f9a216c46f17cd10ae2368be683330664284426d83121b32003c00704d90bde17b8be085eb0bd45f042f185e22f82214c19f178d109e0048bce884b1f3c5ee40e981d22f6a211c6ab17b510860c28632883f1a945ed441d8d5a2f6a20dc6a717b507de00485b683df11fc2428bf2808301045f041bb83ee07bc6cd8d9d1b2636446b68bd901fa35f46c18d711ab606ea0f7c1ef1ada35c46ad81ba88333dec1848f7c86932dfc3db8348882f38443c68e1287ff0ffc0af40ed81da2f6a0f0c78503c104563bd81150f1205b220ac02902c50e4e1c98d08854b0a9481f4413854a40f20f7c1ef1b110df61be8d3486ef0ddc6a1441185920b34564440b97ba18f45ee880f0fa50c9e79583271e59100673188131cc90fe65ee880d0db21f5a1f6cf7b13323df2039cbe105de01cc17843eb9d3e097474e43e98ffa2f7a179cbe105ee302417943e7851a0daa1f2c28d17c50f6e2cf822e87b318e431d8be317b20edc06243d597ca2d645ae8be3051a11121e7c3a518820e7a1e4c32915910f1e4ca899117e90f0e31f83c197b2033460480c887732f7c32d8272876b1c8c394816084bb09745ef887917b50ebe11a8224875b07140e1815e87530f4c1ea8bdb0cb61a921cbc6f70eed0e561bf899917c506fe39b873902c106de5f283fb097211120dac46b17cd06ce0c185ea835b1ccc396816083432f7c377880d1001002e0d68395034206d40dc8dc1036e002c6ad81b31ac635b46ba400b9ada06fc6bb8d8b0016368a1cac1a31bd506b66fe8dfb072a06b46f64395837236f4100820b03f3068c6f441b983f20e540f78d8b037206fc6bc43959b4207bc6c38d7d1afe367c6c98c191b2107be0dc8d6d1ae906ee0d48d5e837306a40d98d64835307bc1ca8397037206ec1c981a8872f0df469b439586ee35121c9cd050c16341a1c8ceab000e3ab21c5cee5000a3b9a1c4cbe11de60b3477a4387870e2f6c7d783d91f610e1e7d789ef1f610e065f29011062e404a152cbe5054907c682d819f20b90706831800920c906fe0d98d6903820ddc0df8d48836707c41c0837d03650e061bb8d4686fb34c45ee8d3301062f621bcced7118e3b621bbcd3f04fa35021bac16d031e058a1b7c6ed0ef90d9e00082c506bd0d96482890f0bfe0d6c0b6891517e90d6e489835a86c72e6c56f8aca86c32b64567435f850609ea1aec7d517b90d6e48c816c86b30cd41abc8e311d20e821aacbdd16b21f421a9c77b022a03540b6435197b6039c08786a6869f1f345ee41158eee04543bd434d86620cac0b1434b90e61bc43bb4349967a32845a2434196fa285459e433587762f82199c3d30745021e5f082f7004a2f942268445010e019c0b1432f918a2632194c8e111ce058218dc47908f6058a070cbdb0d520384352431995c22f9414682ee862f13445f04315825e09fa188cbe508f604bc225430f84ae0594116430d88e2307c23542a5a07240ec1528b5b17c50c264d2899f02d90c1e53e8a8117e90bfe08d8b3c806700cc5ec42fd9432285c0b042eb9c2e38b2174c97317c50b9e4c68c6d131503c65ed825701e10b96811819920490b8e7fa8ff7150a2a1c0b642b3918a2df415942e181e22f6a16fc3a318960e7a16cc71d159d0b1e7a78f6285773eec0ca8fbc856b411415a40eb97b6095c07542b9900e2f7a153c4ff054d06760ce904e856b067482642b185622f8a138c7170de609c20e3cbdf038e0ad45ee42b796fe1bbc53342b5901a201a14ec29d17bd0ace08d898285630dbc61d8370855f1e1c3bf42ad959e32cc56642ab8f0e1e2c5fa42a99fea11f47fb42a5a072152c81d42a393422fd20ced049033a412a150c6f714cd)) (q (ReplayFast.packedGroup 6 0x112c281829317c609f45ed81d304ae057c0b982228b6314f421d452d97be262429684628b5f2f7c2bc84730e3a162a088c11117bd16b632b81608b570eec5f041b597ce06d461e842c8b4f265c32889888b4b3f647f54597963e2c74565454b8a961d422cac1f90415159e1cb86f70acd164671c8e40823f2f7c375877f023e0ae22c6cb2d16522b222c5cbdf0dd611bc08f877e8b0f03dc5ed458584ae089a2c1c3b50ae5096e731881b1cc9045e231811707d109265ee86d910aa0d72049c24904b614f202dcbe1077615541d283a105960b145ee8bdf00b62e04001856d16b213645f18be5051a0dac1b9802b0102057c02c843501120c6c0b18be7093628542c3405b97ba27ac1dd8bdf170215b42818b5909b2196c5f18be517b60a341eb83cd0b060dac1b984c5099600ac0af805900b610d4049858517e5161e4628a708b0b15d412482268b070f545ac84d900b20dac015815e8b032424648890a8aff1b4c0b0457d846a0594113457b97b617fc32d81dd083515e65ee880d0ac515065f38fe7055212dc7f68ffd0a810a4e5ef865b13d209d44c4829308c5044632989890222118a29ec4770a7915de4c680e7130515d611c823317e515ce367826c87732e0432d83b9022e118a2b6cb4319662d022b5c6f7072e159e05c877e8abf202c2af45658106110a2b1cbdd04761b641ae410b9b263644082810b02c5047608e835c8ac305b411f88b9131d157e4088bf48abb3dcc7c4407980f201da1a9c0a7014602ec1a9455b9d8e0794764455784ae05e411140bf817e02d420d455587760e8416582c50759154645c898d029a243a225c44b047e26222a7c8b9121d112e63686530a2511261db83a081831d34060875280ff11cc56f8ad904fa2f7411d80a3014a196c5ed8257044605cc0af8077010602f403f846b05c21d1c39e88111016182c2a683c706b6112c0a984488a9b2b6456f8bf48a9731cc3a74545918a243a1cac39502c515062418379033a0fac0fc82b5041514f623a8bf281a702ec069841a861f08d418741c797be141c63681c68a6f203c0b644e389c62f9a29ac25917e514ce16b82d1075914c61d28c45074114be38b871b02c114b640583c68a4f390472b45258a423244300890a8a431804484428797b6196c4c48275050e108a281cbdf0a06146e407846289c711d4271842c8a33203c32984628a232f6c4f485108a2708fc0b688b9131914465ed865b0c12107a285c3b7074914261118c230451141e5ef86eb101a11ba282c127023211ba281cbdf04ea118c406816c838f071c5ef45018cae108227fc233048e08b20e3c6eb038d13f65ed825701d913665b684d917c503fe21280ff06b9130648f891b17e905665f084c1007e0bba0a8c15117ea056456644fb909e13e638c884887ff150c1ff44f38e5e1cac0b044f18f161dea276c905121204fc1a942f587ee0fd40af42f185e230e417a44e7909e1c9c42444e589b2150c5a143ff89b22cfa1fec3fd07fd1386140844e80732f8401c84da89bb103c206815e89b72f8414684cf05dd0f9e5f184d917ca2f8c11583b307cd0c361868be689b3152c5f244d7806e05f421f44d585b60b740af44d38f422f720f2c1e517c103365ec80cd18261102268cbe702c60c6c09e842a899b020406444c99eae3daa263cf311e8d130e7838f1a83ff3c1c79041ed83da07fa1f1ce691cf90f867348e8287bb09e472943939c7a394a1c8ce3d1cb1080e1018e2c8347068c704438b9be238221c4cdf11c050e061be83931cfd0df61ba83911cd50dd613c838b1ca909e613c83891c7d09e610183811c5d080e0fd82031c3107ee0d181fb1c09074e0c28013042e074a0d1c1f3034637ca018c00f001a060c027827900610cae4f583dc85cb0cc448b892106560dd2109c3e307c104de27f813683d315b42b5408b8ada022a0d4c1a91b0607a41be8d9883e706a40f982131b090a9617282a4870f0e1c1524483870e120a25fcff1200512f67f99000896f3fc480044b59fa23f8a259cfd11fc112c67cf8210895b3de47c744ab9eee3e3a252cf771f19128e7a78f64893f3c9c79e449d9e523cf224bcf271e7d12567948f3e8927083478941d99d120762248ce8b03b1123e72f8e74891b398473b448b9c6a3922005c00b1c4912260058e22835312240d48d60891335746b941c1a0a60702105d05103810806829905683f3414482b41b9837238320f5c1b91c15002e0dc800b1c1d06ee0f58df4837312240fc820b040206ec0dc8dbe891307ac6fc448583d637da0e0d05503810676823819c854b40dc1524483a06a0a92209d03308250fae818841285cb403c1724387a01a0b921bcd00906f10dde803837684233eb4108420f9f56083a15dcfa905760e1c7da42bb85763f02106ced50419081e7698206840b3b4410241ff9d9a07fa0ecce9b03b107f674c81fc83eb3a5c0fa41ed9d2607b21c9ce67072339441c5ce3b071338ac1c0ce15040738040fdc1a31bdd07ce6cb81e883470df40d1820303f636dc6ca81f28347068c6f1437d9b02084e6ae8d6e835f33dc0d741f199ea06ba0e0c213038207c483041c1838241a2109c21306fa07c482f437d8382419a172c2e520420e0480c42e585ca40aa1bcc379203e0e0480b437985ca40a21bbc377203a0e0480a437785ca409a108c211070e) (ReplayFast.packedGroup 6 0x83a137ca2304dd1a5e304877680a3014421f469589ba16ea349c47508751a4617680ca8d1f181c276468d92562d64345c7a10b891a264958b81131119de4958676808b16f445f80448b631e243be442996ce10a2068cbe5033e16c205bc0d1016e1e0233cc8bd0ad605b233bc1d10ceb2d643d086348ce7172c0b04403880610140af42cd97ba0b3421246718ce22f6a322c6390c8919c602680f08cdf0f4c1d545cb813a02643ce85ca818f031c259466d9e063c2a0b3c1670069199e33383ed17c519ae5ed80ed181e0b8230fcf850577187c7cb82ba81d72f6c02a80ea8af71e242bd466990d22122333cf7b070a3df2171c2a905c62f9a332cf2b18923cb2331c9e30cc3182448442fd8d0e1a1417e454f93b6153a129c8c504a5197e1d98be28cbb118c63c846c89b313645ee416f82d605bc0af46158c2a2f621a7c1ad15910b36643834e82130b345f041038a7a040c084831a80f701ec0b1465597be39342008e571cd907ce5ec8d6d03e5002643d80088c9b1e14375877e8c972f7440682928c932f7c2118117050d09ce5ef86590f7609ca323c93b127e0582322c93f0cb2108219fc33f05030a0415e85ba8303060400682cf03df00dc29640fb806e0bba07cc0f901f607bc11b46439ce6393472b452d887e057a12dc52d04b605b2320ce630c2e3992319cb590c6518fe30e8fdc8c771a1c342816086db2f8c145836c8b931724487463784fa260a096cbdd025a213c212463597022d221b6cbe306e6304c1b6463397c618cc1468be48c672f8c1e2837287d321a41f4408381062f62318c7a916b22d22317c7b716fe2d22316c7a917b918ae5ac84248c532f845f2828d010d189e461845e865f276c19745878d06161c5ec40d982522f92021c1db008603a2059c0b302760362312cf171e6e3c0c2614623876e0cf429845018cfa14022f4c5e917bd1886221804b088108ee432823a84c309841468be48bcf2f8414684b905dd179607c80fb17e51506044816289f721b427d43879fce12dc241819d070e3fb47fe837907d60ad45d985e483e706a40f985d11af912c61158448890b06440b64387a03615021bed01b070d031e06384b086ef406c1bb42bb818e0aea0ebc1d7090907b62ad81ec840b156c10241af83ae06bc1be8e82840f156c10344938ab6124a0f5c1d703d506ee0eb81ba834706bc0eb81a28373075c0dc43dd83ae06bc1ee437583ae06bc1ba438183ae06bc1c0420383ae06bc10141fb83ae06bc0fd41f383ae06bc0f941a983ae06bc0d4427983ae06bc13c8e588917002c2454483a036120a152d01b05490de680d8378896b179c25a44b38bce12ca107c0c7041d08460638fa10421187e2f38fcc8c3b179c7e744a189420c5c156461b82e605dc0af461997ca058c18d8289086905fe0bf818102bd185e414882502d90656191819517e518560658c070191184e79582e51e5918465f0803705e1183e30489048107020c5ee460d8b522ec423945f9858a0b2c0af45f78f6e2e0459e45f58ca6261a237cbdf16fe1bdc23745f397c60edc15842198b4608622f8c1af03ae07ec20b82ea86470c841918bf28bdf17dc2f681b28bd7118464383e88bd31e8c5ee45e3909e2f72244c9eb13b60b7a005c1d7091217a46ff80d30bc6002a2f4c1eb0015034e0698dec8bcf3f1c5128fc883af075c5ee41af835e2f62063c0c717c1179682c81c08bc706ec0dc45e18cfa195421045df84ae15f2027c16f009d17760b884e989d212ba2edc16f006917662758acc8baf05e40bd8aca8bab2dfc50a8b488ba705840d686810c0606ca2e8cd9301fa36420a2c14508ad173e1db83aa8b9b19f434081608b97058417e86f504d5146628c8bde809f013c01a45c9829a04fc4c645c7927a171205cc161076a1b4c0604035806a10fa058c0b901a2106a057c0b1015e107a211c423016e107a2e2cb810ad9146e5ef864f0a35011630481ad09d900ce0198045087d170e27584ae8b830c5c5f245bf862e0ed41564285850a16ea2dec609120916ee14c844e8b7302241c28162828b051422c45b38d6a1acc5fa45ab8f0a1bac3bf411189762f9202dc5ab0a620e944f5805b0e3a2f7c5c081110b1616ca2dbcb79001115ee3c2816c81cf260c2a8898d01ce05b211dc7870ef507c65c0807f8cb6260a02dc1f100b608ec5f285ab00fe2f745ac8be3074a27ac5ef8b81022214c40048b4f16a60e842a88be105960b141468261010601f41fc815f02da05cc111825717b615ec2ff891d121116d6452845e83e316ac29883a500b611cc38e81f081bb03bc06e841a83e327ac5ef81f1170204442d945af9fd63fe2296ce6310323992281cbdd101e18f4149446997ba2154405847085272f742348c7308d506a66b681a883e32f7c5c0858a835f07c402081ae83573c2c78f40d39c2206ac709407f97be16ac29883a513d60e8402d8b8102222f8416582c5059216bc2da8bdf170216bc2b689eb052601fc46285030a8901fe5f38bdf170216bc4f581110aa205b403f817b0446095c5ed865b0bfe034c2c0407f800627ac5ef8b81001215b41568be5062e16dc5f2831708e62b6456f8bdd046608e45ef89eb0a5a196c03f8bdb0a860a341e683d70b6116de5f18543051a0dac04082768b6b1c742d9c4ed0aa218040b6450381762412149cbdd17be))) (q (q (ReplayFast.packedGroup 6 0x2222f0c79f0bc11efe1758e42862f0c5c566469790da1a5a3dec2eb072516562ca841386ee0ad620982b4898f130c38884c68f773cd43b98f5a8f6b3d6c7ec8f6f0c3d126e74081f487030bac7218e5683db0e040f644998932126c0b147b390ce16aa2a7c9170a9d1026026840882cf059c12547af8db211c22eacb590ba900c601b8030808b2f6c022860913d2195a318ca1517622df431840b5816a1df23d5c79d0f3e0582177cbe107760bba3b4c3290ed11e9e3d08bde8f4b1b843aa46f397621bca2dac16d116616d2260cf2b09823cb23d1c8b70b6909b6378826c8a2727a4289479984fa1b2a08ac1e102da17f408a4767887610dc26c87668f2f22ec48b89068beb265c2fa4795976e219c424478f84ba088a1a9c3530a41156e462855a8f17249c225474d854a104c3a640e193da109a022c3290c1227a407080448f0f1e845bf856c8f07156c5f347819216319448747778c0e1dda1cfc9db073d1de648b816c8eeb091c1134749918a1d223a7c80f101a157c48a816c8e9b067415a85948e9327a429fc65b17161b2a1f5c3eb056914ee29d853f17e50e1e3a783868be31d246ad85f0898f1d3426341af9ab61d240d744a38e9a128a163c74d058d068e6ad81a287bb356c3a483dc86eb356c3a483748703356c3a483808407356c3a4820283f7356c0fd41a99ab606a2175c74905d509e63a48d5b04f1122e3a4848a80171d240058e351c9506763a7819c856b1d3c15a47738e9a3d2a3b8c7491c651dbe3a48e308edb1d347a6476993d21814482445b918a116a29bc80d0a6d0fbe09483ee8ab72e2c2ad47678dc210923b2c9e90b7905665f083bb02b11d8e30480e109d91d8635e843c8ebf18243bd43e187c207d23acc8690f36139a1fec23d07f904f610a82f0824b04f409283ee8eaf2f84267843c8ea3199478b474fa0821ab4821474d9e821d347a0892f1e851d365f1833d1e85190e72e864288d70f5c29e43ff976228545a241278a8613641ff8cb116850476093811c821b1094086846a8e93389c2f48e288e8f0eec1d0474587761d12394c0990c0e1ca223fc5a308fd1cd61dd87348e8b0f3c1d0853113d6042448747438c7e3fb239fc8df11ca058207dc3c501f50be61e282f887c70f8c0f6473b97ca0a342a1843a8e730a3417b42f9807a0be2360c28d08711afe6c98d910d821afc5fa473787a60e8a39ac3d3074d1cce6ad8bdb1afe17440fd472f8b3e1122396c9871946261222fc1610c8e117a394c3290b01197e4a3893d1256197c1d347258d4e2b220f9cd5b03e51bfe7218e570dfd13761768f2282fb0edc1d2412389ba048a0bac17502fa092a391c3cb07620e8a390cbe502c60a2c13b471b97b203dc384402980521c2238acf2b069a3cb2389c1f51cda3a02388cf2b090a3cb2291c52b0a460892385c70b16791c3e37b8a72896b04a4222405386d6014c1b941f5896a07d20f6c4b503d907f625a81fc892312d424841d9896a0762386cbe50a860fcc21d470b99122d1a13fcbe502be04a45f282f5063609fa1fec3fd097212ba1abcbe106720ecc1ab443f809a10fa384cbd90076033231ac93d0c691c1e5ac892b16811c165da893d16791ace050809d0c121aca2c8ce710c8610042c84317862e289422245b18c0216c230bc61717b9162e5c586590d95047e5ef811f18da162a347c8e50d1d1c0e45c899305cd1c0679589211e591bfe7378e3707251446288887317b51bf61148bdf04ba1bdc3bf46e18dc22f72289c5a70a251bee30087890ef509463c3878b04a11be65da86f38f5213ea376c061085d099e11f84b30ca6099a372cbe5036e12e4033c0670875195e32b841e872f180c1cb46e38f0a1d4236fc0170022092a36ec7ad0f62058236dc6d9101a1e14223452586a6149236bc6f504d917563d085d48dab251c59e46cf89b2150c5a246bd862e2f9225ace8f0d2a3a320dcc4b503721adc70341b98372387a35bce111c2630a46ff437186721122044c6b70d7a05b2038c65b084501be037807106e101d6044807506e108765ec821d02bd0a5614a844e8d9b19ec33f81608d97260c64e89848d93271408483a0873f27ac1cf46c795a6320456446c597ba2d643d082928d872f841d9828d00491aee7fe8f731fda3e2434c863e877b0ef45f046b3835a1dda30ec25d08c50a8e4cd82a28ab72f9c37b8458896708fc0b688bd13190e5e4398396891b123472d8e4c842319ec33f81d0841b08441064205842212ca0fac1f5040907ae0f58e1e896b06e4710420d8c3a12d2103c2070ab6083478a46af840e3c42176c2071e1d083e7ce820e830f0bb40c346ad97222f7a34ac85917b919d600a86948b7f0284510832903ca117a280c4b90b7d071e2f481c687cf2d641f342d1924e18e4280428585a20cdc14245bb926616ea319c92b0ce9172e26c863287730ee45ef4555985e155226bc4b9062e1c9c5684409859e135a0e9c00d03a50b4e1698408881b02842e54167809a059a19fc40d067d1aae49f8500890b245c1a68921090916de4f385b685e30bc45f0408581062f44042438b83ae0e2a354c25d10d208b2266c4cd17b11a4e5f283170d2519163cf86448bd717ac5ef46a791da23ac0b046a596fa2d1a351c9eb13b60e9234fc4cb098a2fca34ecb81168516ee5da8630881310242dd46999f36) (ReplayFast.packedGroup 6 0x17d4344408d97b208dc0468162859f2f8416486c280732f84167803883d707ac70881b9037637b46138e1284f32f7c5c08568835f06bc5ee4265857e0992121c09d0485080e101827880a3004402847fb813220ca3e9cc4f0fa51da604b8768856f0adc5f345678ace2f62318c92b0c6119765a28ca5167d0af632e8bde84f70af413d40e984ba03a2091c8770ff5003e0078122872b0e547bd46c197c20ecc01c42ff813602845be82fe87ab13645ac83d517c6314c360402589720092428c4d906d502de05b816c80ff2e2c03f484d83221062421cb7d13191b9e3738be0899b040426643959efa199c1ca47fd9172241c48b82f68e73168c22446e7927a401416489470b461d1c5ec410797ca020c040831b0ecd040e40687fc8203040c08381010635133638484cd0635069610c8be080eb0fc42d182d5034901be03a806f0855160e5f183b700fa0daa121c6e70b05090650a884281170904045824285332f8425c873884f70a6413d414d944a0d9c5f241438286053448344ad9eea12b406384b7090606741f583791ffa3fb431f869903ea3e2a421cbaf11c61b1a41fc4170f991bb63768466907b26744d18bf480c32f9c03081629077276c17348378c6e0b822f1cf870575109604185e308491ffe5f2828d0dc909a64ef82688c5718ac5ee4615890a243a046c0810c2901e60468078896b12d45f241b797ca04a40db408780a6021a3cecbdf10d217aa08ec0ff023a05b23b6c79d04d9014630d80508b2339045ef8e5d0b211bfe11a876c8d4327ac4ef83a486eb1ffc025856684f307cc0eb8e070f9a390c13c86ff17b906be1ba81ae8a0b277c28240e984fa1a8407448358f6e2cf2382cb7d0e09134e2698bde8bbb0ce436a429796fe193c40441a589761772034c8c708cd018618d8297085d017e030843500c6017c0d2406780ce1112030c06900c20692419c25f0dad20be13a85368fcf21a43f3482d93be0a1a211c2c7094909961dd824b0cdd07de13281f6863b0a5c18f831c850f108c1434535848e14d22d7c6e10b5d20ae32d8bde905315d4117481b8db2206a34ec7b70d39209e0bc85a3095d20961dd83aa8c8b1a1432245af8ea61e340d2446d97ce3f9c15485ae88c311842368c8b17bd1c0632d823f117a2e2c4c746e987a20e8a2f7c5ef02c115ce1c584170f9906d65f3814108f606d224bc6e90ae5096e78b849f092e3cac79687011e46245c176825b03fb39b40fe481f944a2b22085cbdf1716042a399c845108e2b222b3c03f07761102284cbd91ada1cca237c35b0abd0b7659c8b3315910b6e16e82da87bb3ce4251431797ba0f7420083e2853b0c5c56440e597ce28540724145838a1422072cbdf17ce2dfc37b829d08de159c07281448e9f244c3a7481987760e821d8c3b1079a0e92400c3b10a791f5640c8f88889f07140e183ad0bf2113a386c25d0a11180645f87648a0b196c4c4445784562002213c9dd171221d421341c188fa1c320a2c457028a14140b6419d833a0702290c5210c02207a395c3c70caf26246488986875f0eb43ec42db85b60eba279cbdf10ce1e6c15c434b97b618244f484f30a220d2c366460f881209321d7c3ad075d0f8646289e90c1d06be1f087d5035d13ce436872b09e61b3432b420f9f0a083a410c6af1e450ae65ef86eb101a0ae240fc0d50ef9206e3cd853708e1116e30089210b0105665f082c902b1082e5f38b7d08b507e60fc820a903320147b942b9857231b428346558caa126a40bcd93011236422facc910be9205631e865308a9204e15f866e8fb308d40b287d8900f06a41c448059e721dba401c33910030ecc1d047d386860d143e9416782ce0e823ffc03f0776110a3fecbdb011214dc2ff841a8c831f0c3b98701098619041f147fb971203823fcc99713151db60b7822c892317f43bd41238386004c09141818022003c0c042078922081a0ecc1d9040d124e248849284030764249419d833a08020fcc19d03f1128e3b684a28ee31db47b0476f8eda3d7a0f5c1eb0ee106e60dc877083fb3a1c0fe47299c3a1dba2e9c6a70ba503ee07d8be08df3025c39446f58d061be233ac0110ce916fe04f85be82d30fc40b484bb0b8507262f481c884831a541204639926a18e20c3c6e1030d0a161fa828483cf231c0f341338dc204ca359c6b317c90fa619c817c82171bd41f440059b263644002810a8fef0ce41db853087d32f7c32d83e88feb16042a2860b13d603a23f7c2bf07761cd462787368fc32f7c5c588670fc11fa643387e78f3621222adc55b17cd1f7e73683e08dff1f7c37f41f59ece3dba0d7c1af03e91f964ec83068ed323143b44391876e08ac29842eb85d60e42199c2bf06651d361bc83770e991f8e5ef8b8b0cb621cc3f0c6f70bd51dce79b87728f2b1cc43ca47df8faa39b23eec3b3074d0e1e2528f73070d16560ce85948fb7278c2de42d790e60b5a3cfcd931b221e7c08547d984ae08ba3ebc27d046e03b2317cbb10c5d1f562008e4e800b001404447d382de08923bcc8c706cd1ace21b8c55087119967958f2d0e021de2312c7730cca189216bc6f10d65041e0838102809f0b5c02743879f12031c34c863f070d1f4674281fc8f9f2f8401f82ee8f9b386c3b747c7899e2f9231cc6390bc11f1608482ee8f873cd43b947c196b21ec459f479f8322)) (q (ReplayFast.packedGroup 6 0x1fe608d86a48fb31ef406983928f7319443fc477d93d21b2a3a7c74f0a6d10ce2198c390869150639d80670a811dc672b81fc8edf042419a88e3074106a60d487cd0e521adc403450f825e2052245c4170f7d075e24581d6853f143c14f41a3825e068a39fcf3b0edd128e79d84a28d5f3ce43b844958d5e125234ec6af1e490bb61768494893739bc24d41eb83d6391a005c1eb001506e60dc8e448be306e4723452f8372002a1c9c5f107250e2e2f88e4283e707cc1c541a983520e2a17cc6dd0a5d0b0616082f885b31e6c16c45d38b3e20aa1eac0170d39044639f811084070f545f241af840606ba16dcc4705b5126650b8498883f0afc41a44059276174a013c405004d00ee056803a882b24f420a42c384ae107a028c2c300a1090e05082428ed31ee43fd46fb81321da230bc0a50c2d183e7818072875f10fc2cf87d9075e0d0c2aa45738592166c30742319762084411841d7891a075a249cf0300e5080610886f283b31bec73c885d1c8e07643e88e370b21075e3be81d880e701cc0dc81f303ad01ce0058e371c8a123410084931cf201cc2c8443f806e05dc165843e80e735b40f981d70ae620fc40a88431bda01cc4238bdd0de501ce6b681f303ae210c5ee823500e504be0d481d680e7059401f87190f5213ec33f867b03a20eec5f284d7082204bc039486f97be3934200878290cb03d404080ce90bf0a24179485d8016391c246485b899e04ba42cc11b0bed210e5ed8d7f0ba2068a297c1d10a5d189e4628842843b0b2c1db82c5007e087224cc8e10c4d082e18d8499041521364f589bd106f0eec16483a281cf02ec07347f3817605b2367cbe517c22f8c1468339010d0f965f28be1128e24ac1f2808683b7076c4f588368c5b2ec450a862d09b21b3c3f98be290972f8414680fa90930b2412648458152028c133484197c60f141b5828d17c918be5d88a150f6e1364367862f126e2f8a22ccbe514e6116441dc47d087520e632d89df13051ce63cd884b0e7102ee05d89048bd717ac5ef46258c4a1f0a3b9ca2115a1078e009800d0456078a297c1610da614ba261c7c30ee61d442614835877619ba418c309000616e237dc1b903e6075a257c2c90b3612ba148cb8105222cf22d8c6fb18f216c2416c695109e08a2415c3d306720eaa17ccbe5051a12e41f8806704ee085417c43a7821226fc1d34617815a185a358c6090d61209e2d185de8e6f0eec15f87368fb7238c3ed44f991c613e240acdff082e110a3bec5910fa1114671b8590853f1364228829f0ad9046609081190ef90e5642683948cd319a47bd449d876e0e8224ac495093a1d44791438983e60e22358c9e90d6120061a3870289f31f6c09f86628887381c3e644418bf20eec1d043bd90ce13e2174c2e9077a110a0b3c07d00ed01ce220807302cd1fce5be892b16910efe1df8800804b00945f0477b8ef61fcc3be479d976220d23cacbdd0f42285426d478f91c62b32390cf5b134a1c822e9c9db117e260a274c2c109d102be04d8bdb10e6174c4ef80ae8bd721cc32d85ea8f07396c7384767854605b236dc6eb0db51ce642d88488e431c443e140bb8176243a384cbdb10d2196c41647058cb6277c13a46e982da14dc32988088d3b08ac1404669907a3df2320c32910a517965a78b6f0ad913a625c84e88bb71af425c8ad089b713642a1865c890f2f841e2803f09b51206155877e836723b40d940f981f2120424385e48a5f14bc136422f847208ba2c3c70517cd152e78f84d58f86190479644bb97b618241a8445f8bfa1e243bd44159256188c5f143ef8f3a1e3c2f543718a6e08fc40a816c85fb097412b856a85b3213c17e879480a300dc02842698cb62e2c13441438972050a145cbdb0c1227a4439865b083508c63db8668836f0afc374419f87ae17920b3c621082a0bc20acc239033d050e35e82d88223058445f845e81b32f9409483f7086d035e38e857b0a95023620c8003072901d612e8867044d00ee11f88b9124e20ea013c1c307dd008e011802717ce00ec33f8bdb17b20edc5f284bb07e20c54046828b02b100ee0b38be5004e2f9c03a83f109760c545ef8b81004621044188839108a211c5ec83b70076023406c828b08f2035c3b340d997b20edc5f283f109760c54046801f0e420744367403b97be2e045ed834b0c1227a432d88bf12861dec4c7846317ba02c40a18536807314dc5ee402797b208d40138be50a8612ec5f083c5007e0a340db80390461009e5be8841108e285438286d50349008e01182c917c1008e5ec803b046a1c242c38027004605c439c85db045603640c5811086930edc046416989b2150c34e416782ce2f9c5f285a302d20b245f0425f8592209a0d3c2c90e8d059e0b382c917c1059e0b381a717be1a0c33f867b1082042c5ec89e902c2230c2ce83710a7e2f8a0b3cbe5034e097c0e281c309aa069c2ce8bdf118a0d240d3825f038a070c2ce8bdb05fa13545ec816707762f821a4c1690f05097e0d3859d17b61f645ec41a7942a21040d3884717be2dfc36a834917c608645f041a790821a14343825f0e0904be0d3812f0315114626c850f1689110e22880830885107e5ed825d1056107a429ca15159120ce15f82528d4b2df43528c89167919063e18641122e3caa2fac5e9044502be32d80ae8ad3194c4cb8b811256) (ReplayFast.packedGroup 6 0x2f6c21f8e3717c6183c78185d1205a3e4400e8487007e08d41628018803b04bc0dc886f17be10047268bb11bda06a47208e570692076c3ef8d6d00390a761f8829789d60a5a00ccbe5099e006410f871b04fd076e8028f5305da0b1c78b8be517ce0aa47f38fd50b7e0e1c78584ad1ef63df43338f1f0e41047681683870caa38dc7204015802a04745ef81da83f710fc1d641db8e4e213c5d882310c6505d65ed80f70092076a096cf730f863e24096411d97b62f841d7811d002a18c208ec59f17ca2f6c5f08be7023a40141dd8f6717620aa47f38f030fde3c5c6bf812f1bda06a42f8886f0ba235b41c5834909ba183c1768e4d1cae1424393884f17be100400a83ed1f223f5471b86af0fb224ac5c085690fbe199478583dd0a763c7c2528f730f86031c7c484b70d3218fc7f68ffd06f20a940fc82b506ee11b47ec82bb1f0a3dbc7ad8f510a860a341f4835708961c0c22d857b055a0a740c38760825b1a647ad863f1ede3fb47c28ffd05760de47ec82a508da165208ec1750ea101865f384f700c100565f28bb117c200545ef8be306720edc32d859f0eb21bbc350867f0cf62e040c481611286162a00acbe306721c9c24c8bb10b862f945f383f317be1e6c5f08bdb17c60edc19c84030106126414688350a861c9c2cf850b04ae155421f83b10a720054377876f07ae154c30d800f025a04740fd86930b2d170e2cf862c8b1722fc4c141a383461f3219ac109118a0cd419486cf0b1513563e184d50b861e7c00e46fd8d9a1f9a1f4c9eb13b60fa2277c4190f2213ba377cbe30672152c220442597c60ce41dd87a9084a100a372c9e912191b3e4ed88468d8719644c1435586aa3d6a2dbc86b0b6d1ace15f87dc86932f7c72684010ee10a5e25c825e83f714d4414401f8a6e0a5a00ec1fb0fb1006600f801d00320d245ec4125881e0492177c2c505dd1abe42780a5015a206a177c03f099e0a0c177469d8212121a24ac7310fd10e1e5f38be505523f5480284950b7e0b1c1c3462587c63c3478f86248c5f08d401f885a8c5b0d6442946179cca185c73140218042007c38a45c3815602b4332401b8032006c38a45bf9e06137a10ac621042916ee5f0803f078a0a342438c3f0ead05d61f98175095f13ac25c84ae83331a7c0cc45b596fa1c1a261c4c31eb5151670387fa864b2f8415f83250e7d01ee5f1854300f50e864ec8544802b005c00a85f908ad0d5638a87c2859f0b3c1aa86c2836b2ec41a08a1505fe251c4a281bf07420b241aa4061836a01822cdc2c509c113be277841883ef15641eb81f68b130a342a180528b0f02142a5cbe3078a01f4201453b900a1abc7a887c310063c7c15f8f1689bf3c2c26f45159e06152c20b87bc89332f941fd8be109720b2424c407b97c62f84146837305320094029807a85d71efc17544ef8f2619a226fc69d0e51101e56c8acc86e72f8c146854306e5100e5f1828d0a860daa1aac10915910cb65f28403087508be19c83b3102504ae2ac855317e5048651283f10b0d04762c4822e8223167c42140a18e321eca04dc09b17c1027e4f481f08137026c1468be3125622fc2df409b823a2f9c04d84b90592101c24c409b97be0b242cd811d17ce026c3938407097204842d887b310ce1edc5ec892b17622f744278b5909ce102c42684de81372f644958bdf09720b2408e8be7080e166c000809b013e0484088859b059212e45ec8bdf001a004c1a281c5049a209446f89eb014204ac487890505e618245ed80790ad21212088c17f0e3a07444708bdd0b620bbc3d08b59006e140c1d682250af216d2050c59b05920d14009800d049a07141dd892b17be0cb45c088df0136027c05088bf022210141aa8b3b04fa20ac03b44df8e0605b2196c09b013e028458f8110856f07140bf412182f2170a08ec8c1023a0484470878117be23045f28be107f60b2425c8499125616fc50e859b00022dfc0bc84af0b862f6426f84ef056e0bbc179803705ca0cb41d686e50c5e14ec123822289332f845f28be30a860ecc36744599182250c0e0c9e900fd04865f08bdb17ca0fec08e8a1d1182166c00082c9097223844a185bf17b20eec0908b7d0c5a10ec1aa81c117bd0d5641f884701cd07063778a8714e504d678681fe8263097443482228243095c0bc8409075a088a08ecbdf093204d409881e50ed6101c50e88c10b362dfc37b8a73029611645f08bdd0f422f9441d814308fa070426c85150d662f8c5a486e110ba2f743d086f716fe29cc2dd8ba7173a276c48780bb0e9e04741aa86950c7a08940b6871f02421bf242ec75117b120ee5f281431075116650e876b080e12645bf86f70a2e11620e0c1e50286070222cc13103ca23045f08be502861162415c0830c9512664a184988ed7230450e8bdf05432dfc150443197ce10c462b842a80e32f6c4ef868310d201c218ec4f700aa0f4c18e429582be08ac14a47518592206238ac71517c1022e1ee808b09451cfe1dd882a81f70a3416580fa8e53201439f808b8ea23c7a042c05102bd01ae5f0831f10bd012e025806b01160212230c4630ed6118235bc3290d8d07ce0f987cd0e521adc1c4484793d60a6c62783a29087095c111449b9c6e2f74389849b0802393c3de483f93b6039a41acbe3051a150c2c141158b4e0452415c03d05e11fee3e680d30351)))) (q (q (q (ReplayFast.packedGroup 6 0x17a434a8bdf00f22f845c588c50ae6249c471883e809700bc4628007002a2f6c12b8057005e001c00a817702e62f6c12b830f04822df41258be10aaa2064114804b0bf1015e11682230d2a2f7c2f48b8b081a0cd403c805700d22f8203cc80d0f5d01a60e18555087e092a02bc927107d012e46283cf009627ac3cc81d2809708e446283cf103227ac12985f90d96182c13e8077009603c2017cbe7005e01a45f2402f97c22f94003801517b6095c017822d17be2d643d38579044614ac1ac8b810a5224ac2aa883f0ef207ea017c17302ee092c5f28bdf17ce0fcc00a8bdb06b205ec00383ed1ece40144958b591afe0c3c6f681a903b239e409785f104ae38dc2c887d107aa390478b87a10ad22e040178229105a08e4119857917c2199404585c11e0613741ee84a500ae00ec5d7816d0c6a000c41f88c7029a186c0c280790cee0c6c2fd85ed061a160428680d50f4a06d2045c17b06b20ab202bcbe705520fcc7ea8fe71f220ec41e783d7018e195429e84b71e161cec78f853b1ea204b2017cbe102ee0eb410485170a3e07145c080070f422f9c1f98bdb06b224ac5ac8555050600ec04585c1065a019c23c823707860f04362864b0a6e20fc00188c704ee015c01780f0811705ec1564069802a2f6c12b81790aae0714275825500d22f8203dc66d0115001e00a8bdb04ae001c12a859d0aae07145f283fb17c6150c5f08409078a08f43ff821700f502f61c1836880d310241fe4007800e2f9202bc193032e119a003c00700ae0902031c28d0a860c241c1800300c501962e0808680c71a7c2a04019835239045ef8e4d0caa10041c98624800f167c5f0801517b6095c5f3805713b624f400c805717ce24f44ed8be302e605dc10b854b0c36001a00cc22303862f6c21f81fb000f2f8c2a1821717be2e041e281f70a960dcc14683f317b6095c00c85f906ce0eac46383cd07ae0b9c1bf817507061cec0da8163098a132c34f806300ca15d40cf800680af2f945ed801517c200965f1859f06721bbc2aa8173022100560128015176e2f7c32280570d0e19da02bc01517be1e6c5db884f0779009600a86f5004900e65f18445020e09dc0c3836900ae032a012c015007224f45f18bb517ca1ea40938be1051a0f144ed8241017a12e421d806705920094314808106d216e4313403997c22f945f3803909d600543d480bd0972097a024c5f9010d00e65f28be717c62f843d48015127a2ed44278bdf170205a407680490b7600e45f18be5002a2ed449e8be717be03b40248be100a22f6c0b982210456107a01cc28117ce13dc5ed80550e4e095c5f28be3051a0f1419f80390d7a048400781470b5d00e65f384f717b6015412b805f17be2f9421d8479046e03ac33589eb04fa01a42308275000600e2140c79d1442288c31d8494824301445f182170b0d03e65f183c506d60a0403e861a81db28941f985f6809300545da872711c6101c5ef85b71e2e2f942008e4d200a2f6c5f382a91fce2f842498f031afe04bc2e887a91ea63f5407684cf09961af426b8ded0ee6176451181a90a1218ec6b685f109161ce443783491cae3d9c71b82ed07260b1c3ef84df1e160c7478f8377002a24f45f18be5176a2f7c0b48b8117ce2f8414683c517b61ea419c83850242014c370843501f2012418d43778b8e2d4c5a78669098215743e182051eb612dc7b782b5041e0dda1c2cb1f084903b65ed8be517ce2f8c5f0828d002a24f45da8bdf02d210ec23c8067046e2e0412b83c50f52213c024810704ee0da41b58047071e03b2034cbe317ce09dc0838369070a0dac20181470a3a01a44c6404997be2f6c12b8003009205d407888b904fa14dc230440397b62f9421d847900ce08dc5f1810704ee0da41b580470ce2085a1bfcb8106fe05d418d43ff918a07021bfc2b105cd0db6023836883472f8c1e2840281a706a406981a2828310ac0a0836c85632f8c040838505610db60b1837f06d90ace4f485ad05650e1e25f838687d701f41f343e98cb20aca1f2c2a503f10f5678182ec875f22fc0f8438b863a3dbc06382cf096e1a6415a83778e8606747fe8376870f0ad47fe81f906ef0de415243418c7e12f2198cf751f150c767b984aa859f3dcc7c542bb8a5e123a005c00b09190ad68168482854b40b41f542a18106108214fc5a9053d087610e8bd8853b059431741f78b122f8a090c59303ed02f61fd8120809702f40254295868a20d2142c2a117cd02be15f831c812f025c04c80ae846300441ea41db87e213a20dfc3370b3506d62198be4804f05ac013403b814e00ea028c00d00a1027604e8768821716a4364401d86622f8200cc5f90529005600a8bb10f522f7c5c0801910d2196c231801d07fe28541a082ff02161f244a281bf0df900765f38019002a2f7c3468be317ca2f8414683b717022ec43d4884f0e4e1d64118867f0daa17dc26d84d710b2160c0c485f907ca212c17a401997be00745ed801517be1a345f18b8117621ea45f28be717c20a3400c84f707a6015414286b3057e197c19d85dd063a05a4512825701d608dc30d805e80333d9c00c401d802a1ea43468be3076e28545d882ff068225140df8b810daa2f945f1879517c206d414684d700a60b3c105843b0872129c37086d70c8100665f08be717ca0a746bf8be5002a2f7c3468be717c2) (ReplayFast.packedGroup 6 0x84c0f3832b0856037c23a8575019102ee05d8985107a0c2440e856281ab2f7c32d81610c0a160443985eb0dd60af428c846e81a32f9c233842d118e11ec4188984813300043458bde811732cc1b08be117c60f143518b9b174a37b40dd8e3703723d4c7b38493200a35fc0d48bdf10de39043d0868b0fa219541ea85bf058e0c747ea80c7070e1d0c34c855d1efa19a44d28975133e202c12487f280f70a940ce40199e2e005473c8018805f2e7c017407793be249c380405b86f216fc35d40518bf207ba025c1dd02d900868028378800f24ec1344001800e1f8c2cf8000801f1ae42a6400197be2f945c08015004211cc11c80510446091c12c80070cb6003c025892713be00045f384f707de1b2c28281b1118e2664218847708ea0efc080853d079606545f0405197ca2e040b981770496012c003865b001e277c36588c7004200045f384f7002a11cc11c823317c20eec15f8051075606341e883cb0a7a10c2028cbe707e60eec15f83ab07a20f2c29e842f0aa604ac191819880972f7c007893d000e003c0008be517c60edc19c8be709ee0c94025402180422f82025cbe317ce0fcc2a18b811072141446382b106360502010c1c317ce00040e2808517ca0d0c13d400f97c200542cf8021001e088c12c8473046608e40008be709ee014415f83bb0e4609341d1840f028e0c4c215853d17c900862cf800102e605dc125853107762f82007c00117c214cc0e1859f00a20932000cbe1001e001c000874917bd00060008bde80331f0c01084d48003012c0008007001e006404c80150c72167c11180630ced012e0078019000230940b280070b3e20b43d08b8100ed00964938bf5078e0092000c5e90032003c003803b0cb600044f4804b00b608d435485670206118c5c0405b809600042f480190132003c0038639170219dc34080d0809707140e18007001e00644938be702ee186c0258be50506092c4f4844f118e07c2012cb750a0900660038fe717ce003c1f680011afa04bc4f48f171ece005473c8f910b3e38dc0dc802508e608d46f681a903ae164472087d107aa006400a859f001e001c5f3817302ee09341258109009624ac3d0887300b500660988655104201ec2528be51faa0aa41f980c7011612bc25b8f51200a16fc2ae86990e8624ac26983b91ffa1c0c40b874d1ada11b400c87b48133000404c89c90a210346493865b13d201dc32486950d5102665f38be507e60aa47ea85a1000e3f9c00783ed000235f409789e91e2e3d9c00a8e791f2238dc0dc802508e608d46f681a903ae164472087d107aa026400a85a1001e2f9c5f283f3000e196c4f4817902f605cc0bb824b06b224ac3d08689174a2e6c659805b132a26441b0886317e902662578131200a1954410807b094a031c25b808b1ea216fc2ae86990e863ff43a6846d1fb2187c49584d307723dbc38188171eb635b400c408b86ae0ce449584d300b500962aa852a801f2f7c00788e3000e0f842cf802480d302c405f874a80af20bc30e402597c60ce400a8be7001e0f1400389e9004a13fc5f28543051a0a540fb837307e601a40e1805701c615f411a84cf011e0964068405797ca2f9c01283f317c60ce40d18083002a150c5c083c506e607dc14a828d09fe001c32d800f0bd2070c2fc806500ae08b43548259022e026449e850480d32f941f9854309fe0ce432d8539026224f426983b90ab2026412740578bd201a432d8405076a2f9434a80570116060c2bf40cb87b21aaa031c9e90d021814161402597c60ce45f38007001e238c1e2817317ca150c146829507e62e042fc861b00ca138406588c70bae20e459c400f800e2f7c01280150b3e2f8c19c855508e608cc34a83cf078a001c4f4865b001e167c0b986ef17c9003e111813104b22f9437781f706e6068c1f98b81001e023c04184d307721b84031898916420b32012cbe70df60ffc206811a8003001c00080250e922f7a012c00700021bec0128bdf07fe103432340018b3e000205cc5b901020da204cc37b00c501a649f85e080970fcc5f2400197be001c00a830f04ae0354025822d0d2a088c034843f0bd20b441d68001076a02645c0407785a2196c20283b50131012e5f2801502ee001c18782570096035403b8be707e603ac0bd882d0f422e0404cc0790c72238c493865b080a14142898995132203b404c86d3017211a42a68ba910ee0382076c5cd0bdd03ae10483ad049617a447189270cb627a407581c50786037c07140eb86ce231c3dc877d01d62dd45c48b1910aa215c325836481d701e401d88e3124e27a43dc816d0175038e1dd85f9075501de00a817702f6001c32d825700962f9c4f48069049a092c114882d021217e41e7818501c601dc0418be507e62e045ac892b0ad21e8431581f10af2016c2b086d3117e1a6c2f740d597ca005412b80d5044601a4003843f00af2f9c1f98057075903565ef80d517c9015e02b8be281ab001c00a802504ae012c5f18177042e2f9c4f4854b07e6186c49e81f1118e0d9a065c1bf1382231c41c408b818211941fc83090a6e22e43964057837e231c3ed4025802a00945f2404b82e6070c111402f939e215c214400797c2167c00a800700a22f6c12b802f17b6001c02881c304c900be111817304c9001e2cf802f002a2f6c12b8007009609540bc8557045a)) (q (ReplayFast.packedGroup 6 0x16e7ad838b1f2217344ef8839118e10ac301831b0366107404081050d2100ce7b3800117be1a347a98be10926005473c8ded0376000c01985f110de1f441ea82c7142a2f9c1548fd51fce288c6598067127a25147c880990652016c3b289751ef9019e0008003002a39e46598a151fce3f545f382a917be1a345f18f531e2e2f8471b8ded037600cc2f8886f0fa2390432a85bf1e063c2c7b3849307aa0b1c78f8061076e2e043d084e50d16023c32c8059057a195c2e0880f101a1134033866510621f0c2e583691eb602041c5806f0c51023e3458b8119661e843468be309ca2f8403083b71ea628545f382a91faa3f9c5118a211ece074419486f90a021134033847908fa1b6c1728613087a0bcc3e1803d1eb6058c1c5805300df0e647c8405997be19645c087a10e3a0af43e587c90ea61d6c3ae8272806737b40f94003800600cc0008be107762f7c3d0868d1702197436a8be300fa0982019c0030026003400085a9175e134c5ef868d17c60cec03e849d07222f841f380df0002000c0098047001a00542d48bdf0d1a2f8c1db833b02162ebc5f082190722061403e83e70d16250c1da8361108215242a383a50be6023c4f58e7917023e442698b9b174a2f9c7f382a901160354369826b048606c4019865b0d2a02ec07f835d1172157c29b835b0bfe1602019c585044e096429a832b09c60f7c0f4827880070004001804916fa00cc385892b128e25144a18be3076a0edc5f1805903121eb45f080610bf208640434059834a190202bc49702d900ce5ef855b008e005400085a90006012426985b517c62f7c206801917b6210c12b8be100c2004421f815f00b200cc19e806e80672f6c12b88c517c60edc0008b7d0f0e05d426c843508f211ec07582370c4e195c4f5827d09f90066462845903820acc31186fa80070004001868d17bd000e0018be0802f08cc3ba400380022f7c5c080f100022f7c5c087a117c601841db80f91e062f7c5c087a117c60edc2d48ba51736004400b80030cb627a419e86e7128a250c31182190882042c1da818906c2046c3028d6d0032097412b861d083620442af81dd02ae038429b40199e2e005473c8e371bda07cc72086551e163c7c7b38f530002124c0dd81b910de1f4417682c70b7e0c742d48f911c9a2f8c5f382a91fce011c111805900de35f400c8f5b1ede0cc434c820d070e1d0c7ea4003802e27a45ef865b00022e043d0868b0006097412b861d00ae01a43e587c9017e02c40764003802e2f7c000809f118e1a2c26c89e91702196c13a8657002a16a43d08be300c20edc5f38047044600cc02c81b508f603ac0018537057900ce00a822317c60edc5f3800102be17e404281c9006610fc30883a303960734048813704260cac27a80950dda0c3409980b90c3103e638586d5128a250c10c83b50822021a078cbaf127a1c2a070c8b90dc901be00a80470b52089c1198239079e018407083b107ae01ba076cc810ea903ae5f180b9041503861d8846b02f9005e00080150b523c0c7c88bdf17c6018424983b71ea62f9c7b380471bda06ec73c8bdb1afe10fc19988430b0a06a40af8f1700b208e41198e370be2114472087d10caa0bb42df8f0b058e0c7478f80170d160cf41d8817d07ae14f4037c1b5086e151c34f401797ce0aa47f384d9040606d47ea84b908f6031c80283870e861a642ae82cf0cce0d547b740118022005c16284b080d32f6c32d87a11702187412e868b00ae1f2c3e4806880b73f546f681bb1c6e06e4781886f0fa20bb416384a5018e12dc0f982b51c82067432a805b054901861468be4808f011c000868d17bd011e5f28046809324f45d78a150d49011e0238bdf02f605cc0bb8be304562f844718baf127a0a343d08b8109ca0124250404797ca01bc5f08be302e605dc11586b3072216a415f817b051a03ac0238a1501c5011e5f08be3051a0c9410d817302ee08ac5f3823101f2186c03e81670be6011c03086ad01c103ae5f08be3051a05cc0bb822b0d660afc0bd830505e61282071cbe1060a176c17940e191c2239c36e829e80df2f940378a1502e605dc5f1822b17c20f140bd8179051a0384084810b11c2239c36e808681c305dc5f0817317c60a3403788c516fa285411583c502f205ec36384a10b520124351874709b217e406f85e9166218dc0b340df97c606145f083c50b521a8c129800116fa15b44a180d197be181c339406f97ca01ba064cb810d85021e5f18ad109b60192037c06f17c22f8c146817302ee08ac1e2817b17be1e845c080c902120d64473829b053e160c043861b0bb60d7c51181d1118e046c36140c99ea600045f08493002a39e46f681bb02ee05cc71b81b910de1f441ea82c700de2f7c3d08fd517022f8c1468be705523f9c1158f911ece05e4802817b080e0ab42e08adf0092136c2728a211446251404c812301a902666f681bb1c6e06e443787d11c9a3c5c7818d7f0352390432a85bf1e160e2c7ad85090a2901265f08be3078a160c024406f800200540bc817b17c605cc0bb822b17c216a43a383cf0bf20a342c1807d0be60f9c04c8943194a2cc473c8f911fce2f9c15483c50216022c2a38185058a32cc1b086a317362e945ef80d504d6090c0d8819b17be196c0b9817717c608ac2f9808f17ce0004068806f012a09e42b78571054e) (ReplayFast.packedGroup 6 0x16406940ad80ea0382052c0ad0152029443980b081db2e0438240eb90e616aa05ec71d0179038e43082ae81c3071c11240df8fc62f6c5ef880f0ca601740ea85f481b3143c6ff8ded082e201c1c0400b83d6002a05dc0bb03d50356175849a8173157402c83ed017101be037855a8187031c06140d3818e1a6403d40d1826a130a03dc743068201ea065c8231506111a03dc0b7004201ea061c55d096e1a6405b874300420f92060c0c115921b4435340c18eda1c9205ec36f18c6078205ccf530f7502ce5d780970ced000e2618f6f059e1a643a18021016607e405c8ff900061692058c53702da1bac40440a39ece02c200fc0a3003d01de05380ad00ed02ee287812f0a8900867fe80208173401420940b7a00a0ad2059d00506f902c6251831c815f0b1c18e40ab8f7e190a04fcb5910a1016e3cd805a8133219c38640958b3e08ba03cc07917b902465d4842680fb01f45f0400993da0022017cadf005d023e1778be0811b276c2a88bdf107e05b445f87ab00b901a60348698811718244f488b90ffa04242de408582fe076a040cbe5128e0cec115868b05ea136425a407d85961b02037cb810e1601b43d08b810e1619744a18945035a0f242ed826d0dc2080a036c947127a0862034c3950ab9019e08786f1016d019619b82d280c7074401c401f81561e8400f405f82da01765ef8653101e0af202dcb8b0dee219c374401f8dee21cc00f405983ea0cc202bc9eb07a6039a02ac9e912860eba021c043071a014a026c93d17021412019c3d305bd00662d8844a802f1c742d840158aa205b2008c76317b500165f183b307360e7403240038c3e178c33384c7099100060008bdf0d1a2f945f180050b76000a002c00117be1a345f2800317c6121c0018001000a00445ef8a1516fe1e843858109002a0bfc4a287e3069e209c5ed400580022f7c3468be517c2000c11a8be717c600142c78599051a133c1e28016800b2f8400a80030bbe35f40978e79059238dc0dc886f0fa2001200bc21d099a0362002c0010926000c01f80150afa09742ef8bdb17be1e8411a8e791ece1a345c083b91ea62f9414e808d000a005c08e8f9101e2018c06581d0802f35f46b680d280232f845ef8015000616a42ef8bdb0f4215f412e83b91702146432d861d1022202c4f48b9b174a042411a83651172040c2b340038002000c3468bde80072f9400c810900222f8c0008055076e000c51280170d4a2f840308947074e04ec4a283b501c5005e00b80118002015400c8003144a239c02c801911c2000447386dd17c201544628be300920edc00a8b7d0212000c51285a902162a9456081e30022122419e805f0c3615dc111805d17ca00cc258860b009a1844483879717b6248402b82b280b309c43fc401980322f8c02a8003144a00043638bdf0952129c51287a116fe1b540248448802f00045f18015175e16a43118055076e14c45be8003144a0cec036861b09a62d0426c801717be2f840308737057e06dc042805917b60b7c02e85c10632196c4f5860d05ee05640618989017a0c8a02cc015076e14c419d800300da186c31180010e6e0afc04282df00ba27ac0348222803301545ef88c500062894142800100aa2f7c5f28baf17c616a45f0840d00322f6c21f83b700060fdc17a84570456061403e86a307ce20cc3c3894301a101565f2800117ce000c1f88059144a0154495826f0f820ca4363405997ca000c5f3805507e2289402c87b10f5a0ca436340598002000c5f3805507e22f8c512865d00b21c74568405580aa00043468bde80ab16a45d78be300aa0edc298833706762f9c0018be507ee02145f04055800201543468bde80ab2f845ef8003144a000400a85a9175e01544a3835917ce2f941f8894512860ed41b08be307ee2c9458d8b3105523e445cd8ba51fce39e4220807d0be6022c06a86d30ed9015602a87a117bd015602a80010d162f7a02ac00117c62f9c0018be500b2017c38e8bdf00062f9c5d78be517c6016458a84d907e20aa41fa83f71faa16a47f380550f962f84030805b045610fc5ed865b057901567b38ded037639345ef840105763d4c802801500022ebc7c88b9b174a16a473c806709b22f8c02a828d17c1019e1138e370d2a06e4060875310de13bc3e8820707aa0b1c25280c7070e1d0c34c855d0b7e19540f98e4080bf095c5ed8bdf13d201a202dc583088101661fb85c117c203ec1f582f480ab2f8c0bb861b0456160a028c0fb17c1000e0018be4808f40141c34039970203c2004cb79001100ce028815e800700040018a1517ce288c5108bdf0d1a2f8c1db8be100c20a5c8028033057e00e44a3893d128a046c32f873517b621cc30183a90166140418282f680731c740008003142a2f9c5f08297200a00cc1928bdf0d1a2f8c03083b717021e84659804709ca1a2c02a8bdb0cb617ac0d882bd0eb6016c3e480590b8200e202ac4f717c60edc12b805507a602bc02f8163046e02041b680f280b700045ef868d1ea6005473c8ded0376000c50a8be717c20a5c80280331c6e06e443787d11e0635f40d48e410caa137c5ed865b0d162d4c5a7849305da0b1c19284f717c60edc5c084011c9a0aa47ea8fe7144628846598f6703a20ed402d8a21076a3c0c7858be1064e288c6598ded0f860ca40ff81231ada101c1f186bf0725))) (q (q (ReplayFast.packedGroup 6 0x3e4938b8b0dee1c740078267014e1e2442280b501ad004e39b853107462f6c1a389eb10e614fc2d38678801f26e44dd8acc801b09141284007857e0eec000871d001a001c024809517b50036311873707462f6c4f58873003e19e403f400b801a002c5f18bdf0d1a000c5f083bb057e1cdc3a383a3068e27ac5ed865b10e62e0400486890b4e09d411f8991132a17f405f841b001e035a006cbdf00162f8c3468001001a2f841dd8003057e2f6c337852b00f100360058be317be0004012400b97be000c000871d17c20afc009800317c20afc1db800b17be003419c85d30b9e2f6c04b89eb170217ac37886470de22f6c32d8873012e1c741438839138e19f44e4816102722b22009c2df0066188c4f58bdb170221cc32d8275017a2f6c033816c801b2f84781807300162f7c2008f67000237fc6f681bb102a07ac20b868d00721e845d78f531442288c5f28fd5008e39e40068bdf000610543d085c516a600e45108baf1446002c2f2809110e6196c07685cd0e3a238c203804b0d6100365ed8d7f0ba2201c05587d105da39341c0871309be02bc006803914422ebc3d08a23008e39e43468f53082e37b40688d6d062d003602c8f6f040a01ec10780170831002e0018bdf17ce2f84005800d17c20eec16a87f70ba62ebc5ed8097093218e433b400d97c62f941dd82d5020a041c0068013030a0d14126866f0165002e1dd868d0f4210545f185c500c2019426c82c117ca014c19d80848007000c0058be3118a000438e8a1516fa24ac5ef85b10dee17542b4844b0e1e038c5cd8ba50fca05b2005c00b00060edc19c83570d462314482860704e22df4087400b800600041388bdf0d1a2f8c00a871d0dee038c5be8a15118a1c3c3d085b100922f845be8a15118a1c74005885306c62e9402e816d029e0e8418340158212239c194848907d1002e0d380f300da177456180e68007005402f8003038607142fc8be080072f840008dff1bda06ec40a81eb10de39345f38bdf00aa006402f810917ca01e47c882a91faa3d4438e85b108323d9c2008fe71e2e002c20b8e370a4e07f410383d50846031c25b800317be01545f18568800705b445c876517b635fc2e888070f7a1f7c2df8f030356000c6b681ec80bf2f8400a8bdf00aa000438e85b117c600dc0b68568806f00ec1dd874707460d1c4f58702803300641648be08033005402a8be300022f7c02f85e90386006438e85b1016d00665f08be500021c742d88be3047e1d1c1268103097200dc0c0834702da0dc430580190c7a140c3bd8b8916ea2d9c155815702a61604088845280bf00545ef805500022f8c03c8be100021c742d8823f01e61d1c1a380190e060b9c0b688bf16b2017c281411183ca1f12081c03b01e620043a3405f8fe21fb43bb87aa80ab000438e8bdf0b6200541db810302222e043d0805500bd04461648be08207000400a835717be0ce41db86a30e3a16c45c087a102060442010c68309f500560008f171bfe37b40dd881503d61c747b38bdf080216c43d0868d170210647a9801517c23c0c7ea8493004235fc228811503fa096c26e8423022e042402e866502da201445c855d021608147c8803d8d3200f208bc0011faa1a347a98be30e3a16c420c8b810f423d9c24481030222238c47388e11f220be406380c9007a23bc34c8f2d0fa904462a8816d00b9005600a82c917c100565ef868d17c62e043d080010e3a16c42448103002a239c4708ac3157a0a42081c93d0221019e32d860910e612245c0806706a211244a3865681e727ac4ed8836807b3f9c5f38be51faa0aa401e40ef97c20b242448615053102de079803b165e2c640b680ef06e1015619c83570d460b74081404790ce18ec273403d8e86011a010cfd517ca1a347a9871d0b6210643d08f671bfe37b40dd881503d6105c16b8055022e3e441c480ab004239e45d886cd09f500865f382a91fce105c3e883d50846031c25b80b703f20a9401087430d3215742df8e3701a900765f0803d003a10f208bcbaf0e3a238c5668adf037a288c510840713b624f427c86090cc600242e6816d04760a8c4e5865113122dbc0a8401580ba0052052cb810f42196c05240ef901e03bc1494019906e27ac00c41159bfe37b440381bb082e110c71b82ea82032f6c30488730f42203c25d80dd0c9e146c22a8b7b0201019e5ed851100ce015438b85cc80cf24f45c08bdb0516144402a8873009a03ac38280670b9904464a38448821f046c073410b927a20fa083c59d0109012e2d9804a820b1b7c141867480f72f9c7f382a900f502c640280b0820722e42e4410196e216ca046c68f011903ee4938bb710ce1e6c27386850d0e1c642b5840d05b2016c33986a70f45009e0b5802681f3149463c852081e7276c3c540bd8f121242003c71d10e61bdc5c5840d000e02f422f83970f56191c38286e8804b21cc048802f0e3a18243af85b1007603ac11d84f10af60dc435a802481e3051437f40779716249c43989df00ee045203cc01717c600bc048871d0076276c49380f104ba20b403c844b02da1fb45ac840a80f3218438e807903be1fac3f68ad90e5503c65f1803b13b6249c326844b02da2dd431e8b590292140c4e687f10901038636c86e280630eb415b8030804f009c09481b103161e343bf40d3900a06ac058c0a30f76) (ReplayFast.packedGroup 6 0x3c0c2d18d7d100e02ac3e882ed0012196c3d08097073624f42e38063013e19f415040099f223d9c21180c700f61a642ae84df1c6e0352003c0030b3e00040048be50e3a2f8c5f08be70b5218244f4823b17be1e845c088730cb601bc16b84f1144a001c473811b0ada262413a8b530ecd001e000871d0ebe000c2d485a313d218245f0806107762b3433084ed0d7a1d0439e801d031e0c6c22680fe8007003400a8001002213cc5ef833917c60d1c0098731000e000c11a8be1077600fc2b2800f0fc21f8c2b586f71716016c3298bdb047e12cc45e8737003226c400f845c801f001c5f082bf000600fc1dd800d002a00442798343068a05bc19c8be3046a2f9c5f2832505e2006411f800f00222f7c3cd800700461cdc5db80208047001c18f8be7001a0fcc15f8003007e0eec5ef801506860d140b78011046a01c41d1830305f60c0431084d10a59003e5ed804f04ca0eb4092800e803f052c2294019800e2f8415f800317ca133c3e781e5001a0fcc11a8015067200fc1a382e909b20c440074015800e005429883bb17c1005600a8be3124e000c003801117be2f9411a8be1001e107c0c880191701003e5f08375001d00665ed86830e11005600380030b762f92009c01110ce2f7a008cbdf00220034001823500262f8400383bb083e14c45ed863901650046003800317c616ec5f2400f97c20eec01f82bf027900365ef800d0d1a2f8a006c003000e16ec5f24007801e13cc000800f17be000c003800d06722f8c008810911c22f8401b801717be00041a5823506e203f42b340118006001c007800d00022f7c00f88670e621494008834506722f8c1a38be107762f9400a83a313d6112c5c04015899e00fc11a80270bf1004619c8be317be08d401d837101fa159c5f0400d801e13cc5f0800106b2003c0018235000e00440068bdf003e155400a83da801b2f84000800f06b22f7c008800302e21cc44338525001a2f8c00383bb0d46006200fcbdb0c020d2a00ccb8105ba112a006cbe10002003c1ac83b70d4600640018235000e00342aa801507b500363988bdb001a1a5c3b280230cfe1ccc33d8113051d0066003872f000608d40b5821d17c1004600789db00021cc41ac8bdf0f36219c07c8b81002224f200ac3cf01b6159a008c2b913b60174046400f8e3a00040038003046a004c1ac80110b1a2f7c3d080150a0e0b7400785250a3205b445c810b00ae0f3c5f04015800e000c12e80f1011e2f92008c007000611fc0e1817105b62f7c11a800100ea004c1ac87a1015a2e04292839f0a3205b427688b90c162f8408580351091003e0038003046a004c38e801100022f6c5ef8873000e0d6416e858d001d004e29587d2802300045ed8007000608d40b8852306b227a438e8bdb0c122414484813f17be21cc3d0875f06a613b40ad853701ba0d44080851b0c9e11545cd8b53165a04340ae8ad4801f2f6c30489e909da19441a88656800f001c5ef800300172ec43988be10f8e00fc1dd82350d1a003c5f18be500fa0a34047869d001610f442988650052087c13f8be6800f2f842498003007e0eec7818e7917be1e8420080011e2e08d46ff868d17022f8c7a9800f17ca3f5404784cf0d3a01f4146843d08b600444328e4d00ba1c4424282e3093e16043048d7f01761e0c3e884dd100a004c2c086090df22f7c3468f53000600fc1dd823504ba026403a816f030a00ac0168063019e1fd47c880f71fce3d9c1ca800680271c745ef8b8100021e8402e868d17c6000c11a803f07762f94267828d00222194242869d08b6047c072816d0102153c45c874480232f6c14580a501160224066400f8d1a2f8c5f082c90bce2f92005c73117b621b4005400d97b621b4008400b93d200040058bb10f522d64495865d04de0844022400b97c61a74008802304221cca003c4230185000e5f0800317be002c15f8be5000e1af4035800c80172f7c3d08be10776000c00086db0dd61b643c281910e3a03ac2d5811917b6097443a860b0c0e2f9400580cb013a285453f8b7f034209f407482e113d603d411b8289118a046c32c82e70652050c3fa834d02aa098c0e7400b97c22f9400080030e3a2f7c36d81190c0e1e844068be7001e002c2958555175e2e0415e865905f2074404d80c080172f7c00980030c2e2f7c00080a11cf2393438e80eb1afe03643898dff1bda06ec40a81eb10de1f44346800b1e2e3c0c001861717be00040508e791c9a1c740758d7f01b21c4c0d58dff1bda06ec40a81eb10de1f4426e8be100e6096c0518fd517ca1b6c08c86070c1616ac12e8bdb0f420eec406819101522e0415e827d0cb20b8403182f901ea3e4445f88e11ece1c5406380ef017200f2009c68d17c5003e001800117be1b6c5f08be508fa1c742d5825d01421e8440686d9105a08a40ef85790d7a0fe4238844d01062f8c1fb805107cd00363d0880d03220ae40528b8104ba2f6c15e83d30fad002e7a985be800f2f8415f83bb03221c7407081df00821a5410a82f080072f7c0058b8b0006000438e8be107760afc0038be30d1a004c0018bdf00162f840038be300021c7437b80e317160244493802f17ca003c0038be30d1a000438e807717b6107c1a18345005e249c07d8b8b0dee05fc083803101be088c12e82fd0efe099c006816c801f003c56c83c7065d)) (q (ReplayFast.packedGroup 4 0x3f5424382a91c6e0e742c88f9117be3934200800b0f422e0429381fd1cf20174389825b09ba1c44069400597c6001c5ed8f670002000c2d485a30b3e2f945f08bdf00de289400b8b810f4237fc6bf80bb0a1e105c6f68807015601842e884931e0600340028f911c6e0bac12d84010176201c0558f0305d607f40048d6d035d00367b380030b3e00042d485a317c22f7c00b84011bfe001c6bf80bb0a1e105c6f6880701561c745ed85d109263c0c3c78f911c6e0bac6b681fd04b60032002cbe30b5224f42728004801b06bc004cf1709ba2f9c5f282a91faa3d4c7f385bf035602bc05880c7003601a403d400797ce001c5f180090b762f92004c00317c2018438e803f046a0eec2d185a90c121f1c3e2881f0b020c5406240078006001c73c86f30cf616a438e8be104021ea45f28be300c22f9c2d18be309b62f8420883bb09ae0f2402881890456160c17a8086800f0004003801717bd001e00380a517bd001e001859f00022f946ff8ded037620540f58be1082e124c78185a30b52106400382bf17be3f5400483d30cbe1a2c006800317c20e6c2e58309009900367c883891ece10647a980ab0fa20bb421180c700f61a642ae84df1c6e0352004c0030b52167c7ea8be517c62f8403080011bfe37b40dd881503d6105c7a984930776) (q (ReplayFast.packedGroup 2 0x16a45c0870b17ce1a2c5f28be30f4213945128a2317ca000c5f18be100c21c7415f8bdb0776163c2d185a9000a1af4179844d0c520c8418580930085001656688f911f60324194400197c20eec0038bdb17c6001401f823510ca3c5c0008dff1afe02ec2878f530006167c2498f031fce2f9c2d185a917ca) (ReplayFast.packedGroup 1 0x17ba2f64001859f000228542d185a90d4a251413886b68003000c2cf80010d1a2f7a000c0030b3e2f840038bdf00020afc5ed83d30cbe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x84810008090000000a0001000000000000000084000000850000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x84810008090000000a0001000000000000000084000000850000004000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x84810008090000000a0001000000000000000084000000850000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 52, 54, 59, 86, 91, 156, 173, 175, 204, 207, 215, 228, 235, 238, 243] 0x84810008090000000a0001000000000000000084000000850000004000000 hsat ?_ (by rfl)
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
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 119 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 54) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 54 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
