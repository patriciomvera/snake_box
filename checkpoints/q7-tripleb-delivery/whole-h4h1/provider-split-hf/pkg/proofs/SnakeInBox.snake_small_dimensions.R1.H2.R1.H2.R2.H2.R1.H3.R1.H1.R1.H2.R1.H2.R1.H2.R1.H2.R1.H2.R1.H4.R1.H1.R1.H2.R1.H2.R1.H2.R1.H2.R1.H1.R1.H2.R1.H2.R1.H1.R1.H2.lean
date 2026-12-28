import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ca354648c5)) (.fork (leaf 0x1c61ac33863) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1aa2644a893) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee35c698c7)) (.fork (leaf 0xf61dc39833) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x15222414809)) (.fork (leaf 0x15229c52889) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1de33c4784f)) (.fork (leaf 0x1d21e434867) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x14227c4b88f) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d639c71863)) (.fork (leaf 0x1021f43a86d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1da344668c5)) (.fork (leaf 0x1ce1bc34867) (leaf 0x124898))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x114a27)) (.fork (leaf 0x13e2744d893) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba3546689d)) (.fork (leaf 0xfe1dc39867) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x20230440841)) (.fork (leaf 0x17a2d452895) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0xda1942682d) (leaf 0x12b826))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1c22844e891) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1de39c71867)) (.fork (leaf 0x19a2744888d) (leaf 0x12263d272))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xb8569236)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b232462889)) (.fork (leaf 0x1ca1d434865) (leaf 0x122894))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c23646b899)) (.fork (leaf 0xfa1d439855) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb215422815) (leaf 0xba16c0e81b)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c234467891)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x17e27c4781f) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ea3b472865)) (.fork (leaf 0x15224444809) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ee3cc738e3)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x13a26c4a81d) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x2023846f8d1)) (.fork (leaf 0x1021e43a859) (leaf 0x10e615428))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x2023e440879)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xde19c2782f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x6a054)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1d239c728a9)) (.fork (leaf 0x11518f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xc157b2f4)) (leaf 0x2023045c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 4 7 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ae33c638c3)) (.fork (leaf 0xea19431825) (leaf 0x121812))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16a2744a815) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee35c4b857)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x130830))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xde13c1780f)) (.fork (leaf 0x1762b4558a3) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13e26c4b81f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d2394718a5)) (.fork (leaf 0x20220430841) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1722d454839) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1da3346288d)) (.fork (leaf 0x1ce1bc33863) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c237c6b89f)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1aa34c62855)) (.fork (leaf 0xe21bc2782f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x85)) (.fork (leaf 0x1c62ac51883) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1de39c53867)) (.fork (leaf 0x19e2444788b) (leaf 0x125e44274))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xbd5732e4)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x19e3346584b)) (.fork (leaf 0x390360680ca18822024) (leaf 0x123896))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1da394668ad)) (.fork (leaf 0x1422644b889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1c23646a859)) (.fork (leaf 0x103175) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822c4568a9) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e234466891)) (.fork (leaf 0xfa1b435865) (leaf 0x12a824))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023e4748b9)) (.fork (leaf 0x1822844f899) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15623c45883) (leaf 0x11e635270))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xb4561234)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be3446784f)) (.fork (leaf 0xd219c32849) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1ea3545a895)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf61dc3a873) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f23a4728a9)) (.fork (leaf 0x12e25449883) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xc4d82302)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 5 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x19e324638c3)) (.fork (leaf 0x1c619c31823) (leaf 0xca58d240))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d638c658ab)) (.fork (leaf 0x16a2744c895) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1e61ec39863) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x13a2340e80d)) (.fork (leaf 0x1722a452889) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d21a432849) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ea3945a875)) (.fork (leaf 0x14227c4781f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x11562326a))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x1be35c678c7)) (.fork (leaf 0x1822e45a8a9) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ba3446684d)) (.fork (leaf 0x1ce1a433847) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023c4748d1)) (.fork (leaf 0x1762744d88b) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ee1dc39867) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xde19c27847)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1b235469855)) (.fork (leaf 0x10a16d) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023e470881)) (.fork (leaf 0x14e29451883) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1ce38c63867)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xba56d236)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 2 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ca1d432825) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x110197) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f23646b859)) (.fork (leaf 0xf21d432855) (leaf 0x105603262))) (.fork (.fork (leaf 0xba15422815) (leaf 0x1422741081d)) (.fork (leaf 0x15a2944682d) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a233c48851)) (.fork (leaf 0x1d61ac2582b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ee39c5b877)) (.fork (leaf 0x14227c4e891) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1922a444809) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xb255d2b8)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1a233c6588f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1f23d4798e5)) (.fork (leaf 0x13a2544681d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d639c728e3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1da3345688d)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021c437869) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2102202402803004)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c54869)) (.fork (leaf 0x1a224447889) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xc357f23c)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 0 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 5 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x19231c62889)) (.fork (leaf 0xda1a432845) (leaf 0xce595242))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16e27c4c897) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xbe15c0f817)) (.fork (leaf 0x1d62b45588b) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1a233c66851)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x13e25c4781f) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ea39471865)) (.fork (leaf 0x14624c41803) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1d239c728e3)) (leaf 0x17a2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1da3344684d)) (.fork (leaf 0x1ce1bc33847) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ba2844e89b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be35c6785f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd219c32863)) (.fork (leaf 0x17e2e45b837) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1b235462895)) (.fork (leaf 0xfe1bc3582f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x5702e)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x10d18f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x10aa13) (leaf 0xbf57723a)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 4 3 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d633c6588b)) (.fork (leaf 0xde1a433863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1b22644a889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf21dc39837) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xde1ac1782b)) (.fork (leaf 0x17a2e45a895) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e6354698c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822844e899) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1de3a4738a7)) (.fork (leaf 0x19a2444688b) (leaf 0x139842))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xb6565234)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1de33c6588f)) (.fork (leaf 0xe21a433829) (leaf 0x12789e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021f43d875) (leaf 0x13583a))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1b235c63897)) (.fork (leaf 0x1e61ec3a873) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x14620c11803)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1a626c49883) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xe619431823) (leaf 0xc6d8623e)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 6 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1aa33462845)) (.fork (leaf 0xe619c31823) (leaf 0x120890))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1aa2744a893) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1ee35c69857)) (.fork (leaf 0x1e61dc39833) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722a453889) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d21a433829) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1be2844f897) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021f43a83d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1da394668c5)) (.fork (leaf 0x1f22e45b899) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1a23346284d)) (.fork (leaf 0x1ce1dc34867) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x2023c4778e9)) (.fork (leaf 0x17627c4e89b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fa3746a89d)) (.fork (leaf 0xee1cc33857) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xea1942a845)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023fc70881)) (.fork (leaf 0x1822844e821) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ee39c71867)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12363f272))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xb956b236)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 2 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1b234464889)) (.fork (leaf 0x1ca1d436865) (leaf 0xd159b244))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1da3ac728cd)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b235c64859)) (.fork (leaf 0x1ea1d439865) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17a2b45288d) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e234467891)) (.fork (leaf 0x1d61ec3584b) (leaf 0x1298a2))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ea39462865)) (.fork (leaf 0x15226444809) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xb155b2b4)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12689c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ba2744d81d) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023846c8d1)) (.fork (leaf 0x1021e434859) (leaf 0x1348b8))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x2023fc4087f)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1bc2782f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x72064)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x14224447889) (leaf 0x13c848))) (.fork (.fork (leaf 0x10218428821) (leaf 0x11e88c)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 0 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ce35c638c3)) (.fork (leaf 0xca18c22825) (leaf 0xcd593242))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13e2644b893) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xe214426811) (leaf 0x13a2540e815)) (.fork (leaf 0x1762b45588b) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d61b43582b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1be27c4d81f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1da39471865)) (.fork (leaf 0x14622c41803) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1ea3cc6a8d3)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1da3746688d)) (.fork (leaf 0x1ce19c31827) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1422744d895) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1b23542c855)) (.fork (leaf 0x17e2e45b897) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xde1ac3384f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x87)) (.fork (leaf 0x15a2a4528a3) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee39c63867)) (.fork (leaf 0x19e27c4788b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x11d80a)) (leaf 0x37c3f8600bf16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d63346588b)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1422644a889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1f23646a859)) (.fork (leaf 0xf21dc39867) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xee19c1b827)) (.fork (leaf 0x10e1b1) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xda1ac3282d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xb212422809) (leaf 0x10ea1b)) (.fork (leaf 0x14227c4c821) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d239c718a7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11f637270))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xb5563234)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1de3446784f)) (.fork (leaf 0x1d21a433865) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1d6394718a3)) (.fork (leaf 0xf61cc3585b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x14227c4e89b)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be3646b857)) (.fork (leaf 0xf61d439863) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d239464869)) (.fork (leaf 0x13625c49883) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xd619431823) (leaf 0x11f88e)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 1 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe61ac31823) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1d638c5586b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1be35c4b857)) (.fork (leaf 0x1e61cc31833) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xe214427811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1d22e454889) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d61bc3686b) (leaf 0x128820))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1be2844f81f) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13683c))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x1a233c668cb)) (.fork (leaf 0x1822e45a839) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1da3446684d)) (.fork (leaf 0xee1bc33863) (leaf 0x12581a))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ee3d479873)) (.fork (leaf 0x17627c4d893) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x10e1dd)) (.fork (leaf 0xfe1dc33857) (leaf 0x133836))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xba16c2684b)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ba35469855)) (.fork (leaf 0xe21bc3582f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x20238460881)) (.fork (leaf 0x1c629451883) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x10f18d) (leaf 0x125643274))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xbc5712e0)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d633c668cb)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1da3ac6686d)) (.fork (leaf 0x114197) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1ea1d432855) (leaf 0x105e04406))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xda19416825)) (.fork (leaf 0x1da2f45682d) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e2344668c9)) (.fork (leaf 0xe21b435865) (leaf 0xeadce252))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1c22844f89d) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13623445883) (leaf 0x1388c0))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xb355f2bc)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1a233c6388f)) (.fork (leaf 0xe21a433865) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x17a2744681d) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ce394718c3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x17a2d44e895)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1021c437831) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x2402803004003004)) (.fork (leaf 0x10f1a5) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e23a472869)) (.fork (leaf 0x1a224446889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xce19431843) (leaf 0xc3d802fe)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 0 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 5 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d232463889)) (.fork (leaf 0xea1a432845) (leaf 0xcf597242))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16e27c4b893) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21d439855) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xee15c1b817)) (.fork (leaf 0x1d62ec5588b) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e2344678c9)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ca38c62865)) (.fork (leaf 0x18628c41803) (leaf 0x13783e))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1ea3cc728e3)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ce19c23827) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1021e43b859) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xee1cc33863)) (.fork (leaf 0x1ee2e45b837) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ea35462855)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x5b036)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f23a4738e5)) (.fork (leaf 0x11218f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xc05792f0)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 4 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x19a32c4684d)) (.fork (leaf 0xde1a433847) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1b22e44c889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c23746689d)) (.fork (leaf 0xf21dc33837) (leaf 0x10960b264))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xee1cc1b833)) (.fork (leaf 0x1722d452895) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21b42682d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1422744c821) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee3a473867)) (.fork (leaf 0x19a2744688b) (leaf 0x12163b272))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x11b806)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x19e32c4784f)) (.fork (leaf 0xf21a433849) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14227c4d88f) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d639c718c3)) (.fork (leaf 0x1021f43d85d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1822e45b8a9) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1be35c69897)) (.fork (leaf 0x1e61d439863) (leaf 0x12f82e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x12222408809)) (.fork (leaf 0x1101a7) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1da3ac718ab)) (.fork (leaf 0x13a2644a893) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xc758730c)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 6 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ca354668c5)) (.fork (leaf 0xe619c31843) (leaf 0x120810))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1de3ac718ab)) (.fork (leaf 0x16a2744a893) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1ae34c63857)) (.fork (leaf 0x1e61ec3b873) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x19222424809)) (.fork (leaf 0x1622a453889) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d21a433849) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17e2844f897) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021f43a85d) (leaf 0x114621440))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ba354668c5)) (.fork (leaf 0x1722dc54839) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1a23346288d)) (.fork (leaf 0xee1a433827) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x2023c4778ed)) (.fork (leaf 0x13e2744d88b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ba3546685d)) (.fork (leaf 0xfe1dc39857) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xda19426845)) (.fork (leaf 0x1ea2d452895) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1141d3)) (.fork (leaf 0xfa1b42682d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227448821) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ee39c718c7)) (.fork (leaf 0x19a2b44888d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xb8d6a236)) (leaf 0x17a2d45683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(bitC h 40 1 3 (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 2 4 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d232462889)) (.fork (leaf 0xd219422825) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c23646b859)) (.fork (leaf 0xea1cc32855) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1da2b45582d) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c234467851)) (.fork (leaf 0x1d61ac3182b) (leaf 0x129822))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1da39452865)) (.fork (leaf 0x19224444809) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xb0d5a2b2)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12681c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13a26c4681d) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x2023846f8a1)) (.fork (leaf 0x1021e43a839) (leaf 0x134838))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x2023f44087d)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1de1bc3382f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x6d05a)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d239c72869)) (.fork (leaf 0x12223c46889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x11e80c)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 0 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ca1d432863) (leaf 0x121892))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1aa2d44a815) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xba1540e815)) (.fork (leaf 0x1d62b4558a3) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d61b43584b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x13e26c4781f) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d239471865)) (.fork (leaf 0x12622c41803) (leaf 0x11762726c))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x1b235c6a8d3)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1da3346284d)) (.fork (leaf 0xee19c31827) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x10f19b) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c237c6789f)) (.fork (leaf 0xee19c2b837) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ea35469855)) (.fork (leaf 0xfe1bc35867) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ee39c638a7)) (.fork (leaf 0x19e27c4888f) (leaf 0x126645274))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xbdd742e6)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 3 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d6334658c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1722644b889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b235464859)) (.fork (leaf 0x105175) (leaf 0x107607262))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xde19c17827)) (.fork (leaf 0x360300588ae1582a048030) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ae354698c3)) (.fork (leaf 0xda1ac3284d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1c22844f899) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19626c45883) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xb4d62234)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1de3446788f)) (.fork (leaf 0xd219c32829) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1d6394718c3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be3646b897)) (.fork (leaf 0x1e61dc3a873) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23a472869)) (.fork (leaf 0x1a625449883) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd619431843) (leaf 0x11f80e)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(bitC h 57 0 2 (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 88 [87, 86, 84, 96, 72, 24] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 1 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ce324638c3)) (.fork (leaf 0xe61ac31843) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1d638c6586b)) (.fork (leaf 0x1aa2744c895) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1e61ec39833) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xc214427811) (leaf 0xda1341680d)) (.fork (leaf 0x1d22a452889) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d21a432829) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ea3545a875)) (.fork (leaf 0x1be2fc5089f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e63ac71863)) (.fork (leaf 0x1021fc3783f) (leaf 0x115623444))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x1de39c678c7)) (.fork (leaf 0x1822e45a899) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1da3446688d)) (.fork (leaf 0x1ce1a433827) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1762744d81b) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0xee1cc2b837) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xee19c2b847)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ba35469895)) (.fork (leaf 0xe21bc35867) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023c470881)) (.fork (leaf 0x15629451883) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ce38c53867)) (.fork (leaf 0x10e18d) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xbbd702de)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x19e334658c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1da3ac668ad)) (.fork (leaf 0x111197) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1b235c4c859)) (.fork (leaf 0xfa1d432855) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x14227c1081f)) (.fork (leaf 0x1da2b45282d) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1c2344668c9)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x112a23)) (.fork (leaf 0x1822844f89d) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x11e23445883) (leaf 0x138840))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xb2d5e2ba)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1de344678c7)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ba2744a81d) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e639c728e3)) (.fork (leaf 0xfa1ec3985b) (leaf 0x110619430))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021c437851) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x610a212422843084)) (.fork (leaf 0x10e1a5) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x14224446889) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xc357f2fc)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 0 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 5 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b232463889)) (.fork (leaf 0x1ca1b434865) (leaf 0xced96242))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21d439865) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c2344678c9)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1be2fc4f897) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1ca38c628a5)) (.fork (leaf 0x18624c41803) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1da3ac728e3)) (leaf 0x17e2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1ce1dc33827) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e638c69873)) (.fork (leaf 0x1422744d81d) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x106a0b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xea1cc32863)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ba3544a855)) (.fork (leaf 0xde1ac2782f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x5a034)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e23a4738e5)) (.fork (leaf 0x11018f) (leaf 0x128649276))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xbfd782ee)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 4 4 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d633c6584b)) (.fork (leaf 0xee1bc34867) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1722844c889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c23746a89d)) (.fork (leaf 0xf21dc33857) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1622b41882d)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e635469893)) (.fork (leaf 0xe21b43282d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1c22844e899) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1de3a473867)) (.fork (leaf 0x15a2744688b) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xb6d66234)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1de33c6584f)) (.fork (leaf 0x1d21c434867) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1021f43d86d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1722dc5a839) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ee3646b897)) (.fork (leaf 0xea1cc31833) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x18620c21803)) (.fork (leaf 0x10d1a7) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1de3b47586b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xc758723e)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 1 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 6 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ca33462845)) (.fork (leaf 0x1c61cc33863) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf61cc31833) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xe214427849) (leaf 0xba1340e80d)) (.fork (leaf 0x1d22a453889) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf21a432849) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17e2844f88f) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e63ac718c3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x114e22442))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1722dc4c839) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da374688cd)) (.fork (leaf 0xd219c23827) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x104139) (leaf 0x2023c4768d1)) (.fork (leaf 0x1762744d893) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fa3746689d)) (.fork (leaf 0xee1cc33837) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xbe15c27847)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b235469895)) (.fork (leaf 0x10616d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023fc60881)) (.fork (leaf 0x1c22844e821) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ce38c638a7)) (.fork (leaf 0x19a2744680d) (leaf 0x13a844))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xb9d6c236)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 2 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d234464889)) (.fork (leaf 0xea19422825) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da3ac728ad)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f23646b899)) (.fork (leaf 0x1ea1d439855) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1da2f4568a5) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e234467851)) (.fork (leaf 0x1d61ec3582b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x14227c4e899) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19226444809) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xb1d5c2b6)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1422744681d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021e42c839) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021c43786d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x79072)) (.fork (leaf 0x1ca2d452825) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d239c64869)) (.fork (leaf 0x16224447889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xc2d7e23c)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 0 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 5 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ce35c678c7)) (.fork (leaf 0xea1b434865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ae2644b893) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a233c66891)) (.fork (leaf 0x1d61bc35863) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ea394718c5)) (.fork (leaf 0x18622c41803) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1ee3cc6b8d3)) (leaf 0x1f22e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1da3746684d)) (.fork (leaf 0x1ce1dc37867) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1422744d88d) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ee1dc33837) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x20238440861)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ba3646a895)) (.fork (leaf 0xde1ac3382f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x10914b) (leaf 0x4e01c)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ce31c53867)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13b846))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x11d88a)) (leaf 0x1141bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(filled h 13 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 4 1 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1722644a889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1b23544c859)) (.fork (leaf 0xf21dc39857) (leaf 0x132834))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x620bc1682b)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1b43582d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd212422809) (leaf 0x110a1f)) (.fork (leaf 0x14227c48821) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x13a2444688b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xb5d64234)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x19e32c6388f)) (.fork (leaf 0xe21a433849) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e6394718c3)) (.fork (leaf 0x104a07) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1722dc5a899) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xf61d439833) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x12620c09803)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d239454869)) (.fork (leaf 0x1a625c49883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe619431843) (leaf 0xc658523e)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 1 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 6 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ce33c648c7)) (.fork (leaf 0xea1b432863) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1d632c5586b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ee35c63857)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d61b435863) (leaf 0x1288a0))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23dc798d7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1131e3)) (.fork (leaf 0x2022043c841) (leaf 0x1368bc))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1a23344684d)) (.fork (leaf 0xde19c31847) (leaf 0x12589a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x17627c4d88b) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xfe1dc33837) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xbe16c2784b)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1aa34c62895)) (.fork (leaf 0xe21bc3382f) (leaf 0x12c828))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x5)) (.fork (leaf 0x1c629c51883) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x13e2444788b) (leaf 0x125643484))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xbcd722e2)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(bitC h 48 1 3 (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x19e3346588b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x123816))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13225c4a889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c23646a899)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x106605262))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x15a29416825)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1c234466891)) (.fork (leaf 0xe21b43582d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023e4748d9)) (.fork (leaf 0x14227c4e821) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13623c45883) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x11a804)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1de37c688cf)) (.fork (leaf 0xf21a433865) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ce394718a3)) (.fork (leaf 0xfe1ec3986b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1ba3544e895)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b235c69857)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x640a813024043084)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1a228448889) (leaf 0x12d653278))) (.fork (.fork (leaf 0xce19431823) (leaf 0xc4581300)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 5 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a232462889)) (.fork (leaf 0xea1a432825) (leaf 0x122814))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfa1d439865) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d62ec5582b) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a233c64851)) (.fork (leaf 0x1d61ec35863) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1ca38c52865)) (.fork (leaf 0x13224444809) (leaf 0x1378be))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1de3ac738e3)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ba2744d895) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x116a2b)) (.fork (leaf 0x1021e43a869) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x2023c440871)) (.fork (leaf 0x17e2dc53837) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xda13425845) (leaf 0x5d03a)) (.fork (leaf 0x16a29451825) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d239c728c9)) (.fork (leaf 0x11318f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xc0d7a2f2)) (leaf 0x2023045e8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [81, 90, 18] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 4 6 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ba344668c5)) (.fork (leaf 0xde1a433827) (leaf 0x124818))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xf21dc2b837) (leaf 0x10960b414))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1e635c69893)) (.fork (leaf 0xfa1b43282d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023fc778bf)) (.fork (leaf 0x1822844e891) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1d239c63867)) (.fork (leaf 0x19a2b44688b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xb7d68236)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1de33c6388f)) (.fork (leaf 0xf21a433829) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14227c4d81f) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d639c718a3)) (.fork (leaf 0x1021f43d83d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1822e45b899) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1be35c69857)) (.fork (leaf 0x1e61d439833) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1322240c809)) (.fork (leaf 0x1131a7) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1da3ac7186b)) (.fork (leaf 0x16a2644a893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xc7d8830e)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 6 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xece4168a14875f08c42b443998a262b9a1c1c82b06fb1fdc42e437b842e0c74406888a86eb2b942168435012e11c410a436d95b205c426b827486ab2a7c3b2434d82e2117a1a5cae714ee297a1a4c2270db61c4c369434586ce0d8c10a433f83b22b62197c78906390cb64438b8b11150c9653b8a7b06610c8e4c1898504250c7644b8891042d0c6e41d8a3b11050c5e1f585188627151c2874307922e0c1a188c1e111ca0c1e48d8216860b047c0908214860722cc45b821283c32b8447081e111c90bf6180830304290bee7c08f9084ef09dc6e242f984ee370a17ac2771b810bce13b8dbe85d709dc6de42418482336a174c24119b10b9e1208cd685bf090466a42db8482334a123c24719990b661238cca85af091c66442d5848e331a15ec2471989095e12b8cae8577095c65642b984ae32aa15bc25719510ad612b8ca68567002c64f42b184ce3122157c267188d0ab61338c448557099c62142a18292309a130c261182d0a6e1308c1484c7098c604426984c6301a122cbf904d209145f5429984d22f9a148cad50df10a2656886e8850f2b542eb427d94ee183c3a8427b95c60f1c1ca42779b7200046dd427583aa2b62139c111004e045a138c07700e109b64c389890425099660f8c2104bf184456d42579946089c65242479982330c0b9c17315b1090e6588b2f19650906667822b19a108fe3258ade8297323c6468c63165103d607a8c788017002c6448c790472002c12782671912052c61c8c4918b6002c13381491912052c6458c7118e6318c62b8c4704da30da11ccc4d164e313a0a5cc79185e2c6c618400b84e2052c1338c4b049e30f41328c2d04c23074120823f0486091c12b823900163e3c7c68bac8017002c5dd423984722f2212bc25717a5091e1238be08487090c5f8423f847e3002120c25f181d052e133824f029209841318c5f18c231346278c49187230ec6178c29182e3024139824504822fa45f58be517b2052c5eb427397f204045f9427184ce093c0a48c7518ee318c1358c5b189230ec136cc27183e2c54610426b98c631345918c4e84d309a45ea821917ad09a61208bd884cf30fc1148c40849f05241328c2a8293099c134824f048a09045fd8bfd17ea2fa45f58be517b205245eb426984c6302a133c26118310996132826304be3032132c2611835098e601800318090986608821b1825097e11f824f17fd08fe121823f17dd090e123824317bd091e12b824717a1095e12b825f1f1a3e2c5d5425f80162ee212bc239178d093e11f824517d908fe121823f17b9090e1238243179d091e123824f1f163e245d4424f80162eda123c2391789091611f824117b508fe121823f1799090e12182451f123e1c5d3424580162ed2121c2391785090611f8bcb0482090c7c28f831745090e0058bb0848308e45df423f847e09047c38f85174909060058bb2847f2f0411ccad31779002e5678bae801300245b2800a846f00245b1800a846300245b0800a845f00245af800a845b00245ab800a800f00245a0800a800b001458180068457001458080068453001457f80068007001457e80068003000457d8002844f000457c80028437000457b80028433000457a8002842f2b545688aee842b2b4c5678aec84272b4456a8aea84232b3c5698ae8841b002c56380088417291c005420592c6002a100c961001507f6412800683c3208400341d3903e001a0e6c7f10005072e3f68002838f1fa400141c38fce000a0e0c7e5000506fe3ee800a837b1f6c00541af8e1a001a0d4c70b000d06963848006833f1c14003419b8e02001a0ccc6d100050616366800283071b2c00141818c7a001a0bfc63b000d05f631b800682f718d400341798c66001a0bbc631000d05d6317800682df17e400141698be6000a0b1c5ef000d056e2f6800682af17ac00341558bca001a0a8c5e3000d053e2d88002829b16bc001414b8b5a000a0a4c5ab0005051e00385a90009051600385a70009050e00385a50009050600385a1000904fe003859f000904f6001859d000104ee001859b000104e600185990001043e00185970001043600185950001042e0018593000104262c58008820f162400441038b0a002207fc581001103f62bf800881f715ec00440f98af2002207bc565001103c62b1800881df158400440ed8abe0022075c4e9001103a6273800881cf0f9400440e587c6002206ec3e10011036615e800481970aec00240c985720012063c2b7000902fe15a8004816f0ac400240a9855e0012053c2ad0009029613b8000814709d400040a184e6000204fc2650011027612f80088137061400240998306001204bc17f000902560bd8004811305e4002408382ee0012040c175000901f60a7800080f3052c000406f828e0002036c0a7000901ae052800480d3028c002406581420012031c09f0009018604e800480bf026c002405d812e001202dc09500090166037800080af01b4000405580d60002029c0690001012e0318004807b0184002403780be0012015c05b000900a602b8004804f0154002402580a60012011c027000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800f0005) (q (ReplayFast.packedGroup 6 0x78c0ae81868a27144c5734489891204621ecc3d915c918d63d28ade8a1f143c57345178a2e2b9a319c74b15b518c63a48ada8c5f1d3c56d433186622b82316c0010fe508c61188ab28b0f00144144237846e161a1cfc39f15c518a61ce8ae28c4f0e6c57146258f422b7a309c79f15bd1846114863e8bf3239c57045f791c62b82148c173052109e600082788beb024c56a86268be7239457045f1845a259a2f7c42d15c913be113815286670ccc5704335866a2b8219cc33915c10f9e11683e68433086c038402d843200b20edc1db15b10afe00282be886b10d4572442b88562b92218c43115c910be2178ae4886710cc572422f845e13ba0ebc1d715b1019e001806684df089c3694007800e09ba2f6c237157117ae5308ae68bd3299457345e780122b0a2f2ca5d15cd16fe3d18ade8b1b1d1c56d451194c62b9a23eca5f15cd11de2888ae68573086c2fd42ad8f3a2b7a131c0090b1908e623b847d15e102c615c80b1192e052c6468c8f19321abc63c8c7d18d2098c626823f189d02c62df82ad18f208e42df80b104c631ac62882ab0ade099414d82690b1e0a645f18b0917c908e66318c690472098a058cc4d0162313a265ce77099639e22f1cae7153a15222f0c0bb017208422efc7b10c1e19d22ebcad902ca078c0ef45cf84aa012408845cd87ea08422e5ca19171e28422c7c58f17ed0ab61568c80881b10347aa45c9881a3d4a2dfc2ad190509961328c228adf15bc61945b995b618342dbcadb0eee1d2a2daca371436082c44445b39ac61dec6b245b195b61dd4370874e8b5f2b6c57985910ef21d2a2d6ce77123a39e22d5c273042916a600282148b4f367c12e8d9c8b4b35c46b18d65167d168e71488991c5516864988af2872b2b8c1ca8b21073d167e15384688b3b05c4233459b851e0cc22cccae1068a165e57083a7067115a618e8569042d07760ee8ad88b2b097456c84e1009e09d22c9c16d15b116465388a6b15e514f65728a7714f62b84147842c87030e6c5a6839486ab246448a8af286270c4c57342b395ca0a2c2388430855f2b94147852308590a86311835484d7136c0c684aa84cf1c4c38c821284bb097456c425787022474570424f8e361c74109424789c214f2121c2190b6909061a88e6282931bcc3ba876881eb045458c811a81e70d941b08af08017090c2c88241048e098465f8257055e0a840058149049e099c64f8c8d1942313413580f3189e323c610865481e7309c61d80f5189a32340798c2e81eb312461b8c4718ba31c407a8c8485430a8462b82b3029631b2157c2b302960abc6388c87001632822c8c57f19d1090e67d8cf90b22090c675459184c232ec16c82e9057715fc6734261857616441568c8704c20abc6394591993a0ab46408c791936323c5958c8c855b09846378c6d04d6098e1228c5284c309141508c58848b0ab42c8859304c2098c2c782448b27099461245918ade30d22c7cbf300a22fd22c5cdab000e36b22c4cde5000a379a2c2cdf3106237d22c1ceb307aa3ac2292cf25145a3c9a206cae5081a3d442928f4e881b103457345819ee208dc7b942b19ef200247bd42af85423174158856f049e30e2150c2af0b02099415045818ade30da2bfccdd15be1c7c66f457d9bb20aa46eb457b95b2135c2bb83450af3059c0f181dc8aef2b640f38043067d15be6178093186107666468c8f0d861af410b41d59c4638dc71c8e291c5638745a98e1481072b640ea808303b115a63fe88648acf1ddc3ba831c8ac7000416285628acb174c10b4563850609e22b0ca191722284a2afc74d15b5157645d86050bf5156e2ab878b07b9156646f8ae08aaf1e3c3c9831c8aa339dc73c8495126a2b822a4cae714ba2e5453245258a4a2b9228ac51515cd14fe5738a9b12f62972054c35301520d6229ec2a708bd14e635482168a6720dc41c821280a3014456c453195ca12d41f9842c8a5f11c423982148a4f238457044fd926624dc10b44fb82ba0f6227acae508e6057421844f195ca11cc0ae843289db0a7c23884eb88d22ccc23144e98d8a1b1c57944e78c0a19c2206cf4f1ea2103453c8ae089cb0c7410b87f510c513563db879e899724ac4928216899320cc4c38a12898f1e1457944c587c62972261c97f12fa084a25ecd171a5512c656d860f15c112be4748ae088730fac21c41cb8382072c42e43e5878e2b8a0bfca9107c905f60bf817d0cdd12b656c81df16660cfa252c3dd10bd1246455849089473ce41178f3a892b39dc1b48e7889231ab44b3448b842e1ff44744489962e0452242c39515c5120e7258e5e89033afc1168ec088cb3d6c232447b872a2b8a1ffc3ff1ec911961ff8f62866f0cdc570443f952a2a3457944398a46145a1edc1cd07b510a656c845508a2076a149c29315c9109e4bd8a9d0de61d9c0d789d8884b21e4439885e88432a543e88ac2883719042fd4415872e2b8a19bc335168a0cda209cad909b60cfa207cf0508ea3c1a206cf4f0a5a3d42204c85d171a216a200c92715e50ffe7af82311ec10ff6515882d0e2e28521f1c8bf07c50f9654c8af2879b0f3457143e3917a084a0efc1df15b10f860bf81a5042d0f7e1ca8ae287bb224c44a8af287b7061410943d988622d1421943cf910a2e3444143cd92920e721dccadf0e2e1e8a188c31115c10ed62328b4b08cd) (ReplayFast.packedGroup 6 0x371c1498dc88f47371c4028dc88efb11bc3be42a1953e188c150819f0ed51e2e35b86d50d723a6435e82e70f151e8604983528f2b1dcc3ca479f8eea1cc23cec2a509d506a60d4855e8f2f07d411747958ef22bca039c07304311e4e7428e988f23086c1084707809a1c1a075c0eb15e11e3e18e8217101a22323c6c26714251e2e3628ed90f023bac77e8f0e8f13205c51d888c84af095c10a47859e5e138c79847818cce160c1ff866d05761194174477d88da2bc23b8c777042d1d9e2e1875b94561d3e42f8b8310c11d3630382b88337066c31b474b88da133c23347498eee186c3b547478c060ae2245cae106220c1c306848a8e8b0c1c10b87fd0bf109ae25a826a8e8325042e2860f0f7e19c2296ca8b0a5a2b8239dc8a711462bca39cc0b3016a084239ac209040e1b7a399c5450aaa1792398c6f30ed9179e51e85e68e5f28dc393ca2114351c36291870c837706d459681ba8e4b2b84146836306711b7618e87810db91c8e2de82428e4306441084715878e02bc1d047118e2a1c44109471f87de0fb410844079316101c57347198f5e1c5c3d3418195c2183431981810be5186630c87770e1f1dbc5bf876a83e714b4291851083db07b40f983448e1b14b423e45cd87e61732385cae10df21bac03d83368e130a0413c4707806202d40c5802c8e0b0a9413c443988722b9a381c15d03711c06104820704211bfe14282788dfb1f2c3d486248df3078c0f38344849b0934312416b82d613ba202c4050806084237bc1b1166e06ca375c1e303ce0852374c71714561582373c5230a31166e570852d15ca2b841d3859a8a5b14b457246e58072079c0db46e38c9a0ae21ddc3bb12862b8236fc2d105a6084236ec3dd0efa0c7236cc8110c591b567428e87092a39ac7268e568da711bc29d846885bf3b4c75382de8da339f474846cf9ca639b2366ce531ccd1a067178e428ca709a470c462b9c0a38622c5ce051c3d16162c585848c0335a46be45a79ad2360a2d0c4911aa5163e69e8d528b1334f46ac42db85b634aa2c0ccef1a110ad615a8d028afb33bc68142eb8556169c71842ab84d2162470d42698afa09a415582eb1b9d15f62be8e0684d315fc13486531b2915fe2bf86011afd15fe2b785a11ad515be248858f1aa9124624885811a7d124616d857f1a590b6e16d856f1a310b6e15a82db1a0909c610d8270856b0af415a8cf0845b24f41168490883722fc301821b0c3e106a2edca41131d1496555862a89472adc2ed442d956a1baa122c2450d0102961228c7d014a149464a42bd848a0af42518c7e881b10b4206467d885a19f2333c6670cf91b2e7818f148d933c0c78946c59e023c4a35fcedb1de11af676d8eee8d733a7417946b79cea3a2a35ace731d151ace73a8e888d6339cc74446a39c96398234fce251c751a6e7138e3a8d33389471e46979c4e38f234ac2d71c2109de6c482768d27362c13b46919ac235d2347cd5f1ae91a366b08d768d1734cc6a446899a6a352a005c00b1a491a0e0058d228d0331f415e42458d02091462a468198a231aa158cf6905610ba67b382b085b33da47b642bb9ece3db2058c0b11a1909960588d0a801702c40058d0e84c3099467940b18d020aec17482d90162098465e468184ca33da33fc26519e90ac67b582b087ff3d741ff440d9e9a103233ecf4b081917267a485c88cdb3d1c2e4442d9e4610b2333cf2108590be678f82f88b073c7417c42f59e320bd2179ceaf05e50b9e75682e689033aac24085831d7112062408ec68b4f385c2c4c57d1c050b5e6ea82d685ab374c16a42b79ba20ada2c2cdcd055515f617585850b12372c2be8dda8b1316246f445858b0a37da13bcd9b04ed0a6e6cc829a8533365c14c458b9b2609a2175c65305d6162c6c885a71b41162e2c58dae8ca735ec300cd670b4335442c7cd3b0b0334a42bfcd150adf340416dc2b519d90af664980a4856b14942b782db057a32d464882b48adf15fc670452598f6128e6288c6681472f9405142fb97c6028a158c2fb056216047bb42b185623dfa17dc2fb094616047ba44a385623df2216c42d1e6e1494796442d89463d0217cc2f91e6a149479542f989463cfa17ac2f51e66149479442f589463cf2179c2f30b063af2179c4811d950b9e17385831d750b9e2408ec885bf0b7c2c18eb685bf120476242d785ae0b7c2be8de285bf16246f842d78b0a37fa16ac2d505ae15f46f042d78b1237ba16ac5851bf90ade15b82d50afa377a16ac5891bd90ade2c28dfa85570aac15b857d1bb90ade2c48dea855716146fc427784ee0aac2d38da88557162c6db429b85f20a6c2d38da68537162c6da429985ea0a642d38da48533162c6d9426985e609a42d38da284d3162c6d8426584ca0b9c0588cb905ad09962bf8ce4814b029416f82d5056e32da052c57f19c5028e155856f04ca0a6c13482990b1d02860518ae5044e0284052842d08be1b7c0b986d28aa339dc73c85510b4117ee10d86010bf5194657183c70701192e57183a70735190e51583b28b3f15142cf4153844e0fbc0ac815280e3086c055808b00e1157610d855c89f72b9423984fa8c832b8c4ac80af073900260048ac28c7f002456144e78c8e139a31ec21b0835108600484208c770d645a5835a8c730d7458c83568c6f2b6c3a78b710e99061e115847302ce))) (q (q (ReplayFast.packedGroup 6 0x2b7a371c6070dc51bfe1f682a50dfd16762a3859c869304f41a440ad809202b2160c403058117ce2f98ae0901b229456c463f92aa18fa30ac1d315c207f440d880c8ac70fb415285628bff18542ff86e28b0316142c04995810a045a3ffca2b0ffd264e53b8510932309e4108498f8b82218a4c5c6db0b1925ae4b58eea930b3a64173434b95ce26241a544bb880a058a236cae5097611b421a482390462b9a4c0ca2b0b8a2172411c8b514ee208a4bcc8b512f117b654285ec92f309b44ba49778dae1dd4317497594ee24aa4b9c349042525c61fb83f904210d2609c810d0691209608b8b0d023119fe33f86bc815b02b40c5882492df045c587811a91973a04240c8cb1d2a12024b6cc8f025a32324b5c8050f2739bc3c982e68da338a45a98e2a85bf1b4416f496995be1f243d6862492cf1c6c4bf8a1092cb20b45168a1a8637205c18d496395be0ab45bb85be8a5b14b456d49618c421d1a4afc3030e991e1e06482148b6335342d98d571ad915e62bc8ad8816f117c05b84668b4b2b6c3df85b08b2b164c2ca42c185020b040b142398246049411c8304848b35cc2d28d4d1aad080e1228787042d07fe0ff820315e1256e046821892b302ac0568210929b3a147878e991dfa0b9c4a5c8051dd5251e1538638927f136c13a493989ae117a49ac4d708cd24c60888b1f022524be01a87b492572a7c5334929855218e2493c359168e0d5a492cae106722c4c1994923851a085248cc10f0216246456f448981220d62022c045091124763d8860f0ce124663d787110c25245653b8a66921f000c1b98214921705b422f490994ee163240ac8150c59240602188a491f32b64021825303bd23de56c81db161a077247ac7b115b523be5158a1c91d3095413a48e7807a00ac0db48e582b22b92471c15f036d1ed63d787b5036910de0ae8473086d238608a805d0221057e0af8ae491bf235c13980a90429236e2d18e3291b32a742f248d7823e021c08b48d587a2234e04883528a731a9c29c4325864a0a3c57248cf82460494578485381b20852422cef30d8a199c1ff8efd1e1e160c3368465107d1fee56c816703c6076a3d5c22b042d1e96571839d16a221fa3c5c29310a618b217dcae505f61fea3c2c2fb108a1e9471c8e491c661e2a130c78519fe2b6467581eb04c2341c68d478185f61eaa35cc2fb0f0119fe42286b885bf1e9442282de85eb0bec17a4481908a12022c2c7850cfd09a63d1858481471e143d180a304d2387a15bc7a3056d0b563d182d48d2b1e8c34a42658f0a0992466c78504c102c63c280b085571e143d180a30555194e05187850f46194a2d0c785014616822b7c785014615ba175c0a30f0a1e8c1758e42856b028c3c282b48aff1e14051857e85b71e1405182da857b1e1405182bc814b1e1405180a489231e1405184911ab11a2e005868a8d13002c344466785f6199a206c2fb081919f617d867c85f30bec17c458385f6160a35fc7a50d7d1af63d286bc85cf211417342f3908a3a7c17948cb8f4a3b5a402c7a51db1153e32386490425134e4a385ec852720141498ae084b3153c26983cb04b215cc13148c98c8e192413648c5854a0d4a458cae1051e0e9c19848af95c2084c45687f70a4d12a62548f168bef204c3e945f38bee2e0c2f948ad917222ec10948ab89ae05b413a48a7815e045a452c1d71672077a451cae1068a0cda450ca0d0c25227616282c90421226e5738a9f0bc921fe57183ab073521f657083ab066d0e061c08ae28d5f323c3578c8c82972b847278495029521ee051878519fe0b6a43cc17103b90e7657183ab073921de17d8eff0ff21b2c33e858310eb0ffc3368465107d21b605986de90d3214c42ac24f1421214e415882f04251e36515878c8d0720b450b439795c60b1c1d6839680171e14341800b03d633f2005c26500151e9676684071d9d1e165728cb102be32ca17dc78515b1028e05185c705f51e8e3d187a515c121167518ea1129120fe7b782b08e8b1d14570410988be118c084877c907b2b9c2a2843889c7138c26b8a148e07078c381483b8fd61c9410a4839953a25ec5334829853e0d8c31c480b8fea202c3164827854e0f0c1ae43498426130c37a8348904b00c4016482395ce2a7c2884821953e15541ae481f96da19ca40ecae1100a183c293481b96de12ba40cc25f0c1e0cda406c1fd03a617da020c02f008200b2404c4d7095518f630e863c900f205c4ec480395b205c4445888d00a2138c13a4801850a058a3ffc85f03a621720d2c58d034a18ca0b1c2a304f1056e0b1815b0cdd1e2e7238e5d1cde1e2a184c309042918fe54b863e8ff73bfc36587810ff3103c78747f39df23c2a0fbcd1103ee344a3f8c16708e60ed23f7c4bf15e11e0e0b9876c848b358c3c18d648297395c7358e80814b09140a580a48fdb382470e47eb95c201ec1b3833683d734440f58d128fd339dc1bc8e788fcf0854375803503751f962318b4908cd1f8e04881108fc30aec17447df8aaa151428847dd9a7235023b3c8970ecd1f6e4c387d28f0f358c3c38d6489fb39dc27e8e788fb31dac0cf87648c7f28f431f47d79456284a3eac2a508bd1f4e3fb862c8f87138c56c47c18a7611bc23147bd859e0b2c10847bb910e2e2444447b98ba6221a3d9c6db04251eae779840f0d8a3bf478787808f4b) (ReplayFast.packedGroup 6 0x38a439d8e2a8e2b0eb438a48ef905a23ba4cac435086214b44ca467582ae19d2433c621134512762e08866892f038c07081b2891b125c246849b093a12644048ad8921f1fa410a8e7706e639e227ece771cf21fa448784fc95ab1d3c2e08568956b2504457402f805e2ad2569c6530d012b462e08acf82aa19ba566c7750c612b2e4448b6b111915665c985589593227c10b4ac795ce146c29a8516951712547264a498cda11924d5c51b0a3e2bc2076c0ed15c520fe545883e908b2a2c42242fb95160bea43bca8b10ed1e1671f8a8b0f0921ee6938a4910f51e0654587808d732a2c35c46819c7e1a02051cd27149226ac05146a39c7e1a8a241ce3f0905194e5248d270ca516865248d270b4115be5248d270add0ad652482b48aff2924693857e85b7292469382da814b292405244bd9a4e12f2248cd2714921242345cd270d15002e693800b1a66352a1ffca8b07fd11965458464958b38fc7234ac39a4e34c2560cd271a5d2afe71f8e48957b25042e386709577255c2e9878e95730c743dd4ab795ce146c29b851683a7148c2ad415b82b60c1c10b81d30bf1156e21a843b0a2d0cbe2ad832f07b92ad601f802c93bf17044ef87ba88ef2b9c28b8b3d08ed0c460d28310956714b42c64ab1882a0e7e592839e955f07841f047718eea1dc2556c08502252aae0ac84ee955308fc31249c18c6618dc29689c0806700cc290499582be1632128c25102522652175c5e107bd03b61e3847a81d710c407585ef01da10c2155cd271c7e292415586810da20baa43aca8b0cfa21d2551c40710112a866b78d390b1d009601282fe953314ec2a689a4952f169c14c45e392f6178a547ca2d1425026e0ac84c1036500f604d8214804f009c01e84ac8f0f01ac02587868da31b4470a4a8b9eae15547ac46899a4e34c43444a899aba0912543c60915032a0433c4a8384ba18920f7cae712f617a20f6c1ed03de03ca33cc67516ce19e20d7cae3047e0f2424241a9835e06a239ecae3106208fc1e383de87c31cf42ef867102ae0f823d9c18f15b116ee2dd87b2950316341f0863282d705640b54a7d95c21ff45224a7b95ce152c28acae70a2a143a53cc133022529d601e821494e72b8c1d68a5694df252c77e4721868a0cca0c9c1930e4129b63158a698c0209a2532cae5051e148c21a435b86b62c741ae4a63851e10aa52fcae30c522d443134a5d82ba06da52bcae3079229360578628949714cc3dd42bd857a2926626823f189d271e6a18d57138d291e4cc8e20948b2b844a0860f0ab1290e57183ab148302bc3134a33906620d410946af811e0d4a28acb5b0a290af615e80a50d5e31e2485c405054e242a518c71b04dd0de604383788f570dcc49987aa944f2b9410a828d06e9234e2a988d29247248c1a28a2704292356153855311a928be1b380870c75289e29782be944b057c2c64a1f82be18ba505c09106a5282614c8d6d1b010de61bc863a9407120477349ff89f627da4fccae507d60aba4fbc34510520d64043821493eb2b940ae847308551e8e2db87a293e705642f740658662019419c49f195c2183c4f349ef92520da4475429993560a62134c9ab04d10a6e4d5829a8d2726ac3494277935609da155c9ab0555194e4d5865285d726ac17549ed95ca148c1f5843493d7014444449e795c229dc29349e595ca08440ac89e48f571eac10a49e595ca1c7c29783d893c70a5c13c49e192f628ec50d49df8c661634337815507c10d5e1ac835707aa0aa4446472d95b6183c396452181760124016451d8a3a14844d249dd854e167c044845e93b70d7402f835293af15142aa85e88bd72b9c53b88b50bd5275632287b10f4d20fe72b8e710d6e19fc362866707fe20fc232866d0b063c3c77e894b130a3a1436a85ad1cc51f766b882450b661f724e9cadb0ace18da4e8c04f01e9273e3f484fd000614ba2e1c31d0ad2170c3a749cd945a101c2f748a99c5222a471549c79ade34dc2c749c388823bca4e0c15f0bdd26fe0448468812f025c21a49bd8f8e16324ddc0930ed1193e3e18a3b0c9d25be042896e8bf7185c2fd49b98dea09ba4dbc4e10c9d26ce29685230bd126c604883c706a526be36085c10cdd26b63bc87689357363c3e38d8c816302c467f8d069353192439149a795b629dc307815f0f621632279c52d09e617a21d0c3a107620e94578464f8a8e0d32138c95904e11936326864f042526960f481e515e1268e30282b893432bcc3bc8a7f0c65267e50d8b81142126761e3827288c3091c27082a716b21182396cadb14ee1efc4c5472b8e561cb42c649219d0a26144a5480599d6160468d8d1d03d633f42be41f595c60b0c0fa47a3834a085a35fc24f0f9a19143d346919d023a0c2d68e630d991006490840083eb0e9c1cf41ef83de07d41a2468d8f9a0ab2339c6910d1a358c6b28d5b167e35320bdc67302f619c235ec23f0c2516ae1e380a90b550bce17986be856f0bcc35e429985320ada132c2651a3d02c60588d208d7f201435f42d7900a3bb216ac2d50f460b5c709499b85aa383a4ccc2d51c190b9e74d82e68f8f2b6c3e344bb802612ea4afc13912bd265e09e89870f1506060c08ada8b3729dc2cd4801859620024bbc97715b525d645a89748bef20ac2fb48ab832a22aa452c3ed10011f6e41987da90370a1457246fd8dfa)) (q (ReplayFast.packedGroup 6 0x10f41b98824868735e42b584e10b46385426f84cf078e02bc572840f1dbe07f42a28adb1cc63c5c2d88d810532266c7108e37157e1a8c1a1856b09c220b426f84cf078e02bc57281fd0a8a2b6c3e1844108b22bf459683530a36024c467836f0b96272c4e489c50ed21d942b3825d13d50d0e7798109087a2cb4291851b1c9a233c72d88251cde0d0c35b8e771d0a0adc362866707fe0b6415884650cda160c7878efd12963a344c24463971a2adc21c88cf1c9a20940488d4d0b6216cc6c3829b05aa1a7c2418b350b1e169c14c899b1c42151421c8e4d09c2168c71b8abf1cb6398c73786b715b602bc1e385b31c2a3d1478b8e8d070235e433f8e010c0238241348e1d0c562e143408ac515161b54173848112963b9c17d4373965a146c467410989da137c59984cf078e02bc31c87c108c62d8c4678b57006a010c03380f501ba094c084436f8a36233c1e383530126148c296863915b6093c30382b90be61e641b9836f0c662d8c4d5877b0492094c00346e3882e107c302c1b9160a06da130c261158117fe4028ac08b933a3430082691c1638747198ac51cba39bc35b86d50cfe2614362894b1dfa3c3c2c1840d07fe1f8423285c905ea3c2c77c8ee709022a2c340862b1c020eb4520456595b62b7c5e243278dc617fc049831d15960d5c154832706a617cc1ea89330aca221a0fec3eb15c906065718adf15b61f0c30787b1128207f45e38ae315b62b7c5728bbb0f6218142a28ae512822b6c30789b1087a20b459689950a5a148c51681a503022b52302cae30a8a2b6c56f8ae5177625043d8860f0f860f1c3028a77134e16343198bc9165a10c427c8523145a279c55787f70c8e1cf4464824f142d18167a28bc71c02398c78b8d7919d623340588689158634dc6a2867318c60af44028ac11a822a24349869515b616c46c3829b1332360414c8e091c461a5c0ea8abf0d4616cc6a68ae51dbe2b6459a84e10b1e385430085a31c3a09a4719862b158a1a0472e8a8b1cde1adc36a82b705ce252c43b8ee71d1a12020fecae715d229dc3ef88c90b1a18cc3388aaf07c216f43fe826d11d61d343028b5503fa024c4168356979310f45ab863900061e8c3fe893311d52f1e56f8ae315b62b945dd84c10f62183c4ca89c115ca10f426085630a8a2eec4a0860f078e2cc431c8b5700061dc43fe89330bf20abc0ac85e1113a2eba5e2c6450f9a2d225e1c25d0b7d2f061828824977f2b9c1368ae8977b252c3c04bab8efa2eaa5ddc40707d62ba25dcc12515ca0fac4d58374976f16cc6b64bb5875a0bc256ec1e1034a2b7258ccb3916312ece288875d0c652ec656c8cff03d60aaa5d7cae3175b0e9c31444d394521f142694b5d8d6239bc5ae4b2587fe2c925d5c9ab16592ea6647813319192e9e20682f507fe172416c846505612e961e88b3096332b9476f840f16312e8e18f8626973b0ef45784b2d965a2b925b6c1b511c62db2596c435165a10ba5c8c09115ee01445c84b9b8f96189249bc60d126e17ca5ccc52d0a46149a09bc137049e1a325c8c35311be0aa4115831d11112e3625f851f0762092c11b4b8b807613041d6889d05e12da65728123024a2da41824b898f62153c309468d8c9a1a325c3c12103ce019a09bc61d0dc504d66468135026d2e162d18e328fa71c6c1278a330fa52e0e26185ca8c3318643cf82169703168c58d49a193422b6a5b7cb6f04d12dfe03b895a82d706240b54a4d878e29325bec25502212dee4c2894b10ed29061e38a4096e308fc1e38380850f01441434b6f964e18025b6c7c70b192d6e2188b5b08552b267148e2b11522b2233ac6750ce12dae154835296d305740754b3599d62b6467f81eb1669236e46d8ac496cb387459c46059282181429388eb16aa209a5b1c6eb134a0ef44ed4b61878e2cc21bbce771cf20dbc1bb8af096bf03cc1ae4b5d9d0a19fc4c2894b10892d5e21e843b08e62c525a9c3eb15c92d3e57185e101d92d366c2829a8ec71d8c2884b498f621892462c545118a08425a3cd1b15812d062608ae4967f227438244bb8976084259cce3315892cd62be84bc83ff39dc73c890f06ee0dbc0ff4b31811a0d4a56ac94115a92cbe1e385e107012cae25e8d42939b172c4e68a149653286c51685ee964f12f42c747ab9d0239dc73c87e90f55178e2f18ae6964b1f84591c2f5164317242324a6d94da1a023d5c9370f552c7e2c78a68963b10fc5334b1b9cc6356c3ee8d85053626646ab8d6d0d3638846c08e3705322afc70486a31c3a1e12550cd4315412c464a58f4516212a866a685b11aae2a8258cce631cba2c4a58bcd8105312c561ae89db10a52c4e73786b70daa19fc4c286c512962c4677e8f0f161f160c43a4137826e2bc229bc0910b9d03de29b80f706b915fe2bf8268961702e4046811095ab0c7456a4b09860e1e3c10b831d17121ff42c34a8b9cb239ac3488a8b1d012c1e4f182109607021c4124b018c9a084c2ea824295ff25ec4774afd92fa17da477c71711dd1bc612981148aaf1b5c3788a3082d7081c0b5432f8aae0cba57dc6e10c6d2be653b883895ef024449840d3950a29fc57940cf81a6033c0da461f8c3e1b8a57ac97b15362452577c62b0d012bb63fb881493d727ac07a4aeb82a2085a48dc91b0be52ba65738a7708f92b760c0821695af2b7c38b86128e77) (ReplayFast.packedGroup 6 0x16c458b45bd928216f448e49fd814a15f24f5ce2113cf38dc45549cd874e1bc2489ca93122527262a2850e932f2b6c69b85b3163d091624c8244931b38044974295852a2b924bfc9271625257e5d58ae4926f39c474246c1808614ba24ec0ad1321091649b882d15b62b941f5849d15be1f0c01f824509f229dc495898713122cb423a8b8913fa093c31086070e9a1e642dc81a516120c743dd81510e9d0e0e04888248463159c1ee8a7f152608c2122cadf15b624dc4168ae507d612743e1803f12821ec430780fb10ce09142968b990b7206943fb8ad5063a093c5168a210d81091656f8ae315b61d8c63c80a5166a2b640f58937007e3a3467f886701f61ec44a08f450b66168c4168e151af22b941f5849d1c0216b43e18f17165a10ec4e1839912be1ecc12780010fee204431689fd0706171c122816b043a08241088521072218aa4afc82d15ca0fac50a89cd145a28840af895e8c5717842e7424599d62334058800b1a0e2d1c6a3867307fe1a7c6a18d5d048a2d344cc8e211c6e1a8c572840f1dbe35342d88b171c12387459c89270d6619fc362866705b20ac452485831e1e3bf44a589851d0a39c472c86810c5629a469b858e92bf274c360493789c22b62497c58b0b462ce224ecadf007e24bc56c84e115ca13041f587c315b6183c3d88941105a2b94433824f1382265440887f70ace1ddc3ba84750fa62c244fe849c925f2b941f584c115b61f0c07d882d142a288442686c109c22b62360cadb0c1e1ec44a08ae5132a258c4e084750f921f3c3bc87770eea2bcc1aa8b09129e1b042f845e7954a179a485c11f024604845dc48678c8e219a349c2d715ca3bf42078f0f0d962c3a23dcae3078611ea008c011001a242a138c011002609c22abc97f0aad0b5634982d484ef09dc16a46958d261a521ffc2770d290b661ff82d885770ffc15d46a3957e1a8a493cabf1cb922ae55f8e5a84cb099456140b181622b0a14dcd8705351cde68e8ac082b7056c57043e18e6e0f82443cb2f15c51a363468ade855b1c5c1564357924e0d5a42dca4115c520165a48ade90032d2456f47ef94762bfa3f0c10b12bd1f6e09d89968f1704ec09e878a8f8b0fa40c684b510111f06203898c86870d0c5714763978a2b7a0b5c3f902d51cf62b58b8c8c7b180c31e46f195622b8a344c23f150519b61f688008c0322ac56c45ed91721f6a144c15f05111726545814a8b4f00d4033c12103ce010c0334137898604da2b2cb5b15c9121e46786f115e111961278a3314290a560918125119e2da44d584871659067e46788a6808b0484022419b833e066a13cc29504f10b263dd878900a20f540884033859200ca231c2070412227220fc6210e990dce0c5836f831208421a1c2c314e500ce0c58032864f09744b14299825a2ab2134cd79162d08de5208ae283fb35b454b41c5975a2b8a0d8c863171e216a0c0c82d0f7504de5198aed042503ee4a08a2901f5042625e858881f71f142f640f9824e03d2077c94b1dce3bf477c8f0f1e16160c5d3403f95be07f45738ae5081e2b6c574897b1de63b7c4c48987080e29dc3ef818115c634dc7318ad9099e138426f84ed1c2a168c07d82a9087a2cb40778adb15be07f4574840715ce03ec21e8b2d054a0aa456c84e1105a168c70a897b15ca29dc3ef84ed1312261c0c08ae301f200fc270882d15b61f0c56581090c0e0c9c0d287b0807f31e405783c7014a00fc56d85b319d623340588689158634dc6a28673100a2b046a08a890d2635e46c2829b05aa1a7c5738ae912f63bcc4c38a771e2e093c59a86070b1235b46c082991336388471b8abf0d4604dc5d987630f321d3209bcd791e8634dc6a6858f0c0209a47058e1d1d1a2c62077c0ef09c220b456d87c3159604243038327034a1ec2077cc79015e0f1c0528805158235046bc80ef012235342d88d81053216cc67588cd01621a245618d450ce620145608d4115121a4c6c2829b05aa1a7c4cd8e211c6e2afc3518f17166a163c2e440ef95ca209431d83050246049407787ef09e900fe26f8ae509c628b427a843116d20564412803f010e09740e281cf042a24bc2df4109905a093c580884b09c503ee56c81fd15ce2b6c56f8ae912f6101c5728a770fbe13b40c08ae309d606c456f81fd15ce2b9456c8adb15d225ec53b87df080e060457180fb15ce2b6c5748989130e04da07dc10901f603e42f789a6836306c45738adb15d226244c38136836304241e384bf0762092c4ed8b57046e1bac01a841f036100fe46b88df01ea0854046803f042107f60c08ae303fa151456d87c315ca159405783c7068629dc56c84e1105a0dbc4d8809104aa10f431d8b91165a148c49b436f95c606045728adb03fa15941a18ad906de2b942a2856b09f22cb457c843d02110dbe5c684e10b46385467588cd01621a245618d371a8a19cc63c80a5100a2b046a08a890d26103c76f85451cc63c5c6a685b10b662be46c38ef302120a6c21e82d5165a1a7c2918e4d09062cd42c785a70532266c7108e37157e35e42e4434399d623340588689158634dc6a286730aca31e4052880515823504544869315c60f1c0c080af1dbe2b9456f81fd0a8a2b6c7a28ad9099e138426f8e150b46118c27085a31c2a137c26783c7015e2b940fe85450ad635e46c2829b05aa1a7c1a189b10122)))) (q (q (ReplayFast.packedGroup 6 0xb5434f896503321c741818e631d1a2aec7a28f1715b634dc0918d41166a16c43c08b171c16266c0ea8e1d0d462ce44938e6f0d6e1b544c282f302b72b9476f84c11296380443b8ab113e1055e572811d007e2b8c2b587c315be2b6c24c80ff020e2b640ab8e63172622cc45b8aff120a240c48388ff049e22341e78a15142202bc1e3856700a228a4203876b0ed209743e487cf02e603d44988231052a09044da874a82af2b6c2d98d4d19d623340588d371a8a356c6b8811d007e35e45a68ad903d6048c2c08b471a8216c458b899b1c2a168c005868f05aa1a7c74687c315be03fc24c8abb1e8a3c5c5a984f502ae2cd43c04157881e3b7c7108e370d462b6c705897f1c3a270c59c89ed0aca10d44938e4d02be14b47378e570d6e1b54735867f130a252c43b8ee709023a0473c84fd118e2b32091c0a518f21d8a08ecadf01fe2b9c01f88bb11722b6c12787c30932284446487b10c2503fe01f824515b500fe4168ad909c200fa070cae301c20b8c177839e81c30b8c1778414807f1f0c56f8157007e03842468a2d116e22cc1278a1481d326644f540e1891a03842a287c315be055c516803f15b2137c50d840701d22b6c0ad8ae515c60f1c2a284bf145a286c203885b015e0e944af81e50492048c12980070ef603fc0c28517082e13ac154834f114e04744ab81cc82b716f443389790876145c296815a839b01441e7418594362a7c50a898713121194310841f0f361daa07fcaa7102e272c5368a8b0ed100fe41687c315be12340ab8a2d007e286c0e680e11576101c2a2851701fe14b456d80e915b206140ab8ae509821f0c56f80e1091a00fc55d8a2d1436101c2a285170a5a2b6c0b483110eea1ddc49041859182230c2ed83db15c60f1c5728b01080e151428b852d15b6137c0e680af119e2a944af89a50492094c003877b06f21f040c286310c1d0f6e2de83da86f311644e589c513760d4a188cadb0c661ec20e9c3790dd5055e4168ad909c22b6c3e18adf01c21234188890b1576074c6a68f171e8a3a340ab85a31c2a2b640f58ceb18c60af42c08b47119a02c46a38d5b0fba002c3398e010d2a16cc3d8860f07ce34dc6a08edf15ca103c6bc8b1a87cf2b944e183eb1329055e56d87c315be0384246831115763d1470a85a31216250456c81eb19d6318c15e8581168e353446680b11a8e356c3ee800b0ce634dc6a085b105360b5434f860f0f622b8c0198e8d1dbe2b9478b8b710ca2177c48e8d790172055c58b8b3512e2266c3c0899508ee388470589c30eea1ddc71b8e1d081e1a8c3c28e6311fe1e3a0e9cb930c1e250457287c307d6074c1f38a028b7b19242de4b098c8a2002580c3eb156d2bfe481890514d9242e56c80e115b61f0c56f8ae507d6137c1888ae3015e2a9439e84cf12be094c24685d1158e2694124890b000e1dec23b4abf8f921db255dc8bb1172093c58045d1917622e41278afe8b83188c3b54311891a2b64270882d0b463a3457180e115b616cc6a68ceb119a02c469b8d451ab635c4005868f0f862b7c57283eb1c2a00fc2d68f1703d6250423b88670f62183c3ba87770ace26543dd844108ea2aec5848c790b8217440aa80a5166a19ec2c0858f168e271c14d8a9705aa266c34f8e211c6e1a8c4bc8f4503a6393445583111cae2ce470e8e0916e23802346c3a5077a297a23bc47715b503867a18ae70f862b7c56c81eb1a9a33ac46680b100162b6c69b85b314ee35143478d5b1ae2038470086950d1a135c56c468d9e2e208c5828e8d007e3bcc45d88b909c2093c5728edf0b96103c4c48d790d1a31e40528581168e350455f40e195be2b6407084d715b103865a08ae31e2e2b942b180e10312221a070cae715b629dc5828ae5081e3b7c2708e151de6208c7318e8d0b66353467588cd016234dc6a28d5b1ae2002c3478f4303d603842c08b471a8216c414d82d51af22c5c4cd8e210d2e25fc59a8780960b2b9c54e81ee81c30af463180e110b52c0652d8a1095ff296c2e54afd80322bf2522cb9314892bf600b801b0fcd2bbe71b86a2958b29a42d98ada92ff382c0ea8e1d0d462b144bf4ac395ce0fac2a283988b432b6c2d08ac2958b168c59c424589320914411803e958716cc5344ac18376238c4de4abf9c2a35347008b8087b70f6c3a84ab19c2a168c5774aaf94fa1e8a38ac2c70e292ab62a78800954b2b8c1d283bf0c4d280e53e8aa493e3172450149df9a8216c24cbcb0b042124864168ad486233b7c57286b31ce20c4221dcae507d6148c21c843b1659074e57283eb03a5058e1658162862319fc188491b878e02bc52f47819a9a265a16cc94113e10ac616c82b0862324843c041e1810e04620adcadb1236183c4a081e10f62156c188815b13bd2a9656d87b10f46225c4ef4a8b81262092536c6230f9a2b2c2b3876a929b1b1472b86b91ce225322adca6d15b511de30787b11381038e2968a7708ed038656d80e101c50f9e2968a770ab504d609a8c8e817b02f41f34a8380762ed253fc2a9102e26c2244c3c70911246e306891a94e7266c7104071841201c2536c60f0f6206923b7cb730edd13a664784e9191912262a58488944b1dc431b47518c1e1ec42c641b38b122eda071c0e30c1e1ec451281b285d31dc43a842bb85760ba2520c8e30b1912f625e858f14d91abe2a586ae942f) (q (ReplayFast.packedGroup 6 0x1b446486130f622b6a036cadf117e22f412789630f9a2b6445a8ae11e2e2b941f4818d09ae09742bc857716262e5c4d98a2704522b8c416805b16362b6c3d888df047e153c58f806d04522b844d9882d1e2e0fa40c684d707aa0cd43778b33082d0cd65758385165e0cd2036c8e100a2161c149833300da01ac08b458795b6230458c8ae502be1b5c1ec831d06f6085c23a8586963309bc3778753063a18bc32e886291db2b841d38b188b0f23b42c34b33863a01444454b2f870e0e243e24b1f8792013c4704b1b9e2e2b9456f824f12c62b640c684d704ba15e42bb894911452c665728adf15c20a3c19889b315b6232430987b096273c5c25a8ae480b722fc45e8f1715b22b8c45a8ae1172e016c58984b515c9016e56f824f12c61f3412e8ae11e2e018403a805b15b61ec446f823f0a9e232408d8825044e012436f8ae504221f144d9828507120192589cf1715b2063426b8adf049e258c12e85790aee2b6c3d888df11922b941f489b3144d2c3e57083ab00ee0cc2575cf171462057c36b8ae507b20c744d98475111a222c2f789fb052621842c38aea96132d9c43049a98c1216da41ac835049e26a2581c5e90a5a289a580c285085d2bfe5848ade800f094c0948006959b2b7c3d881d48b1f2b8c1e4858e80530774014827495770c1411d88ce931f263c50a4a97882e2a2e59b81d694db08fc3144a5d86ce0cd252bc3ab14ad01c603b80708faf1c5c3eb4a039ce21adc33f86c50cce0ac4524858313e73c3c77e894b130a27c624a8e8493d709744b149bf937e117a4eec25b01e511be77982d71dfa11ba365c57515c50a7614e821485172b9410a828b06e903be73186d5130a3bcc76f894b1dfa2b94365840f01dd23be4778b1686f308542978378939f0954177402f805e0852484c90915b5272e56c818d09ae20a42bb89c795b21bac10a816711ed08ce0b88255046505960f1816503b901ce03f8072938b2b9425a89c393e62b920f0c11f03c10d4e154881106a523fe0f181e70dd60a7c47f49bb811a09c24acc959015a2dfc10849b584ba15ea4c9c7cd0ec91b863708ae6931f2e7c509405d80d601741ac43db8b0a2b6467f8d0707b525fe6a08d5d0fb925c600e8017010e0d141ac406d80b6017c199406380da018c199496f854a18e249ac60f128223aa48ec3c312170a9c4ed49078a5e2b92482c0870c7601ac08948ff962a13aa477c2bd0b0a341c5a38d4309222edc56d48d3854a234a43acf0f0b0621d246fc24f0c250a863e682a091b30f1c36f838d118f023441248c395c61d4437882d10bc1230644b898e915305dc3874185830a0a6a44fc11f1605022e0458b7c8eff1dfc36e468587aa024c34280af024e209234ece011561185e30b82b8882b0c3411741f787f624e20f8cd111a262b640fb81f087eb024c34e8110812b236457340818102025447b43f389420fd41f9849f15c61ce41d584148fcb20b451d87e48fe70d1437c8a5c8fcb205c4ab88828f831c7c2754785905a28b425a89e0825f14bc3be804304a604bc08a478195c60b340d7475195c60f1c52f446f9de63ba477c8ae51e2211ba349cef30d251b862a38398853b14bc14e846886ff25042e2866e861f09b44774309861e0c2209bc303026d025e04b85ee86770dfc19d42e98dc20ba23a1c04f17860452252c82d0949105e12e84168d33096c1314301853a0c0417f46818f920d52245ca770915194e3708a2484632b9c53b82308c6325042e284088bef1edc2edc54f0c2507c60f882148b1f1784314456593262b9a288c7390c5112be5e181108933085417e804705fd11de12a836c88df21d417c843b9de6103c3f9441f8bf21d0c2574195832e0652044c089013223da20bc17304e90f9e3d785be87b707ac5a343a58a8a2772171c04f04aa0b8a1cfc7c90b7d0de60b38934852b0a54571431186462052008c54500210bbe08f896e85d7059c23987e485c70f4457b40ef9cc6172436a848105ce03ba14ac3c905d506560ca8210848b013c1e4889905fd06ce69b8d4103662b6a120c9830bed08c62888ba108f9080e057825501220f1c46f41d58c262de42df41cd875a227432041998ea22b6a0c2cb35138d056e70a869f0d3238a471588a91c42227c4cc820302af35b414d403f905a00fa09ac24f170504762c782bd1669041e2608ae4807f2b64270803e81ff2cfc108403f9c2a168c56c81eb19d6055c63182bd0b022d1c6a688cd0162351c6ad87dd001619cc56d8d371a8216c414d82d50d3e1f0c56f85bd0b66047407f803f09322aec7a28f17020e28b44b28a1503320c0c59a8e8d1cc6163c54b8d7913361e047108e0b1c6e38743518b39124e39bc35b86d5130a0bcc0ad41079c2a168c56c81eb19d6055c63182bd0b022d1c6a688cd0162351c6ad87dd001619cc56d8d371a8216c414d82d50d3e2b7c08e80ff007e35e458b8b3513361e042d18e211c6e382c70e8b39124e1a8c56d87c309322b8c3b18c7919fe35e42b5860f0f6216cc69b8c6315763d1478b810715ca3b7c1f384cf16a6103c23b89950eea11bc4e781350d66194c3408e591ce23a1415b86c50cce0ac452485831e1e3bf44a58e8d1309055e56f811d01fe00fc24c8ad902ae38542d181eb19d623343e18a2d142a33fc6838b471a9a02c46a38d5b0fba002c3398d79169a) (ReplayFast.packedGroup 6 0x31e45a08adf0c8a29e25a0c7b115bd06ce2ff8b35036524b606b80f48dbb1e8c4d0892d14f9131e2b5857115e1083644a8893041a131c36e4b3f85a20b4c13449df905a1e3a11cc30504720a7c27548e995b205c447441b580ca0cc437580df036909a6134870113bd2cee6838b46966f35e45a645b18b6209a20d9c1b31af22c5a492cae101e62492476c8ed15c51dfe3e787948a631ef43bf40c7844e09bc108815f0a61007e5708215068a0a7c19c80c709d5006e00f802100362b9429183f29237246c5714b098a462b9c4bd86928fff17143ff4a7995be1f34312401189c2004233dcd5b1ae1114e70a85a316c91136226845304e9077e1278ac082c305840ef45398c1e19ea22ac53914f111462288454960f15542a585e885030a0407f44cd899a2b9a53cc7b114f12bb63e686230fb12a3e56c804f15b205b42708274891f101c2478a8e958314cc2ea44f38aaa13ca381c4c10e05203656c83450052010c26c81ed10191c0e38186f9068a00e40dd4aab92820df24c1c98310261e2a53cc6090cf1262e0218a78919f148c18b47058b221dba349c52d0a461dba28ccedf12951076291854b0a31011e56c81e7008d09fe382841d0f3909e613f827888ff262c56d4479930a12041798692847308e423c847f119d297603689c689ab2b7c38b84d48af72b84291883a820b2b8403d8a5c820318042bd8101020a18ea2c4cd3715b6162443ac123166911de77e86c910e9065e56c8197009211da53ac21509da2b9218bc545062d0d3656c82a5069905e63b681790ec928fe0b683b4941f1d043df860f16ea0dfa503c97d15d9026604c8a7493e72b7c38b87cd07cd277e56d8d3713bd26f6572815907de10c2265c4cb0006095a2edcae3078e2eba081c5db15bd03c656d8a770c1e18ca04fc09f01e2040c578499d95c20eac451499195ca0a34238899492bb0f8c49542198a8a20a203fc08d133901d603a807f0431218616982d110c21b7a458c4fb077921e651b8a3d0f2921b602180f490c305b42e641f383e60a7c41040ad85a602b20bec17d09c90efe1df83a314bd215657182cd08f5173610885cd15551ee637a89b90e7e1db2298cae5050a14c23d2c52d09f217a23cbc8970f711b8e56c818b04aa01242eb46b995ce148c1f586e08d1b395c73886b70cfe1b144f986b88bab25ec51d8a108217043c085852992f628ec42a445588aa09d2266ca9b0bc912862408421892a3a021f9cae507d60ef21e2c2a707a20d7a1decae5042a14bc20b435b82e605c43b242ed8b8e0bb4431433d84da1f5a190c98704da175441a4169947e05a2124cae5096a13ea0e3c6030cf105a64ae8420817b2b6426b8878816b2c2443240b38552205c1ad40a7847e0f1c52f4031838e1c5c56c87b3096a06e45708ae304922b8c1d587eb02d21c5c25a8a0d0f662b6429685230a522d142958ae713661dbc2aa80310aaa2b8c38b84b50f662b642b984d9078a0e5452f826305a2128411f825d0e7209340b687030fce2a7405b403186422d1457183ab0fd612d405980b50b9a0cf457183ab03c61be40f288a301822b84571887d00ee14ac5a2852907561fac3f3803103d2269459b868d077a029c05e433d8c0a05640ae86df0e72278c10a43218d1a2694302815f02ba228c10a825f00ee26f40184249875620ea0e3c16915c106e60ae81e30c0905a657183ab0e2e12d45008a0f0f662b640f38afd0c0a0fcc0ac81b90e2e1ecc25a8ad903ce18140ac8ae307562bf4124824b006a28345038a0f0a5a1b8c3868ac104be05a419b824f0002071c39c87a507aa0f0c1e2888d01e622642668796837321840dc857309b20f14255886d14bd06e60ac824904962b8c25a80f3099a06e403b832101821b7c3d28041067a2642430c3ab10fa0ce403b80c1050a1b7c208c041042106e61d588b106620a4c2118797113221944308b66806312d40dc81b50822056401886df160d2ab657388ad15d123be57383e30a7d20be0c688088e47184c3128ad904ba013c0c782748d4f20bc391460b8c8a182c4a086a70b8a1edc33d426584ca344405888cd19d62cec68942db85b623ba46fc8df15bd17de2fb8ade94af2ab456f431182760c42512ca2515b520d608588348eff295c571420d841a1dfa23bc47715b105960b28ad88d1b1a3457149c993922b9a57ac9cd15c50b6616c8ae093ab1f344ea4aed91662bb2530c8b515e91dbe57385e9172e11f2055ca6115cd01ce05580728e0f1dbc3b643f584ba0fd2269c2cf0e0d07560ea8ade848322e4120440394e2134a0b1c40302c5219e45b88668c3f22dc30f425784ae39da59bcb9d16bd2cce5718575058e2732262c10f027a2b9c54d84c483e3006c00b81f0965f2b7c3d881d494c72134700453d8a5a29dc29e8ae116b2298a58ec6f9066d1c9e51a872696372b9476f8bbc869b1f0c51d855306992c6612a86169627154c2764aeb868a0d6a4d4c5911639185e048899c8bfb17f430b49518456132a204c293081108b648f8951045923b61668a568fd30fc4135436d80a20db2377c3a90746269236bc3a907461df22c3cae307aa02bc52f4417851a2cb20bdc84b063a211c0bd42579cf21fa412b438593522b6a023c047067d0cd63b88ada80db2b7c127896304ba15da02dc903117a22d45cb8ae3117e2b7c127805b11da))) (q (q (ReplayFast.packedGroup 6 0xca622387a106b50c463e381d485db2b6c45d8adf1172093c566415382da054a138cadb0c1e2422131c72d117222ec56f87110bed08362b78ac4840b385470e88da83db3b7c359867f0f262c6a0e2c7af15ad06a644986bb0be102661e48098832720dc40a417d82a22b3a0bbcad904ba05cc54b417595c60b0c0e240d7821e20dc5ab40ab84be287a04cc04f0115022612d85430ae2098a020cae30ad60ea4313402d95c60b0c2ed402b92da2ea42d481d8801300245708089147625ec54e85d1122a2b6a004c0890156153c5718ae507d60022011c9490c4d00261e380d7011208fc41685d515b22784516879b0f32042c54e800904be191432f86610cba00ac0018b19005a2c640118175063a1e7c56d402d8046218c0ba87f5005a085a015c24115ca148c0208293005501065ab854513fd00260048644805b1e7c56d402b812e1c82011c8131476109c0be876a8013064c00080d7011208fc41685d50f662b643cd8799153a1514015850b004607b44ac8008805708fc407808912f628ec11f882d133e278451684fb0a8a204c00d83c701ae2b9429185d50f662b643cd8799021602ac54e862712920ea4016854515ca148c281866f0b8e21440d48b57165a26dc4ff8099005500b641283830126021c213876b06b61bac51388f7000623e422c84df099e05f45af88510621002610883c7079a2b94291882d13c228a44bd87270baa28ec3d98ad9145a042c0248537008200b42e3866f001208140bb8ae50a4621c41768b29012e057c56d83450c5e1e5431f882682ef05dc4098a2d147608344208b5713fd08362e3886311121fd40aa833482ef1db438786f3012605dc19484e48013171c40989e1145225ec51d8009041a218c176888f0fea2ca40aa815f04e22b6a0c9c08912f608fc4168a3b133e2784516801b078e2b9429185d50f662b643cc810b011a064c412850b0a0a10d431389490e62171c42881a916ae2cb42248b308e6319bc281c133025a22c221ac1b906090ca6361882484e31dc4317420d8e6208344544023811225ec11f882d0baa1e6456c8a3b133e1ecc28581ed13c228b4085864515ca0904291838b0e4a142c1e38ad903260904572852307161c942b585710a060f1c0008211004606a419c8065165a0d8409741ed91ca05b427741a98526260c5ab8a53136e1bac5b6419395ca148c0468075104a1bac458802b95b6000c473802b02be29043178a5310161dc206bc08915ca148c4bd8a3b047e20b456c89e1145a17543cc80ab10b2215c1478ae30bb60f1c01982c50702142c28489c3012e084410d808d04e2256c434825f04821914337859902662092055ca3b021a04e409e813481132a7411f86cb01ae2b84323864915c603b419183c7014e022409e82270dea1b7c57283f10a4612d451d819306520c640f68817100e11d412780aa832717bc0af8a308113022406b8ae115ca148c11f88390c922ddc3658ae301da191c1918781014e153c0d4817303260ccc12f83f1129220c440683e3101612d42f78a3b02be10d2406c0d715c208fc32486cb15c603b405381a902e6064c572852307e20f1c406808d0c7520364e286de8c7324344ef443595b618bc2b3877115a21eea0c9cae510620f1c149832916ae07b425a819283db023421a895a83272b9416982d10dbe064c57283f10a0a01bc31c844907b106a606b8ae115ca148c1f886cb10262b8c0538949047e03b441883c70c8e19241918b77153a07b4149898316ae294c51d89d9062e18ec23a808d070a06a436f831d00de21941ec41ed95c22b9429183f1102612d40f644358a0a0d62044c0d715c22b8c053831915ca148c1f8854f10262b641d486470c920c8c54e84d7086a06340444435896a07b65728a3b086902260b988f70112096c0f6408982e60224406483981ae2b84365823f101f2b8c1e3887e886b276423a84348f47094c12d89248d232dc457144d989b2098a06bcadb14ee035c0b7883881af035c32441838d9e1a4206bc6cb047e2154076883115c609041098323044e1b7c04683c714be2b6c4a48a77047e19145bb860f01e206643b9856703062b6441284af12c628ec06b80510f9e22244078a1d01f61e8c2e6c9af1341064e0c985cc95172c045724731863a0834398464f8c9e2b62474cad909c205c44748255009e2a2a5abc13d06230f8c1884865945a12cc43244219c9e2b843678420957f07ac56c49b7810e017441244dd95b62b9c3968aac87af0f5c26e826291d32b6402784e111d1230656f81af103f1ec430942a3854626da3c5c941118102ae1ec815f04de084c1f1878b086a14b429180aa8957083455f83dc88270b1c2ba84aa8043013c2094019831a008400e801909ae271a044c089010210ba33bc81f0ced287651a8a2114392d561e3811696a720c43144b4995ce22d42b24b458066084213aca8b04e92d063de858e88ef252c23b45c1953e1702551c18d154612d4572493f92fe2d3246bc66510b916c612a85b08d83063449f447188e211cc18283c701ea235c36043138e020c4a340c7070f9e1a02176c29305d92546572826f02be14bc1ec469b92a2095a34bc6970d361b447104a798a8a27da4f1cd3712fd0a5e4338136817f0a5c4f180bf0c7115f615e857c8d4b14c457141b383662b6a311c62312ae1a920d9c1b3014a) (ReplayFast.packedGroup 6 0xf8c1e388f7145e23fa169c7f70a8a20ac1fd86cb000212d4169878b1282012c02b8adf15b61ec453b82d90c1e24d42dc80f1034a0da42b48567060e27ec1ab42d3832a20242f686df055205b449c4241878e2f02037c3fb15b22b84000824106ce135c1b086cb062e0b4c56d806f00aa016419883a9070e2cb40c689b515fe022409742d395b21b2c3e2406f8d960c5c1fd86df00de124c2f742418d960c5c1998055096a06541fd86cb10121b7c03785ee82771b7c3e240d7821e04ec09e852d0a4612c42e8408189660fec2468413031a2b62006cae30d96020400682d308410206000808104822b84415881315ca0fc451d8acb112e224436580d70e02107206bcadf153a1f3430c8ada81032b941f88ae315b21b2c06b824115c2148c040898309ae063425a882f165a006c225844515b62b7c47b80090dd6079440080650dae09741c384d8810309045708ae50d960004087813d07c603b41e382d3073601041d184b5078e2b941f884d70a8a28bc0448adb0cde04bc56f87b107b200240c686250102097401489f682031bcc4f489d881af2b941208ae10a462b8c56f80010bc20fc456d87b1138a0a4c06b8689020110860008b4e8307060c210476b90fa2b8a180c4e1009e0f2418045f58ed605dc3b4417982f217d43b244b98972104a3eec54512151f1e57388bd1135160657785190b011e0e56c857703ce09743c188f68f5b19143d68b9a8e1f1c3c57147a1854e154c1e88a0a8f333d0c3b6479596de16a62c5892f0b521e4e72b876d9de6280c35746d193ce16a428cc6d11c39011628c8844806f0f240224025806e009239cc7c315b209540b8804304e91cde09c813b0bed1cc656f823f103e2b6a0d1c23f09a90486090886c81971bac0d1828d019610aa396c533133d1c9e41887d6864f0c9c58542bd857a1cdc67f857c8d5f39345708ef3107d0a2e278828a84eb09d456c446395b628242d941df8f6a2902045cae515be227439082c3058e28ec10d82c50e7220c4045889d058e086c162873908c6043408781df0d5e0e4453d46af858e1c741618a3b1062263c42687270552205c357408b8986286c426808b147620c41ea888d102604d2045c08b089204d2045c8310d5e0aa4565888900a2022a393cacb11120144045c08b15b11c86570828f0a462c3a38ac1eb168d13361f184cc8e1f0f0c1618bae8d83164421f85e88d4707ac59345118a222b8a34bc6eb06d60dc44d2468b8a8a0a9c5d2467b8afa2c9a337c16d08ba2cc4108465d95b2077419f816700860d12217c433168610ba317ca65012e214a2ffc3eb06e917ee6ab81568ba32ad457040a5814a1cdc67f89fc8b8f2afc59545ab86ee0f3663c81fa871b1a2c1c641918a6214dc33982ed079904060c881008b5338e445545859c72249a2c0ce390d4515be71b89268aa3266c34b45439336388a29ec9990d2d09961328d468017099400540b18162351229bc0b11a8d14c6058800a8a0b21ec6a142bd857a1602140c2bd0b090296052858080bb017456c401380260a02281c18d10c10c4e1898ae689cb14c457143e787ce2b7a1e9c53d15c907e60fc8ade835324f40d4419392fa064a044c3d3011112ee3608ad88043008456c41538312054a0e2c1c515bd117e45b85fa8033006456c44499066281a223c10f10690f6e1898ae686df0eb442d42a58e2e28ac4c7427786de191463c80a50b0a02c46bc83db054a351c13b89e316990dbe26a842684c715d438a41f98c922462091cd7919fe09946a681f9024609dc1ed826286b7098467f826506b60dbc59a418599fe09941308d47054a3534176836f030a0b52213ccff04ca09841528d7904ee2d3443a835a881722fc4b0438d8ce60e321e6cb4d04ed0e3649f827684c7098c5a64377814a16121b7c0a518f227521adcd471a862a2219ac3fb105d0ca60b8846085db35342d9867a854b002c6a3867285370f8c44d42639a8e356c3ee41ff95be07ee3e68afe83f33534005868f0ce616cc69c8d44817f07fc0fc81fb06ed012e56c804b172a296c4eb404b95be22ec45c804b044e153c47a88de80972b8c176804b0d96230c19a88b5017e0f1c1c686df136e023400c85aa817f09ec5a780bb081602fc131804b117622e40c684d714b9012e56f8ad9172a296c4eb88b91176012c416852884c70f1c4db808701722312025ca5b117222ec1278561145a0cd445a8ae305da0f1c57283eb009600cc2b1835b070226dc27c88ff09e20a2c021807f06de12b2025cae507d6012c1768c79014a098c59a8a5b117222ec1278561066a17fc45a8ae3078e33ac52c8e8d1c02168c2e88a2914421f0c51e87f105360a9402e8a75136e24142f08051044e20d4456429b95ca0fac3f88e15119a02c46a38d431512002c33986950d3e3b7c67f81eb1e2e0f1c63c8e631362276c275845f1a9a2a8453a832905362ea43e489990aa238846bc8e37162e1a8c70486b11c3a19fc59c89271cde03bc55885a118c602bc238435b847e184c47a405d878e15dc02181890316265a025ca5b117222ec1278561145a0cd445a8ae305da0f1c131804f161601741ad87bd105a174429487c315ca0fac15388ff0b3e241c17f833f006e012c0c589d1097608fc21186130f8e1bda1adc2271582004202ec08700ba044a19acadf04ba22ec45c824f12c5)) (q (ReplayFast.packedGroup 6 0x6ae2a98328826314bc098812e834b12a42f140eb95c6014412e83c716162b942b180eb15c62b942b1805104ba0f1c585800b098200cc1b989a70e3e12b40d282b30a161bac411890481d72b8414784c100660dcc38f8211095a164c0ac89c3137a07940f382750a5614bc26f83c101d5069638f82110b260564277413382e2138413a400b8d422b940998ae1001620f20b0c61312ce153a04dce1516c9002e0b08ae302662b8412e8051105a002c4bd809a834702441f28612813705545728785078e2c2c22e81a308a212b408584b309f61be40f384cd10422414581400b95ca07ac2d181611e863b7c04d8e0119fe002c63c83771a0e1c54132867315c6014412e83c7161604cc7278ae11d1a1ec4779840f01c233ac4fe8b2b15121a540d18f17034a063c1b98d790c2619b45a6823f1c2a14f43f181fc834b014412e8ae3078e2c2c57281a31e2e33fc0058c7906ee341c38a82650ce6026c70081eb02662b840708ceb13fa2cac544869502c23d0c24a8e4f1d1a12b437c81a50f36053c38d8d79169a14f424181c7142e382436881ed1cc62a7c0d541a583d6393c7468ae30f6201440d283c70e621f8a0d2cd4d0b66355c0ab853d090606944648612834b16cc6a68f1715ca103c77985a31e863b7c72785cb1102385452389e70ad22ce470e81a51c1107f65238483142e1a1a0e3c761012218ec0d5c40b07c609b42f241a58c3207f20d1c7c50c021b7a070c82d078e1ec438b8a2b01c2138c0d2818d03462b5a0d2cae5095a15dc0d581a70df21bac297829f051a0f64410842b080e26ca0d1c8c90dd10586028825d15c604cc57083c7148620b4050815502a32b8457285230a8a006c0a884ac82ab063c0c685d4814320b45708ae50a460f1c58587b10a8a006c0a884ad031e06341b9861300021bfc464854f0ac2284451687c3014105461e38ae10f621bac37c81e703c6021c482812d11c2044c19f823f00c20aa40e3833311be22f43ed40e1878e068c470409b95c6014412e83c7161604cc5708637113a089c17282c505c203841d38b7114861ec4572815106e605640b0809b0dca0d142cc88a3103214b433c861302aa053c0d24535895a079c53c442595c2056424986e5068905465b884d482671a8409985e302662b942548051084a25040a8825d0de616f414385d9085a14d4296837e8a6b0974571860f0f6203e42c6855b05121c6c30944a980962be2212c0fb00a209743e487cf0f3604cc32486470986178c4168a1d0de600244a0860f0f622b944d089af04f6178c0048ae50a5a0dfe2a283eb0a2d09ee307883d0db904ce350813282ff210450d413395c6014412e83c71616250430787b115ca3b7c099837f084a054440580510f6209745718ae502663b7c1bf8425078e2c2c4a08a77095204b40bf8545062e1bac3ca84ac82ff05fc05780bb0c2616f438f818f0e3612b445685350dd505fe2018a770f9209741e38b0b01ea0fd409386c70aba16f413685e9155a09ec0bf82270e36288436f856090172b9c41e86f30a8a0c5c1f585170cf214b40968a810dd629f42568917126625bc1b94795831e184a096c087025a044a254c25d00a2177c062885a884b33fc0058c7906ee341c38a82650ce607ac67589fd16562a247008695081e2b8c1e38e8d04ba08fc3f188e11af2353450b8b4d0b66154470485430b0210943d88a77119210743ab80f0884b2b9c7a2883d0a8a0c5c0768e4d0dd612b469b84a90f290dfe5728ae3078e2c2c30787b11016158c01984c106e6084438f84ad02b205840f382b3042a0de60438931022604b433c413395c60f1c4a0860f04ba1ec402885c50e2e28ac07c823f101603d447080fb0f921f3c4068ae70de61514416831707d60dfc2128a1502660de2406ca771192107454884a4901708fc32846d18a861b42404c94103ed08c657388ad046103e62e289410e8207dc05780f88de7031411b416183c60582346cae30aea03b2343ce0913ce387459c85688c6f273457146199a6e2c9a2b4cae11c9e1a3229cca371446285229ac7df09d9136649885de89a312b42a283eb11fd12ce51d896682a305540a881f68963078c0f38a9913ed0316062892c87f30fe44e1448d95ce15141fd8516834b097c06f81a50b1a19e41448687091a1bb21e0c08702560f04089449395c20a3c2918338891b128c14342af95c20a3c291833081572b8457284c1051e148c15780ab0661117622c845d04e90f9611f83e5095d122e7a280091e8511de4188a3b1421034e3e787c901a511a656d877b0c6d11162a2840508d11086042848900d62d521d9ca2d076510762a4804b14cd0e6e779856f0d5e39bc24a839a882739bc1cdc6b31d0a19fc4c28476870f150429a8af086bf0f1c57b43599dbe2b940c186cf09023a1c7738b7a86af35e456c81eb04c22cac2c4846286a7122c570433f868a0d7a18cc4b503710c5e1f584ec85b32d840198404838f1ec40e342d387460ea43778af109a20cfa112c2ed1a7225fa110cae307860a542f088c70f7907de3d88538832b0884112811081af084c12789b8810313b410a406f81ae003456c80810d960c5c16986cb001a0c5c2a2810f027a2b84037819500ae01641e383530fb6297c1f1831906b106560008ad9032a1b2c26b854507f6043c09e87c50dbe05b40fb82a90fb6) (ReplayFast.packedGroup 6 0x2b941f5854515c2148c26084a9076e0a3c0dc82af003e11b406087a3024113666758f171a9a16cc0d28bb101dd123e5708307091d13462d189e6899b2cac6bc8a16897338044c6858b0b0912de1e583f5029112a657083b7007613042498afd0fe511de29b89e3166d041624180cb0d6619fc4a6401f820a007a0a7c4d707f611da0a6c14f029a1e9a251c3eb0dcd123e30388b70be511de0c684b885d305040a382e888a32b8c0288451047e19141f244518016200217dc0510f8609d217bc78b0fee153a04bcae5105a168c2548e01091e191463c83770a6211dc2288ceb014a14dc3398e8d0012122c11f8ae30c1e002c3d88edf05ee20b451d84a907d6123c324864709862b8c23b860f00161ec40288297154e112440b871b0aae1bd406b89d902be11d404b8645047e0f9204bc7490f722b54516809685ef398c076837f107a05440d98b370a5a393434a8e090a7a156c1c286330196150c2c08ad50ef639bc0c386b709fa19fc74289851296128c11382f71c2a387459c8e571cd63a042408ee705f6115478b44a3905a00241bf852d0ab61ec4307858d08a21924322854f05121fdc376878b09460a1a254c691091f002c3d8862488ef2b94570854500161ec421c80090c49116e4db821488af2b9c54d85ea88ab28044b142f785ee1ef42a28ba488a3191c32485c5145625cc41986911555112e53b88b511d510ae573897b0966042c556441795ce1ab435586c08827042423143e5878e0e3a1d7cae70a7e20b445f83ae87972a9c3cf43c1828a11521d7cae712f61314294438f84aa1f8a1c5c71b0b7d026e439888101350e1e2d9815685fb0b342ba87e885e3150c2d44097932a0f641ae403995ca2b8429184c1051e0e9c24980db0586025c17e862f00720bc21bccb8912fa172a1b4c71b11dd0d7e296835d95c225041498a4510390cd622d845704e907a626b8ae701c207a40f283fb066a1bc425b83a3070e147428b4295852a04461e487bd017204421a9c293051e02d21a7c93d1126217a088c05702210d1657088b506a50ca638b8a2b142909e62eb821504f21782172c1370606268a162c23f0c250ace0c284ac84cb1d4c13741fd80ca22c20e3c2c708ed0676136829a83170bac14e41858dd6178458f4175834e067425641519a6e25fa096c3c902e9044e0af89f881f3112c4f6409b9c56026a070c54107961a6206dc28f0a460192062c7170c2617dc323897d0189032e70486d0818b28ec39640a19166064a018c18f03a9007649d89a080171a84005401795ce1c5c3c2882d12f6063c2018ae10f6200c41d587eb0e5e1b0449e88930be20da43b5881901b6037c37b87e702be2acc392400b803a2b8c00580c515ce028402887b104ba2b9406580e115c2148c1c78725031e005c37584ac81d72ce469b80a281c30284028825d15c60f1c47087b100160314573801d019603d4570818f15ca148c256802703c60fca065c5750c26192432384c31476172a00ec00b01422b8c0628ae70ae215ac028801d029e1c6c065829715c62b9c00e825d078e063c4a0879b015e177c2b58571025a0182065c71b052e097457183c7031e2384030c45d095a151434b835c803b15d43d886130c92191c2618a3b0b95005e1e3801d010e044c00b80611145031657180a1018a063c38d814f00a20694570897b078e2b9412e8451095a1e1427d81e7056605440fe40c595c6002c05081a50f62014412e83c70d7a238407a897b105a055406540a195c6014412e83c715ca002c74682c515ca103c67f8c7906ee341c38a826515c60f1c76f8e8d04ba01440708ceb03d627f45958a8901f22b847278495030a1e6c0a7871b031e35e421384ad169a079c0f186f901d6380429e8483018a0f1c12e835f0142071a062ca171c121b44359867f03162b9406280a083173d0c0fe8a0d04da3c5c20588451cc625aa0c2c0f91c9e33fc63c83771a0e1c5413280e119d627f40f58b2b15121ec4571800b1d1a01440d18d4d030a16cc0758d571c02055c29e84830c261ec40d185b319fe31e41bb8d070e2a09945448d4d1aae055c12e83c70d7a238407a8e4f15c2168c4168ae5081e2c2c76f88c91af2285c70486d1019606340c583731e2e172c2b0871f000219b43e18a2d020638540bb8e1d12a22ce40908e5701421e62162cae71e8a15d42b585710a8a0fac78b85a309da0b1457283eb0a8a13b41e3825d12820b943cd818f095a1bac043812d09b10b9657283eb0a8a0f1c58585710ad61ec435e80f511c2044409884eb0f3a0d3c1b984d0858b2b847278523058a063c25681e903ca1bac37c83c1010e131c3be82e502250b1624a8d7915ca103c7798cff18f20ddc683871504ca0f1c76f87b10d7a068c07a88e102220bb40918131169a13ac59682a7069e0a3c70a8e631c021a7c16242e580d20eba162ca470906279c20942b3815e267406680f483fb12b40f181e715ca0a6c48289f70dd614bc22684f3082d0316062857a81972b841e38b0b15ca12b401381e30df21bac14f828d124620843d28339077a0e2c38f848f0196148207ccae3078e2b9412e87b100a2183c53b80f90f36053c38d818f115a12b45dd87df09da0de437540f98f62184c3d88a77119210743ab80f081c32b8c12e80510f921f3c07580e1145617142018941101a03e2070c0e115c1))))) (q (q (q (ReplayFast.packedGroup 6 0x103c4a586c51dfa3c3c2c1840d05622c8417a843b1dce3a3424041cb839622c203fc07f0f9a2bfa0bcc55114e613442418b5c80ff2b940608ae1092a398c7278ceb119a31e4052853705da35e45a6819103d633fc4fe8b2b142e154424186b11c2a29cc2688e6f1d0a2b8c2d98d4d0982158c1478d37164e29a470582050296073c1f5852302f210dc1db818906e6166412e85e100fd073e78b8f431d1a11e20bccae1051e13041e38a2f074e0abc10c83eb0a46124c375843706c20d942cc8425008601dc256805504a6233c23684c682df29a407a40fd862e0852060ca77083a1ec400f844701fa1c6c45680f10eae030207ec7b114ee10742df875701e103be05783c7113e29dc3ef8bbb039e13b402180ee81eb382c70e88da81df07443f8821481d71ea41cf401f803e002c3d886450c49039e1e389f6813b38245b2839a811705ac04540459e86011204dc3ed0699007e00f897b01361c5c51585608137007c028800b0f622b8c55483e503da3b7c5728b050a5a3d0c1e381a515c228bc74683b703d633ac04d8ae515c22b8c14785970ca21be43818429095a027407e846d13b9026e04d8ae1092a398c7278c7906ee029429b82ed0a6219cc2d98d4d19fe27f45958d5702ae0b54700853d09061ac433f8f170b6235e470480cb1cde3a144c2894b10ee3b9c240814b131a29a469b8b26813712b419a88290dd5007e00f87170016258a00fc01f0016258a03bc5631689007e5728ae30f62002c554801f078e1c7438d88ad15c228bc0c7805101ce3b7c2078c7906ee33ac052853703d633fc4fe8b2b151214c4339805115c61ec40058aa907ca35346ab85b302ae0b5400f83c70e3a1c6c4568ae1145e1254727818f1d1a3c5c73185b11002154446484830d6219fc07a8e8d1dbe1c7400f871b115a2b8424a8e631c9e31e41bb8ceb014a14dc0f58cff13fa2cac544805115c61ec40058aa907ca35346ab85b302ae14c433982d50b62154424186b10cfe20040b78d79031e01dc631840f078e3c5c00185a317520a1c2d085dd1c1614943688e6f1d0a26144a588451e86151452c83eb013605e4075864b02e603bc7008247156103d607a8e8d1dbe1c7400f871b115a2b8424a8e631c9e31e41bb8ceb014a14dc0f58cff13fa2cac544805115c61ec40058aa907ca35346ab85b302ae14c433982d50aa2120c358867f031e01dc631840f1e2e1944387809b1c2a3d0c539884509a225aa07ace01019639bc7428985129621147a1854507d6086412540e781ea12b401386f903c61bac29789f7053e0a3415f854d0a76113407389a50a560ef2125c9ff0397271c3e1896480ef0f1c57083ab16a60e3c03b898714ad01de57083ab078e28bc12d82531002295c33186650002070403b8ae1006a2bf45c380df04960cdc0798899062a218a03bc077039628b40dc837d10750e3e57080f5095a033458e437d89e627da03bcae1006613044f281b900ee26720f9cd370afd007e00f897b001602540f6c0091001007e00f87170016258a00fc00b12c6014400587b103da2b8c55483c7071e16cc63c837719d6029429b82ed1a9a05341db85310ce607ac78b8e630e3633fc4fe8b2b1aae0e1c16a8e8d003e318c5728edf081e03045708e4f092a28bc04d8f4306fa393c5708ae5081e3b7c74685b3078e07ac38783a71c2a07cc3758d37095a2c9c2d88d790aa229cc534848309a2382c102879286fb380429e84830d6219fc422894b130a3a1473780cb1af2282204dcae1078e28bc24a8e4f15ca103c76f8c7906ee029429b805100161ec4554838f05da14c43398cff13fa07ac6a68b2b1aae0e1c16a83b71de63c5c73185450a1213e42b8856b11fe35e440084ad142e2324129855109061ac433f86c506fa380470480cb1cde3a144c2894b1dfa3c3c2c1840d05622c8417a843b1dce12040a5898d013616844b28ba911610df65708ae5074e0a3c249846d06c2257a060ca770fbe183c4008a570c8e25042e887f713de17b200fce8d18f20ddc67580a50a6e1ec455483c7071e0bb4298867319fe27f40f58d4d1656355c1c382d50b660edc78b8e6303c22b9476f840f003e1c6c1db89a714ee2eec3ef84ed0dd618142608a2d1002295c331866510660df200fcae11c9e12541d5839d03e61c2c25685b11af2154424186b10cfe03045708e4f15ca07ac731850b0ad6007c0a989bb1c021ef42d18e090196385470e8e6f167212a407740c19e8621144a589851d0a39bc06580c11c0112a669b84bc83db2b9400587b10b7e2b8c1e384a915c228bc727800b076e01443d88aa9071e16cc63c837719d6029429b82ed1a9a14c433981eb0e3633fc4fe8b2b1aae055c16a84ef092a002c3d88aa9078e3c5c731825b04a616c44008a570aa23a3432586271192120c70086d70e661c3406581ed1e860fac59684eb05521f6a277c115095a009c0f186eb13ee07cc2a6853b0ddd12a600583b714ee2eec3ef84ed00161ec45718aa9078e01442548a770fbe183c00587b115520f1c0a6871b1002191c46485d10fa62e8c49444a9895e27ac04386eb09590ede0c7896283e707cc570436384ba0ee20e7c0af14ee2eec3ef84ed06c60dcc3ce8471039e07243ea4363878e02bc0468b0b0482073c3f841f386c607cc39240c1898200ec16e81b9170e248c5a589f6803f) (q (ReplayFast.packedGroup 6 0x2b941f584c1051e148c27d89c303a2023403b40f19af233ac466801704c214dc1768b4d04ee35347a28f1715ca3b7c69b840f1c9a35e40f58ceb0b6638543b18cff18f227f41ab8b270aa20094534848301ea3a3435740c384ba048410a409f9a6e3502047ce150b462b4a01ac0430959009670a8a7309a1007e3bd8186802f005c3d08024802f027c4bd86e9013e005c4168154802f2b94416809f0baa005c01280f315c5005e4168025013e2b842158009021628ec4b388ad12f629dc583841d15c6005c3d8801f14fe18942da88831112080430a80f104e20f840de8945087d005e4168ae5013e27845168a3b12ce17540ee897b004a007c0dc81cf15c60eac3978a29002e14b4535883b15fa030c58c81690c8a1bf42c883dd0345005e4bd8a3b145228b40dc8b07040605a40478017075606e43d885230af61c940f38035036a238c0ef82930abe19ac334832f10c5005e3d6816912f6105c00b89530d8107764168ae115ca073e04f8ae313c228b40dc81ce81672934571408f8f0a06e4101816907562134196888903ba0f544a982a9102602cc0478aeb0c9a1c0c372824d02b21f2c44e85110d820fdc38441dd865a22241ea8b6a83a302bc12041cf813e25ec53b841d151a2a540128b07003e2784215800904061bf43978a2907ba2bcc0d1c953065905e638f87d4813f027c5978ae5004a073c0798ae2813f073c012855302e2095404f871715ca2b8c1e38a2f02f208fc0e241798c2e20b42978a2b0dd2138c2038466813f2b940e78ae3004a0f1c2a989b10f6231e41bb853119d6029429b867303d6125473180f30346010c0738187047a34dc0788d4112fe393c67f81dd004a154c0e78ae30f6203cc0d1804301ce061c11e80f11c9e31e41bb8ceb014a14dc69b897f1a8202441e3863b136207ac12a849502e2398c67f809f13fa07440848e8d084e0d5c3f8838707d63d0c0bc41dd93fa38040848695070e07743f883eb06ae3d0c746817883bb1f0c22783b313fd027e260828f030e1be41b081dd0e06137c267844f013e10da079c091078e18ec37c8553136209540b8818f095a077402184df099e113c21e80e702ba061c11a80f30a5612fc21941cf804a1ec45708a77039e10743ae80f081df02bc12a847101220f1c453855302e22eec0778b130e960ed421a824109be12fc0c3823b033d0096012871703f21cdc1368a2b0ac101fe223833c808b0fbc51f402595ca00940d28ae11d1a12547318e4f1af233ac46682610a6e0bb45a6842703d633fc3b18c7913fa2cac50b855109061ac403f85b31a9a3c5c022823f09161c3c7008edf0196382433f8e6f1d0a26144a588771dce12040a5898d14d234dc5934045804a0694570807f15c619b40f0402580fe2b8c012804511922b9433681e18f621d8c0f0404595c6009403f804507860a9c53b841d13ae20845b0831f15ca19b4230816d168101167278ae5004a12547318d7919d62334130853705da2d3421381eb19fe1d8c63c89fd1656285c2a884830d6201fc5718e8d0f623c5c207866d03c208fc3878e01019639bc742898505e6078c2a2804483db1be4312861304ba063c32e41e38cda0f0c51782a709c22d84414846106e6271c0b687bd0821078602783c309c21894391861304ba059c0b6818f1616011c3de84ad13ee163c0f2854d0a760b4a012c02511922b844c48987018100965728e4d1af233ac46682610a6e0bb45a6842703d633fc3b18c7913fa2cac50b855109062b8c5708a7700fe0a9c4eb8b61009e0f0c20e88211d1a13846a68e6308c200940b3816d18c61ef403b82ff1c021e1c0658e09191a39bc2d08edf0d6a24bc33f8d3709b107261f5859e81ef0a9c5b080af009e0f0c27080110112101422287bd137e03dc58a82ff02420c2c1868253098e0e82012c04f078602bc0f084d3054e13842308b6102ce05b43de87c10e3e0a74012849d084611c447f8419039206da03fc07f03c628ec4bd882d133d078e67588cd03d601fc0d28ae1092a393c51d8e15003e3c5c7318d790ec633fc130842718f227f429b8b2b05da285c5a6855114e613442418e6f0d623a140f68ae50f6201fc0048613031e200412e81a515c22a744bd878513662b8c1e381e283db3d0c5828ae51dbe29c453582b71d1a26144a588771dce12040a581ed0c8e20b44f08529102622245318e091c3a168c59c41ed9af209840f5876318f233ac67f89fd1656285c2d98d4d100225a43e7873b167238747058a691a6e2c9a0f1c3eb145e13c445880430a6901fe03f871703c626244c385f683c71ba403fc7b100fe26244c381e30f9a1afc301863d0c3a293c52a89930fb20a4437d842d051216320bccae5081e3b7c70a8f1702f1078e03f81cf092a33ac4668c79014a14dc1768ae5081e3b7c4648987131207ac3d88e151e2e398c6bc842714ae237c5a68cff13fa2cac50b855114e6078c30187b114b629443a387550c65078e7a180c11c9e13442418e6f0d623a1415b884512963a344c241cf9192261c4c48ae101831ec452b88df0aba1d54078407f80fe1f3457f407f81822b8424a8e631c9e385403f85a30b66353467588cd0a621a3c70082610a6e0bb434a869f09061ac40f58cff18f227f45958d5702ae291c4f38e6f1d0a35e450b8e091c3a2ce40a582e705e63bcc78b8ae51dbe) (ReplayFast.packedGroup 6 0x261417986c5016a135c0c683c7096223dc51783e90fe212d415381e300421b4c2aa854d0886094c5788415160502d6229814b090211bc16f86cd0d3a29a469b8b268103135c1f487f1031a0f1c17e806f0a8a26dc0368080812b2b8c00b84b5031a0fa41e384d70f62184c31288a10e3a1c6c12e8577012a005c0c684d7000a2b8c3d8862504ba15dc309871b078e0bf40378a7901822b8204acaad15c2039c5178555160500ee00b8005096a0fa4017823f0012191c002897b002e2b8c416818d078e135c54e81a5012a2b841248a2f160615dc0368b190f0609740e0856708aa02d2017c00515c625ec00b84b5031a0fa41e384d70f62184c31280190e3a1c6c12e8577005e0bf40068a7915c20302017c3c704622b844fb8a2f0aaa2c0a002c00515c6005c0a78ae6800b2b94573801715c60f1c002823f105a15d401187b1091a14b41c2883d15c2156c56a8ae70aea123429687b1107a2b8430786330ee6115407d8a210f9e173413d4005802e2b8c5738575078e2b9400b848d0a5a1ec441e8ae10c1e1d0455e8941033219d4540815f000a29f40c684b503a606da00bc0e5002e2b9c2a2803b002200bc3d781fb15c61a2c48e88270f7a0a9c02783d109c20bfc06e8ae30e2e2b9427083d115ce02240e480c50d7a04ba072c02f0e2e28ac416898e805f00bc46a803a819319140a183c0805f00bc0fd40bb8ade14642c240a989c20f4409881c8805f005c57387b1015228ec01d83d1009e2b8c41680bb0fba02a4416801700762b9457184b3005d02ee0c7832702c200041b9406192820bdc33a402f87a2013c57384e1054e15144a387fb018a018416782ff019202ec01740c595ce15ac28f837e80c30f4402784e10a8a251c04480610d2e09740ed8a57000219ba054cceb119a31e40528d79032214dc1768b4d00760f446a681eb002e3d145738f1709c215143d887dd128e33fc4fe8b2b142e154405484e103da08fc57181e315c902a67268ae3090602a40628c631c0238242a18ae51dbe0724207852f1752168474685a8818b15144a3804f07a21384153868b00221ef417f80c90fba0b641d284988153151426980f6813b05c4515882d0e2e2b9c2a586e909c6101c3ea850f06262b8c103805c80cf1ebc1a480c4807700ec572405d81220f1c315403b83f620b402e84b314762b8c01d801715ce152c04883c7015226c412a816b11a611642f08b190842271c0c7837880bb005c01d8ae303f62b9c2a583eb02e21d2c18b816b04aa02441e3848911a6178458c8421104a173c10a80e506261c040c385710a2608d44d5403b80ba00ec38b8a3b0c8500ee01d801719d607ac04e84951cc6168c70a8d791a9a16cc46685310d1e38041ff869f03f631e4052853705da2d345238aef0d623b7c5728f451e2e34dc6a08a171c12387459c856f1cde3a1415b8e8d130a252c43b8ee70902172434e8a69164e33fc4fe403b95ca0274147801715ce148c2608d7919d623340fd8c79014a14dc1768b4d03222b8c1d3849503d616cc6a68e151e8a3c5c7318d371a82285c2a88a731dbe33fc2d189fd15de2c9c3588a691c1603d470e85851cde3a1415b8e8d130a252c43b8ee70902172407884c1078e00ec05780b3113e0b7403340f198c62b4c4b68ba90bfd019e03385fe813b398c7268e15013a168c7008d4d0b6633ac46685310d1e35e41ff869f090607ec63c80a50a6e0bb45a68a4713ce39bc35a8edf1d1a19fc0f580171e8a3c5c67f89fd1656285c7048e1d1672395c1ac869d14d234dc593409d905a027205fc3ad0165027667581eb002e3c5c74680f11dbe2b94746805d1476041c6bc8ceb119a07ec63c80a50a6e0bb45a6819115c60f1c7268ae103d6005c57385b31a9a38547a28f171cc602bc01d873d070212cc69b857119fe35044fe8a17164e15440128a69090639bc07a86b51cae1b5433f8e6b130a252c43b8ee709023a0405f809d031e0de2078cc631dbe35e446681fb18f2029429b82ed169a06447268ae10b6635347a28e6319fe27f45958a170aa200942418e6f0d6a19fc69b89fd1dbe2b9470a8e63164e29a407a8e570daa39ac1ac8985129621dc2d18ee701e62b4a04ece771cf224cc0dc88e30f6a243c0018a2480ef1ebc0a081470ca5017603b87170f5e005c57385450b66353470a8f451e2e398c6bc85ab0a621a3c02e8e010b4620b451583ff0d3e2b8c0788ae51dbe0fac20783e713e61af4271825d18f233fc3f88d0701ce1c540f88ba9024211dc6318a47056a2bbc74684cd013903c602e8ae100ee28ac41687170f5e18c42e287f70e9e274c36d8b8880bb2b8c0fd83c700ee1c5c5728563002e2b9c1f58545062e1ebc1f386bd04ba26dc32187c30fe2017410a4077802e35342d98ceb119a14c43478e151e8a3c5c7318d7900ee38042d183ff0d3e07ec63c80a515ca3b7c29b840f02a22d345238aef0366382470e8b391d1a0e6a03bc01715ce2b8c2a280f115ca0fac41e84c10ac60a3c29185710ad613ec53289c30ec60f1c4b880e700ee1784021808d02620462078cae5081e005c76f8e4d1af233ac46680f118c60af429b82ed169a06440f585b31a9a38547a28f170ec633fc63c89fd1656285c69b8551004a2c9c2418a6901ea3a3435740f3991e32345d484810d861eaa078cae3002e2b9c3b180f10432))) (q (q (ReplayFast.packedGroup 6 0x1fc41f383170185019e55384b680432b8c1f88ab70041017e0028097088e0a5a01ac4b50dbe20ba001c76315ca2b8c5708003079200d41a1882d0a460fac270801b0dd605b4352821b161e03cc14986630cca06c442e8a2d09e222c418485a6806b02bc570811f00f6209402f887c8007000c00287b1006a19143f2800b0c4900d657283eb000628ec4168ae10a462b8c057801b00e6019c0b5825500e2037c0c781ed060a02ac04286eb006a0ef206fc57512ce0de2033cae315c2000c0398d79147620b42ba89671e2e00140e68e0103d631e41bb85a31c2a393c76f8d4d0b66019c1bc8ceb04c2064467f89fd0a6e1a7c59582ed090604c450b80171c12114c72b8e7113e21adc15b80df0012201400580f681bf07ac7278e8d1e8a0d6434e8a691a6e2c9a055c3c7104901ce57183ab000a070404b831b0de1000e0fd8ae1000601c412a8ae502d62b8c0f0857500360fac2918005020e07b4039818f015605a40fc86eb006a072a055cae30dc208740e8407395c6078467f8ae100362b9429183eb000605ac03881ed060a15d408382550f6235e478b8ef30756393c002896303421d64675835b0156073c5a68e01002e037c28581690ac2172c516873900e5037e2d18e15084e1a7c2418ae5081e3a3476f8f4506ae06d4501400398f20ddc57181e11af215d478b8ae1003607ac57283eb1de6168c4168e150a460eac7278edf000a35342d9810719fe048c683869f168e120c29b82ed169a000c0c787170e3633ac0e781e302d20f8c0fc86eb0396010c57e84ad01be0974198820314ad000e57181e11af231e41bb81eb19fe341c5a3853705da2d3472785a31c2a048c34f84830aea041c2d98d4d015e1ec478b8ae100362b941f58ef3105a148c1d58edf000a258c075861304ba1f3c32d86650cc2068467581cf03c6142c54f840302d21cbc2b085cb145a1f0c278830500e6000c2d380431132045408d81770b5e0f540498769040217c2101c2930db1080648f877080e72b940a980af15c20eac45881fd00f601cc142887d0422017c024811a83c735e42078e4f15c23a347a28357004a280c72b84531c16186453441a192c60974570801b15ca0fac41685231456138c0d08ae10a46036c032829303c5068610085a7008615dc44c817503420d4c2f74201938e068445841f995c20eac3f541ed95ca05743718473151608420f1ca2b0b8a235c26a407f8e6e01fa0f0cae315c20eac11b41df800a1f5c0eec10702d107364168ae515c2148c2608721051e050c0e68b8b11321e220e9c7af0e2e07520e7c9fd0799062638e83e282db06240b688f683830f5452140c19c0203020dec7970f1d06e63e88624836f2b9c54f8b48836b38242298e56834b150412d83d683472a4c4d64185880a0a8c1084183919222820b4c8c9081609b20b0c82d0e5e1c120a6c7cf0c7d052e1618bac82870fe457241338ba61aa431141319a9a16cc2fd41199c02039c0d941078f62111c005814c820b191c3f040f78e3a1c6c41684030f9e1f24205826d049e1cbc4ae881114d616441ee894f11150136026813281e7138402787b11002184c391825d031e093c0b684ad00020612078c7bb11160aa432740e99dbe2b947a28e591ce23a144c2894b10ee3b9c2408183107a3932073c5a31c2a291c5778ef315ca103c76f8f451c12114c05d85690b5a041441e8e4c81cb25b45d483f281bb29dc2ad40b593220852053c60b15a901de12a8470800b001457140179c0238542d180e8800b005c03b8ae1000a0eac48d404587621fc4022823911b101de03b8017000a2b8c16380be80ef2b8c00b8ae5096a0fa403b8005015e28ac41687510776033a03bcae300ee2b8400280dd016901de00b800500ee02bc0c68ae5096a1d4405340dd95ca001457180af002e2d441e3839d00ee2b840c684b50ea2029a06cc31115f9029e4d3849680ef01dc06c8005002e2b8c057839680ef036403b8ae1016a001203bc01701b21234053852d0f5e16e403b8941105a28ac2e140d9802e2b9c2ba8ae2819f01dc3d785c3027e05143068777144a270439484088183382422940a7814e2b9205acae3015e203a053c1fb014e005c57383fb000a2b8c5638020814f005c573857515c502566a68b6e810334dc209403b913e0dac06c83710d2e08bc243402f8f9e0f72010c73d096a0f1c0578575031a246c1ca8aa5093602244d2860502b2033c46c400583f62b94010801715c600140fc802f047e00ec16385db0d1a2b8446484dc807700842e2802f0c8e00140fc87b114560c3c201882d147a00ec0108a2b002e2b8c2e2882d069e00bc323800503f20c3c51e8a370e2e27ac46483c7145e03ac2c889d7139500ee570860f14ee25043a788af065e1b6c13e402f838a008600b83e915c60f1c26b8005031a12d401082c700762b8c00b8021058e053c002897b005e08fc2ed8ae10a922a7201dc7f1012a08fc46485db15c229dc4d389d70dca13b422d4021802e135c1f4803b0fe23bcc6bc8c63050214c467582bd0a6e19cc70083ff000a2b8c0c681eb081e0f1c7468e630b6633fc2be8b2b15122d3429e8095047e191c46480811e86008400b8081031a0fa41e384d714ee2ba44eb88b909da26dc52e402195c2393c24a8483014e1ac41d483a3096223dc0b88d4d142e38240658e6f1d0a) (ReplayFast.packedGroup 6 0x37c735867f01c21b144c28b1082430be406640fd94de03f208fc0ef1621046e78782b10b06033208cc40d081e03ba083ce150b461a7a082c6c5130a035c53782b101fb3c3c07e41038cfe26143628a6f01ae3c3c15d80fd8b06035207bc2d70d9103ce16b8efe81df252c36440ed92963bfa070ce711d0d037e73786b481b714c434740d98a6219ca06bcf430ccd03567a18a4881a33d1433340cf9e8a19f2066cf451491030e0fe8ae0817f07a457140b38986035a057c38b15bd005614d8ae68027005400940ad82962b8a02ec1cf15bd003e007805c814b036c570409d8f5e0ba204cc12d15c5025e2b880e081170dfc573407b85860c0201bc02d092100c62178ae4805b0af4282400395ca00140018ae7006e00b44bd853f098a22fc12780310fde20b40aa80d8806300140018ae7005a14fc45f897b098a29845708ae50d2600c4416852902aa0c6403d403183a600da016c02d15ca06ac4168005006e00b40018ae70f62095420d803106421dbc5358403083619143d88957165e1eb40dc824f07ba2044401407b95c62b841d5883b15c900de001800515ce00dc4bd84c50a7e22fc5718a6115c20eac416891b0a5101ce00587ba806f00b40018ae5000a208c570807315c602bc01b8099139e0f24027819500e20fbc272407380062b8c002882315c20eac48d800315ce00b40b88255017e2b9c4168005029a1dbc44d87c714e229ac45f824f01d6172c0b083dd05f6253c481888a805b07ec57180050006208c57083ab15ce02bc016897b0a7e131445f824f00e60f244768b530ba901ce001800515ce25ec262853f117e093c54f81ef14d629c4571882315c20eac0a680eb07ba20b41d785870f1100b6572840f15c602bc63c80050006208c57083ab1c9e3d0c7468edf0fd6246c0598f1700e600b4700807b009e0f1c0578ae5000a1ebc38b872706c612bc2038121013901ee67581eb1a6e025a039c5a31c2a2b8c002800310462b841d5891b1e2e2b942078ef318f20ddc72785b31a9a3d0c7468edf1af207ac03d80ad19d614dc0c8807305da1a7c0988a1709060094501808b1cad025e2d98d4d06ee14c434780a50a6e25fc34a8d41026214f42418d79012e285c5348e0905e102761a8807080f7000c5738005029a2b8c4118ae107561ebc38b8a2b038a03ac061809d00f6171420181830cca1dbc53583250949030e41681de815b2d1c67f8d06813b2b9425a818d000a208c57083e90492135c5738a9f0f5e0d8c2bb8b030305022e2298e0b14d234dc04b407794761a0a001c0030ec5017e0b78e56808b1f343228132807f3c3c010403b8e3a040a010c5831dce103421d8b24800700841718005000600ec224802115c620b451d80450aea12cc3d8854f00ee20b42ba84b3000a11242a787b115ca017c15285710e7a28ec291808b007e002c312408b875612cc2a780af15ca00144c78465031e22dc08285fd01262b54055822b024a033406a80d1060a06ec146833b134901de03b89410c1e1ec40028817147620b412a80af116e04143128093001602ac1648883024e23cc0fb88430bf101de12784650c6a002c01fc0050892153c40b8a3b105a111c3dd8883109600fc172405f905a12cc0b58a3b075a022c26080330c821e2444c884d150611941418790808b008457280050076205c51d882d000603ec22887bb1106255419783eb0f62183c0718632807f1a14404403b8042095457180af15ca0fac2a3803b006e0bbc038403b95ca2b8c01083eb0a8e05c43a5873d007615c402f403b80422b8c57280050076000c02288b501dd00ee0108ae5007638045718d790b4638541f58c7906ee14c40028e8d007e34dc78b80b10ce60ffc34f807715ca0fac0108ae3007e027203bcceb0232029449f405f815e0f1c0488b130706090455d8186808b2b9441683eb015e1c5c51584e300ee167201fc0ad0f8a0b441ed403b86de2b8a010c003007e2b8c41680210aea12cc0028107052d008601d803f004220b4001803f0966017a010c003000a29840108ae4807700fc01d800315ca20b41f582a5096a20b45158941019d00fe57180af15ca00fc2b58571008a0f24270889f039214bc061812e808b34dc5728ae3081e3b7c74685a3007638046a68c7906ee14c42d9868f007e35e41ff804504c214dc1768b4d0a7a38545238aef000a000c67581eb00e6285c7048453017615d478b809714d21a7472c876d1e8a25d405f40c38616169a039c07316550116571871707ce09745158ae507d602bc41684e3078e227c2a287f1024203f201fcae3015e00fc55284d7008a2b9201fcae515c61cf4057803f079206941ca82cb0022227c0548220807f34dc6a68c7906ee14c42d9868f0076380401f8ceb014a14dc17686950b46385434f8f17000a000c7468d41026204644ba80bf83ba001201fca2b0e2e1ebc57283eb15c602bc41684e3007d01c6270818a808b2b8c07083eb015e0f1c11b889f01da15141d8812f008900fe1e3889f0a8a1fc41b1812114e900ee002800315c62b9403884c1018615c405f82e105ba00fc2d380af078e227c572873d07d613d41ba852f042a146c14f82bf0d2e0d1c01d822f161a067a061cae3075a08da04bcb2700e733fc4fe4071905a2b8c0388263054901c6572871714560fac41684e315c602bc1e3889f0a8a)) (q (ReplayFast.packedGroup 6 0x404048823f1192185c5aa896500d222c2080c1cf081618941f1821304da002c408862d143621043dd40f795b62b7c002809f004e151c07884a315c903c641687b115c205443078941009629dc572889700c205f41f580f11312059a079c027105a3c5c631828115b233fc092853701b2027c56f8adb000a3a340f585a31c2a38046a682ed153e1a5434f81cd15c2393c2418ae51dbe148c20783eb045e08ac1508c7901ca0ad45958131002e077c33f8d790382080c50b8ceb0182168472b869d03c607a44c28ee701ee03cc3fc8583081a0ac4591843b001212cc40b8a3b12f6102c43483e30202260c596422f95b6027c56f8ad9000a009c4168ae5081e3b7c70a85a31c02318c1408cff024a14dc06c82ed0d2a1a7c0e68e4f09062b842d98d4d1e2e3a340f587b11af207045a68ceb002e15f40ef8b2b0cfe285c0608e5703c62614077822d0d3a07a477380f30ff2160c20682b1164610ec00484b3022a28ec205862502f6002c525422d99fe15f456c81eb14d234dc59341f98012045451d862503ef05ec03941cd8b7a219c4bc4045953e20b420180c90f9a01140e682170b8208b443c415195c225041a2409f95c6027c5708ae50a462b0a04fc15115be027c1178ae4813f07dc56c8adf03f215d40a88adb004e080c7468e150b4635e47008c63050233fc092853701b20ffc34f8f1705da07ec5a68ae5148e2bbc04f8e4d0a462b0a117c3eb0dc214b42ad415195ca08bc118822f15ca1ae40fb8adb1c9a183c1178adf03f215d456c820315ca009c7468c63050233fc0928537105a3c5c6bc87b107d605443708b4d0a5a005c11a84b3026e018424742359c2a168c6bc8e0118c60a0456c8cff024a14dc06c83ff0d3e120c69b8d4101be395c060882d1af21ec42d9838514120c740e5858884631ae4570422f845e2b845728523158508be01385a31c2a07e46bc8e0118c60a0456c8cff024a14dc06c83ff0d3e2b6c1768b4d148e2bbc56f857504062b9478b81f71d1a086404f8e4d0a462b0a04fc01701be395c060809f142d086641684b3052d080e3d886490e3a111c005863484032b84183821701c629f20fec81715c216f44a0860f0f6228ec2ab84490f760f3c18181370a9e139c3a6884311e617e20fdc557052d07e657285450a2907de56f8adb000a2b620eac61f049e0752013c8e9004d04d62248a3b0269059e2f988f114cd009e0138adb02ce2b7c2de81f710ce25e20fbc00515b1068e3fe844a82cf2b94571816707e215d4166826b15b1059e5718ae5004e2b6c0b38adf0f62219c56c81f7047e068a0fbc613049e068c00081530bc1068e56d8ae303ee2b643b1804f0792009c0b38adf10ce16f43d8856b0ae203ec57289410c1e0fac27081a3154e112414b824f026a02cc057812d01d628d451c83f5066a0d542fa85130efe1cfc58489af155d068e56c8ae307922b940d18ae50e36093c18187f717322b0a0d1c12d0e862c7c054417795b213840278adf01f625042e2871714560f9c07587cf02ee0fd40d184a483ef2b941f589c882cf2b6c56c800515bd009e571802715b20bf45724115905a2782013c02715bd025e3ff81d8804f2b6c04b802715b1025e0028ad8804f2b6c0fb809711d22b6c57081f70ec6013c63c8e4f1c02318c140871704c214dc06c81eb19fe33ac2be8b2b15121a54098853d090616cc6a68ae50a463b7c3d98f171af2285c70480cb03be009c5728adb15c61ec411f840b11be00040a985e0804f009c0048e8d1de619fc270840f0ff61b1407285a1131a395c0f1898514de3c3c2c1840d05622c8c21d8ee703d234dc15540978f620b145718ae115ca2cbc1e4804f025a23843a186130012010427080970151009e0278ae30792200412e8b1f022a013c572852309c2006c1f5802702cd07de5708ae50a462b0a0f4c6cf0941078e24a893683c31b3c4c2811a83bf1254359411b8d66232c33f811a83bb0dcc29041db975204ca0ebc8bf0bc9074e1d3862882973b7c5708e4f092a395c0a541d191d23532044c4df011101fe194871705f601fa0e0c1c10dd1073e38d8612820b393c72b8e8d0209073657680fc805f1f2401741cb8b8a1d6a0b3c3bd0dd6271c0b387b313d6075a0e0c8c90381072638e836883831edc38b8612815b0f2405641bd816203620ddc3c90bc212120dcc0a311b500fe0778a6f007d06d67738985019906c632c8c8e83572ea410641a1945618c2081c495020505e60bc8210832b28ac5738a130bca1c4c0ca419f95ce2a7c1f185e481fb255c0de40d78d662ce433f80fc81ab16cc6a68e011a82285c70480cb0d662c9c534898d1cae24dc4c282f30d8a035c15880d50b063c3c5378ede81fb1b1472b80d7126e03f20cac8bf117a28cc3c640fd8562261407e411b81de3b9c06880f30235062e0b3847308d5037e572840f1dbe3bcc06f8e630b5a052e3598937029504860f381da819f20b43b340b7819e232c15d8ee7024100f60b885470b3a02dc01e416f8eea2bea0b6c5a30add05a62d18aee819b3b7c0668ae482c31f3c2f3414b8cfe261408fcedf15ca3bcc207811e82672b94260828a825b09742df412789c21fea090c43b0241046624a81058d6624dc15b810482071acc49b810281db28dc2c840cd81da1fe42c180cd02320ac2092c1eb1675038606682b081bf) (ReplayFast.packedGroup 6 0x31e443381cd0b7a03a4035844903f60a5c4b982270dea33ac0888bb104ba00ac00f870680d7069416580c500221ef4110808500d602a203cc077047e11ea03bcadb03fe2b640278adf15c61ec4007862504ba01dc088807d0b2901de0078adb002a2b7c2de802100ae2b943d8862515b2002c3e787c904ba07345718ad905fa013c43380fb0f62183c270827500f2020c22484c308ba205c127824500ee20b451d8a21111e253c4d0408387d615145a7827f0115019e45281ba80af00540108ae715b62b7c0e6402195b62b7c0028ad8802b23a400a401b95ca3b7c011401595be2b6c56c8ae3001e07fc1e4804f15c21ec400a818f0d7a12bc02b8ae50cda0dca00ac00f15c2005456f8adb15b20014571801b03fe031c28384f700ce2b642708579008e2b941de8021163d019e56d825d001e2b6456f800501c2006c00a8ae3018e1ec40578a5703fe1a241e4804f00ce18947278c63050233fc092853701b238046bc83ff044a2d3429e848315c204b438b81b30196077c7048ceb1066141c2858e8d0b66353478b8ae51dbe19fc0668c8f0056076432c865702ba11cc3fa808310b9033676f8ad903d631e467f8e4f15c238042d0898d1cae078c4c280cd1dce07a469b8bb081c32b6456d801b001e2b7c00a81ff009e049c6bc8c63050233fc0928537044a2d347008e4f000a2b8c06387b1025a1c5c0d980cb1c1233ac12e81eb01b20ffc29e84830a02141c2858c791d1a353478b824702e61c1c3ba802b0b4226340a540239de6103c08c40218cda178403e8a8e803723a45708ae5107a2b942078edf1d1a393c631828115b233fc092853701b238046bc83ff001e03841128b370a7a120c5708adf002a2b6c571866d03fe006c40081af059e09a406581df0cfe38242d98c791a9a08fc41683c9004603cc69b86a314d2263472b81e3130a03bc291804f03d61ec478b83b9076e002467581271de6039453782ab1e1e07a4010401b95ca19b456c804f04ba006c03e829481e72b6c0ff8c7918c6017415a805919d6323c32a85a481c32b6c00a8adf15b200140638ae280372b64027825d0b2a006c159409798f20162041ca2d07b10166631857d056a025c675401595b62b7c3d8808315c2003c57185750f02189412e8ad9002a013c03c84ba802b003c571857507920b34242805915c615d400a408395c62b7c5728adb15c2020c08040d181a2160c070407583d619ea00acae30f7a06ec0b1881a801f2b6c56f800f000a2b62007c00f15ce2b7c56d87b115b201d40078adf002a2b6c0398c7915ce06dc72780f3029a2a7c2d98c6305022b6467f81250a6e036457283af081e3bcc41680d51dbe3a342018f171c021dbc3e386e90e5e075c5358ceb09d2093c0f5803706b6055c34a853d002e120c08c8e57018235e416d40f3801e2b7c00a8adb15c6031a06acae715c229dc30785bd169222d43b785f304da232447d8746818f2b6457387b10792013c03a8ae715b201cc54f87b10ede075c3e3824f025a0b1425785cb01261f0c13a817304461da43b2873f0016111c132829a80eb23244c489870816084c127844700161e9a039cae713aa106c38d871d033900560798ad915be04fc324864715b600140078ae701aa0c8c3e3876f002a29c453586f500e62b6456f813f001e2b6c00281b715c2191c32480d515ce0c8c00a86f509ae08fc57286930f8e2b640c6825502ca15dc57283e9032e0ef41278075018d01ce0028a9f1476093c416814d12c612ac03940d581e6168c70a8c6305022b6467f81250a6e03647008adf027e35e41ff869f001e2b6c00281b71c9e120c57080f715ce191463c8647047e06340f58ae5096a3a345718ef30032103c1f484d702a6100c464882d0f8e1dbc349806d049e29ac1df8257077a258c017896d00ea002c3dd82b50b8e04ec4fd8a890ae615b41a98b4d01862cb41c48d370efa094406a413f95b22b6c56f8005001e1ec4064c0c90c2503f605d8ae1092a041207bcae71192035a079cae3001e2b7c56d8ae501e62b8408080838c8e08fc1668ad901fa2b9c0c684b5000a2a7c07b804f09b6232424f87c700da093c4f58083163e2c0a080cad90f62001430980c995ce2a7c45080c881fb2b9c0028a9f0f621e044608aa3019103de32287b10f9a1892079cae715b2001445a8a9f0ac9035e5738a9f00b61792064cae70bca073c0c440b998f207c40d5406980d2085a055c9e701ad027e57081510c1e250433a409b827e05145434091819203f2042c545011a0f12034c60f060e068a031c4130fd9003e0078ae2804f1c443538212801f027c56d8adf001e009c56c8005039a2b8456c84d7031a1b2c00c8ae5003601bc3e28503043602e403a806d0429003e56c8adb15be001404f87b1105a03cc2a38ae502d6003c0a0822b012213e404d8763007a021411981cd00c601a414285e10155026e56d809f0f622b843078941009629dc56e4091801e050456d809f15be03cc57283eb0a8e1ec43738ae10c1e25040258a7715b900f656c825500360fcc3758739008612b40c78a111192184a007cadb004e027c56f8ad9105a00143d881f9004e2b640798adb013e2b7c07b8763040613e4284800501e20954572816b0a8e20b400287b10122003c11981010a8e0244119816b02e21f0c04d873902f200f42f080748203)))) (q (q (ReplayFast.packedGroup 6 0x21ac43783dd0c36244a038c67f0d3a078c0f481b480db00542d18e1515b62b7c020800f0046048c34f8e0118c60a042d98ad919fe049423b8a4715de01ac00682031d1a35e427b85070a163c5c6a687b10b7e02bc52b871719d606cc70480c10176077c5728edf0cfe016c51d821912fa393c4b2840f045a395c278869d03c6132c0f0405b823e08b44c2869d1cb2078a020cae5008220f2022c7bb079e188447e8213098605fc0c940419dbe008c572852315b207ac00a85a31c022b6c2d98c630502353406d8cff024a14dc112869508ee14f470a8a4715de00344168f1700d62b7c201814d039a3a34727840f002e010411582a118f2039415a84cd0182395c02287c90016111c02a81c119d601bc34e803f096628ec4bd83e30f76224c4d4404580d62b7c56d81cd1c9e005456c8c63050233fc09282a118f20ad426680c11cae16cc23b8017081e3a342d18e011a9a036c29b82250d2a14f470a8a4715de3c5c1e5806d007e33ac037869c808301ac56f800d15b607347278ad9002a20b401187b10082002c0e081b30182395c0228115147600240bd87ba808b01ac0068adb08062b7c02087c9002a053456c800b00aa011463c800f18c60a0401185b319fe049423b81cd1c9e005c572840f1d1a143476f85a31c02353406d8537044a1a5429e8e15148e2bbc4168f170f6200fc34e8d3700b60c743dd87c30fe200ac15a86a31af229a2037cd790b41016e30487770c3610042d786bb0c21010600a8adf15b6003401187b100da06cc060804100121892020cae5002a2b6c0068ad915be103c76f806b1d1a168c70085b318c60a046a680db19fe049429b82250d2a11dc29e8e15148e2bbc0e68e4f002e3c5c72b803f0d3a005456d806b153e003c3a4831d15be1ec4571804515522b6463c80230a1a2b9429181eb19fe20b42d98d4d18c602241e38627008225241d1805b05260d4c4c08a2d19d613c401581f280db1ba446482ac80b711b4596895f025e094c0438129022d01564168895146e1eea006c02300320032017c9af06f500662ba8ae2801b003441e8ae4801b2b6c035802315be0064004840b002a00343d888de8033003c56d8adf00462b64285801500d62b8c572806f005e153c6bc82270c8a31e43248647081e135c746850d09fe168c70085b318c60a046a680db19fe049429b82250d2a11dc29e8e15148e2bbc25a87c503d6063401a8019105a0734201814d04da093c0368b3f00aa393c4b180eb1a6e030400b800b1cae3b7c07288b1056a2c9c534869d007e016c4958a6b07ba1eec4fd835306ce0cca017c7b10816237a011c06b15b62b7c06a80150b4638547008adb0b66318c1408d4d01b62b6467f81250a6e089434a869f00d62b7c5738e8d00e233ac0f5857d165604c45238aef1af2285c70480c10176008c00a85a31c2a380456d85b318c60a046a680db15b233fc0928537044a1a5434f807119d615f40f58b2b0262291c5778d79142e01ac56f80750c9203dc572802f002a03047008e091c2a291c0358adf15ce2b6c779840f039a3b7c07e407595b601ac56f87b10191008e78b81cd15ca3b7c72783af1cae008a017cad915ce2a7c416840303de0da451d8a6b12c6002c01787ba80e32b6c56c806b15be01c4013cae7153e20b45158717032a1324464898908161c64005802680e32b6c0358adf00ea192432385c515ce28ac41688c9029a1c5c187834f01d601c203acadb00d62b7c3d880c880e303b43b7406b95b62b7c0028ad8807f3bcc5708e4f03be078c0f4867f130a00fa02bcad919fe01d2026c82d0395011e4b68ba9042a0a7c1e3833e80432b640f38900803f08a430480b4802b005456f8021001e015c0238ae50412081c57187bd003e15d42838adb0b7a1ec4307894115b20954026844903aa04d41e4804f0272191c45b82b91712177c312809307ea1ecc14c898b04f1013656c804d0309011e0078adb0ec62b7c56c804f0042005443385bd0f622b8c035804708920a5c1278227025a0442023ce0100ae003c00f8adf15b62b64631828119fe04940108ae300d60b3c16582691c1216cc23b85431af220c400a87b10b7a219c3b1857515ca011c4a080f31a9a07ac69b8b2714d212e44c681230a7a1604746823f1e2e0f2463c850109ee141c28582eb01be05dc72b8e5919d639340728bb080d7003c00a8adf15b61ec42de802100ae007c433876315c615d45728047079229b410c8adf001e005456d87b10b7a008402b801f10ce1d8c571857515ca011c746823f1e2e0f242b5857102463804631828115b233fc09284770a7a07ac63c8d4d1af213dc283850b02ee33ac0d98e090a8616040358ae507920e8c1958b2d08da257c0978253163d01ae72680cb01be395c49785a1191a25b4054404795b2140428386250c2609743d9871b049e04dc00084e10b2a011c2f08b1f00e1019e007820915b61ec43078abd00ce0774380406795b6183c4a087b10cea0fdc071855b0136080200fc057001e007c104802115c6081c3de8ae5002a2b6c1f58067169e058c071835c803f2b7c03b8e8d002a008402b800f15c601e416582cf1dbe16b4631828115b616cc56c8cff024a11dc1348e011c12150c6bc8d4d01b60ffc29e85811062250407981eb1a6e2c9c53484b90d6619fc4c6823f15ca0bf478b81ff009e) (q (ReplayFast.packedGroup 6 0xa0456c8cff024a14dc06c8e01001a01ac56f8ae700322b6c57284d702e21ec412a8d7907fe1a7c69b897f169a291c5778d41031a0504014869b07d2103c0f584b51dbe3bcc7278017019219144648c790d2622c44b682b50826030408280d68033008c0358adb15be1ec40108ae11282183c2de802d003e2b9c035802115ca003c0068adf15c22b8c39a801915b2019c1e3823f07bd00b64168449096604d418180610a9e117c3a2402195be005456d806b004220b40118a3b012231e400f8ae715ca148c76f800f0f62003456c82551e2e07ac2d18e1518c60a0467f81250a6e03647008d7907fe1a7c69b897f166e291c57782070412103c1f581ed0406132c0158037096633ac0d98e8d041a3824060869d017639640f1898502361b3c727860f089204d4030854f0fc2117c31c402195c62b640c684d7001a05c447b801f15ce00640078735017d007e011806b15b62b7c3d88a9b00422b6400f802d003e003c285800d15c62b6439a87c515c900b60118adf001201ac56d87b1002a20b451d862503ee2782010cae1013e16f43238009064617aa00fcadf15b62b6400a87b100d6003401183af04aa2b640b8882d15ca0fa456c84d7049212d451d82750042014400f8ab8804f0a0467581b3057a11dc0734023804e3c5c00a85a31c2a008c6bc8e0118c60a0469b81bd07fe1a7c56c8cff024a02c44bf8b37148e2bbc6a0882d00d63bcc56d81eb0082009c78b800f15be00340118ad904aa00542d18e151af2380463182811a6e06f41ff869f19fe0494058897f166e291c577802f15ca3a3401b8ceb036600b470480c10d3a12e472c80df029501065708e4d128216b400b8ae51dbe3a34359840f0cfe1b1402080d11e1e29bc4c289371cae03040d98081141e025a020c00d00d62b7c00a80f115b500de1f5852315b205c41038209105a171438b8a2b07fa138c13a81ed0e7201241de870104520a1418e892100ca252442f402f802a2b7c01180271e2e003c56d800d15b209542d18e151af2380463182811a6e06f41ff869f19fe0494058897f166e291c5778171105a01ac285807f1d1a33ac0d98e09018202ec5728edf081e00b434e8e59007e0732016cad903d633fc6bc800d15b6003c631820f03fe061c63c802b0419009e007800d0046081c1048ae315b2006409d8ae48047008c56f8ae7105a01ac56d87b11282183c2de88b514ee11f45df834b1192018422f806880472b640f580231e2e393c631828119fe049429b80d900d62b7c00a8e8d15b62b9406a800d001e38042d9820f00e6009c0c38c7919d600ac15a8037005a2a2434a815b02ae120c00b801b1cae0d5c060402395b2135c56d806b15be2b941f4800d0f6209540b8801501aa20b457184b5031a092413a80bd005201440f2801f063a1eec4fd8a0506a61a4c5968ae50d2612d41f482590dae030a006c06b15b6003476f8ae515be2b842de85ad1c9a16cc63182811a9a036c3d880151c020734746802f03f6103c56c8cff1de6049429b822508ee1a5429e801709061acc33f86c5008a01ac56d800d15ca008c56f8ae10b7a00bc0fd83eb15b21dd40a3814101f6005430789410f6212d402089c1001625dc512819b052601541818681083d011678b80d11e1e29bc4c289371cae03040b781b2805f20b40358adb001a2b9456f8ae110ce16f4011802f009a2a9c51d82970892130c1f586f50166286c403815f145a0112026c06b15b60034572840f1de600bc78b8ae115be005474681cd105a3b7c2d689411c9a16cc63182811a9a036c7008ad919fe07ac0928537044a11dc34a853d002e120c359867f0d8a03447878a6f130a24dc72b80c10366133451580a7012d00be56d8adf001a2b840358ae510ce16f401183f1096a00bc5538a3b052e112426186f50166201c0af8044805f2b6c00a8adf00d600345708ad901f620b430789410f6201043e487cf001601544d08355129e06a4017404588ea10c41af8432808301ac56d800d15ca103c7798adf15c212d401183f1002a006474681cd105a3b7c57185ad128239342d98c630502353406d800f1c022b6467f81eb105e049469b8b3f0a6e089423b80c1004a1a5429e8d791002395c24180f3126e1acc5938985056e29a453780ef0d3a3c3c36780b6801b01ac56f801515b600344168ad9040601340208817154e28ec3cf81490aae002c0224041801e008c56f8adb00822b64006804d03d608ac00a85a31c2a048c34f8e0118c60a042d98cff024a11dc5238aef1d1a07fc63c8d7909ee142c4168f171a9a1ec476f80e5056a133470480c10176077c33f805b023e33ac4c285c50e2e28ac29c81e3069e16fc72b8e4f0c1e034c04e404d802a168c70a8adb15be0104007802302461a7c7008c6305022b6467f812508ee291c577806b001a080c74681ff18f2142c4168f171a9a01b40058edf03d6013440b8a3b043222241fe8e4f112233ac0d9801703b203040ef806f1cae01c2026cadb15b2318c1408cff024a07fc63c882d03d601340d984cd09aa01640d882b4809b3b7c56f806d0f9e1f2400a85a31c2a2b6c020800f0046048c34f8e0118c60a042d98ad919fe049423b8a4715de01ac0068e8d1af2142c78b8d4d1c12030405d81df0cfe016c08f8ceb130a28ac1fe81e31cae393c02689210c6203ec067830711a2) (ReplayFast.packedGroup 6 0x14cc5708adb0f7e2b8c56f801b0e2e03ac2ba8539003a183c23f801f0e562e2429381c3142500566318281016233fc092897f169a003c57283eb1c9a2b840048ac3002e09a438082b5002a353406f86a300bd009e58f80a913a1007656d860f128a0072011cadb15b2008c56c8d3718c633ac15e8d41050202c44bf800f00222b6c2d98e4d15c22b8c2ba8f1715be35e40ff842700322d3463c8cff0b123a3402e8a09002a15442418cff001200cc007854503d62b6c2d98d371c9a2b846318ae501be0fac2b18e57004e14b41cc80170e0208346a68e0b0371009e67f8adb0f6207ac2d9860f1a6e318c2ad85b70c662b243bd8b39030e00ac1068e0b040a07440514023800a2b7a008cadb0022008656f800515b1007e56f88b71166099c56d87bf0c1e066423f85bb060614cc2a78a570016090a008c01100122b8456d86910e81005656c81eb004a1b4447480951c15004656c8cff15b62b842d6801f15be35e40ff8c7915ca0044296808a80232b9476f8e4d18c60a0469b80b1024a25fc56d85b31a8207ac675857d0212055c0de82d508c6154424187b1001e0024571814f1e2e3a34570860f0ab618cc3bd81870056083470586d10d6619fc00a816b00223534102808f01d1007e56d801f15be001456c401f95c2003c56f801995b62a7c02587b110ce2454464898711bd00565718563110d003e56d8ae715be1ec4007801515c222d457488c90c262b9c007801515c222d45a4801f15d1005600a8ae7130e2b7c46487b1001e102c46f401595ca00242608ae715be0054007876f07a6056453b828f0d2627d400c87b100e62a7c3e381d715c6093c1c98391113a166c096805304e6166200fcae7130e2b7c464800f049e24443a34019801e2b7c57387b1003223244c3840b11bd0066007800910462b8456f8ae7153e1ec43e381d7049e1af42ed4015801e2b7c57387b100422b8c0078adf00122b942608ae7002a0064323864911921dbc00f83d3117a0f8c0af824f04de258c3af4019801e2b7c3d881cf0c261c7400c4015801e2b7c0048e8d15b2318c1408cff024a14dc69b8d79071a25fc5a683a71a822b942078edf15ce3bcc6a68a170b66208c2a88e4f0de2120c16182c71c2a009478b81191cae03d4534805719d6135411f88c90029008657088b516922ba446489870c26093c4888746803f2b9c2f28a9e80332b9c205826d033d005e4b681da802b393c631828115b233fc0928537044a2d340c88d371a82285c2a884831e2e16cc573800f153e35340048ae1081e3bcc2f28e8d117a22fc0568e15004a046472b80f514d204741338a2b0ac1003e56f8ad9000a2b6a006cd4d0b662b4a004c0150b46385456f800f001235e47008c630502003469b81bd07fe1a7c00c8adb002e01ac571857515b233fc0928477148e2bbc00f80c11c1238742c28a3b07fa33ac1018e8d1dbe155c78b84f70a1608ac14b8ae11c9e03940ef8e57005e01c2006cadf15b601ac00b80190042003200bc0150b46385456f800f001235e47008c630502005c69b81bd07fe1a7c57185751d1a006478b84f70a1608ac56c8cff024a11dc5238aef003e382406080bb0296156c06f8e571cb2393434e88dd034233ac072802e803f34dc56c8c63050233fc0928d41003207ac4168d790366104c26a80f30cbe169200dc95502c1005e56f801915b6005c5738a770ab5005e72780150b46385456f8d791c02318c1408ad919fe049429b80d907fe1a7c00f81eb001a05c45738adb04aa20b403f8ceb0afa2cac5448b4d148e2bbc03580d51e2e3a3400b801b1cae0d5c060401f95ce2b7c56d87b10306380400a8e1515be00246bc8c6305022b6467f81250a6e2b6c0068ae700d6035400c87b104aa34dc4bf8b4d148e35040a0817109ae129c014869b03d63b7c57283e9081e168c06c83ff0d3e3a34779822b0ede1a4c53b83bd1c9e25b424180d70192191463c82b500c602aa004c00f001a007c5728b3d15b200d456f8adb004e00640118557002a28ec416806b102e007c3d88009080625ec312810b022a1cbc00583e3079e1eec4aa894f108e212c4d481bf0ced00d621c8adf15b6009c00c8557002a20b403587b115c207f4224800b0a9e1892011c00d001e007c0114027802a168c70a800f001a007c6bc8e0118c60a0469b81bd07fe1a7c59e801900d62b6c56c8027002a168c70a800f001a007c6bc8e0118c60a0469b81bd07fe1a7c00c8ad919fe049423b8a4715de05c41158adb15be13fc74680231e2e20b412a807f19d606cc70480c101762b942078edf01ba2b8472780e51cae00bc34e803e804f00d478b8e8d15ca10e4570860f004e169201ac20704120fec572803515c500be56c81eb19fe34dc6bc8adb18c6083463c81fe805b396401f402395c62b64103820902762b9200fcadf15b601ac0068019003e008656c8ae7075e20b42ab88ef02aa09541b68446803f2b9c56f801915b6007c7278a770ab5007e779801f004231e4631828115b233fc092853701b22b7c00c81eb001e003456d8ae704aa05c40358ae5081e3b7c06a8015105a3c5c7468ae30456168c70a8e011af201fc1ff8ceb0d3e15f410e821f09062cac5448b4d002e040c72b80c1008e0b6a010cadb00d62b7c039401f80d62b7c56d80d515be2b9c00c8adb01ba00542d18e1518c6))) (q (q (ReplayFast.packedGroup 5 0x3e56f800f0b7a2b82007cadf001a2b84000800f0e360a5a007cadf002608fc571800f03fe0f2456c804f15ca1ec409688e1009e0f2400482c300020fac270807b08ba0cd40c58498801f2b7c0068ae10002003c38d8296801f2b7c006801b0002205c51d800915b22b8c0098ae110ce130c30787b1001e250c49d8945002a1f2400581c7143229b41ea80111109005656f87b10b7d003e0008a3b15be0034572800909822b8443384c3154e183c3d88a110a661bd44dc83eb100e057c23a8031132a14b4007401395be0034570800100261c6c14b401395be1ec4309401184162682007c2930ab22072006cadf000a2b62003c60f11ba1632000c0090022001c0008ae3079207d2000cadb0012001c000869103890006631828100022b6467f81250a6e2b6c00980151c9e07fc63c8adf0f6235e4004800f000e004457a883116663c5c57183a71d1a3854675842703d615f45958a89169a041c2418ae51dbe148c147840f07d602942608d3706ae10dc0618017004a168c01e80b9001a382c102802c8027008456d400795b2003c000800715c62b6c00a801100120e9c57280a509260a3c0ff85710ad6142c28484f90066054c59683c700260d842f0812e800f2b6456d800515bd00060088001107a2b92000c00115b607fc56f800f0e2e2b8c3d8812d0d7a15ac2b8800f15ca0fac0088009051e148c1d38ad90f6200cc260846d13f2050c0af8175035a069c0218133018611a4003895f025603fc0468b548033213c42486708003003c008800915c62b94291828f0982050c00082c107920b0c2f081d2800333fc6758ad903d62b7c0078adb000a006c57185751e2e318c2be835700122b9426080110a460fac00b8d790502049429b8b2b15122d3469b81ff18f208347058543084e15440b48019006608140b6801d1af2318c1408ad919fe049429b81eb19d615f45958a89169a0d5c69b81ff18f208347058543040a05b470a84270aa205a40078ae50a460fac00484c1051e17bc0af814315be001400d87b110ce183c4e081991d1a093c3bc8773150a037c000873b1cb2084400682090d710076746814a803334dc56d81ff18f235e4631820d1c1600440078ae50a460fac004828f0bde057c56f87b101d616fc35e8e8d01323854102816d0296183c4e0819901be1de43ac8a851cb21cec006401595be219c3d88979021a043c01d401195b62b64008800515bd0046726800f00222b845718d7918c60a0469b80b115b22b6c67f8125071a008c572856b011227cc56f87170f7e0b140968027020e120c70a8e8d0032219c63c85751e2e00242b185b30c1e00cc00a852d08fe) (ReplayFast.packedGroup 3 0x1456c400795b62b7c0038ae7000200340e4897b15362b8c0048a6115c20e9c57289b3051e0ce43d882c5038e0d04314400780020034007800915be002c51d86490c8e130c57183a70f622b64572828f0982004441b8a110f66004c02880f913da001c220812080270004007800915be002c11f80990c8e1924261800d14762b942608011027a20dc50d884d1495001e00484c10a460a3c00083eb13f2030c0af8007014100460008009022602ca005c80115be2b640058ae3001e00241d3800d0f620004309871b0e3a0a5c572828f0a461304157814304be004400982c300720fdc2c7401394760602008c0190011)) (q (ReplayFast.packedGroup 1 0x1a32002c0010012001c57182c7047e176a000cadf0f62003400080050392184a006cad90012001c0a78ae280172b9c002800112f6115a002cadb15be) (ReplayFast.packedGroup 0 0x56d8ad90002000c56f4001800a2b840058001047e001c0048ae3058e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008100400a000008440002000000000000080008400000410200080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008100400a000008440002000000000000080008400000410200080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008100400a000008440002000000000000080008400000410200080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 45, 52, 58, 82, 87, 103, 157, 174, 178, 183, 205, 207, 218, 228, 235, 250] 0x40008100400a000008440002000000000000080008400000410200080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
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
    exact (j15.mp hpred)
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
    exact (j10.mp hpred)
