import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ae35469893)) (.fork (leaf 0x1ce1bc34867) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17e27c4d81f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12363f272))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb9d6c236)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1de1bc3382f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xea1cc2a853)) (.fork (leaf 0x1722c454889) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ae2644b893) (leaf 0x13d673282))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xd8daa248)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1d61ec3686b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xde13c1780f)) (.fork (leaf 0x1c629c51883) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1da3ac6586b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xc9d8c240)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1be35c4f85f)) (.fork (leaf 0xfa1d42a835) (leaf 0x114e22442))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1de2bc5588f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1422744d88d) (leaf 0x148689510))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xe3dc037e)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 14 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2402803004003004)) (.fork (leaf 0x1822844f899) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x15623c45883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xc2d7e23c)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ba3546689d)) (.fork (leaf 0x1e61ec39863) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x14227c4e89b)) (.fork (leaf 0x1da2f45682d) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b22644a889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xdf5b724c)) (leaf 0x1151c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b235c64859)) (.fork (leaf 0x1da1b43584d) (leaf 0x131832))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x7e0dc17827)) (.fork (leaf 0x16e2bc548a7) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e23b4758e5)) (.fork (leaf 0x16625449883) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xd1d9c244)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d639c71863)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xb1d5c2b6)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ba2744a88d) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xe95cb252)) (leaf 0x1ba3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 5 3 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 13 4 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 9 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 16 3 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b635c69893)) (.fork (leaf 0x1ce19c31847) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x5b036)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee39c53867)) (.fork (leaf 0x15224444809) (leaf 0x126e46274))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x11d88a)) (leaf 0x17a2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1c23746d89d)) (.fork (leaf 0x1e61ec3a873) (leaf 0x10d613266))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1d62b4558a3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1428d4))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xdc5b124a)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1d61ec35863) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1d632c5586b)) (.fork (leaf 0x16224447889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xcdd94242)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1d6394718c3)) (.fork (leaf 0xfe1dc33837) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x1de2bc4782f) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17a2744d81d) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xe6dc6250)) (leaf 0x1d636c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(inc h 15 5 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d21c434867) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x12222408809)) (.fork (leaf 0x1c22844e891) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1f23a4728c9)) (.fork (leaf 0x15a2744888d) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xc658523e)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1622bc568ab)) (.fork (leaf 0x1622bc5388f) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x13e2744d81b) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12781e)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b23544c859)) (.fork (leaf 0xde1ac3384f) (leaf 0x10760740c))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1aa2744a893) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xe214426811) (leaf 0xd55a3246)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1da3a4728c5)) (.fork (leaf 0x102a03) (leaf 0x11f637270))) (.fork (.fork (leaf 0xce12423843) (leaf 0xb5d64234)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x2023e4748b9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xed5d3254)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 10 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 17 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e6354698c3)) (.fork (leaf 0xde19c31827) (leaf 0x12c828))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1de3a4738c7)) (.fork (leaf 0x14624c41803) (leaf 0x125643274))) (.fork (.fork (leaf 0xd216424809) (leaf 0xbcd722e2)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1021c437851) (leaf 0x1338b6))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023c440871)) (.fork (leaf 0x15e2b4558a3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1de3ac678af)) (.fork (leaf 0x16e27c4b893) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x12589a)) (leaf 0x10f1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xea1541a815)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de3ac6586b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xcbd9031e)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d639c728e3)) (.fork (leaf 0xfe1dc39867) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1da3ac668cb)) (.fork (leaf 0x17e2bc5382f) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x10f1f5)) (.fork (leaf 0x1ba2744d895) (leaf 0x14968b514))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1288a0)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(pinD h 12 1 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 7 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ea3746a855)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x11620c05803)) (.fork (leaf 0x1822844e899) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1d239c728a9)) (.fork (leaf 0x13a2444688b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xc4581300)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1da394568a5)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe05b924c)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c23646a8c9)) (.fork (leaf 0xe21bc3584f) (leaf 0x106605262))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe214426849) (leaf 0x123816)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1e63ac718a3)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1388c0))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x11a804)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ba2744681d) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xeb5cf252)) (leaf 0x1de33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 5 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 13 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 16 7 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e635c69853)) (.fork (leaf 0x1ce1bc33827) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x73066)) (.fork (leaf 0x14227c4e891) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1922a444809) (leaf 0x128649276))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc0d7a2f2)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10e615266))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ba3544e895)) (.fork (leaf 0x1d62bc5582b) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1722644b889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xdd5b324a)) (leaf 0x1ce35c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21b43584d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1422741081d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x16228448889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x122814)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1e6394718a3)) (.fork (leaf 0x10c177) (leaf 0x13783e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ea3cc728e3)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1422744681d) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xe7dc8250)) (leaf 0x1a23344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 4 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 12 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 15 7 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1d21a433849) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xba1340e80d)) (.fork (leaf 0x14e29451883) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x15a2744680d) (leaf 0x13065927a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xc7d8830e)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfa1d439835) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1de2c45788f) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b627c4d893) (leaf 0x144858))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe2dbe37a)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1de1bc3584f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xa213c2684b)) (.fork (leaf 0x1d22a453889) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe615429813) (leaf 0x124818)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1da394628a5)) (.fork (leaf 0x1021fc3d85f) (leaf 0x12163b272))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xb7d68236)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023f47a8ed)) (.fork (leaf 0x14227c4d897) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xeedd63aa)) (leaf 0x10e1d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(prev h 17 7 (by decide))⟩,(bitC h 39 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xee1a433827) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x820c416811) (leaf 0x5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x14622c41803) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xd212422809) (leaf 0xbbd702de)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x108a0f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xee1cc33863)) (.fork (leaf 0x1d22e454889) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xd9dac248)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1d61b43582b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xba1540e815)) (.fork (leaf 0x1c62cc51883) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1de3ac7186b)) (.fork (leaf 0x19e27c4788b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xcad8e240)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x2023846e8d9)) (.fork (leaf 0xf21dc39837) (leaf 0x115623444))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1de2bc5582f) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1ea3545a875)) (.fork (leaf 0x13a26c4a88d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xe45c1380)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 11 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 14 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ba3646a855)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12e82c))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822844f891) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1962ac45883) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xc357f2fc)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1e61cc31853) (leaf 0x110619430))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1be36c4f89b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b22844c889) (leaf 0x143856))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xdfdb824c)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23646b859)) (.fork (leaf 0xfa1b42682d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16625c49883) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd259d338)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1e639c718a3)) (.fork (leaf 0xfa1ec3983b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb2d5e2ba)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xea5cd252)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 5 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 16 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x6a054)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15226444809) (leaf 0x13b846))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xbfd782ee)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61d439853) (leaf 0x10de14266))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1d62bc558a3) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13225c4a889) (leaf 0x14167b284))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xdcdb224a)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1d61ec3584b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16224446889) (leaf 0x13666527e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xced96242)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1d639471863)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1d239c728e3)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ba2844e895) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xe75c7250)) (leaf 0x1a23346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 15 6 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21a433829) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x15222414809)) (.fork (leaf 0x1822844e821) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1d239464869)) (.fork (leaf 0x19a2b44888d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc758723e)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1be36c6b85f)) (.fork (leaf 0xf21d439835) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1de2fc588af) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b62744d88b) (leaf 0x146685286))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xe25bd24e)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x10e1d9)) (.fork (leaf 0xfe1bc3584f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xba15426845)) (.fork (leaf 0x1622a453889) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1da3945686d)) (.fork (leaf 0x16a2744c895) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xd5da4346)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d2394628a5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x139842))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb6d66234)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x10ea1b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1478de))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xee5d5254)) (leaf 0x1c234448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 14 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 17 6 (by decide))⟩,(up h 104 [112, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x4f01e)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ee3a473867)) (.fork (leaf 0x18628c41803) (leaf 0x125e44274))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xbdd742e6)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023f44087d)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1de39c678af)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xdbdb024a)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x13e25c0f817)) (.fork (leaf 0x16a2b4528a3) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d638c6586b)) (.fork (leaf 0x12223c46889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x121892)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ce394718c3)) (.fork (leaf 0xee1cc33837) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x15e29c4782f) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1f23dc738d7)) (.fork (leaf 0x13a26c4681d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe65c5250)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21a433849) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x14620c11803)) (.fork (leaf 0x1422744c821) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e23a4728c9)) (.fork (leaf 0x19a2744688b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11f80e)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11161b434))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x17e2dc578a7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13e2744d88b) (leaf 0x145683286))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe0dba24c)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b235464859)) (.fork (leaf 0xe21bc3382f) (leaf 0x106e06262))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1aa2644a893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xc214426811) (leaf 0xd45a1246)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ea3a4728e3)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x107145) (leaf 0xb4d62234)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12a8a4)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 13 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 10 3 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e636c69893)) (.fork (leaf 0x1ce1dc33847) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2102202402803004)) (.fork (leaf 0x1c22844f89d) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13623445883) (leaf 0x12964b276))) (.fork (.fork (leaf 0xda14426845) (leaf 0x11e80c)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1e61dc39853) (leaf 0x134838))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1be35c4f897)) (.fork (leaf 0x17a2c45682d) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1422644a889) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x12681c)) (leaf 0x10d1c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1c23646b859)) (.fork (leaf 0xfa1b43582d) (leaf 0x103e00260))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x7a0d416825)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x340580a012223846010) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe214427849) (leaf 0xd0d9a244)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1d639c718c3)) (.fork (leaf 0x1021e434839) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xb0d5a2b2)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17a2844e81d) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x129822)) (leaf 0x1da3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 13 0 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 0 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1be3646b897)) (.fork (leaf 0x1d61bc3686b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xda1341680d)) (.fork (leaf 0x15629c51883) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1161e9)) (.fork (leaf 0x15e27c4888f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x120810)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ea1d439835) (leaf 0x114621440))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1ba354668c5)) (.fork (leaf 0x1de2c45782f) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xe35bf37c)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1be36c6589b)) (.fork (leaf 0xde19c2782f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xde1ac2784b)) (.fork (leaf 0x1722a452889) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e23bc738af)) (.fork (leaf 0x1aa2744a815) (leaf 0x141852))) (.fork (.fork (leaf 0xb215429815) (leaf 0xd7da8248)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1021fc3b83f) (leaf 0x12263d272))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb8d6a236)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1be27c4d88f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x12b8a6)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 14 5 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b6354698c3)) (.fork (leaf 0xee1a433847) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023f460881)) (.fork (leaf 0x13e25c4781f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x12622c41803) (leaf 0x13a844))) (.fork (.fork (leaf 0xb212422809) (leaf 0xba56d236)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfe1bc2782f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x20238440861)) (.fork (leaf 0x1d22c454889) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1de3ac738af)) (.fork (leaf 0x16e27c4c897) (leaf 0x13de74282))) (.fork (.fork (leaf 0xba15429815) (leaf 0xd95ab248)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1d61b43584b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x7a0d40e815)) (.fork (leaf 0x1662ac51883) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1da3ac5586b)) (.fork (leaf 0x15e27c4788b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xca58d240)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x116a2b)) (.fork (leaf 0xf21dc39867) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1be35c678c7)) (.fork (leaf 0x15e2ac4782f) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1422744d81d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xe45c124e)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 14 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ba3646a895)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x640a813024043084)) (.fork (leaf 0x1c22844f899) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x15626c45883) (leaf 0x13c848))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xc357f23c)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1e61ec39853) (leaf 0x110619268))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1722844c889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xdf5b736c)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f23646b899)) (.fork (leaf 0xe21b42682d) (leaf 0x105603262))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xee19c1b827)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e23b4758cd)) (.fork (leaf 0x13625c49883) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xd1d9c336)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e639c718c3)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb255d2b8)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ba2f44e895) (leaf 0x14685c))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xe9dcc252)) (leaf 0x1da3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 5 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 9 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 16 4 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b635c69853)) (.fork (leaf 0xee1bc33827) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x5d03a)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ce31c53867)) (.fork (leaf 0x19224444809) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xd613425843) (leaf 0xbf57723a)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1e61d439863) (leaf 0x10d613424))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1d62b45588b) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xdc5b1360)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x14224446889) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xce595242)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1d6394718a3)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11862926c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1422744a88d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x10915d) (leaf 0xe6dc638a)) (leaf 0x1a2334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 4 (by decide)),(prev h 15 5 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21a433849) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1322240c809)) (.fork (leaf 0x14227448821) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1f23a472869)) (.fork (leaf 0x19a2744888d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xc6d8623e)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be36c6b89f)) (.fork (leaf 0xf21d439855) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1de2c4578a7) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1b62744d893) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x12789e)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0xde1ac3382f) (leaf 0x1328b4))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x20230440841)) (.fork (leaf 0x15229c52889) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1da394668ad)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xd5da4246)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1021f43d83d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb6565234)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14785e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xeddd4254)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 10 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 17 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e635469893)) (.fork (leaf 0x1ce1bc33863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x87)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1de3a473867)) (.fork (leaf 0x18624c41803) (leaf 0x125643484))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xbd5732e4)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021c436831) (leaf 0x10c611266))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2023e440879)) (.fork (leaf 0x15e2b45588b) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xdb5af24a)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1d61bc3584b) (leaf 0x130830))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1d638c658ab)) (.fork (leaf 0x15e27c4780f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x121812)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e639c728e3)) (.fork (leaf 0xfe1dc39837) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1be36c678cb)) (.fork (leaf 0x1de2bc5388f) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x13a26c4a81d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xe5dc4250)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x12620c09803)) (.fork (leaf 0x1c22844e899) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1d239c72869)) (.fork (leaf 0x15a2744688b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xc4d82302)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c237c6d89f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11161b268))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x13e2744d893) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe05b9370)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c23646a899)) (.fork (leaf 0xe21bc3384f) (leaf 0x106605408))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1622b41882d)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13a2644a893) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x123896)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1e63ac71863)) (.fork (leaf 0xfe1ec3983b) (leaf 0x11de34270))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xb4561234)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x12a824)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 5 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e636c698c3)) (.fork (leaf 0xee19c23827) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x79072)) (.fork (leaf 0x1822844f89d) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x11e23445883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xc157b2f4)) (leaf 0x1722dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1e61dc39863) (leaf 0x10e615428))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x17a2b45582d) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1b22644b889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xdd5b3364)) (leaf 0x38c398670c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1c23646b899)) (.fork (leaf 0xfa1b43584d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x14227c1081f)) (.fork (leaf 0x1ca2b452825) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1a228448889) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x122894)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1021e43b839) (leaf 0x1378be))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1de3ac738e3)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x10aa13) (leaf 0xe7dc838e)) (leaf 0x1ba3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(prev h 4 7 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 12 7 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 15 7 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1d21a433829) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x13a2340e80d)) (.fork (leaf 0x16629451883) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1101e9)) (.fork (leaf 0x15e2444788b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xc8589310)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1be36c4f85f)) (.fork (leaf 0xea1cc2a835) (leaf 0x11462126a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1622bc4782f) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1448d8))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xe35bf24e)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ba36c6589b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xda1ac2684b)) (.fork (leaf 0x1622a452889) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e23bc758af)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb215429845) (leaf 0x124898)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021fc3d83f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb8569236)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023f47a8bd)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0x12b826)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 14 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b635469893)) (.fork (leaf 0xee1bc33863) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x85)) (.fork (leaf 0x1be27c4781f) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x18622c41803) (leaf 0x124e42274))) (.fork (.fork (leaf 0xb214424809) (leaf 0xbc5712e0)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1021c43786d) (leaf 0x133836))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xf61cc35863)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13e675282))) (.fork (.fork (leaf 0xea15429845) (leaf 0x12581a)) (leaf 0x388350660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1d61bc35863) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x13a2540e815)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de3ac658ab)) (.fork (leaf 0x19e2bc4788b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xcb58f240)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf21dc33837) (leaf 0x13683c))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1de2fc578a7) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x3e83f07c0f51e43505a074)) (.fork (leaf 0x17a2744d895) (leaf 0x14968b288))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x128820)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(low h 122 [121, 124, 126, 106, 90, 58] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ba35462855)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1c22844f891) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1d239c728c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12be50278))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xc3d802fe)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3746689d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b22e44c889) (leaf 0x144681286))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xdfdb836e)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b235c4c859)) (.fork (leaf 0x1da1b42682d) (leaf 0x105e04406))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16626c49883) (leaf 0x140850))) (.fork (.fork (leaf 0xc214426849) (leaf 0xd2d9e33a)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfa1ec3583b) (leaf 0x138840))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xb355f2bc)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x17a2744681d) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xeadce252)) (leaf 0x19e32c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 5 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 13 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 9 7 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 16 6 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e635c69893)) (.fork (leaf 0x1ce1bc33847) (leaf 0x12d82a))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x72064)) (.fork (leaf 0x14227c4e899) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19226444809) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc05792f0)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf61dc39853) (leaf 0x10de14426))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1de33c5788f)) (.fork (leaf 0x1d62bc5588b) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1422644b889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xb215422815) (leaf 0xdcdb2362)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1a224446889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xcf597242)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e6394718c3)) (.fork (leaf 0x106a0b) (leaf 0x118e2a452))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1da3ac728e3)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xe75c738c)) (leaf 0x19a32c4684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 4 5 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 15 6 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d21e434867) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x19222424809)) (.fork (leaf 0x1c22844e821) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1d239454869)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xc758730c)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be36c6789f)) (.fork (leaf 0xfa1d439855) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17e2c45782f) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1b62744d81b) (leaf 0x146685508))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xe2dbe24e)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1101d9)) (.fork (leaf 0xde1ac2782f) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xde19c27847)) (.fork (leaf 0x1722a453889) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1aa2744c895) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd65a5348)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x11b806)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x110a1f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xee5d53a8)) (leaf 0x3a0380688ce19832048050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 17 6 (by decide))⟩,(low h 104 [103, 102, 100, 112, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xce18c23827) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x5602c)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1d239c638a7)) (.fork (leaf 0x13224444809) (leaf 0x126645274))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x11d80a)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf61d439853) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x2023fc4087f)) (.fork (leaf 0x15e2b45582b) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x142854))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xdbdb035e)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf61ac3184b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1d638c5586b)) (.fork (leaf 0x14224447889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xcd593242)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1ee1dc39837) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1de2fc5782f) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x14585a))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xe65c5388)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 15 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe21a433829) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x18620c21803)) (.fork (leaf 0x1822844e891) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e23a472869)) (.fork (leaf 0x19a2b44688b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x11f88e)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1de39c578a7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x145683504))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe0dba372)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f23646a899)) (.fork (leaf 0xe21bc2782f) (leaf 0x107607262))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1722d41c835)) (.fork (leaf 0x16e2bc53827) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16a2744a893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xd4da2246)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xf61cc3583b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb5563234)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xecdd2254)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 13 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 10 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 17 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x610a212422843084)) (.fork (leaf 0x14227c4e821) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13623c45883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x11e88c)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf61cc31853) (leaf 0x1348b8))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17a2b44682d) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1722644a889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xdedb624c)) (leaf 0x1101c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1f23646b8c9)) (.fork (leaf 0xda1ac2682d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x15a29416825)) (.fork (leaf 0x16e2a4538a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x13625449883) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd159b244)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1d639c718a3)) (.fork (leaf 0x1021e42c839) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb155b2b4)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x1298a2)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 13 3 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 0 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ee3646b897)) (.fork (leaf 0x1d61b435863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16629c51883) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1da3ac658ab)) (.fork (leaf 0x19e27c4888f) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x120890)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf21d42a835) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1da394668c5)) (.fork (leaf 0x17e2bc5582f) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1422744d895) (leaf 0x148689288))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xe3dc024e)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1b634c6589b)) (.fork (leaf 0x1de1bc3384f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d22a452889) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16e2644b893) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xd85a9248)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1021fc2f83f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb956b236)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2023fc7b8df)) (.fork (leaf 0x13e26c4781f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xf05d9256)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 14 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 18 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a344af43df902a079a1eec5af116e22121ebc799143105660ac81ea87a7272c4e98a2684ef09dc50943d1903a1c3c2d98568878b203c457888a8767206c0f343af869e29dc1a5409b8136164c50843a194260ac4140439f8502284a1cec4ab14350c56188830d03c90c4e18a83128737210c0d08848873328444ec8722872b05ac20f43939422057c120438f94260a3413e438d8cd21b4a1c5c79510850e164258ac510910e0e47188e503cd0dfe4ea8a1a86e722a44588a2686df133c4f48a1086270c4c0f243639422133404c823886c31b7455786d6868b047c09081e8868728441208a6304790d061bc837703c90cfe1a9835903d10cf67618ed285770aec680433b857633fa19bc2bb19f90c9e15d8cfa864b0aec67c423184623052191c23118250c861188c10863f08c4607431d84623032121c243180d0c6e1218c048613090c601430784863002182c24317fd095612a8be8860709545f3430184aa2f9217fc25517c50bf612a8be085f7002c5ec42f1852e2e0a175c29717010b8614b8b7e85bb0a5c5be42db84d22d8213dc27b16a10b6613d8b4e850b0a145a142b3850a2d02128cb330566094459242d785662c8216aca0b0f350b4e50282ea813f282404f42d191062b2c44342cd901e22bc44042cb8cc61b6a164c6250c4e289a163c05500a21d7430442c58efe249c3da42c3822a2832160cd150f32345a15dccf5000233da152ca11056a19b43924289810601e2137c8e711d2079a135cb5916b602460488a1484ab2f740f88bde84872fec5fe816d8cde19c4508816d143108ce5f58a5f17d9064e60b8c19032508c6604820f181503360668a1281eb2f245e38a591739039e5d880e71765002e0058bc317622ecc116800b051e0a5c5e180f516e62e0c5ca800b052e09a45e180f5178a2ea45d58b9d17222e0415d8b70845b2e1c52b8b8881eb2ecc5d88b69149a2daa005c2c101ea0a5c5c2828f16ee0a245b3827b16ae08cc118824304aa09ac116800b1da23b3c573400b80162bd2116c22d160509ae1358b0c84ab095458d424384862caa118c231167508ce1378b4881eb0a5c147826904f60a145cc8b9b170e2e245c18b7316ea2da45b58b6316a22d0c07a825104662c8c5928b1f162604e458840f596662cb459780f505490b0614b828f04d22eb45d78b9d05722e545c18b7505772d845ac8a4716b50ae65ce8b8714a62e22159c2b3161e07b458842b384662c4a152c5fb14190a5e5bc81ff16f50a3e134828916c909a6147829704d209441198b35166e2cbc5918b25163e2c4c0998b10852f0a145a2428f84f62d4a144c289050a09bc5a3428984f62d52142cb3d00062cfa13dcb4b03de2d32137c23104d22ce2118c24304622ca2121c25504862c6212ac26b04aa2c2a135c26b04de3b3c7668ae484df002c579426b845a2c02134c23104a22c9a118c24304622c5a121c25504862c2212ac25504d23b347658ae284d3002c5784255845a2bfa128c23104662c52118c24304622c1a121c24304a23b2c7648ae084a3002c5774243845a2bf2119c231160a08cc1218ec71d8a2b72121c00b15d508ce1168af8846308c41198ec91d8e2b7a119c00b15d908c657d822d94122bda005ca0515d100260048a8f0015085e0048a8d001508560048a8b0015084e0048a89001508460048a830015001e0048a73001500160028a37000d083e0028a35000d07fe0028a33000d000e0028a31000d00060008a2f000507c60008a2d000507be0008a2b000507b60008a29000507ae5058a07144507a65048a051441079e5038a0b143d07965028a091439078e4f7800a83c327b400541df918a002a0e3c7b3000d07163d8800683571ebc00341a98f5a001a0d3c7a9000d06863d38006833f1e9400341998ee2000a0cac685000d05fe340800682fb19fc003417b8cf2001a0bcc677000d05de33a800682eb191400141738c86000a0b8c63d000505be31d800282b7169c00341598b4a001a0abc5a3000d05562cc800682a7165c003414b8ace000a0a2c5650005050e2a780068283148c001413f8a42000a09cc51d000504ce28d8002825f001c28b8004825b001c28a80048253001c2898004823b001c2888004821f000c28680008217000c2858000820b000c284800081ff000c283800081fb000c282800081f7000c281800081e713fc00440ef89f60022076c4df001103ae26e800881cb122c00440df87c6002206ec3070009036e182800481b30c0c00240d786020012069c2ff0009031e17e8004816f0bec00240b585aa0002059c2d3000102c61668008815f0b2c00440ad858e0022055c2c5001102a60bf8004814f05f400240a582f6001204ac1790009023e0bb800480ef05d4002407582e20012039c143000101be0a0800080db04fc000406b816e0012034c0b30009019e058800480cb02bc0024063815a0012030c0a90009017e053800480bb0294002405b80ee0002024c0730001011e0378004808b01b4002404180d60012016c067000900ae0308004805300ac000402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x256a26fc1ef0176026403c44dd848e053c26f84dc89fb07b427e448d83de01e2004c009140111ae0f7840a87a307bc1e8440f881e2832152c2ab05490af615782bc885b284c1468280858b0014162435d9792187c5e3421388d6084c216835d091909f6509844714ce09f20ecc1d714ba0762255c4ab143502e60ff80b8895f12bc50d44a7894e286a20fc41f143116763938a108b371ca450845998e4a28422cbc0070edd0e961d28a148b2b00043b94593842626522c8c9171431160648f8a188aff246450c457d922a286227ac91d1431085e10b84f4813b026c504809c813f026c04f42df80020b7a0a3c1f1028d0e8e1d18a14874f0e9c50a43a9875228521d6c3ad14290f9610883e487570eac50a457b841e1a1a2bcc1ef00f115de0f6802e86170014185442188422862214c4291431109e2138a18884b109450c4181841e0602038c00300e115d60f88646847708ec508423d847a2842167c007059d08fe11f8a108ae7240450b45719206285a2b6c905142d15ae10b89fc8ad3268c50d4567801228022b2c99d1435158e4d28a1a8ac3268450d455f933e286a089c113141904460888a0c895312a450d455d84fa284a13fc27f1425156e1408a128ab3183c506455783de15a22a0c61314190c063048a0c85c3184450642858c1a2832060c30101822f4407a8bc717922f4c30f8a0d17662edc5d08285170e03345c4422d970e16f45c440c18a820b845d98bb1045a0b845d8854101820a145d18b8b05ba141c13582d90566147c16b8b1d14762c7a116cb9d174208b414240c1970e03045c4455585560a0a2a9cdb908d236ea2a8c317063207922a7c881158e221a1b0cc4b0dd2313208bc11714190b2e37082ca82ef0d840bb86e503d5011602281e88a9b260c4ad8ac912a5147e28f8b3085c30b845dd44bd897a3a5a2a2c4bd1d2915061708bbc84d709ac5ae45078a0e2db229dc03d008e0cb229cce711ce614e423f8a188a7339c44c28e728a6b359c1ad8d688a67327439b8c9e8a63327439d8c9e8a5f0264294c8b3141911e644e847911061efc0f345278656035c19645258dea082c0f58523800a07a2290ccdb055e3362211ccab195a327464f8c9114e232221b2c72314210bee0b5842685d7284c0c8828b04fd0ad6508858f07310abe50982af056a28443b18a0c85b7284c14984468573284c1498278852f163c304428f8322111a134c3b9142909562a4854b0699090e2118a18846707b429342318d2e1a540f340e79ace0d946b4400b84661484118824304f62fe412a82eb05b6002c134828f052e2f645e38bdb170e0ae40738b89179216fc5ad40e796c22dd40738b89170e2f245e38b6916d6038c2fc8a0c81cf2e0c5b88b81172e2ea40738bbe85b70b6c5c882fb01ea2e92175c2fb01ea0bac5d48bc100162f6a290c193184508ce61b8c350a4208cc613452184f62fd418d83230607064c610427b860614841708bc104f60bac5d5452197ae0b845dd8bb117662f545e48a5b178d0b8613d8ba7174a0ae4142c251171909ee12882db1725094617085210a4609ec142851f04a1148e1358b5e8a43141c5b7451f8a3e2834597854b1659147e5968059165d1476673800719d1146e69180051a49146669887d11a65145e6fa88b51be5145673384671cd112f650b8e93097a3a42289ceb3042e3ad2178cebb00123af2175c2db172e0bc4283828f16e50b6e175851304d60b6a289c50716e1064e0c98a128583345c68a82c105f22862288c249043a143e0458a14847308e4508450d8766079c3e188808a1732741328c9e8a13286c1fb83b31339141e5b4809b16d514165e38bc90c6618b40f54291998e0a4466445039436268c4d2881b07ed140633186d889ff25ac4ac44fd8b5a14ac293438d871a079a218ce47086239221bac20d144905de36981770dad0dae1ba836b03d1133e5088163099d09061208a1089f7255455a895c89f312f450b44ad895a286a27bc33f03d201341d744f39436275446d899c89e3234446981e6897b26cc25e8a1a82a72834306815309c318640f544df9492087a26ec247029e088226dc34503d200ec07044d9897e092c10e44d7818603140f240eb800a03b4075830a82a7283430681530c11135619f832c89a323f450b44cf848e08fa263c239047a01d425ac24903d112764b58a168937391c4958e48892b254c46a8a16891725a43dd89548913284c1588487830a0a02241c6350c6e289a1d9c81d076512063dc81e688f3206c3dc888288e716bc446446d8e7a1ce4513446990ce21840f5446191be23740f3445998a2319222acc9d049a327a227c84d153a211a08cc1191419112e1ea8a24888f09e4509443f9cf6084c73e43dd913a0f7208dca0d0556046a219c11b14190e1645983848137026c2c88a0c885f362c6d0442b9c02084470144179d3a105a08aca0d0562045220eca81095d0f763db83dc883711dc1a5441989de284a203c4071d4d105e2038ea4882b246c50c44138826183a207c5c90baa103c209ca950c21103e2e485d50c1d102e2d5856888131b8c3738a26880f3a8410a8ea2880719b448a43f987f228321ffc89d0b5e22ec1ff4401870626721ffc7bd11090f7e40b83de87fb2844407839913b20e6c394817903d50fe63048aa10c150fde387870d03cd0f8e3db83c487c3)) (q (ReplayFast.packedGroup 6 0x1562235c58908d51b5e3cb89208dab0bd416f43cb87962852352c0370aed0fe6506858f07f1188e0d3857c8c43188c3108a2686bf0d7c0f442b394260aa43524251993a1cfc64f40f584a203d415946d3811207d2366cd710d97351c6ad46c99c8e24dc72446c7989607f4626415b82b62842121ca19048629dc21346c59c4e38ea360c74103d51af662586f518991aee64886b798e631ea35acc9d0e82327a0bcc59b02f20d92359cc4b0dde3132356c9d509a628620adc5871092056c2cd413d826e04f40f446ab8aea079a354cdb11b8d01ee03d85788d4f340c1748d048d4b067413b42f785ee0b7a351c2ab04ed1a867158e3f1ca109a613481e88d3b1a74509469f930e159a34ec29309111a6e39a81ea8d270aac50646918d121a2c0f3468f98f63242343c1c710950566506858f10920e6c0ac85588d0b283445e8a0d0b1e1524180417d89a205f42b64683942609dc532855c8d03150454e82848cff283430b85850ab119f650d867b897612a233cc58b0aad19de34c82da8ceb2844336858f13c60d92174c2e9142919ce22f803f065519c629381f503ad14b629682328cdf0aa4141465f82ae07921f8c8eb14360fc44708a188ae305340b3814682af05340c1814682ab05540ab8558835315c40d484d08cbb1de42ca465b924e24a40f5465385ca0b7a325ca1b097612b2324ca15097602141d2464787de0fb40f241f583ea07e40f446458516284a321c29b029a0752320c8d711b2079a31fc7cf110118f61e58a148a0f392c283463b9c4638f231cce231c6d0c9e70a8de9064d17c66df8dd28bc70c946d745e19b2a36ba2eecd951b51176e6b68d8285830b046ab45d99a86355a28ecd431ab9146628e85188ba7328c65b45cf994632f22e6c5131919172e63b8c8c8b9331dc649431d863a31920c9c1931885171e6158c428b8b064c61e45c1985630f22dfc5170bc638e228bc5170b7e178470b45178a2e38922dfc5bf064e17746f545bf8a42176c6ea45218a4217646e04521864a174c6d54325864a173c6cb4325860e17346c2430785b2172c6b742d9858214846ac42c185820b6418383251a150b061608d4485b316ac16c85c9199d16ae29285c71971149628a85c51949145628985c1191d144e28985bf18f1144e18e85ab18cd0c76182831d18a50c160c98305187d0a260f7801306820a220c9c2fd032630b2017c00f001a07b40288315005d01e60f780c3010601e225ec6ef04061492205c8170ade07bc385858b081512164fa887487b727d43fc40a387b6028a176c48505d9094612885f0856709445db82b30a2a2f3a17ec25105fa144c5dc443f887e12f22f4c5e9097917b621f85ec8c6f17a42f646359c8a395a318ce431cad18be7228e548c57390c72a46299c3a38c2313ce1d1c5d18966ef833a8c2736dc6e646119b6a3732307cdb71b9518366da8dca8c17362c6d146099b1a368a303cd631af118166b28d788c0735946bd46018642353a28dc51b1aa10aee66182ba8bff331415d45fd993632ba2fdcc99195d17e664d8cb08beb31bc641400b8016317a2f9c00b18b917c65db82fc84a317c41288b8e8be32e2c5d142f19d560bc2191cea905e10c6e7558eae86073aa475740c18182311a16bc0c11889002e060800b189109ee16b8c2e818317c418183230636030413d8bf68be30b5c61945ef85ae30c2178cead05e1101e74f8406897b3a3c25e45ed9d1a12f22a2ce8b0a8917ae7448544887f399421f45e99cc610fa28fce610a3d179e72f851e8a0f397428345e59cb6141a2f1ce210a2f1784709433b9be20cea19bcdef066d10ae6f6842b0a2e37ea215c42b1c1117862ee85e11bce145c6fb45e1885638122eecdd10bb736f42eccda70ba7364c2e7cd810b9b35ac2e5cd550a430b046a043219a220c8228dcd1306410c7e687831e8613343418445199a120c1a160c3250a32146c68382c11a31146e28d8d268a33146469a42bb99aa0aea17fccd305fd0b7666882dc8a3b333416c43258b920c9428e8ccb0a42337228ec51d19d5172665a85c79942171664585c198ea16fe63185ab989e0c7661d8305832630a217ecbcd0565064e28a8193063a0c145f78bcb05f9064e0c98c1a8a2b2ed4289cb8b173d09ae58f826a867b2c7413542f1867a0bc42898eb885e30bc4760433d867a14542898eb68a2b0bc475f443f887e39e428a8e6e887f10fc741451f8a3e39dc28a8e6c8a3f10fc74045078a0e39d428a8e6a8a0f10fc73f433b8676145c6ff433b8856383219bc3370a2e37f219bc42b1c150c9e19385171bf10c9e2158e0686430c8419382c11a410c9e28d8d2e8643146469e431f863e0c841608d1e8643146c696431f8a3234ea184c309063e0b0468e431f8a3634aa184c5191a710c1e18383090582346a184c51b1a510c1e28c8d3685770aec183852119c90c1e28e8cf285ff0cec17f852119c50bfe28e8cf085bb0cdc16e852119c10b7628e8cee85b30c9c16c852119bd0b6628e8cec85af0b5c19080c117e60c2216bc193183d0ace159831f060e0bfc5f842b383263072135c2dd0a0e09ac16c82b305ae147a2d4c8d90ca21c242ba45a7942a378c1e58de487b323041ec8a0c835f06bc0d880a509a9131e2638a108b4b07bc04c80788b47284c0c882da8a031b8428045a183de020403c459f88fe) (q (ReplayFast.packedGroup 6 0x6e408d855b00aa0abc45983010a1e107a138c7bf142a05340dc86a482370d0450a4115891e01745098a0d022a046c6434115892e123c02e8a13141a1f6c6dc84ef0f7a32cc3e88e5917121efc39b88131afe3a646308dcf09463a1c08a8a3f086609c450a814d0d4904565d98a0d022a046461c80510c11046e3a18a3f02351a9635283408c1314d46a98d3f052231cc07a877118da31fc64a8cab197e0bfc18f8d4b1abe35d46c485ef18820d8462a8c6918f632446538cbb05ba0c246a38d5b1ae2361c6cf85f50bfa0aec30086070c12387c30786250c4e05341a08da51b1e1bb208bca0d022e28fc219405d80ba018410e47e99b861f9e3b38dd708551f8e130825914491f7e4978e488403312c1008c4c822b283402b81148fb7019c035821c80c7018c034821c8fb3008400c8a110556131a392c021003212d405c80970a511bb670f8d530e0214d46ad8d891ae236746c38db11b32371c6d68ddb1b860cdc6eb8763085638ac3b3863485230a44509441f8136163c20f43bf9b720efc6dd412b97922f1c095872b141918d650b8e1f1c4e390431a8637080e1bb420b85eb0e4a179a3ebc813116622023eac7c7116e22023e9c7c70f551f2e6b38a7f1ad117c62f883268f8b204c44047bf891e1efc032821f0516284a3dfc48f04320a2c50944818f7e12023dbc05702251d060ee8a3d03b5167650885870e82166e2cd8aad0b391ed634a898311be256a3d9c7a903ce1f344404743941a0aac08b456f8b6615bc38287428f63062c0c781e48f5f260c11889528f5b19644b584d081bb03740f447778432019410f46a19422321c2998c91194d16de3008cbf0c0e0bfc217831f0c1a352c3128d5f0c4e35d43158d890c6e36742038db10dda371c20b8ddb0bd60cdc2f387630d410f162db8776859b0b3455183c48f57222c551888080131d9400444b5848e12d220fc0b904922842069c41f01a6109a0bcca11028605e40ac43999422163438783988f53203440881e68e8720442c685568a63327464f85310e86289a3d3c3770f4b0b9418686d4884732b42118c87192109de13f8a5104ed1e8e32d84f48f43203c3cfc8b30a9d104e2098a0c866b0b9419a468b83ca135c2bb45478a8e08ce345852b04651e6e12886b503d510de21b8a2489fb1a2c27e43d78526075a17cc2f907ad08261978a7506590816102820914491e6605d80bd03c914ee293853b03d11e4e31e88868f231d8c715478d94ea0ea23c5c439125628623c4c9d9134d08461088a268837015c20d457f94321604557857e8f0f117c0ea47858dca000c0f441d5807e075226ac30f09a91e0e3ca85948f03235c32e477f942208fc525823a8efb015c506477b829a0a6c10c4777913a220a3bac3c90ce519763dc865c8ee7232c4ea89a685870ea41d6808505ca0792088c2c300be0442105c03f08c60caa101cc4b189a080c10581e88ee317bc0608c5b18b21b9c2e344e18c2e13823b7c1d500ee075a3b6ca0d050a2a6c170476b913a221237cc219011e0872375c2e70665100650d89d70801192e50d86eb07ea192a375ca1b097612ba325c3410c9517a625d83a48b7f0cf437545398a7217a22d3c5a70df209ac353833d0b7d18962d38624864f1be42d383268a0f14e428345e58a72179228bc33d0df2169c13586a70a2e38f2215c5a7085517be19e85ee8a331a9c28c43098d4e0c22292c33d04d6149465e431f8d4e0c7a300c6a70c010b5e19e82d684f70cf413d419384d60cf40c940c1867a0302192c26b0d4e0cf41928da885b30cf4353826b05b10b06135833d0d4e0b022e6c33d04d6173228ac33d04d61452183c26b067a1a9c1838d828b8b09ac19e85c48b570cf413585aa8ed309ac19e8525196d0c7619e826b06390c1619e826b06090bf619e826b05f903d619e826b01e9144e19e826b0a26324a2fac00b0be9178e19e86a704d6178a31bc5390c6d10fe29c843e8bdb14e42f6451f8a72147a2f3c5390bcd18a637c86288c4f1be431343378b4e0cda19dc5a71bc20cea3b3c6f91c311d8e37c8e1a8eab05a40a3474f94260aac216402d83aa00b40ed419b832e066c0f2474b82d608fa2d6c5ad0d2e08ca296c5ad0d2e14b23a3c1a3034a079239dc45519551ce64b08967144d054e50681290a7a054a1f2c71907ca289239bcc9d04c6327a396c35900760cc22cfc59f12b6260c50c427d94260a3413e472b9792187c5e3472994260674393c2a904fd1c967288e53093638d471d47239c8e1b94724472194260aac05f855c8e3f233c2b1471d94260a4c0c8839e8e330d541ab8a248e2b0cfc17983508e27021c12482208e231c1c50882a9073d1c0629a8d748dff14d46b846fd880e17ac20b86ec86cb166455b83648df724ac21d8a188be725a44ae400b867a17cc0058c390d8d002e16b800a8df3383c1f88e10867b2fac0a88bec84d70cf4021826a8ddb3ac417846eb84f603022dcc5b90b12155a36dc0bf031e1b6a374c19108af11c422b46e786c2309a018c04b006215da372c937126a07aa34eca13017e1a72371c1e704621b7e2dd85430465188e31184f48dbb16e42dd81e6835706ac0cf88448db7014409c4687919e269a09cc0330aed04ce09c81330601050e2ac8143060118760d386868c37186c30e8a268db328340f5853f02a5160e50686170b06) (ReplayFast.packedGroup 6 0x8b40668a0c907b31f4648868490771b546af4259867e096438c42fd85fa03d43958bb28cdf06743374415882a2b1427a467594221d7433a483994260a2c1478a1286d7359c1b58d68906f0b746538cba906b128c223428194260a2c140483390661592378c6f10b2d0eb6336892080cf0e9403383ac85bb0a7c16e4519853e146217fc29f05fd17fe14f85fe85770a7c15d42d9853e0b62160c29f05810c1e14f830690672ae42b1483189f2158a417c3c914291b4e1d683a905ce1b4a25bc4b3096e1fe2416ca13051a17f210bc4b7042d0ace50984ef056516de14f8c810bf2325415d86b70b6d1e2640787888e03358438043bf91a60efa35bccab084614cc35b478b89f226c410c47858f161bec0f442b394261ca452882b28d0b115465345918df61e122bec6850eba28321afca190afa2b542c840e79ace35a4073835e8f0b1e2c3c2482b810e038203aca11055608f403a8238905302fc50646ab8b160c02344c65b0f1e1602327c0fd020a1a2432786670d55209e14587768fb301a411e424b812e1f62122c24b048a2892412c097022d200e3e7880290471a6450985fd05152086508824702c61dfa40fc4710b3d206e1a88a3f06992056384870b03cd202e1bb8a1490131b842bd480788fa015c1a34805855e0e3a349c6930d050e561ca8a18900716ec3d6439588fa0e5238fca1b1032159214fccc9053e331a060c71f0182200462040c181823162400cc4b189a29b461c46ab8c821aaa0b9c4f90751052e0a5817303cd1ffe1f587548ffb163c0a14395943213341ca47fb8f7a23244c1896912bd19ee50d83410cf51fe60fd81f714491fd60f484b501161fce03187db00ba02e23f8c95d1566254a3f7cc270b8e315462b86c71872170213cc27914251fae4ef85668d471a8c50947e394260a3426b84468a97087c3bb80a5067d01662a5805914191f0650c866d130615f23dfc08d04310fe650688bd07f11ede10f8a4904411eb640788b3110117de29585f68f4f327412f8c9e8f0328541d58a4907591dc626082168ecf1f343e783f68ec7260c1f045fd9426111c52a827e8bf317f42fc8c9d193e32546448a71190d1d0e50b89b109a11c963e7895483c313440f085728c53286c2af8abb0ac5189e5068bb1045a03d2312c6250c510cee19d862886130cec31342dd85ba0c2216bc2d718b11c7e0608c5a8c531d8c31443218ec638b218fc31f0d4e0c846a846ed863e353236ac31f1a950cde6ee833688ff11fc4c18a188b6303342d88a0c89a727a42698a108b7b03342de8a0c885713c421543e5802a0f92352c0ff01f61f3c3d74009930e00222b8c2b11425143e38f8a1a82a704740a94183830615c217dca19099a0bea144c00d05110c5e18b850e858f1f04163460987da1e9a27ec54309f910de40d87808863391c7248431086d09de13b8a1285a70ba416945c78bde171a2dfc2af0ab50f462c683d086cb0d9450845ad8f9e1f340f3457793aa158a296ca0d05621eda28dc3e907d60792288ca1b09de12a2287c3e90da913a66ed833689c7134c2b1448f80a615da219c465042d10ae0f382310cce1c0c1df441f94361f3c137856487cb191c36a43bf8ca215d2163c5430a590a462a185ac84cf0a3410e41878e0e1e22089c7ad142d044606480cb03c902f627884fa80ab189431340519426204c1338055110e0f6424788b3141a01440884055830e30e40958055184e1efc0a681131026099c44187d1017a1cdc6308c730bea0b1c6368c7f0bfa221c6a98e1f091e29743ed8063171206e41488d7f092e3a646e784a31d0e0d046d28d8f11662ecc07a85c118ae31a463d8c97084617fc1df8ca719820bfc18f851b07ca13bc50943e59cb21ef469f85351a96181c6af842f1aea18346c486251b3a189c6d88dc71bb60cdc3b18e2b0c6a1d9c2158dd71b8636b46cc8d871ae2356c6a3830905ba32cc65d43bf825631cc64885c9190e0c7439280871739061e4098267110e061c13383bf102622cc44343bf80ae204c2478267110e0f640888a12830f22cc50640bd84f62e2462085c7187203d417e8bb1173a046c02880bd030e04e2163cc270b7e09ec62c8c5b0d8e30e46204271860a0c7422c86c71871099e6308c730bea1cdc24787bf00aa29742888c870bf6143c10e825904c2284431e81131aa6387c3ed8063184e16fc13d814d171206e40958291102635fc24b8e991b9e128c743889d1a7e28546c8853506f20ddc1a08da5062a00dc13384e909c60462133ce591426139427587b10e320cb40df846318960f945128c5907b20f546368a0d176231fc2c780f5192a0b1c2e38cab0d1632cc62a85ff197e2e74634860105fe0c1463d8607063e1164648842f1a96172c653860d1abe173c2e9862505ba146431383091a921bb208cc45f0e320822089c8af0f8e1f1202ac81300aa1f1c457888080ab284c409848f00aa22041ec81130f7e046440980551166220208cca0d00a205341a08a14822722cc088c11304da099c088411380c601740898273023106e61df8a1480ab284c247805500c60a2a02ac48f14261ef43e884eb09ca1efc02a826d0372204c0e681cb1166221c31e850f065a08741ab83550fc506e650987bf141a032c50a8115829a0d0202aca1305161f441388115091e1f6c3df8055021a156c0dc4055829a)))) (q (q (ReplayFast.packedGroup 6 0x20fc42c876884b309141b6836684af096412b871884b7327464f850b04b52296613883f0ed21ad4431c8a5189521860c588aa90bf1ec42ad45919c8e1644724485793b21a1a356cc4b0d5a3132428cd99114d18d619086348da71d9c3c4464f942a0f24369446b821603ec23545ff821e1c34327431f8bfe0c7a15dc2bb063d18062ff8600880f0aec300431b880e0c6a181c4070605182e42f860a907b217c6cf477d90be367216bc2d710c50306060886285ff330417f476598ae2182138c00b04e11b8e2d686e28e0716f442846f1915e0f64459877d06950f9600883e4877f1c0c1df469f8eca1a7a20ac41514310b5617c82d48b9b1bc442b414b907a215a0a0c141029500be0c7802e8a33173428c42ef8102137a16fc2ef05bd169604285a480fb024c03e47698ed21462453cdc71b5a229a487c23900c208fa485cca70b9d1bc6378883c86cf0d9c25a45b79b4a36b2292ca0d025216da16ec52505b924264598886920f28342c78a1913c6160c2ac81430cb610542c086650f1e1382482c4dd09761fd2481c5b30b6a079a09fc13f03cd1f4e45787d29203284c145827e91ff19a42d448fd88b21722355c6ab04610ae63d882b88ba7284c15586828b9b173422a85d288e71ef4459847291f322cc36e888691bb0cfc19847c19432278c3ca88dd0f8121fe2c5841290cf28444f1858f0eba19b41b247ef8fde21823abcd7310cd1bc647c8ca68d9b1b3443f45458e921d5c378442b979204c45e34417887e179420385450636105c17840cb8f9e1f34215402f819600ba47dc1f900e123e62998c8891eb25a4464895a916b22d428c48f382a21342476c7b1088d23ae5ce8c27141a2ec439580cc91cf054c0f546858d0a2842472c7c711790a660fb829891c70c8471f48b5912a174a141cb9d184e22d422c80050505238669f8d530a6a21ba29fc53f0ed9237e37985968c4f189c116869d1739236650984d705b5235e6ad88a291ab0aac14048c790ae115465348c589220862019c03303c9230e10781e8854f0a9c1cf4785997e0bfa06ece470f0a3922023c04701b9230662a8860917b255c56b8952917713c4118895a916b2e746138459019a1acc28246eb86a61baa456c2ab073d22ae0a68754914f13a46e187910fce18d2452c4bd1899228e6b8886687af00fc1eb48a18c3e15621b3c3670489226e38285b88e9f284c05f874e86170d4c185473392c2186a32bc6651252195c399857a8437086c52e821c913305343a0489788b231f244ac4590b95224e20b8e4d0bca1512447c5e5111b151420b488b9a92356a1c6c231071922266b8887f90ce366237ac6f510cd1d0614581850e8121f612f80050f3521ee6258c4d040607fc356485798fa215a37ec7911d0e1bf242bcc870d42324442b487999760b7243bc45918fa324203ec07d0af10cbe01e8359065d1bf671f8e510bce1bf22f9c8c90be521d6366886690e30ccc51e83308b5716ac28c45db9c8e05d472442998532075a2aac0bf051a1552160c2c10a6a176a437c5d90bb521b63de895e88d70fdc235486b812e07a2283c4170a0e1512434c6670ae905de16581eb0a7a05da428c5af0d46283237fcc390dfd1b366a98d3f0a6a1b321dfc6950cce0efa37fc5c50dfd1ffe28f86fc8dff116437380cc8deb354c6a48d5b0dfd1b662c186d88ddf05340f246ad8dde1bd40f546a7829a1ffa2f5c6ad099a158a12fcc9d04be327a2dbc4e102a614f454e85408a4305340a3442394260a1c151827e860f0c1c50c433d8bd6105a193c5af1166222214fc28b14250a0e630828284e3108c42885b6819b3184066827084d7108c0668c61053e0c9c353826b067a14846e9463590a218d22d3cc61019a108c14f85a68a2f108c63080cd053e145a2edc4230bb514960668c610a49182e211860a885f108c2174193819a064a192c423019a318414f83248583033463082c08b9b033463085cc8a2b033463085148b8b03342e245ab819a31842d54769819a31843b4431d819a318418e4305819a0c1207ac0cd01e9116663084588a27318406685128beb31842fa400b98c2002c6378c848bc7108c63080cd053e178a203c851080d105e428841690cf108c6c3486398c231b2430cc6118d1217e2118d8890b72864331892908291a6e399869a805f00dc017430793c61f0216ccc610846033416c85db10a60c1a37ec8510bda1bf242cc455190d1b960a78741014a087a0bac78503fe1b920b7c16f02ea1342003c0071449215e6548c730b951e2e3a1878a83ab119c4b581d48e87023450a46518ca21d0a42ac8b70f8e221212dc25b1449173e2e782dc83bb29e4194415d815207a2053c0a7012a07720a4c15d0292051a429c7cb1aa521464288a191d32279474d48519d32134c74d44239afa204c6bf4263992e108a12fc26304be07a239dca111912325439d484f807a0cb2426c03d06b20822425c03d09a91f263c88e3e8f871f0c3e481e6908f13740e2483f8ba614622a3c5b50f92151a0e2c4b503d2022c110419f833e07142bf4283819a080c0958270838f0aac0c88293017e13bc14141a18342071c2bf471d855602fc38e444f94321e3c2bf81c7089d1a7e45c869e8b2b079c3d4859481f3033407c80e317662f1c18242fd819a28345d8872b0609090625a8240845b0bf4066cb871712) (ReplayFast.packedGroup 6 0x1fd250ec98310b5283e3de83c49417204c3e94a0980d60e8a33cc8e904de0f7c33c4a07901e144a502ca1b11b615da4fcc2e90ad9115e1f389f886330c6422b4a0388be0c3c426486989ae09e2348c69110d111761738330879b0f3422e4323942613bc191481b8042008c187833f05e611c440d462781820b5c2f78c390c4d090e34687ee806b031401a824284b3163c4f1825894031a3446d898312b5024e467809293ff154c001826893eb27d450d49f988be27e24fec4d313b210724fdc7a90f051a6e0f5869b0e7e24424fcc30f08ad27de046886493eb1904049c9b10ad101fe03f80930af1149e22f803f0a4d27ce50883f713b205e24f8c09b0b1e08ea38ac71503d10b6e50987b105b527be4c0895293db27542bb8ab90ac927ae509828d073d27a63f3891392263712099c58f0265279e04682190f1612ec2b149e58b7a0e7a22cca1308b229a43a748a59436229425649b98d1a25e24a0c2b700ae07ca466c3b314351c4e14687128fe311fc23887f089a7134c4f28a188fef0ba4195477f941a16bc4598412891f26644dc42d785ae312c060827b184e29ac626431d86b61fda121c011091d02a650c8a1102c61dfc054824285bb0c7416e410b8216250242bc80f10ad1e0e466878292fb06444be43cf85420f3a253c3ef0ea9107650d841d094d15a650d856915a6157a2cdc59b1421137e1bc84de80f702ec03d45b9903a16e2134c2691b7125164a287ee8aef15dc50d49e1803a006410149df8046007c10144ff8d1a13fa321c03f0c85276e27c89b10e861dea4e8c8cf1329273e32d81eb0f1e15fa4e4c4f9074926de4db8a14938f232c2bb49c5841e154a4e1c47f12b527064b58978937b2b642b247ff869e29041a847538ea615aa344ce4d1d0a1ffa214ca190852298c212445d88ba1dc20b8cdb90fd104fe0b8813e84d336ec0dc8268825304bc0948a1913061a224ddca0d09c207ac2c282e093730a2c42687f4936f0b941d2431785ca0c5a4dac45f041126964d28a18930b11f402b8985100d26ce22f83d6935f1eb402b8a0c8483090450844df8106137a029c1e50336014c0f949ad9432191c4d2c2f30729268e19f82571343022c10d499f90221f4a4cecdb30c260154315863705e20cf42f38e511c7e1e44274899b8b6e37224ccc28b09b909860058c891902052c2fc873b05fe21e430086d51a8e181c130499787b2203c3d5499592d213ea4c9c8c106c21fba3dfc28d09761efa432c4bb0df1217642e8865144d25e646489788f071de43c145b98e1e16e21c5c4ef14250dc61358d9085bb0b7443c43699b8a1f9a12cc8b30715091e123824904b20da41b881e8904320844c8c1e9067e0bcc40d45cd8116173410d484b88be006400d884a85070544141498f85361efa032c0650b992636102807092af057c4ab407b812601ea4c5c9b10c82269a3b9c9b1101e1dca4b1c9631435261653c834892fb1a644bcc98312b51e3650984d70d05121e5098293090d123e0cd848e874f28543c683a68b9b2854035878d0b99242663d873b192e1ada3b5c7bd0ed5217e509829310bd17360358065074d144e2d7890885bb08b42f78c41118231f428985cd05b925ce29b89730d5d25de4b58954921b38cc4868e348ed332243b4497594360ecc2af4971801a0d040428578909322cc42444f39436203c2794473913a203c23947218f5a28322e7ca1b09de19f222cca13051a1c8216ec22d0bde310446085c108b2142c639851505ba21642e7496f88be1ba21b7ca0d116628341b784cd1422163c4ac49658e8e1552463c51f118e393a4b1c4cd0739031e1a580c7068d2576217860c84af0d4c1ac825692b3050c0ac4957831209760fa81f284af097412b495184be20fa043c4b5010e07a205bc0db016d250e027834a8fe7285c380c96b119e134205bc0b70841098621787011ab6250a12ec26104ba07a20b0c16103e51f7e3ef8e46832b1cfc2cc40d7816e035c1a64087810e1fca0bdc17b032a16624a7c58b1085252e17c87970699252650884cd128f05ac11c474b942213343a549458b8e0d844604943914621424a0c3830f052096506811f104924fe65382fe927b391c138493b9aea182a49cc83f0a660d9a49bc46709a124c650980c90d0524be06588bc925b1ad439b886290a3387c3be8db10c22015442848d780360372424c58f10911d7e6a9853511ad159e45889e10ebe159a495c95d12ae1a5c137491f94260a2c2fe4251941a2ecc128491d8f3615ee001825e863719842bd42f186360bc248dc1b90be120e615782ea8a4b047429243379b860cda353c6ed1abd14866e28336831b06342904251990e28446398c39184e2e7411685c104a1120e5e48483178d0a7e0c686a685070a7c10c42518506172c12843239426064441c8a5512010c0e18183229233283450c885b11661054292867f0cb5241e50688b3120d1a863508878914b2a142544251907e094439b88a517922f1c2828131000a097a48bc0f50b8124566ba877c922736942ee4727813215e225cca13030a1c9a1e7c4b9079e10ca488c4bb011a08721fcca0d0a921d741fc488d830a24022f2ce291c76394c2f3843f06360bc444685e51c9e231e70f8638914f0134038450b98e631ec2e488c6882f36cc6e342079896081c626436d9c9a105a1b3cc730a2a)) (q (ReplayFast.packedGroup 6 0x34fc50d862719021cec3c286d51432387c50b83e71cb2002c2fc84071c6a3a1c6a985351abe181c6ba842f0efa21d46cc899d1c8e392437d8da504c1009650d806f141a16c4459876b14262864024805b14160ddc1a08da5005200940298a0d1b22286c313800b00de2e7411685ef17621cac0c98993190217e465985b111661dac69f84071416354c29a8607085e204c3eb8dcf142638d450c8e870eba163c0a185830efe187c0458c87147613bc1368e5900a215bc0658a1680a331cc02889090f0a1b546af8d750efa285c3918e1f133a366443a88790a161bfc26e8a3c811728342d887d7011615bc0658a16811716c40378b9d045a17bc5d88a0d0e56064c4c988b31b9e36443b58a1b10261e4c5058d530eba160c0688c9d0c4e002c64085f9196634fc20385350c0e10bc64a86b70f0a1b546af8d750efa36946d886130976284c7438c7318f63244653887910ea36646d6899b09d20cec04589fd09de09b472c821d0c6a0df40b8408b8b6201bc5ce822d0bde2ec4506872b0326264c4598dcf1b221dac50d88130f26282c6a9875d0b0603442c781430a6a144c44f88910fae1f346d284bb142638d450c86271d0e32cc34f81590736210c424820f05aa1e741ed8485063a022c51d84ef04da396410e8a1f01a9022e330817b0b321cf40bf846d10e625ec2c9837b1455014e5088a3b04e614d46a98d3f1966286c3138b9d045a17bc5d88a0d0e56064c4c98c810e761e1436a8d5f1aea286450884cd1426133c51d84ef1cb232246c8800b0bf2101c303842f1b9e38d4743836f10ea21e40a586ff08fa1d2c4d2816b0492014a024c5b1141a22cc3b58d3f1b22373c0378b9d045a17bc5d8872b0326264c50d84bb142638d450c86271d0e32cc25589630a2212a42698a11190e39641368da50eba15f42c782970286354c3bf85430a6a022c0f780490f660e9c33383650b32087439f855309c211a442281a71c92387c138408b941a364450d8627001601bc5ce822d0bde2ec43958193132632042fc8cb30b6222cc3b58d3f080e286425d8a1312c628442be8d530a6a181c2178c87192a1adc3c286d51abe35d43be84ab1b4a36c4309858f0efe187c3d282970a8601643ae8583028612a4272827304da144472c84c30992134c6e78e351d0e0c540f2802501160f043c987a90cce0d942cc8c7318f63244057822d0bde064c4c9850b194e1bfc64e887d0ff2095c03840af90f221d46cc8dad133613a419d86350fce370c6dc8553072208e2045c5351436284c25d84ab1b4a12a427285111cb2258c6438a11098613246c886271d0e32cc057808b01aa0cfc38c8257142e0b3c1a780770a9502be29a8a1b1b4a130c2648d3f1b2212ec3138e8719660ea41d280d9142e387c1a78723043a21943ed827104ae07a46dd820900e20ed405748518da2256a367c56f077e1eca24ac9890f8e1f544cf84950d372034118447f9422285c1f383f117622e7447586ff0d1a25ac154894912b6026c36886cf06010dbe70f8a170efa36644288a2f13fd065636489fe81a328342c7875d028638d450c81950a6a286c6d28d3f0c4e3a1c6598a1309de13942758e5904ae0cc41bd8a171c3e03420caca3b13fa28343ae8143032a056211cc73f0439035669f8331142e387c1cb80d18e4636e4138406f943612ec50980c501aa03441b78a131432031450d84bb018602fc50686470b6207c4037827304722834459858f052e1dfc2a185df145108e650884cd02d2258c11c8813013604721b7c341136e135a08ec5130bbe1dfa037ca13018a030c50d81f10b7a191c05f8a3b083a068450884d3023a0dbc03787be832b19840ca436f941a1d7426984cd08fd0d3e506858f069d076e4b481da84c334fc70f8a171aa621d45188260869f13342698a0d11660a5c2a1875d06ca0efc1b7411d8b7a284450980bf14a209dc506834f055e163c1cd811d025a198434d859888ff22cc2c7829706ca150c1b7c6610f520d3a14bca0d0eba0a5a1a7ca0d0eba0dba1a4c34f069211fc0f94a3f9896313437986f7144d13d650c88c9130613d251ec8870a9e220431e87d1067e21c417381e903ea013c01e80708b5731cc22a85aa924f030c26b831305ca19ca3b8c1f51131039627c8743074902be05780e514491b661e38770875b260c1d6467d8f7a17ca162c891110d07ce3e8830f1179077649389290db1068633e8a14833f28643c781a1033e0b120edc03f08ce0772052c04f03f207ca047c08f014a076a4f6c9ed14352176233845f12b5212e26e845f10961bac0f4467d901e204c33e40079b7236ec1da800710b9092e1258a10900f0bd4403439b8b1e22cc1cd41dd83ba28d24a7c811129d28ee50d84cd083910ce260843282af05940ab42df85c60b7a50eca1d143127ee0f3848113f5250e6dc83b51b751c5619f847d12861c5251cc33f05e60d32296c05d00c614b23a0c023003e053c0fa8740946f1d040fc40b9942a1f6c04580650171014e0fa805288bb0d4c22e4a3588ce00fc1954a33942a023425d89b6946327fc6cc8a2f8d92267246ec97b12c2256a073cd5301ce181a442cdb90372154c1bd820f11b915ce2b68aab0ae5220e4428ad1110528b632c86ae9457119c1954a298f52221a511c7a90fa51a063408a0c8127024c50d4a2190ba36ea50fc35306b2) (q (ReplayFast.packedGroup 6 0x202207ac0f511821d9440089168dbf069c620876507ca309c48b46db8b8e225c1b08c26836317d40d84335801617242fc811f06691b5600585c90bf21cec19a4193834e064a367cd770ef91ade6bb883c8c1735dc30546919aea20f216ac6ed05a91a163768d608cbf1b5416a46278daa358217fcca905fd17ee654887885af0b5c63f45ef85ae3202060c0c118fd17260608c808017030400540cd819a17222e5c0cd0b95171e0668c7c845b08b42e3438d845a17ba07ac0f50b8d043e07e810f020a260c1c644a98952286a1cbc39714350e761ce8a1286f723a41bd42398472284a2a0c9c714350e4600f8390879b25a451a410b85420f3201ac311006903fe07f810a850b20cc50d410d80b20abc086828482130abc04d81090a81085e1e382168b2725b444f8752893b22cc4a743db8f7220343c141b18bf206c219ac785057506c61ed82ba834f03d42f7406f80de284a099ca111912115402d411f9422321c299805a8237047c04480e080df01bc13d80c10d2232cc20381330d0a251407a8bb317620a3405f8593093a08e40c581b1187231044608c4b13be069c2fd811b007e0a3405f8a150792110c17787b105ca0cd402387808bf700fc05f828d143628541e484430f4214ea24ec0f517622ecc3e8830d034e1ec43eb82ee8487026c30f877e8267002c64085f880df01bc2f780c100160a4c61386911966101c34285f918fe320463983e508aa061415485fb0972164c1cf8c89018604cc1598a1b0e0e024c50b41338c4e17bc61383e5026612840ab84d7142e090c1ca41338e0e2834099849d103a226c38b855f119e285a313ca1b142e090c50c816b0c8e0e5432f413381fa03ec099406f80de03d45d886270b251a7e1a280e08b2732cc20380bf0d0a0aac216406f8322061461c82d7001632cc20386850bf231fc63984550bf601bc644449d9436309c13785930f9a127427d459384de164a037c0f51766309c50b856f12d601ba348c3110d2232cc20385ef0182002c00685f919021fbc1f2803514251a4618880f517621b6c5094685990e284400585fb0bf214cc6398c7e8cc3236c35246518b5a257a1adc35b06a118d628a86348c9b004c4b84649811a12ec3bd463592721da21d0c98f0536053c0f483450741148e095842b0a461412309c07103d118162d38e4e826f04dc08f84ce87bf283405f82ab1049042e08783df021511b62368a1a8c07163c45988428bb336442f089128b831d7c3e588a28b4b1e8c50c45959032286a2c9c1e70c9a1a422c1c4bb0afb0e2c1f384b08ae713bc4b2455391461d5c42985d888d311a450a454b905e26da15aca110eba199c15a439594320bd41ca450b941a22cc14b42c591520b1226ec3b707621fe2267c87f141912ae04684d8895327641fb8564892b03242d2448589a6275420e424d8e7e0934508447f807a2632236c3e71475074e6a985350c0d06be0d781d288d30f2451943a18072038211cc185074106c60c281b11872312c11c4443823e20aa202c6970f9e1b7a1f2cc3906c208e21edc9090f090ed63dd8782873b0a2c47643979026285425d84ad150e0e72047c14f011e087a1c8c01900421fd21c4c6ff0b950df63e88467088613ea1bdc69510d90dbe3288a16869f1e542ca431d938a09a214aca211b71090e3f782431381085e14a84e508ca085a17bca1506f219220c1c3ef03050b56301860510a6357a167c3e505ee2864464830684e308b42e0426d8d0a21e2130c12b0856230c282423998822302107c573142d069e07a85af176505fe1f883e70afd05c6046821d122220c20a5c0830af1051e15182ad1449050e2d681f10c120792099c0ff141a1d7437188b30265035644f8882815f1614292872281172624472406f819613f405e405b992a32aa024c42b10f90096024802500de2e742d880530a6a34fc6a98a131432286c25d8da507de07c46e7822d0bde38d4313800b1d0e32cc430828b029a060c0c581491422321c0a38c391882264c64085f9192a1adc3c2831f142e1b543038d5f1aea182c02d8a1b142e373c3138e87196622cc5068bb306463964045405b9b2202bc448889f00b602bc31e8d910a6a34fc6e786271d0e32cc50987d10f9e1b3c3bb8219067e21c41c483970a22387c2558db91cb2101449e405b8f8a22042558511101a20443d48e590462016c45e8875130e25ec43c8531194e324463d8c73069e022c5d982910a861d742c780d18bae1852057c883110e20442d6408b801608b42f78c391882264c64085f9192a1adc3c2831f1aa614d43038d3f0daa357c6ba860b1c6a364402d887510f2052c37f812b085609a406e8e1f04e1016e71a836e80a716c45078ad10ed501463de88828093284c50c8025143612ec1f781f10b6226243e388af1416267c28887b30d2e22f450b40298f7a2652012ca131432286c0128609022100965068d911b9e22cc50d8627001601bc5ce822d0bde2ec43958193132632042fc85b11c6a28647438cb30ed634fc203802507e20f9c72c8a171c3e12546a985350c0e10bc014875d0b1e0a5c0a185830a861c8c3678c7312121e1436a8d5f1aea1df44ce8d9910ea21e428588eb0dfe1a344b58850805316c45068a1b14320f9c24a88b30ed636446e7806f173a08b42f78bb10e56064c4c98a1308fe32cc644814b10f2) (ReplayFast.packedGroup 6 0x195e2f4862e8c73203c3e94635907e18d43cd839b1765179631885e48c6b31cc41f80490c6918be6438c91142220dc49687528b7f0e343be44979436203c4ec8560823300fc08c4035806a286c50b88cf1362284c24b82a9052606142b4870b0e121c444f285ad017e1c822ddce511c4e38ec24545a79c760bc472985a6892f00d450d8a110e0e024c50b448b8f221a22243c3691c4e38ec72985ed05e20cf428f8e4d0c5e246c06e4417919e25da1b2c60f114601543158d990c6e105c1b2439586fa0ca2004c9d300110e161748a170cb226c4380436d9436203c46d89ec86cb0bc42748638860718dc43942fb867a0bc20ebc46303ad0afe3e48e5906050ace6d68299866e09ce3e48e510bce183c3f480551c4e0c8471d836c842b22cc3fe41fd92d626e20efc76111721e8a0cdce590bcd05963e389ee806b0bec5098a15116600d434e81850526285c15f881306ee066c13982a9056612e424384eb09ca125c2de84d70f8a153c44381f102ca1f443e6863d0f6600fc2c5838503be0e544b5846712c2259c14c83d7041219c40fe8719121e08544f1865706c90e562dd8a1684e7285415f82fb142622cc409819b06f20ddc01a8293030a28442c789e3032e09cc3af81f10ade1eca1b2c27d12b10afe50b8a130526061450a803505f60d9425c84eb09ca0e5401f83c909161f4415f80351426285c17d836509161f3415484870b7a0acc34e85bb919222cc4bc86bf0d861aaa245ca130552121c2de82b3119222cc4408811101a1eba1cac2fb11660fba15fc96b08ce0f5c15f820886cb0bec433803484e728442de86dd0b7e19ac1b242599a7e1b3c37e4197901a096201aca13030a285c0cb8a1908fa285401a8273018a030c1ca816b099a26b424580a5029207a4487878300490e56508856f142a00d45098a111432031406185bd0d3a0bec45981431102220c40686d103e2177c0f385430ed900d650a8a1305261a7417d88b31432121c15782a91422163c2b78035007e0f242dd814301060e522ddc2fb1426121c1548a110b1e0abc34e88b30b5e15642ef888287df16bc3b543958b5e2284070427d8eb21d84513419b8b7618fa0cbca13032e284c50a887f06f20ddc0cd8a1904fa27f41f787e284fb0bec5098a1510fe0de41bb819b04ee0aa42c78a1910260ac415788b3006a09f41468a1284fb111c2de81790e0a050c3e2419794220aa41ca819709ae09f243fca17142a28643c184bb114921f636e854e90f3387c362413b81ba04ec218426f900609ba0cbca13032e09da17dca0d0d39057650c816b099a0bec069815c86170ec4185473f8d1a022a1d8c3b1076e289221dce35143239447298e471c921b2471d843b0e7d1bf643a86fc82c307d40b081e890a7369442948518c6e2142439c5a705e121b62ab82f08dfb36643088dad00aa200437e41938d8e064a435c6a90dfb18ac27486fc86071f7c728886b060518e63e4863890d7179c2ab48459c4e2112429c6111b5a01542fc862b09d218dc3e4885185e218e672885a78bce0cf2283c5a70a0d18be31c8e4e86430c843174849864239023c8c7910c5d21163c88e40900336cc6e446119b6218422fccdb11b91002e00585f88beb17d42fc46379d0a18da2f6ce850bd90cf6742833c8fbf3a1c31b47d99d0e17b22abce8706790d3e048855681730d3c0f3405d80ba018c05c47838e0e20023a2c74d0fb107e60fc8a148807100c50c472781921c9a1cbc80f072d03362e380cc806b003401a45c7845a171a319c84313fd0afe1aa82be8327064c46044b785ca076a15fc2bf14290eee217860e872b28641f68394857f0eec25b82be8b2f1d142cb46219b4a0dc2108c7df0f060844218448b9432191c1ca81e485931f7c3c182c90c411086468848a814f029c2104435979218cc5e342538fbe1e0c513414987de05220c0c43504a606022e0cd491ab61702421cc9f049a3272327c02300420daa26ec01900360daa15fc4dd0c9d028e05182be877728543fc84b703ea02241dd83a88c43391c72487df0e4624cc31046d18c121d7a361c6c30da2256a41ec0990c8d0976487825c906723f42f448318aa6366238bcc410e2d1e9664487a5142120ae4ab81e8904b364448a480991461ada400c9b110ad1fbe35387b8877b36e41de8dba8d9f351c36747a5912e1e923f5c89711f91f9e1dc8202838307044da46cf8d0a1b3a3ecc65912e51f2e50882b7128d1d5e61c86df0b8a1d5a35dca11190e1c1c35d47bb9422322422a88b48e7f1cfc71347b98a6a24523d2cc910bd3115441b45d998e61d4a08bc5d90fcd025e5068a11012e045a261c4c9098628920fcc08d0bd1013e0fc804f00e1189e6a38626822f1f6408b451d8b5e1e82212cd490a39100e4eb8402884328642108a8508491e8e4bf87ea8f3b172c44a812b10c501f6064807c8abb284c1cf8a690ab90906508886b04810d765068bb106ba1d5a3c1ce47126639223bec22d07ca309a3b4c24913411b7e61c86de8d9f245436788531ab51d9650982a9018610b23afc03503c90c9e44e83268eaf225c37385c6845b08b44608765100209c22c0c4d3099a16023a9c8fd106e17ec22a86ec8e7f1f9c4ff8dc28e7b069c1c68bb1173a0a6c11c471791821b1a37fc8950d8d01de4d980770f0d1bee2e4873a8ddb321c44a46558caa))))) (q (q (q (ReplayFast.packedGroup 6 0x283428e8d3f1aa62e741c68bb10e56064c2e4835d04c61e1441d891505fa0f7443a8d990b6e13a43e4800b080e181c217876d00aa203c45985af110e227c44887ad0012200c3e681670c6a23843be85a71c4e396471d8a030916176c129875b02a5023e50d85af0f5a200c3e6808e866f36441608d530a6a32cc50d8a0d0a3a34fc5ce838d17621cac0c985c90016101c303842f101e22cc2d787ad0fa228543c98e1f142e016c6e78a131c6a200c3e68167011e322437d8c730f0a115463d883b19221ee441b88751b320b3472c8da506050b3622f8a0313320a2c37581c50fea05440e584f90fee1fca160c63914350666120855082cf158450d408f9436205420589f480b7286c4078a1113b2285c21d87670f5622cc28788cf0e1a1c3c1668d53173a0e342868c730182387c6438dcf1b2232cc71a805b184e08b4024866b0362074c3f7842f02ce387c6e78d911436203c5088a170a1a31cc5ce838d018232cc02d8c27045a06c44ec843b0e1a1c3c16687670f5622cc02481d3085e354c643866b0fde1db402a8a1305160664454850f135226ac4588a3f1766265c27c8a19061e206c22f81910b96023c27b81b902561cdc296883f18721bd41608d990efa17846d283b91c4e0cdc2ee88490d7d059e72c802909f621d44778d991c92214a02dca1b101e284450b850d13b210ec3b387ab11662ecc45488b1196628546c88e1f03321c3438782cd132e143c4d589a9119e14d46a98b9d071a31cc0608c871b9e38d450c896b0fe213ec1f0830f12f6120c298819300b61aec0d88785106e181c3f7842f0eda01541ad8dcf1b22354c29a8b9d071a030465981930362181c2178a1500b61e143f7876d00aa284c71a8a1900a6280c43a8d990b6e13a43e48631090e059c2354487871220fc243435b84b60e2441f86f51b3216dc27487c90c620d6c501848686b725ac50d88cf101e14dc44e88330cba1de417c835b0fc9121e47085e1090e36942ee4199943628444ec880f08761c3c50685af0a161eb42a186410952066430142cd8f860b32286ca1b13b21c1c21d43eb8d9a0c0a0c9c1930b7d0ece187896e85a3152445b85af0eba17fc2a383b30a1a162416843dd98e628343958bb1173a195a0c6c7ef07ba1b3a0b3c3eb02ce06321eec3dd1aa5199633289e31252260446486d68dfb22741f145cb8dfa061402b8c27173a172c37e812b0f890d765ce822d05fa0d7243fc5b109111ffe17c87fe90e7054c3914851919e00a2420cb9d141a2ec439585ca8bb31764363479d8d9e1db46cc879c8877286c21d8564892f286c40789d9137a125a34eca1b119e15922d3c4e90676387c71388490d3a19c424d86371c6a169a419ca1b101e233c40bc401095115864ec84a907ee10ee56c8560860736b43b685b700aa13a43e4863108760c0a35fc5f10d7d20066448b9d1762171c400455f8b8e3242237c46f128110de34a88fe850b286c40789b10abe100414287090e162054240843710821eaa349ca130b6216bc349453f8a7e28321b2c91506c9201e6c8877c8eaf2e742df8757112e2f245e3812b0c5a218a400cc9104d91ff62db84e88f8b0ac423e842b02c11e6e44e87bd0f36220a3cec6a91b5a13a419d879c8f47191c51d479d8fd2238c31887df05e2155c2f38e1f08751e6e2d980bc8efb17844f445b78b6e20023b6cda50c211b0612686c08d47309c2e38c730cad19fe50688b30cfd09f61f983f50e8e284c08886a283bb248c492827d03b91dae1458a37108d14fe30c853e8ea7007c0118160869b28440b582a9099a243a17ac2f5061a0d3212dc25b1425154651c81e8856b0ad4508446b819204442a88806883f1d9c20f43ef902e11aa17fc8b307dd013e01e804e809331cc5d980f518f6321c6488a11173a0e340608909141a24fc17f80490b9519ae6398bb301ea31ec6488a0d173a19ac41b85fb000a097c21585ca84b70a2c11c420198e603d463d8305019a1d4c41b820104b51d864468a128cd703d463d8b9d192220dc2fd88430cd50ace6cc82b2818f20dc3668852808b1bc406380448eb31bac24747218c6a2382388c0c100151c166d287e90a9b0dc42f244798d3217e2201c4610a99100607e80fb0b6a11e21b4c1050e1a1002192cb9d0fd20da42bd8324870728642da85b30706100c0f343838b6a0e0a209c58508250e0e2d983828e0314d443746e79a8e1b9a201c79508051b9e6a98d5b0dcd0ad638682b48da32e7436846fd98722e7461382710b710b665ce8a0d17620b62373c5351145090650882ab003e00841258a63048118be63985bf18f630e461382710c5d16e644a86e70b711b465068bb10e560e22361cbb30ea6195c5e48bc7025618b443146158bc209ca2fcc8d51425012621a80488bab0ddc1bc87468b732e742fc88948917394424545898b7216242ea861485b31cac16c46bf9c6a18c471d8e530bda0bc4463833c8c6b284422a8c8918e62e743dd883f0bf31acc2e5879d025e14122e0ce2910910f761ee8d3e8b07284c14582ab053e04442ae457b885610d418e443b9ca2126c21d43b99b4a364450a86a90bf236e46dd8dad077236642e0883f0af618d2261c4c30b051aae4b583e08d3b0c8442846578c5e195c41986e701991a264b5868d12b519c63c88631093638d2335c5050b950a3e509828b051d) (ReplayFast.packedGroup 6 0x286450a81950c12387c29a8d53173a0e34639871100fe0e2c50b88cf005234fc20386070182309c11689090f0a20ec49d8c7b187209c436188750d221db402a84e509d6203c3d588b109f625844b38467051600bc72c84a11c6a220c6c883cb1b3216dc27487c9005a36445d98c27187201fc02d838b142e233c50980291a7e31cc6e781950a6a354c72c84a3142a38d45ce849505ee321c1288da505ce23840f482030efa10ac2a6402d8f62079400388ab029a094401688e101ba18520c1c18305b906ce4c38566832b18e403f413189760e741bc88a480ff284c50c805b142a01fc30484bb051622941bc87b10bf902a644f89670ad501fe50b8a1300b606542778257062e284415582870d1a285450c82a70c1225ac017807f143207bc3d881e50c8e1d540e480250ab501fe119814306f225ac34682330f9e13c42cf8a15143200bc02d814301921f4450880a900fe00bc50882ab0d1a285450c805b0c1225ac3a681d106b2013401e81b303761ec4038884d0e4e04c43e88091017a16d42fb41d184661f440a1884d019207441cf407f80fe2642119c74d046622f218bc68d12d61d341df856f125e16b4119c0bd0b6a14ac11986b914590a9e509805b04ae13bc39f4257942e016c5098a19142a075c12b4291877e15bc06580d0815328642668075107a02a2052c16b08fa029212cc32906fa21c212bc05b142613bc50a8259050e34fc29a8d53173a0e34613822d0b92373c72c81951c6a284408f83bf0ade32cc01285ad066a1e14303883b127636946c8825b187209c412b86a10eae2ecc068c8b30eba16bc2c788830f66150c068829084af34fc43a825703721e7212bce1f04ad0a1e02885b5065d096650b805b0616284a102c287054d065602d8a15143206545088a1303af00bc0eb849f10c20d020cac05b062e284c27781951b22285c34682591a7e373c72c8a151432182429a8d53173a0e346398711018212ec71a828b005e369419b85bf18f624243008607085e32cc01282050f0a321c648835b00ba04543bb435b8a6a34fc6a9883b122a1db470f825700aa20dc42186b50f4e16444ff886a866f060c088825a832b016c5098dcf09de396418b85351aa62e741c68c730182285425d8a171c6a309c145822d1212369419b86990d2e1b94659802503621e1424484790c0e18bc3538d9112760cbc70f8194866f286450a805b14260c5c0178da5173a0e3463980c1184e08b4484828b1b9e13bc72c85351aa6285c71a8cb3004a06c43c284890c0e081431786a71276364412c8d3f10ea1e740dc8e1f04ad0cbe4b4879a84b31084014805111a6240a12bc19511ae0962028c89d00a1065669f887504b206543ce420583ae17e40c5834083af12ec4b184950c8d001e4a183bd04d2001c102803d03ad087e12b89a3029e087a18bc05b142e284c185c4ef133e1f4c34d808a86070de424a42dd8222096a166c5230b890b061f383b2852f277c291428598963134103837484bb286c4d489cb0ac5073e1d883a28397073c0e5884684830064120419985ce0c2a0b3c51b076503de7238e490d9224d44dd40c78a860a5a04bca1314220aac23e805702d6096c3e5818501ee0974047c2f31309016e5ce838d011e31cc060805b08aa0b0429a8d531c3e285c50d880f1b9e36446598e35119e059c613822d121206c43c28607085e066472c88511a7e20ec48a80970fa21eac27d88b3116225844b38bb3050a14d45ce838d018208b448487851aa634fc41d89150362181c2178a1b135223bc2418e49019a031a142c629191219ac6d283ea812f0b0429a8d9119662e741c6808f18e603040b38c27045a24243c28d531436285c0cc88511a7e20ec48a8e590362181c2178c7b14260a2c50a805b1332115419b8e1f1b9e38d404b8b9d071a31cc060822d12121e146a98a1b10a234fc41d8e590a6a06c4303842f119e203c6e78e3514322764314843b09f226a44d587670ed2287c3d5899709f61c541d788b3116222a44b088ef187201345d98a3f090639241b382dd04d210941b240979912324441b88751b32025a0ccc08f14260a2c50a805b1332286c50b88cf066e0aac160880f14320c3c40d845f0b0615741728053065e123c0f484f90c5209020b3c68d0582286c50b88cf143225ac40f8b9d071a023c63987110182016c22a8a13066e0aac29a8d531c3e203c6e78d91142a32cc71a899902ce284c14582ab061e206c22f85830aba0c5c02982cd0702123a0b3ce5909f6214439287d10f9a34fc0b38407191204cc3038785085e20ec48a80971b3221d441b8c9118f616fc0b5818500ae02940cc40979b4a0c0a047ca1b101e285c28689b1066e0b0429a8d531c3e016c6e78d91196638d45ce838d119e024c047850f0e161c245d989d3139616b43d588a91b4a025c613822d0df61b543c28607085e0d6c50d880f142e26c4160850d142a016c19b8a19119e17ac509830f08e20d7450d88cf05090d76501824a86b7396427d885112c2259c69f8483147e20ec18289150f4a0faa125c24b1041025e40787ab1152265c4d88a19119e17ac50982ab0e9a19644b5868d070a164c20486af09f61d14021830f08be206c19583cb110616c4349809708a202a427b43378582387c50b8d91142a32cc19b8c2706b628340478a1686b738d46e785351436)) (q (ReplayFast.packedGroup 6 0x2e741c6872b1762064c2e481e30e76002c300860702ba36446e78e351c3e0e020aec1e31422016c0ae802d141a22cc2d78a19099a102c1378a0710061ecc44f8891142e1c2434a880f141a002420585af0b5223744c5819502da0f4c30d87490eb61dfc34089f10d62165a0aec15d173a0e340168a0d0e562ec40c985c903c61cec0058c8918e61a3c5088455127e0c7c50b805b1c6a284c659883705aa08fc18582ff1b9e354c69f8a151b2214d435387ef0d9600941e388890b6e13a419d839d11c220fc36882a9030a0a2c2ad423f82ba016c0f18a11143228540128a3b07da04c20aec02d141a002450b8b9d071a1cac5d881930b92078c39d800b191231cc3478a1108aa24fc18f8e351b9e281c31c8851113e22446a981d31b2234fc29a883b122a094c509805b03c6284450c84cd02d611f4154834d047e1d840c284a1014a0572129c38912161b2c44483c70b6e13a419d82530c5632cc41f88e10efa238c1ad82f705e20cdc7268e1f0d89094e50688b30b5e0b24129877f0eb61614439419b8c62066c1ee4381901222241e385b70701098e6c88888815326fc0544247896a091c42741e380b6078c1c58a1907ce284c1d941e3805a28342d782630b1e281c4ec880311661eb444f87670f9a1d743bf8009081e175c1f786790dc608c43c486670e5e078c50b88dd0c350fae11888dc87c30bdc726833705e10f7619b82f705e10f2e7268370878f369416042639432016c50a860904c6009409842bf8c560afa131c26300b613bc5094263942e00b4506805b14260c2c6a985350b5e014469f8b9d071a1cac5d881930b92002c13186010c0e1d74292867f0e46163c3bf861f0a1601646c88a151b9e13942758e35078e0f2c41d89150776387c02a862b06520bc42ab835b0f9213a46d286a8879732cc3c243c792860ef418e835908fd098e5ce838d141a1cac5d881930b9224241318c73062e309a1dcc6cf1b210e0602a84e907010e76274877d0709013e0dc831d067e013a1c2c8e30c620ca4178855710f2066a03ecc7300f90e063e4879106d30d741ad886c808b0f644578044853b0f1c14e843281fb286c07e836886fb1b7c0d3871684d709ac714851686eb394c21f419b9ca6066a1b8ce530a3d0d9672885ec86bb39443ec435b9ca2066a1a7ce270c750d266a48684866f396444743299cb21f7a192ce590c6d0bde72c853885bb24ec30842c18c161842159c42f0c210a9e49d860c853324ec30742638b8e098a143c5530d6d0a0e2a98d9a84e7228c6cd41dd83ba283203ec07d0cad095e03e85d884371e8c50d421580361d4a102c205142506d627782c0820f0854506407f8dfe0e22004c8bf001101f60c986da805b286403e8a11142a016c0168a130c120c0c10d407d9432016c03e8a13005a0b0203ec07d00fe1e0c50b41038de21e4a03ec07f00b628540168a131432182450b88cf0c72208c03e89770bfe16b40f7821a80fb12ec30481d1005e0a2c48f818b0f6204441a0893100fa0214326810301d20cfc10c8107069206d40d682f30c25086e3d8891e805b01fc02d8a19142a284c01684a30942182410d8a10849b2e742ee85f10af609a44f0837084371254068402d80fe00b43c18a16805b016c5098a151432182403f84a1094600b4508849501a106564d489cb134d0346017886103c900b603f805b0716285c4678a13142a2864304802f0516203c016868d0bfe25dc3b387cd0b5a240c0e4402d80fe016c24884a3142a28643048a13005e086c0e88a1900b628540ca86091426387c6138b9d00fe060c61c82710a6a354c1c68c730e220e2c50b88cf005234fc65984070c0e030411689090f0a20ec49d8c7b0946139427589d91b9e39642488e35005a364448a876d00aa03446d2824d0b7a16bc10285f90d86094437388e11b321df42f085dd0b6e389c2908e3b1092394c31885e50bce17c421f894305e210c4449424d9432016c50a807f0716065450984e509d6285c46787890c120a2c0c18c39101e32cc01784911c6a09343e681c9028616b411880850cce0a0c2ba424d901e0b146d285351aa6285c46780291a7e2e741c68c730182309c11689090f0a20ec6c88915135226ac1388711080e181c49d8c7b13b2373c72c84fb0f561eb44b088ef11622ecc3618e49090628fc00388750a2a0ee4159421b851601f4377877683a30a2c37286f9010a1ec20e4c1ef0b1a07941a7814d118903466e787b104ea1254042864d0c5e086c6d2809b10ea16742cd8d990b2209342db8dad13fe0a62016ca1900b628540ca86091426387c6138b9d00fe0a2c0c18c3904e214d46a9838d18e61c441c58a17119e00a469f8cb3080e181c060822d12121e1441d893b18f61394275880f1b9e396471a870f0e1a1d9c27d87ab01a2259c4b088a911622ecc361853110ea1a443b68055005a16f40e4805b1426373c50c8a15032a182470f85351aa62e741c68c730e2201fc1c58a17119e00a469f84070c0e0304613822d12121e1441d893b18f630e413886c310ea1a443b680551766128c1458e591c6a1ec424a8085190e09444628da511c206b46cd8c4b0b6e36b427483250f9217941b8842b0af6037413941c9800e17e4643825111c2366c2db84e90f9207246138b9d13c210ac2f18704839303741398da51b5900b602d8a131b9e) (q (ReplayFast.packedGroup 6 0x284422a8c7319122e742df868f196620dc69f838d018204cc49f86cf1872002c4c18a17119200b427f8c2704e214d424d8a0d176222cc31a82cb084a218c44482d90b6e1df40af402d8016285c0fe808f142211546398c89173a16fc3478cb3106e0e340608133127e1ef469f86270a6a1f1c6a986cb101230e461382710e220c7c16a800b142e232470f8a151b9e078c10d85b709d2093c0478a1108aa31cc6448b9d0b7e1a3c6598837071a0304099893f1a7e189c29a8d530d9620242db84e91426266470f8711063e0b540058a17119208546d28e33143a0b046d687c913fe0154016424f943627544078d910ac609741e389ab00aa08fc3be88e10c6a1eec5d985af00120b1451f421b9a7e023c508845518e632245ce85bf0d1e20dc6a986cb0a6a22246c84215860600bc304864701a1078e6e78e1f011e284422a8c7319122e742df868f196620dc1c680c1026624fc69f86270a6a354c3658809187209c4388831f05aa002c5068bb10e5616bc4598635059636444708889078e1df42db830909d208fc16384bb0ed2218c31041dd8efa08fa0d5cdad0fd208fa01ec359007a23ea0b5c8091a7e238414181e280b7387c1dd805a82cb1aa412941619b9e014469f8d910d961fbc44486a905f5057e27480f8811f285c005808f0ade0efc065813f9192278c35287af09f602e43ca88f1075900b63f4802c81ab002c50681971192163c45989e30b5e26043e3879702ca14fc332885501aa22440ee86d7027e26ec0d587ec81f31e4442282f6818f031c506408f9422284c10d8185011e0aa4029828081ef22cc3d584fd0f5103ae00589830649023e0058a1703fa002c50b88c9011e0d3c6a9408f9426285410d800b06da0e1450b832901d638cc6c88cb3173a0e34613822d0df61e1469f883b0a6a245419486d50cbe086c363808f0016285c24d8e1f14260db41c28dcf09ca13ac50a83810d961e940b08b9d030a002c50b88c91c3e14d450882a901f203dc50e8da505ba015419b84e90d52057c4ff824f07250586509818514220aa414040eb80ae061427284eb14220aa423e816b069a1d2c052821502c2250419f830b05ce0bcc0fb81fb130a03ac22543298016285c4648329069e354a194cd3f19662e741c68c27045a1bec3c28a1300160db45068d9104361b1c17e87a50d9e189c36a865f030a023c50b849b1c3e373c29a8a1105521b2c44483c7070216dc02a8e3309d203dc052879101360ca4178855706b621143bf8619063a1fa46d28dac811f284c005836d142e1dcc38587090c72284410d82a9030a0a042d6880f0016285c2d8808f06c50c9e31584e9064d0e1610d8a1114260aa43b043638b5a2754464866109f61ebc05c879511e215fa047ca13030a2844154847d069a02943d68881135e28341ec808f02c1057e4a183bd13fe1fe4512815f08dd016e02a805a84a701542748252866f285c70f849b0f220c9e3e482f786520d6c2ab82f0805b285c70f849b00590b1e2e08a171c3e126c33882f68437002c10d81fd142d0a5e4c188c90d11086e10d87bd001601442d985b50806118434a84fb0fba02e2136c3811b21086e0058a171192126c70f8cb3173a0e342df86d50df61e1469f865f058e28346e78bb3184e0d3c6a9853510760c9c13683271422002c1b682c7141a284c0178a1503ae086a136ce33143a09b436583811b2109b661c8b9d04e216fc644826d0f4a0a5c2af41e38b6e13a416e8055100e078a193ca1100160db41638a0d142e2324509802f0d4a0aac4c189d50ee610dc38588150b5a24ac000879501fe23c4490857f02da0d8c323886103c90c963e881f3066e1eaa163c00b1306285c19282c70f7a0c9c19b88f486d30acc4ae86cf1b7236ec0dc87e70f490c966598b9d071a16fc36a86fb0f0a34fc32f800b142e232424d8e1f1b22373c19285351872309c138834f1aa620ec48a83851422002c1b68369142600bc1928a1503ae086a1c2ce33143a0e0436587a513be27fc1dd80550c560ca4178855706b61f242748da50d51086e50982ab1262086a1b4c00b142e232424d8e1f1b22373c6598b9d071a16fc36a86fb0f0a1cac613880105aa16bc5d883250a6a30e46448a1100a234fc31383b9069e354c3658889078e16dc02a84e90f220ca4178855706b621143be88e10a32277c35989ff0fd236946d6434f80161a940b2869514450cde34a87a8864b22cc2d7800b0cc2102c3d98437142d0bee2748dad06760bea11fca171c3e126c3c88845047d0bee3f4838485ef0d6c1a783e08597283430b8412857f1094418405b8d5213a402d426f942e387c24d82538f921e4411fc32506b60bea0f1c791108a0da20cdc501152a0b2a02dca171c3e126c15f400b80b6002c0cd84ef1425066e0058a1900b60f9c50983b282bb0abc34140f794220aa44a440af89d21df43e4802d8d8a39340cd400b942e05740f18a1100b6284c50a8a1900160c2c51d83ed004a04c2005c15d005a283450a8a1303c628445ce872b1762064c65980250016200461383610f4a171461c82a9030a0a02005c02d141a2e741c6872b1762064c2e481e30e761e1445985af0016391c72486c9126a13843bf809b015e28647238e490872078c508805b099a00b450682af152a03dc00184c68017354c0168a0d05fe34fc365883b0a6a) (ReplayFast.packedGroup 6 0x38cc5ce838d18e60304613822d121232cc3c28d5314260a2c43f80511a7e20ec158876109d6373c2448217005e06c40e9800b142e232424d8a1d015e055c02d852307aa04043658bb30401057e5098609030503e60168a170016057c06a804f1426373c047800b005e14d45ce838d18e60304613822d121232cc3c281b103a6354c1458a17119200a469f883b1b2224546d282b3031a023c50a8a13009e035429a8b9d071a31cc0608c27045a242465987851aa6285c00588c9005234fc41d8d91122a06c40e98da505661a946e78c3904e200b424d8215190e18bc36580ff111213a46d6833b1c3e065433a819707ee05ac07c87e904d227fc4f088431169065629a8b9d071a023c63980c1184e08b448487851aa634fc41d89150c5e1b2c07f81b103a60acc274833b1112321c61c800b1766094447085dd0efa0b1c2f88633049906367198a1d13fe1aa4274833b02ae0cda0afca1b09e61c3c3868767027d055e016800b011e285c464830705f219b44c184150f821a9450a804f101e0fdc42b88ef12f21ed445d88230706128c25086530391045625d85cd022a209a071cb9d071a023c63980c1184e08b448487851aa634fc41d8dcf0a6a06c40e9800b142e126c10a862f04a21b2c70f816a81ab002c50b88c9069d03263f58096815f023c25d802d0016285c464830713461ffa04bc5e90dda17ea027c04f001607f450b404f941a00b4005804f143616bc27987670f59013e04b8dcf1b2228342d78535173a309c17e802d0b1e002c0648e33071a023c63980c117621cac0c98909142e126c3888cb30f0a0aec35182d501aa387c6d280af1aa61a9c3f782dd00aa0bfc69f86cb111203fc6d684e90eba1dfc29280f90c3e013c3f440d5973a0e340478c7301822ec4506872b0326242465987850e220aec61382fd0d460b5450a8a13042e0a2c6e784bb116616bc29a802d0016278c50b88c9093630e41fc875d0a1614941658d5300b2196c35383ad05f21e3c35683671116369407183ff01a9038e1d7834708f6087a06ace1f02d5025e50688b3001600b40ef8a171192281c40787ab0da61f344d4809681a3193c26e825e8193032400581fd142d03265068dcf011e2e7461382fd071a31cc0608bb10e56064c484800b142e126c3888cb30f0a0aec35182d505fe34fc31380c9141a16bc005802d03be285c4648a07101e1eb43b387cd032a025a064c0af1aa61b2c02d40af805a285c4cf80d4812f227c50688b30b1e1dfc207861b07a20faa016c00b142e07f4016405b8a6a387c136403d893e055c1a0402d811e284401e8a1b142a12ec3b48b9d071a31cc06081330e2211546448c27045a1a3c49f831f005a016c15b800b142e126c5098cb304b61d843a088371b9e0dac16a80531a7e189c0eb8e33012e00f450d8a131422016c01682b70ec20c2c50b40979aa61b2c70f826c807b369402d802d0c72015c29a8b9d071a023c63980c102661c4450884551912309c116868f127e0c7c0e98d530016203c50a8a171192284c659825b0e820a2c064883700a6373c25c86a71a7e1b2c40482dd01fe13a419d803d0aee13e450f80af1c66025c23e82f5081a0342057c26f001500f6064802f0516015c50882b70976128c24c8217094213ac50f815703ca0c5417282df091e21c44828463078200f412280e30479016e0478c7319122e745d88a0d0e56064c3478a1108aa02bc50d805b00fe242c2398d3f071a0304099893f1b221b3c0af8cb3107e373c15f87fc82bf057c0478a1108aa2e741c68c73018204cc6448bb1141a1cac0c9868f127e1c4418f80af1436016c03f890b05aa32cc41f8dcf069218942398d3f1b2210940c683c682bf023c6398c89173a2ec4506872b03261a3c5088455015e286c02d807f1216002c659883f1b9e147431c8d3f1b22238421288310efa08fa07fc5b704c502be0058a1703fa023c5088455173a0e3463980c1026632245d88a0d0e56064c347893f196620dc02d807f107e0d2429a8d91122a16bc0288d3f057e16dc388831f05aa10941e38dcf09d20cec0168a130552002c50b849b0e8206140578da501fe002c50b88c9069d03fe70f816a815f023c50a84bb14221da419f8d910b5e01446e7802d0016285c24d86390f5a281c47087d10c7a21c470f82e7015e07a40528e3280b7285c0058b9d05fa0a5c613402d942e00b400589830be6002c02d8a1b13aa023c508845518e632245ce85bf0d1e32cc41b838d018204cc49f8d3f0c4e30e44c18a17119200b427f8c2704e21c4418f82d51c3e203c4a9850f09f61a5447b8d9101fe1b3c4818dcf0c721eb46a9821b17661b2c2db8635078e13a4380805503b9016e5098a11011e002c4c18a17119200b427f8a15133211546398c89173a16fc3478cb3106e0e340608133127e34fc3138c39184e09c4388831f05aa14d424d8e1f1b9e016c18589530d4a354c0f1821b0d2a1b2c10a87a9101238cc50e87ab0b6e27fc45984e9053236445d986250e4202ba02dca11005a285470f8dcf011e284c0058983142e232427f84bb0ed2266469f8c39173a309c1388455071a31cc0608133191216fc347893f0e220c7c659883705aa1a4c6c886cf00b628540058983142e232401684ff184e254c31c882303c5016e6d2836900aa057c10a8e33143a27fc02d415f811e)))) (q (q (ReplayFast.packedGroup 6 0x13ec50a8007142202a450c8a1b042e285c03c8123004a037430480cb09d62834093813b0fa2234c07b413b807e0f2422e872d10e20cac0f48719039a070c0b18180824f1ef4210802911a6060c36e881111061f843714123800e286c50a8a110152286401280dd0d2e1a5407340dd8556137c304885e8197283401f8293079203a416d40a980f2285c0fe803f052623244c18a1b000e284450a83c90cfa1a9406580dd0152286c03c8a15000e284450b80cb11921a9434a80e6815325e442e81f303b608241728123141a00fc14983c904ea03a405441238ede0cfc09084d703e2039a090c089141a22cc149855b01c216bc073861f00be07c4086811f85121a2a074c0830512090c07040e78f52283445985af0a261ecc2ef84ce81bb01e450d8a15000e284450b89830cfa085c01f829311920f2406e8079142a285c50d80071422032c50688b311921a9434a86770f5216f444387b30bbe133a06ec97910ba07cc0ed820905ca0d5c1aa81d1028e12cc26284af095a0de405481d500e62362065c293017e0aac26f80a9073d001e50b8291000d02a646483c90f6212dc4be4007942a286c0ee8217007e0a4c613803500f2285c29983c9196630e45068bb3017e046c36f89170ade04fc50c802f0c1207242758007106e02a40c587b10682020c26f80e1190e049443b8285040612cc1db82c281530f2405f803f0526046c10b855b040a0aac643887718963134101808d097608340e74007942a285c0ee8a0d143601e42b7813f006a286430481c90616032c4978da512f636446a984eb0a6a38d40d98c39176600f436f83c9017e00fc149811b0152309c13d82171966001c3d8808309be038419a811f1c3e049c091812102761e140b6831d052a1cc42a24007942a285c0ee8a0d143601e42b7813f006a286430481c90616032c4978da512f636446a984eb005e14d471a81b318722ecc01e86df079202fc01f8293023602a4613827b042e32cc2ad8205055e0aac0748335023e0794303878502921a9c70f8007054e05b40b0859101ba084409d85c30ba21cd446f80e6839f0b9c0e740cb943601e450b8a15141a15bc09f8a190c1200bc06583c9017e00fc14986990d2e156c05e80e903aa05340f241c9817e00fc14983c9039104fe06583bf027d077650b8079062d07260e481d101d3020c14480e901c1075e25388d883a309dc0c5878c82db373c30387ef05661aa40b641c9817e0ae20b6c055064d01e650d84ef00f20fcc1fa84530fc501e650a816d143613bc03c8a11083a132c262830f09de064410b8423023101e650a8079004a03aa073c03b06b2229a03cca1b142a13bc073841d142e08d411b8277034a068c187834100f21d1c17282ce81cf285450d84ef10ce039c506419b862614ea0b6ca1b036a2864277816d142d06562de87a1141906361e388890b6e094a0c1c8b310f905b63fd86950d2e19dc3d480bf0b7a1e7c50641319436055c1bb813081d7286c277828d01d6173a0b5c90300a1057e190826b108a18141b8850706ea0bc20abca1b0976229208aca11141a142c15a86dc822327641cd40f98d1a260c0cd40eb8baa111a073c82d034a068c33d40d1942a002c1b6802d01a2283419140d18016034443340e3815e00b2068c02d00160db427782eb055622cc2d782cb142e02a40058983119200b41b684ef01a211b442d821708be0c3c15782ad0a4a246432d81eb02da00143c781290b0227744e6864b072e00dc443889d0c7a091c19589f105d21dfc399820e81a3002c2d788b313aa034450b40d5855e241a068c00b086e26c4407863f0d0e1c2c3d940a98ea202a2057ca13051606442fe40978e8e09e2048ca1b0bfe275c465896b0d1a260c3b186510ece207434e408f973a20dc04b87a70599016e444805381a220fa027c8e3142e387c24d85ba807b0df42f7402d8016285c016804f0fa200f450d84f30e1e1c3409f403d9426285c00581fd011e285425d804f061a0744188811500b614d45ce838d18e60304613822d1212085c1458d910fa232cc0d8878501220ac40c2815f10fe096c3b080af1c66220c02981110c7a34fc0a688990cbe28dc0fb81fb03ea09a41d882e70f02128c3eb8a0b007a36946a98c8712ba19ac0b04091996603540478a15009e0c4408a8b9d184e08b41c68c73018206c425d830d03a2039c6a98c3904e200b40d9800b130624243c2805b0a6a085c1458d910fa2285c46486a509f619f40f980eb12ce258469f86990d2a22cc41d80af027e2ecc48a800703de16cc1dd8315029a086404883d11b4a038c7198a1d02c2148c35140af89d6247a02dc04f141a22cc3e8800b142e23243d58811101a1eba027c02d0016285c0278a1b09e61d9c387870d027d013e027805b142e002c50981fd0e81016e0478a131966285425d804f0f4e277c016800b142e23245ce838d18e6030461c85bf130607f43368909036214d461381d10f0a373c145899904e218243728c870c5e38cc70f869912fa225416a88f5107e34fc1a48425050e0f1c02a80d5082a238447782730b6e13a419b86d312a5013e0058a1703fa2854027802d0016023c50b8a130516278c07c82b1030a016c50d84f3101e1d9c4f2850f04720f144cb87ad110613e4296863d067e21c417282e70ee2044202dc08f009e285406a80f902be) (ReplayFast.packedGroup 6 0xc3c1954033942a05840108077021600cc6268c4b0de61bdc467825d02a6233c00580e903220234003828b1896278425581870f7a060c2288449026a03dc0de89e70f6e211c26980d3044a0e7a0a9ca1113b218a438f89ab0e1e1c341b984810f5504d605f819481ef03dc29487aa8217058450a802100ee00cc005808d000e0a2c467825d10a200fc4678c4d18961bcc37b89e1008e080c08587d109f6259c1b987aa821702cc19581bf13ce211c0a940b3870e02cc3bd80630215011e22e82e706a60e52019c00b011a001c50c828b13be312c32484bb0f7e0ddc1a081bd037e06b426b8a1700660f2442880e100c6011a03bc02113be002c0038a15011a28641458c4b1436192425d87bf06ee0d040de81bf035a135c50b81ed006601dc1e48a1480ef0384031832f008f0c4429d403389de0f9c18c40218016001c1458a150366285c50a800b011a001c50c828b040e3134625820d004212ec01980e909860f0c0cd4033942a02341e48851119e0ea43ed80468043285c0b08a15001602340038a190516313462586f3041a05942558021142e058450a800b011a05b410188cf0c520f2417389c8804300cc010876904820924389887b09f213045068151037a04d41e488cf0012038412e81a90b620b1439c4033801628541e48361142a002c0b08a1702ca060450c829f0322080c0468077189a312c1068a150016285c0b28007051612ac0c08a19053e03a40c88203011a081c0c184ed050a0ec41d582e309ae147450682ef006603da03bc0770a4e249c24687d10a5e1eaa0d9ca1b079206be50a84bb011a066e0fc83a901b206363ed8202830f3134625820d050a051c27682ea826b002c50c813500be051c1a141838aaa283409d87a08303285446783c9008e1ef44e84047840628544ef8c4b007e0b9c3c0804704b105b650b816113b2059400580070516285412488cf02e105960b08a171422059427c88cf0c5105965088a1702c2002c50a8165142a002c00385cc82cb080c467862907920b9c072416182c22854409800b011a001c25d85cd07920e9c0ad820282c3203c50d40ed942a12fc10e80ed0751056e06c81f882a72764508414f901e286a0a4c80f0a81050e50d800b11960f6c4078816827f19fc473413b8b7a111a055c5bd088d028e0c78446806b2844407858f00690276157827681171a6404540618156089c030809d01460af209cc2ef0ae504de187845f0eb1049e46589830b5a1aaa092c5bd0ab9048e22f86428243285c4678a13000e0a34046886513b21be427c880f0ac5047e46d800a817302e405440dd88ce25a44b5803f01b9044e69f853500de181a086c0bf0885042e26b80e081ef04941e180e081d3139c0854077851a26cc03b8787007e053422f819a81bb0cb419f814f0ede06bc11040d18716168a065c08d0542130410e40b9800e284a053ca13097616bc506802d0e060c0c05381a503460d0428840a981a2284a053ca1309de09f204cca0d116626ea049c9cf001502260038a128107222c29a880880eb001c509406792ba059201ec88b0a6a222201ac15b07f9001e50b8007006a10dc4d888db00ea203c3b981870e1628442d6803d0d4a13ec05c82e9011100f627781c70b4628342de87ac806b001c01a8a110f06285a01ac075006a0aac05f8a19142a182426f885e806b28540038a0d100602a401a869501cd00d600380751432024c50b8a15014e283446789c3006a030c062840b028500d60038a0d100601d450c8093142e026450a87831422029c3e88609079200fc1498851119e03a401a8835092200f4174836f01cd00f650a845d052628643968331074a019c0f48083007a052419c868a8153001c50b8a0d100601d450c80930132029c3e8885108ce02a406180c50816050a054c609079200fc14980e907ae1dbc090853a814f2834459880f0f5502660038a170132001c50b88cf1362024c346841710a2044c17487d100ea286450a860907920a4c01f8217065607340dd84a703ae135c27584a30922156c03382a3027502663c18a108127286403a81b4811320bc0ed4075942a001c40783c9142e024c46789b10a1e1434384870b09a628442d6829300ea001c38e8a0d1006039a03ac4fb03b60b9c1728075101e22cc3d54075941a0f7c05f88ad0f62020c04c807509b501e648a818c80db283416484130e4500f60b180a6806b174c0654007800e284450d80a91432133401a8a15004a38d450b83c900f232cc6e78c39052600fc06e8a0d176222cc0d386df007a1cec36a87850246022c6a981d30a6a18240938d3f1076387c074855b01ee0abc61389170b5e0b2c0a98d910e460e0436587a510c6022407084bb0492187c02f82230d020a2411d806d0a860c5409040e98c12283401f8293079203a43d840f780f2285c4b58123143628540038a110152286401280dd141a22cc01f82930792156c07b808901c216bc30f813700be043411982890fa204e40a140f7800e284450a80a9004a0a4c50d855b054601e450b896b143203745068123024e182406584eb042e04fc0038a11142a02a401282931436156c03c8a1712d619640918a1901ba283430488b3007e0ba408f8a0d11a603dc3e780e6823f1a2439288dd09f613440f089870fa226fc2d780e70c3607c43bf810d0136047a09fc13b0fa2)) (q (ReplayFast.packedGroup 6 0x1f340db82e90b16079c08a816f0ad1061609e83450efd04860cd8121142102ee0c28a12810b13cc005407b80f602ec04284bb00c20e820c1c075091d050e06185a0805f050c50b40178022005c0174173851a001c4fb4079830605cc1b2403980f200e41c041c380ea212a0dec0750eb1028e01f80a2826f001c09b40a7814e284a075ca13007203aa00ec1790a11006e00d801c81170644045410d851a04320bdc17902f501f612b807c8377133427141b382f2140a090c02d0242286a0abc03902ad06c6054866a835f001c13341ad800e13620d4c30f0059069600387128337001c4cc405d8412017419840f1976603c45d841979426001c63980c105ae1cf461c41958362074a03ecc390b8a01f20c1c18305e1001e00380a880eb01d4054418d815231cc5ce838d0181061e005849b142d060e19e80390aad06064078a1a806b00d450d417b883e286a0bcc9d9143505d64078a1a826300e4098417380720d720b6c2d11435059637e8a1a82c3147450d415b8c72286a004c0091435056635d8a1a82a700e4236414986f6286a012c039004904e65038a1a826b280450d4127932e286a091c9db1435047e2398a1a822b1e2c50d41119006286a085c0390cf503de3d68a1a81e71e8450d40e98072192a072c3e3143503663868a1a81ab1c3c50d40d19196286a063c8cf143502ae50688b30b160c04157842c807300e450a408189ca0f3a02ec2e9126d00e6044805d005a12ec040808d007202ac03083a914260a3443280bf0fb6136a055c05d079200b201cc05d005a0f24044805d005a284c146808d10ca12ec5068081075201843ed81e90ef600e42a584d700ee038401580a30b42026c3bf40a3862a1ec4345408181120174016808d0976020437c828d14250206509881901120174016808d0976285c467828d079202ac50b805d005a0f24046828d014602fc04084db021a00fa051c05d0f9e00b4251880b051a039c0f8834109ae028a055c4fb0f56076c01f88b305ce02cc50680bf074102663cc869e8103233c01688510792011c01f401d8032007427b405d80ba284c1918a0d1166203c0408a110b1e06744ec838b12020a3c15785bd11021d9c0bc406182b60ea202eca1714260204508838b03220a2c030805d01a10186005811f015606d417580af1306035202eca1301ca0204508838b00ba1d74414880480bb02240728081142a023425d82670f7e05440308a150112039425d808d051a031c50c82670716111c1c781a503460d042be84c900b901864078a1113b202fc2de8a0d020e22cc2c7811102b205ec36086e10635017650a83410976023437c83c901320e9c02e83a503ca03642bc84db00c1031e50980811422203c2ff80c701ca0204508866d0bfe0e2c05f88050732049a072c08114220e2c2ff800b015e203c04080c7942228343ae88b30b1e065c36e80c713e50206509838b0102283415582ea810302041c580e3116616bc165880f01ca286450b88cb13aa113c1c5819112020abc292813f1306198c2d24081871603a41f983f509ae1294249828d0cde04e40448093071e02042d082ad00c2099a074ca1501e6004407440f387160a34044891101e603dc1c58013012503de07b800d012503de25d81e50682193411784b081e7039450c838b017e16f406280c3101e275445980e90e8e027450b88cb089e260c42d813e81d3005c01740e5836a284a044c0890151034e50688b3082500d650688b3142204544ec83f70eba14f401a40d181a20644062812309ae00ba053c55d04ee068c26b4099901628ca04bc45b0db1024e509828d012d01de30f80e08067052450d402f942a0d042344021942a3134625828b004200cc01680a9005e00cc50b8021142a1acc35e89d5119601dc0198a170042232c4ea802d0d661af404c81b501a6024a04cca15004200cc50b88cb13aa00b40c880a9061e117c1458c4d18961bcc37b89df13c20264155880f13ca158c12e84f913561fd450f837305ce1e4c2a78332813300cc50b802111962754054802d142a283428e880f116616bc2b1879309f204da03bca110cda026435e86b30152284403b8a17119627540168191061e117c1458c4d18961bcc37b89df03fe161c101833f01ca203c2fe81430ac6097427384ed0dd626d44d583c1037a0dcc14287b70f26099415289e4813307ac32d878f13062482017ca1b097613bc17582af0132134c4f1864b142200bc1c880a70cfe12f204cca17005a0c3c50d88c9130606d410b8207189a312c10686b30d7a277c4f0809303fe04bc101833f01d2286c01684ef0cda1ac450880e3014e0262074c35f082a0be43cb8175033203cc23a835081cb28442c3812f0d662834270877e80ef285c46589d5005a064414584ef036a0c8c48080ab00ee024a069c02d03220a2c27780e301560bac03bc2af0cfd00ce03b8033142a023400380210516285c07284f9079205cc069818c81cb286c407854081a705cc06c80e480ef00cc50a800705160f240d740338042285450b8983006619f401988c90d4a00fc145808d0792001c0238203021a02cc07381db0f6900ce145808d10260f2400389df00660ed43fd869502d500ce22f803f061e135405986728043285400583c9142e2854010800b13be042c019845f007e1354005803f08be0234003828b0166) (q (ReplayFast.packedGroup 6 0x5c2bf8165103500760028013179200445068bc70c5a04ac431800b086a285c32d80a918e630e436f868f0fd6322448b866d184e284c0cd8497003a148a011ca11190e1a3c07a8091184d007638d8654802f0014016830f08be10ac0958bc7029e0adc23b80571056008c37580450f2616f412d4013800a053c0088a0d015231cc0058a17005a2e740668193184e1a3c22f83611912321c3f585c5142630e40c8828b056200cc0d4802f13ca13e450a819b0ed20cfc23b81030379004600280a918e6285c016800b173a1cac0668193184e1a3c5098361190e0a2c3f585c518720aa4092814f116603cc4438033142a18f427c8136801f1b2c41d801d00690036233803f065900160088a0d0b5e28540028017001e023425d8001142613bc14681af014e0034157800109de004450688b3142e163c083866d13c608ac2cc81550d82196c1cd878f02fe0682006ca11008200340628092801f001450a800114320f9c012400580020c3c0258a15002600e40088a0d097622cc000800f142e01341f8845f143a284c1758183055e001409f404d8026285401c804b001612140088a0d001622cc0008a17119228740948839027d012e00084ef142500e6000841902a5004e0088a0d0072002c0008a110eba041c33689e3142606d40058a170cb613d2008c3230001003e509800f09de0002007c00f141a0c8c000400f801e22cc509828b142e004440981a1142a00041f8801302ae0bac057819101d2260c157813b09a6216c0cf813e802322cc509828b0002064409d854e801f284c1458a1703da003c008818f11b224042fe813b001600b4157889d07b623244c18457123219a43d488f880830224509828d12220004074822904ee029c0d183f3021500e650688b3059500d629a80fe803b31cc06486cb0106014c00e403198e601fc03e86cb00b600f2015cd531ace0d2c437804d12a1009601280ea80370f64459801b141900666d2801880531e9c39b891d09ee188a00ec80901fd006616e8824802b36446d282b280131f34004817a8003285c000802911a2234c0b54013943200940984009820a03ec00e40019426285401683c9007e004c22e80750056285c06380350536023400082e5065621c4105872d08ca0cfc1aa810d141a053c0208a11035a12d40a3817109a6131c04d811c8003284c50a802d079200fc009845d0012000403a802b142e031c01a829b011a00545098a15005a0f2401f801308ba00240158a17018e00d40008075053602340d68031005a34fc0378cb300ea31cc000874f1762069c0608a150056285c00483c9007e004c22e8a13003200b414d875f055205340ea8847007204d40528a18807302e43b540198dbe24243c2865f08aa031c70f8535053607c4091814d03aa211c27d80030e5a1f3c3e387cd13f223340d98d530ac6322441d890d0d1e20dc3658d91141a1b740168dcf00721c8c00c88f8806307943f184d7006203841cf81c5096a1fd405680ef02a2032c27c871900b9005650880150246060431440478e3212fc4d14041942a02340bc862902e213e4504401583ca135c0f6803101c206cc0f484f900c5004e0048001005a00ac50b80c705361f4418a814d03aa13ea004c02d0056285450b80c7079200fc023802d006a28540158a130002373c01f8075011a0f2414d80c301c200544f580f1055e065c65981ef0026387c50b853518e634fc6c88099027a28342d780410b2a1f546d28d53027222cc34080f70226227c3e8817b1422322409984550eca1e1436f883b001214f4036868f122a221441b82b30d52019c365805509d238d444481aa808300b401a803f142a0f24509808d053600540098099141a16bc06180e1027a00044f582af0296026c4598558806b00ac50a8121142500ae03a8a15097600b414d808d0df200b403a8a1509760a6c04683c9007e2444015806500d60e8c0598a1280570cfc03a802d142a12ec4c7864900020f2401f802b06f20d0418a820908ba06fc0f4804b0062033c038402b805a01d450a8649002e12ec000829b011a0f2401f83a900c203b404c81e9141a16bc03a802d142e0a6c4888649011a0f2401f8a130fc6020426b84eb01c201dc1cf80df008202c40158a250146118c0f7828903b22134084896b0fa2150c05e4001805a01d414d8a15011a0f2401f80010976005c3248a1302e6063c3d884d7068201ec070828900c204f404d877e8033177c0694001942600640168a150792284c01f816f030a043450b80c70d320004172832b079a06dc39281a5006900663d8802d142a0f245098075007e02ec0b78185021a28342d78d91142e022c29a8d3f1aa632cc6398c3905ae2ec436f89090f0a20ec48a81b90032044c70f815d142600b414d8a15011a0f2401f827501c2285c063804702420d1450685af00be1f4407b405f80ea00b4090803f011a0f2414d827501c2037402f80690f6e06dc19582e50166050a0aec29b011a030c070815d1b4a018c292817509f2176c5028dcf1c6a019a0c2c02d142e0484063803f0792011c0c5829b011a07a439682e509ae0374070416f9426062c016829b142a02341e4803f0fa2285c063804702420c3404c8a0d0b5e03da0a1c1430f61037603a802d142e031c01f83c9008e0d1450686990536023406e81e90e4a2554426872d030a) (ReplayFast.packedGroup 6 0x10026002c001803908b2283445987aa800700e450a80010026002c509828d000e12ac00187d108921ef4226843d04ee11d436c82a30231000e3e3800b00060f2450a4003800616b43de80050026002c509800706aa0d5c0f8828d142a000400884ab028e1574493400580161ef43e8800108be0cb401f40038b66002c00183c91429000e009800b020a00543e7800914261f44001835906a612d400b84d3000a286412580e68007005400487bd0f9a1f3c3e880030026002c3e880050096051408287cd0002116450688b3093a252c02c82e10bbe23e2001c00b14260a3450c8a17001e000c023800100e6114422983e910d1000e009800b1426003450c81bb10e20ba405a84d102a2069400c803b065a006c00140198016004c50c81ef1426092c00c80b701ae05a402c81e509ae009c05540198026284c12584b503d2004c00582e903de007c0b1823b013e028400c82ed08ce00fc10482d28033002c509828d000e00740058a13051a001c26881510f6e2852007c0131432003c179842901b621c2007c01300162864082800f001600fa007c331065a0ba423380190036000422c8a0d099e177c47c400d801a002a001c0130016000c23382e9020a01342b6817d028a18740f5800108b211042228a0d013a003a00ec4f90e86087200cc0130016284c003828d096a005c00c808703d213e447981a48033002c00984d31432284c146800702c6109c04a87b71429005e005828d000e05c450a4015804a285a009c001002a004c5068045007228444a68008802b004c2d78a0c8023000427380108027002c0098a13000e0a3450a808d0df200e4508806709f2010c50b4013801600fc50b800b0026000450a83c91426023414680bf0236136c44e80391422019c031804100c200dc01a881b13f62862009c00b1426004c50a83c9051a023405f84db05ce000418787748027002c5098a150792043401f40118016000450a828d012d003e459812f025a04fa005ccb3015231cc0c68b9d002616fc48487851872284c010800f1c66373c00b8bb3141a00440058a17005e001402d8a1d0252354c0ca808f0a0a36443f785c5002a00640058983142e00e4002804300d2003c017805d0cda00d43e084f5046223bc32840198f7600f42db84e90676006400589830072285c4b483b500ae05aa00cc8e1022e013a009ca13005a005c50680a9142e00e405784e709da0a2c0ce82b1001600bc4f2803309f228540d4845f08ee087c37887931102153c0de80091421003e0288d3f005a016c2388535142e002c6c88a150072001402184f9002e283440d8d530352373c5d980a918e606342fa802f030e2e745098cb30042101c303805f00ca19b40048983184e004c3d58053015e06441458a03003a08b40118e1f060a00a427684e70dca087c643800f01520122007c6270b7209a437880310032003c0158c391b4a0154274811702bd017e50b800b00b601445088017141a00b4509881b142a00e4002804309f20072028c0690072285c0058051076a05043fd4023802e004441b885903610076016830f08be060a00bca13005a008c45985af0072285c005803309f228543c9805f002e284400e844103790016002837e80d300140424009800a0022019c0050065019e002817880cb0014048404f800a013a031c0050875018600284011435017e002816080bb001407e405b800a056a02bc0050291014e0028126809b00144ba404b800a13ca023c0050229011600280f6808700142874041800a039201cc005029d00de00280d8806b001406a402f800a0342012c005018d008e0028023023e0092011c023002e2844016800b01f20a2c39440258046285400b8a11003a0094054802d0016117c0cd829d0dd20bac501841107f60a8c1568047136a07040e5821303310096002800b142e03441bf812909c2008c346800b1306005c508802d0516038c39482eb055e05dc2c2877e8047387c6c88021015231cc0c685f5002e04cc0088a1108aa24fc18f8c890e56061c0168b9d184e373c14580e310821ca45d8890b187216ac16a85350692245400a8055004634fc15f85b709d21e44012802d002e284414587290152285417582a303360a741568047003a008c4da803700860abc22f800b08e2059c37481ef082216bc459840504aa043c3d94025802202a45088455191231cc420890b1a7e0afc0c38e330f9201e41e586c5022e32cc16c4023800a047a00ec30f0059005e0028a17116616bc0a7800b06fe1a7408880d501b21eca008c005142e002c50a8011176602a4068837f005a2e740b0814f0b5e22cc019856503521e4c27c801700222ecc0548c73173a0e3400e80050016285c01984f9142a053c2d788b30f2605840168c87026e284a00ec68f07ca00140058a17029e00cc27c8a15176616bc459879302c200b4509801d000a0a2c5d98bb10ae200b40c4800b142e00cc27c81a9142a02a40b6827f04b613b42738101043e106a00ec1371421005e613822d02b21da432281c2802700140058435142e2f245e3862d0cb603441bf802d0b4a248440d878f04c1004600280a918e6285c0058023142a004c0088a0d003a001415b802d001610d450b8bc9178e18b432d842b025603441bf830f08ee015c41583531296))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800089000000400800020000000000000100440a0000024200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800089000000400800020000000000000100440a0000024200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800089000000400800020000000000000100440a0000024200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 50, 53, 77, 79, 86, 90, 100, 157, 175, 186, 212, 215, 219, 235, 250] 0x4000800089000000400800020000000000000100440a0000024200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
