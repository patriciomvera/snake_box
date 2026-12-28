import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ce35c63847)) (.fork (leaf 0x1ce1bc33827) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17a2844e89b) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf61d439853) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xca12422843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1d632c5586b)) (.fork (leaf 0x340580a012223846010) (leaf 0x133e604be))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x120890)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21b435865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d239c638a7)) (.fork (leaf 0x19626c45883) (leaf 0x125643274))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xb956b236)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1ea1d432855) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023c440871)) (.fork (leaf 0x1762bc5588b) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x2023c4768e9)) (.fork (leaf 0x1422644b889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xd85a9248)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b63346588b)) (.fork (leaf 0x1d21a432829) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1e63ac718c3)) (.fork (leaf 0x14622c41803) (leaf 0x1388c0))) (.fork (.fork (leaf 0xc214426849) (leaf 0xb155b2b4)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b235c6a859)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x105e04406))) (.fork (.fork (leaf 0x107147) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1722c454889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xd159b244)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1e635c69853)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x11620c05803)) (.fork (leaf 0x16629451883) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d239c72869)) (.fork (leaf 0x19e27c4788b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11e88c)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021e43b859) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b62744d893) (leaf 0x144681286))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xdedb624c)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d234464889)) (.fork (leaf 0x1d21a433865) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e6394718c3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13783e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1be36c6b8d3)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1e61dc39853) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x14227c1081f)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16a2644a893) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x10315d) (leaf 0xcd593242)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1b43284d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x6b056)) (.fork (leaf 0x1c22844e899) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19a2b44888d) (leaf 0x128649276))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x11d80a)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1ee1dc39837) (leaf 0x10e615428))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1de33c5788f)) (.fork (leaf 0x1da2b45288d) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b22e44c889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xd219422825) (leaf 0xdbdb035e)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 1 (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 12 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d636c6584b)) (.fork (leaf 0x1d61bc35863) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023f47a8ed)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1d239462865)) (.fork (leaf 0x15226444809) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe615429843) (leaf 0xb5563234)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1b23544c859)) (.fork (leaf 0xea1cc32855) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1a233c2884f)) (.fork (leaf 0x15e2b45582b) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xd4da2246)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ea3646a855)) (.fork (leaf 0x108a0f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xba1340e80d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1de3b47586b)) (.fork (leaf 0x16224447889) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x11f88e)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1be36c6b85f)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1de3ac578ab)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x146685508))) (.fork (.fork (leaf 0xd219c23827) (leaf 0xe0dba372)) (leaf 0x10f1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(prev h 13 7 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d232463889)) (.fork (leaf 0xe21a433865) (leaf 0x128820))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1f23dc6b877)) (.fork (leaf 0x13a26c4681d) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021fc3b86f) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1de3ac678cb)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ee37c6b897)) (.fork (leaf 0xf61dc39853) (leaf 0x1308b0))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x16626c49883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xcb58f240)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b6354698c3)) (.fork (leaf 0xfa1b43584d) (leaf 0x12c828))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x4f01e)) (.fork (leaf 0x1822844f89d) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1de39c638a7)) (.fork (leaf 0x15a2444688b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xbc5712e0)) (leaf 0x3643c85b0b416628849032)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf21dc33837) (leaf 0x10d613424))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1722644a889) (leaf 0x1428d4))) (.fork (.fork (leaf 0xda19431825) (leaf 0x12581a)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 123 [124, 107, 59] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 3 4 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d61b43584b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023e4748d9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1da3a4728c5)) (.fork (leaf 0x18628c41803) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xb355f2bc)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b235c64859)) (.fork (leaf 0xf21d439865) (leaf 0x1328b4))) (.fork (.fork (leaf 0xd212423809) (leaf 0xea1942a845)) (.fork (leaf 0x15e2b4558a3) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1181ed)) (.fork (leaf 0x16e27c4c897) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xd2d9e33a)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xde19c2782f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x12222408809)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23a473869)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xc3d802fe)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1de2fc588af) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b62744d81b) (leaf 0x145683504))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xdfdb836e)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 5 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d633c668cb)) (.fork (leaf 0xf21a432849) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17a2744a81d) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d639c718a3)) (.fork (leaf 0x2022043c861) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1ea3cc728e3)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e61cc31853) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1d22a453889) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1aa2d44a893) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xcf597242)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b635c69893)) (.fork (leaf 0xe21bc3384f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2402803004003004)) (.fork (leaf 0x14227448821) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19e2444788b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xc05792f0)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1fa3746d89d)) (.fork (leaf 0x106a0b) (leaf 0x110619268))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1be35c4f897)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17627c4e89b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xdcdb2362)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 4 5 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 12 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1de33c6584f)) (.fork (leaf 0x1d61ec35863) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x13623445883) (leaf 0x12363f272))) (.fork (.fork (leaf 0x103153) (leaf 0x11b806)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1be36c6589b)) (.fork (leaf 0xf21d432835) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xda1ac32863)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13d673282))) (.fork (.fork (leaf 0xe619431843) (leaf 0xd65a5348)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021c437831) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ca2b452825) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1a224446889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x2b03603c0600b21582a018) (leaf 0xc758730c)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x102a03) (leaf 0x11562326a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x148689288))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xe2dbe24e)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 60, 12, 108] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1a232463889)) (.fork (leaf 0x1ce19c23827) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17a2744d895) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e639c728e3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1da3ac668cb)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1be3646b897)) (.fork (leaf 0x1e61d439853) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xca13422843) (leaf 0x4207c0e81b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16625449883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xca58d240)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1b435865) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x7)) (.fork (leaf 0x14227c4e899) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ce38c63867)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xba56d236)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf21dc39867) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023f44087d)) (.fork (leaf 0x1d62bc5588b) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b22644b889) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xd95ab248)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1d633c658c3)) (.fork (leaf 0xda1ac3182b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1da39471865)) (.fork (leaf 0x14624c41803) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xb255d2b8)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c23646b859)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x106e06262))) (.fork (.fork (leaf 0xa212423809) (leaf 0xba15426845)) (.fork (leaf 0x1d22e454889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16e2644b893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x10218428821) (leaf 0xd1d9c336)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1e636c69893)) (.fork (leaf 0x1de1bc3584f) (leaf 0x12e82c))) (.fork (.fork (leaf 0x10613f) (leaf 0x14620c11803)) (.fork (leaf 0x1662ac51883) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e23a473869)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc357f23c)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021e434839) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1622bc5382f) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b62744d88b) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdf5b736c)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe21a432829) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e63ac738e3)) (.fork (leaf 0x2022043e879) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1d239c728e3)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1e61ec39863) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622a453889) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16a2744a893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xce595242)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21bc35867) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2102202402803004)) (.fork (leaf 0x1822844e891) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15a2744680d) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xbf57723a)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x1348b8))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1ba3544e895)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13e2744d893) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xdc5b1360)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(prev h 12 5 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ba3344684d)) (.fork (leaf 0x1d61bc3584b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ea39452865)) (.fork (leaf 0x1922a444809) (leaf 0x12263d272))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xb6565234)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1be3746d89b)) (.fork (leaf 0x1ea1d439865) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd216424809) (leaf 0x20238440861)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x141852))) (.fork (.fork (leaf 0xd619431823) (leaf 0xd5da4246)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ea3544a855)) (.fork (leaf 0x1021c437869) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1da3ac7186b)) (.fork (leaf 0x14224446889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xc6d8623e)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfe1ec3583b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x17e2bc5382f) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17627c4d81b) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x12789e)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b232462889)) (.fork (leaf 0xd219c32849) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17a2744d81d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1d6394718c3)) (.fork (leaf 0x1021fc3b83f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xee1cc31853) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xca15424845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13666527e))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x121812)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b635469893)) (.fork (leaf 0xe21b43284d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x5b036)) (.fork (leaf 0x14227c4e821) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19a2b44688b) (leaf 0x13b846))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xbd5732e4)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1c23746d89d)) (.fork (leaf 0xfe1dc39837) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1da3345688d)) (.fork (leaf 0x1da2c4568a5) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1e638c59873)) (.fork (leaf 0x1722844c889) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xdb5af24a)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 3 6 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d636c658c3)) (.fork (leaf 0xf61bc35863) (leaf 0x12a824))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17e2844f89b) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x15224444809) (leaf 0x139842))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xb4561234)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1f23646b859)) (.fork (leaf 0xfa1d439865) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb212422809) (leaf 0xa213c2684b)) (.fork (leaf 0x15e2b45588b) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xce19431843) (leaf 0x123896)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ba3646a855)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x15222414809)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1d239c54869)) (.fork (leaf 0x12223c46889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xc4d82302)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfa1ec3983b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1de2c45788f) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b627c4d893) (leaf 0x145e84506))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xe05b9370)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d21e434865) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x240280300400420780e010) (leaf 0x1e639c718c3)) (.fork (leaf 0x20220430841) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1ee3cc738e3)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x105603262))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1622bc1882f)) (.fork (leaf 0x1722a452889) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1aa2744c895) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x122894)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21bc2782f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c22844e821) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d239c728c9)) (.fork (leaf 0x19e27c4888f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc157b2f4)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021e43b875) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f23d4798d5)) (.fork (leaf 0x13e2744d81b) (leaf 0x143856))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdd5b3364)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 8, 32, 48, 80] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 12 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x2023fc60881)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d239c718a7)) (.fork (leaf 0x19623c45883) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xb8569236)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xfa1d432835) (leaf 0x133836))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xee1cc33863)) (.fork (leaf 0x1762bc558a3) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1fe3bc738af)) (.fork (leaf 0x110197) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x124898)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x13a2540e815)) (.fork (leaf 0x1171a5) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1d638c658ab)) (.fork (leaf 0x1a228448889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x10c159) (leaf 0xc8589310)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x2023846f8a1)) (.fork (leaf 0x1021f43d86d) (leaf 0x13683c))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1de2fc5782f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ea3545a875)) (.fork (leaf 0x1422744d895) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xe35bf24e)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 5 (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x19231c62889)) (.fork (leaf 0x1ce1dc33847) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1f23dc738d7)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d639c728e3)) (.fork (leaf 0x1021fc3d877) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1ba36c668cb)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61ec3a873) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x12e25449883) (leaf 0x13466127c))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xc9d8c240)) (leaf 0x17a2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21b43584d) (leaf 0xf15db256))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x85)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee39c71867)) (.fork (leaf 0x1962ac45883) (leaf 0x125643484))) (.fork (.fork (leaf 0xba15429815) (leaf 0xb9d6c236)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1ea1d432835) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023e440879)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x2023c4768b1)) (.fork (leaf 0x1722644b889) (leaf 0x13f677282))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xd8daa248)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e63ac718a3)) (.fork (leaf 0x18622c41803) (leaf 0x11de34270))) (.fork (.fork (leaf 0xe214426849) (leaf 0xb1d5c2b6)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c23646b899)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x106605262))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x20230440841)) (.fork (leaf 0x1d22c454889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1da394668ad)) (.fork (leaf 0x1aa2744a815) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xd1d9c244)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1e636c698c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x12620c09803)) (.fork (leaf 0x16629c51883) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e23a4738c9)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc2d7e23c)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021e434859) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1da394568a5)) (.fork (leaf 0x1622bc5388f) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1762744d88b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xdf5b724c)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 5 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d236464889)) (.fork (leaf 0xe21a432849) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17a2844e81d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e6394718a3)) (.fork (leaf 0x2022043f879) (leaf 0x1378be))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ee3cc6b8d3)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf61cc31853) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xea1941a825)) (.fork (leaf 0x1ce2bc53827) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1aa2644a893) (leaf 0x13766727e))) (.fork (.fork (leaf 0x10915d) (leaf 0xcdd94242)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e635469893)) (.fork (leaf 0x1da1b43284d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x79072)) (.fork (leaf 0x1422744c821) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19a2b44e88d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x11d88a)) (leaf 0x17e2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfe1dc33837) (leaf 0x134838))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xdc5b124a)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 4 (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 12 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x19a3144684d)) (.fork (leaf 0x1d61ec3786b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023f47a8dd)) (.fork (leaf 0x17e27c4d897) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1d239452865)) (.fork (leaf 0x19226444809) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb5d64234)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1be3746d8cb)) (.fork (leaf 0xea1cc32835) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd214424809) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762b4558a3) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13be704de))) (.fork (.fork (leaf 0xd619431843) (leaf 0xd55a3246)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ea35462895)) (.fork (leaf 0x1021c43786d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xa611421803) (leaf 0x13a2340e80d)) (.fork (leaf 0x16a2b4548a5) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1a224447889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xc658523e)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1be36c6789f)) (.fork (leaf 0xfe1ec3983b) (leaf 0x114621440))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x144858))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x12781e)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a232462889)) (.fork (leaf 0xf21a433865) (leaf 0x1288a0))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1021fc3b85f) (leaf 0x118629450))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1e61ec3b873) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xca13424845) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1a62cc49883) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xcbd9031e)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1da1b43584d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x5602c)) (.fork (leaf 0x1c22844f89d) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15a2744688b) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xbcd722e2)) (leaf 0x10f1b3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1dc39867) (leaf 0x10de14266))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1e638c69873)) (.fork (leaf 0x1b22644a889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x12589a)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 3 5 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d61b43582b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023e46c8b9)) (.fork (leaf 0x14227c4d897) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1da3a472865)) (.fork (leaf 0x13224444809) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe214426811) (leaf 0x11a804)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1f23646b899)) (.fork (leaf 0xf21d439835) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xa212422809) (leaf 0xde19c27847)) (.fork (leaf 0x1762bc568ab) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x123816)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba3646a895)) (.fork (leaf 0xfe1bc2782f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1322240c809)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1d239c64869)) (.fork (leaf 0x11018f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xc4581300)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1622bc568ab)) (.fork (leaf 0x17e2c45782f) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17627c4d893) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xe05b924c)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b6334658c3)) (.fork (leaf 0xf21a432829) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ba2744681d) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1d639c71863)) (.fork (leaf 0x20220438841) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1de3ac738e3)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x131832))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1622a452889) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b816028) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16a2744c895) (leaf 0x13866927e))) (.fork (.fork (leaf 0x10aa13) (leaf 0x122814)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b635c69853)) (.fork (leaf 0xe21bc3382f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x640a813024043084)) (.fork (leaf 0x1822844e821) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x15e27c4888f) (leaf 0x13c848))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc0d7a2f2)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x108177) (leaf 0x110619430))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xdd5b324a)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 32, 56, 88] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 4 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 12 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1be33c6384f)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12b826))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1d239c718c7)) (.fork (leaf 0x13623c45883) (leaf 0x13a844))) (.fork (.fork (leaf 0x108153) (leaf 0xb7d68236)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b634c6589b)) (.fork (leaf 0xfa1d432855) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xea1cc32863)) (.fork (leaf 0x1d62b45588b) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1de3ac678af)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x13de74282))) (.fork (.fork (leaf 0xe619431823) (leaf 0x124818)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021c434851) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xba1540e815)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x16228448889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x108159) (leaf 0xc7d8830e)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1be35c4f85f)) (.fork (leaf 0x104a07) (leaf 0x115623444))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1ba354668c5)) (.fork (leaf 0x17e2bc4782f) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x148689510))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xe2dbe37a)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 3 (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 14 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b232463889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x104139) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x13a26c4a81d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021fc3d85f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1be36c678cb)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be35c63897)) (.fork (leaf 0xf61dc39863) (leaf 0x130830))) (.fork (.fork (leaf 0xca15422843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16625c49883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xcad8e240)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ae35469853)) (.fork (leaf 0xda1ac3284d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x87)) (.fork (leaf 0x14227c4e891) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1ce38c53867)) (.fork (leaf 0x13a2444688b) (leaf 0x126645274))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xbbd702de)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf21dc39837) (leaf 0x10d613266))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d62bc5582b) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1422644a889) (leaf 0x142854))) (.fork (.fork (leaf 0xd219431825) (leaf 0xd9dac248)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1d636c678cb)) (.fork (leaf 0x1d61ec3686b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x18624c41803) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xc214426811) (leaf 0xb2d5e2ba)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x107607262))) (.fork (.fork (leaf 0xb212423809) (leaf 0xda19426845)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1ae2644b893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xd259d338)) (leaf 0x17a2d44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x10a13f) (leaf 0x18620c21803)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15e27c4780f) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xc357f2fc)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1021e42c839) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1de39c578a7)) (.fork (leaf 0x17e2c45788f) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x145683286))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xdfdb824c)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d21c434865) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x13a2544681d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1d639c718c3)) (.fork (leaf 0x2022043c871) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1da3ac728e3)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61ec39853) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xee19c1b827)) (.fork (leaf 0x1722a453889) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1aa2744a893) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xced96242)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe21bc3584f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x610a212422843084)) (.fork (leaf 0x1c22844e891) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x15e2444788b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xbfd782ee)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1ea3545a895)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x13e2744d88b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xdcdb224a)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 4 4 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 12 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x19e32c6384f)) (.fork (leaf 0x1d61bc3582b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1be27c4781f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x11e23445883) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x2a43483905a0ac15029842) (leaf 0xb6d66234)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ba36c698cb)) (.fork (leaf 0xea1cc2a835) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xd219c32863)) (.fork (leaf 0x1762b45588b) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xd5da4346)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021c437851) (leaf 0x12f82e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xde13c1780f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1da3ac6586b)) (.fork (leaf 0x16224446889) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xc758723e)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1be35c6789f)) (.fork (leaf 0xf61cc3583b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x15e29c4782f) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x147e88288))) (.fork (.fork (leaf 0xee19c31847) (leaf 0xe25bd24e)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 57, 105] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d232462889)) (.fork (leaf 0xd219c32829) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1d6394718a3)) (.fork (leaf 0x1021fc3783f) (leaf 0x118e2a452))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1622bc568a9) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1e61dc39863) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1422741081d)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x13a2644a893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x121892)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b635469853)) (.fork (leaf 0x1da1c43684d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x6a054)) (.fork (leaf 0x1822844e899) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x15a2744888d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xbdd742e6)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xee1cc33837) (leaf 0x10e615266))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1da2c45688d) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b22844c889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xdbdb024a)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 12 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1d636c6588b)) (.fork (leaf 0xde1ac3182b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x110a1f)) (.fork (leaf 0x17e2844f897) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ea3a472865)) (.fork (leaf 0x19224444809) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xb4d62234)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b235c4c859)) (.fork (leaf 0xfa1d439835) (leaf 0x10960b414))) (.fork (.fork (leaf 0xd212422809) (leaf 0xde1ac2784b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e23bc738af)) (.fork (leaf 0x16e27c4b893) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xce19431823) (leaf 0xd45a1246)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ea3646a895)) (.fork (leaf 0x10716f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x19222424809)) (.fork (leaf 0x15a29451825) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1de3b4758cb)) (.fork (leaf 0x14224447889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x11f80e)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfa1ec3583b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1622bc4782f) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x17627c4d88b) (leaf 0x146685286))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xe0dba24c)) (leaf 0x388390660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 13 7 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d636c668cb)) (.fork (leaf 0x1d21a432849) (leaf 0x129822))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1e639c718a3)) (.fork (leaf 0x12622c41803) (leaf 0x138840))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xb0d5a2b2)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b235c6a899)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x105e04262))) (.fork (.fork (leaf 0x101147) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d22a452889) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x140850))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xd0d9a244)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e635c69893)) (.fork (leaf 0xde1ac3384f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14e29451883) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d239c728a9)) (.fork (leaf 0x15e27c4788b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11e80c)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021e43b869) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1be36c4f89b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1762744d893) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12681c)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x2023e460881)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1de3a4738a7)) (.fork (leaf 0x15626c45883) (leaf 0x124e42274))) (.fork (.fork (leaf 0xb215429845) (leaf 0xb8d6a236)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xea1942a835) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd613425843) (leaf 0xf61cc35863)) (.fork (leaf 0x1d62bc558a3) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1de39c678af)) (.fork (leaf 0x13225c4a889) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xd7da8248)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf61dc3a873) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xea1541a815)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x1d638c6586b)) (.fork (leaf 0x1a22c448889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x120810)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x2023846e8d9)) (.fork (leaf 0x1021f43d83d) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1be35c678c7)) (.fork (leaf 0x1de2bc4782f) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1422744d88d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xe35bf37c)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x9be357898882430484524426d9b863762084ce3b021238f2133ced904cd09ae55984a284d30ec424e424384863b8a133c2431dc1098647d8a5084bf1aa434681e484bb282c4ff8a5e849b0eac126425b8c7a2b3c31f425994161f0c51d422d845a293212bc5d50b1909463988666849b294c267820884971c4438a8a5e848f3a042088e82848b3b342608ece84873b740868ede847f1d1c3a280f88473072c4e7422d94221a443ae42219492182c308863c841b294438a870f041a07a407e421f8e861d0407c421d8d5e263a10dca4d0ece2be43af42138bb623cc4604211818603f2107ca4b0daa2bac369420d9402283452f42098412294a071c0e3149d082625984a2840f21943a185e10b19081643180f883e7207c4c341f1893e294a0f7ca4b0aa6267436a41ed857a0ae407b41eb87ba0f9402d840d01f507a644580df1121079e5268a130eb9079608187370cd6199a0ecc23b045d074e081866b0d6a199a0e8ca510ffa222a0e6c893160222420e5c91d123e03e20e3ca0f14a5071644d81c481c7038c43e81c5913e03f20ddc68d123e199a0dbc70b15ce1c120d5ca0f14a106a652681d7152e074a071ca4f10f2038c43e41a786660cc407b41a586160c4407d41a39dfe3c3a0a8c1511a7106860a88d36833f054469a419d82a234ca0cdc1511a61044e0898c548333044c6294193822631420c7c113189d06360898c4c8237046c623418b823631120c4c11b1885061e08d8c40830b046c61f411f823e30aa0c1c11f1851060608f8c2682ff047c612417d823e308a0bdc00b183505e60968bc482ef04b45e14163825a2f020b0c12d177d057e08e8ba28247048c5c9415d82462e42092c125170905260928b8282332dd40a4811916cd056e0a48b6282b31a1c38441578e1e19cc36d41559a9a353c0a9c80114a1054669680011a5d053e490892301f100e6171803905d504ee52586db15921b62093cb9b173a01f62d1807d149d04862db8a50823f307c0818c20823730ec3498c3c822f315c62c81158d62292a089cc49020e312a088cc0b18122a3c5ef400b801630145f9400b829e04540968bc702522ee40938ba902462e640908113022e046c08f811100163c347858b288017002c59b411182222d1208fc11f169d046e08d8b5c822f045c5b6411382262df2090c121171504560968129023a048c0928bdb17ba2f2c5e28bb5176e2eb45d28b93170a04ec08c811516ca2d9c5b08b55013a2d4a09dcb7516e204ea0a7c12d025204745f78bf117be052c5eb8bc5176e2e8c5cd8a7d1739052e5ef8bc915122f2a0a4c14916a203fc5a94149822a2d5209dc631149104b65dd8105177904a608e8127174d0476094812d023a046408a8b7716f22dc45b28b6716c22d5404d8b52825b04945c3412982462e52093c127024a04845c4412782462e5a092cb7f00062e02091cb8d02022e3a090c113023a2dea089c11702262daa08bc11b022e2d6a08dc11f02362d3208fc11f02423c2c7848b268243002c59a411f82222d0a08ec11302322da2089c11702262d6208bc11b022e2d2a08dc11b023a3c247838b24823b002c599411b82222d0208cc113022a2d5a089c11702262d2208bc11702323c1c7828b228233002c598411782222cfa08ac113168e045408b8f031e022c7a08bc00b165904560888b3a8227044c08a8f051e062c8208ac00b165d044e59e8111948a2ce2005ca41165500260048ac70015043e0048ac5001504360048ac30015042e0048ac1001504260048ab50015001e0048aa3001500160028a6f000d041e0028a6d000d04160028a6b000d000e0028a69000d00060008a670005040e0008a65000504060008a63000503fe0008a61000503f65238a4314b503ee5228a4114b103e65218a4714ad03de5208a4514a903d6519800a81e728ac00540f1944e002a077ca25001503b64e1800a81d723fc00540e99026001a073c811000d0396407800681c7203400340e19012001a06fc807000d0376402800681b7200c00340d98d46001a06bc697000d035634a8006819f199400140c98cc2000a063c65f000503162e880068187173c00340bb8b9a001a05cc5c9000d02de2e38006816b171400340af8b86001a056c5c1000d02ae2c38002815315dc00340a58ae2001a051c56f000d02862a18002813f14f4001409d8a72000a04dc5370005026600385330009025e003853100090256003852f0009024e003852d00090246003852b0009023e00185290001023600185270001022e00185250001022600185230001021e001852100010216001851f0001020e28780088103141c004407f89ce0022036c2b5000901a6159800480cf0ac40024065855a0012031c2a70009018613c800080bf09ac004405d82c6001202dc15d000901660ad800480af05540024055814a0012029c0a3000901460508004809f027c002404d813a0012025c09b0009011e04c80048087025c00240418126001201fc063000100ee02e800480730164002403780a60012015c04f000900a60158000804f00a40004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xd1468083511a290d161a28d22884f33ac212ccd7083b330420cccab082f327420acc8b031b31e40c2c11718d105f66078148822f0cec08b818d030a30c4606817c822f045c62d433b97ee0ce65e68be0824f2d8409341a396be049a0bcc1a302f20ce477a417982f23bf20d1c1a306760ce4779433b82f23bea13bc2771d6a0cec755427784ee3afa1a3c3471d660cec754434784ee3af2196c32d1d620cec753432d84ee3aea0d0c1a1055238e20d0c1091c8d067e0cf82a91c6d067e0848e44833b06741548e32833b04247204193832606740aa8d58833b0d0c6b34193868235d20c7c18f032605546ab4193868635920c7c3411ae506260c4818f02aa35520c7c3431ac506261a08d70830f061c0c481551aa506261a18d60830f0d046b7415182a2061c1a88d1c830f0d14695417f834205fc1a88d1a82ff0d146944161833e05841a88d1882c30d14693415d833a05741a88d1682bb0d14692415b82b6064c0928c350311056e08b8c5e829305240c7818702fe30ca0a4c11718b9049e0b0832d024e05740a4815b068d104e48986710e6e0eda206ce1f1c3a103470e83871c3d103646a8a4e84c30984524412b820605a409f812a863f1c3c18f432594961c4c192431b81fe0c6a177c2ef14a505060818167028204aa004c00914750966004825882af055c525426382be098a205c23b046506ee08181ba880b22fc56f88c68803127c52941e983d2294212fc91f04bd029e08280a687ff128c52943fd8936294a1fdc76114990fe63b18a4c87ef1d7c52643f58dba292a1aec35d149d0fc600087dc821b04345164005800a2052087c10f0a010fa64498a5087ab225452843d390f6293a0a3c693148a051a13ec00104f90f460018580879f040c095435b86b6293a1afc35f149d0d861b08a4e86cb0d94527436386c6293a035c10100d500b607f802c856f001415b4165820e0592085c10b08f90ede081866683ab075452643ad8db6292a1d3c6d514950e964488a508747222c52843a1801228ea1cfc9cf14a50e764eb8a528737127452943998c7a29220e6c1cd14a10e5e080858c872b190452441818c722922092c181024a304c6048c0b0c9a29221c9cbc90bee2f2a092c12517e50e466f982a71be90e3e45e8b0311850e2e643871719110df61da80f682b31c3c0ac40d5836e035438980fc868f0d1c5b94125824a2ff2122c2451da50dee1228ed0824f049c5cf432d865a2eba1bcc9ab13150b660ef81dd01f60a2c16c82ea836b06c454981b486df3ab44db8eae86b3367c1898da086af334c3b98cd486ab37cc4508df486a729444778a4886a3344c0af8d10869f33846718cd319aa331c54f8cbe869b1d74526434b85d629c41734349851e0d7212ac9e513be297a0f3c28f097e0f720c1c28f09620f720bdca4d0b6a079a0bbc6b50d7603e20afc255149a1f2c524414b8b6a18e2096c6910e0104a61b888a1149d047e1d8844707b9047607f854482371b1435f80f88227230458688bc8017060c1a481130236048c61c811f02ee057c005811d025204b460d8c1d029605ec5e58c0b0bfa2e720bdcba3176e05ec5e58c0b175a18ac524417b978a2ecc5e18bd917d62fcc600415f82be2f4c0bd811117cd05de0bd811102ee2fac601800b18390d2608b8c628307319463a4163822e3182091c18302c60494601812302ee2fb20b1cc19024a2ff45f9412582462fa45f3814b02322f3a091c11902be2f5208cc16306920d2c0918125068e04621a5c12717410d261968bb0868f29245b8856716dd0d1668f80071a410d0e6ad80051ab90d066b488311ad50aa671782a91c590cee75184531d4909161228ecf096a3b32122c24514a50ce6777810f1de105e677b80091df105de0af8bd902f20cb40948bb482bf05dc19c812702bd0ce61968bb2866f077c0d8833580f2234c52741cf839e2932101ccd304063352197ca53043e08144e7432d975604845d643299812302c32c865301f90c962a786dc863f1a1c383431d93162c244c2431b8bae152c2a243198d2604843ad81ce862f17542eb80f881ab1c0406a8704862b0cbc19280fa8593293409e82c8860f294c4e78b0f13a9075e0eb8a4c86072614578898c85fb128452942fb8f7e18e217cca53141e24544e742f7921a243c07c42f58dae292a056ca490c7602b4178c64701f90b660ed81dd03c203ec19082d914b90b7e175803907ca0f7403482de85df279c48289d685bf016c07d42db8886112452e42d988860c8c17542d7881a103c07d42d5816202cc07b42d3878a0f0c07b42d18612098452442cf949e21f457e887e815b292431d80ad0c710b360d282e4859721e452742c983ba0752162c1df01f50b0e4ce899f051e0b8a15ace8112c23a0a159c1af14f206ca102c86504090ac6526822d0d2228440e5894a855f176c46442ad8bc2219445f42459d9a3b3c12289ed149d0aae3848acf0e0d0aa64788a50854f22bc45480fc854b20744908984854712fc1ae42a1911e294214fc919122e03e214ecc8d193d0a6e66981e319a90a4e324864b04b90a1e5288a0f10ba1ff4140c89515b2223a13fc881149d08261d88208845b29343e285af0e8608b2103c58f040d09ee359866d0ccd09e6346894a84ef3adc0858eb884eb093c11442739d023a0c4b5896d01f909c652888ef0399) (ReplayFast.packedGroup 6 0xdbc26f440d881a11ea0cec537081a0672154c36f0551042620681088347068c22a434189d60d020c4c4eb0311063e275818e824f13ac23341258346049208bc1270346045a091c1a3024505560d184eb024e05520aec127034613ac0ae8dba831b068c093818c830b068c093818482fb068c093817c8223068c093811088b3002c22c4187834613ac0938186868f0dbc1a3424586de0912227c36f089d0cb61b7832c88ff14dc23f447d8a6e11f20cfc40d033d06862068e1b034115e629b8e528aef14dc72a414382860f3a2bac7970ad515ce0b3816b01ed15c607d82d705160f7a2b7c17302ea03da2b6c29b19c102b652480950ab602b229aca4b064a153c38985348ad71efc361878c8a6b2b8c17a442b806202ea100ccd3040233521a1c31100660ba20bfc4eb081a14dc1b78a4d197e0a6c19c8cdd067633dc0bf842b031e0d0c6c1846f1b2e09b46d684731b8211ec6ea847d1bd6120c70083471c2a090c0cf85351caa099c732844b1cf23a341964569949e01ec25f835a8abb302c3268c088ab305b412782308aa3049c0d1818507160a722a6c90b07391526186830f14b9151647588c88a87233c45f4541849e08ca29fc3591b5912361b78e7b0a2a1234227832d0a7b090c22582670a6914ee25982b28a730fdc579834c8a672674272400b83463194299800a8a6f392448d8e4a834730b409a8c2e824f292c0938555034514d677681788a67049409145318bda16bc1cb452f88be10fa296c16d02de261228ec0f902360fa62f8855f0239074e28e8952830317b42f880f8815303e414f868f03a5027652580f902ee19ac054409b813a026c0c040a38732028c0c040e181c20fa2295cad30c4514a6324864b14bd09fe56a827e8a4f292432285a9073100f6017803d005914964ce821c8a470a5c13e4387870e238c527452180da147e1bb80fa8a3b03844a5451b941e143228cc4cf094d13a612784e88a2f1c3c07e45159d1a3a3c1238e6d1ce905263f083f08233114425d810e8223046408881488a2736a4288cd7f1b25143e27382f48a1b29440e28281039a1fe42d580fc81b31a1c4a980d90e110a061408a508a17398473a45098ef603f2283c15b03150296096869101491416643871f1911140e6548cb08a0312cc25344ff82ee13ea1fcccd30ef6335206bc3f901ae0d3227ecdc91ba113ee33483b689f31a444da812d014b02943844197876e03e2085c197021513c66f58e0089d734ec1488d3c89d305b41144299853209f2054c3a701520eb2273c9931336297a272c1771309138e73c8e8c89c304a407d44df868e0cb4121844b02b6099c0c544dd93720e8226dc76f01f913664ce86af136a261a1f4c0e907d108465288a490b6a0e940f482110731135e52486450b560e6226aca5309a312dc1cd44cb88ae10fa264c5a10f421882262ca4d0d2216d450d834c896b1e6425a44c18c8a166c31244b98f2a12d6355878c895f093c11a42e58d6e1acc07c40bb85ca2a9c17440af815e02ec1cc44ad8d721e32255c95d12be03f21d9c6b91332263a1bec3b306f91296141827c8947294c25b82fc8943293c25b807306b9127e09f83ce87830f041df80f6893b01ec1ae449b8776124625884a6891f244448980f8889320bc45e443d91aa0e1c527442f9cba39da216ce5d1ce106767278e230339109e6fc8e0c830f061c6f444259b9a37a220ecdcd1bc510666d28dba882f35ec6c743459af636521a0c3450681105666c8cec867733646794339995a330a13dccad1991045e08b8c8084ef31ac640419b98d631ea0c3c1870892373a0c3c15d087a36f20aec155085e369a0aac155085a36420aac15502ba061c0cd8d4282ab05546be415d831a05742138d04831b06342128cee831b063420e8cda831b063420c8cc4831b063420b8cae841b1c44389820c831b063420a8ca0831b06140c68c8e830b045c0c28c7c822f05f408b8c6c84a31af448481030d1a19c4128425790be165408087390b62095a103c1010b4a081a0ccc10312261d1413d414d89b2053208cc1190331052608c8bf902920cec608417d823205f419c8bfa848b09dc122444f84ee113a1a3c347089d123673f8e92890f39f474944859cfe3a42241ce7d1d2111fe72b8e6a88fb395c734447b9c32068223ccdf11c0d11de6f78e0688eb37c470244739bde3812238cdc31bb511be6cd8db088db36746d8446b9b3a36ca233c1931b0d0d0e1a18d8682a333e40a8446599f60542215ccfb085511766688ce488b733446734459994e32e2005c00b193106665fc817c8233066408c8bd083332f345f241799dce05e20c5cee502f1058e7738eea82b73b9477541238246320a005c12300163212092c15b18dd048e22c81630332062c0928123186d11660ad8c7288ab056c63841799dd205e2121cedb048509167658244889f3b24122437b9d8e0dea225cec506f509de7508276868f3a7c13b432d9d360d1a154ce970659068671581a0833f38a40cf41099c4e04241548e348213042472144499b7210f66d1842f9b1a10b60aa8d78832735240c943439a96064a0c7cd47031d06266a28188868335040c3415583360d041a18d3f02aa35421a1c3431abd0d061a08d6c82a334340a8442b9a1e05420bfcd0b02fd0d46684817e82c3341c0b043459a0605720cdc4270336))) (q (q (ReplayFast.packedGroup 6 0xa3c24d802305c51a5e2d38e788d2b155417145bf870a16fa349c99d04dd03a61c280e8823f0a3c08f468f882a0d02166c0fb00660b322b1c28f0ac515562aa8a4a8ac712c41f242ed851e0baa074c03305d9039e2f288290ac5037606e80e70b25037e06f80e90b251a2652887f90b2603a414044dd91ea13721f8c0f90b8a0fc2095c13102550e4e0728a4917e615740c241d7858a075a0bec17d01cb0e4c52440db81b603942c945658aca23dc41e467f907e294233ec62b1b2d0bf655d82fc8cf71cc439980f883ef06940fb854882fb05f4088855d17e912be0b684ae898b25445808952806f29343e284c4805700dc01582e68cf303ec14681ea862b367c18a8da08ce3058466e8cf08cdf042473041838756060a335c69112ad013e1ae804f06c905862758160868313ac1a0435189d60d42232c4eb08c90546275815082ab13ac0aa415d89d6057232ac4b107560f92109c43d104e084a156c8d7055a195445f466589ee19922cfc8570b3d101e0a284068cd3294c42b839e8c0717643cb878c8a07243c30143578266103c1f1434f99c20d3c1ab85028ccf12fc0d646658ab22a1c27446638f8a1a443b4442d9d123a2c15a8e5908590e0e7408e8312da0e0a13fc27f149d198639a847a8cbf047c223805a8b4707740d9405b80b60f9213fc5a301c504b62af812c83c3293c44d827e832f021c04586a90cda1a2c0cb41db83c2076c52e465d9492005c00885db06e517c641785f08cb720bc11f46598e6e1ce407c465782be1ee40ec46558bca053a329c68f076d150e40f85428be317c42a04651936a108c4c544eb99fe17d467e412389d6048c2478c7e8247048c64a448f990e322454e8c7687073a041c18e82832f123c0cb464d8b6a028a321c447050a0b8a268c81f120626d44cb898e8413294c0d384d0814f0824529404b81f60b1403c80418096014402080a68c83263457789828c7f126c1e7463d942e0e82256c7bb0bb212b231dc5d90f1918e611d82d5045518de4da836b0d5e1c322b3c567149118d634889b5129515de03d81ac84ff1fb413f431b81120c6a096c7c50259150642b88ef11790c6e0bb831a83fb334c0fe8cd486c7293c1b18a7f06c91396416882f043d11764cc84e488b7117422d8cd319aa332c65f8a9f197911fe4178984816f188c05b8620846b08ec11a447d82da15020a0c131028106860d0847e8313068423e416182c20622275c123192d11fe2bb847e832715dc733418f831e13ac0c98d888c63063c6c2462b831e360a303c5550db917de2fb8a488beb1eac52545c18bea29221e0c2f70c0d005600a83c08b6f0224042882f0b9915d62ec8574893b293c25f849c801326e4004454d8a9a294a056c093015902a604780a8877f0efc2e0458f8abe16da1c1c4210b1d04661c1811884ef068c13b461f91a6176c46145398a72293230ec82f105a03e21ceca0f07391866228844d14b9185e52984f70735184e2f387b90e7e12d20cfce15033d184648d8915073500b6024802c8c1708f411b8a5c8c0f03e408d868b0e56180a291ca53105e053c1cf43c18782148a2a9c5530aaa0b8a302ca4b0a96128a301c671076d180648a8a528bf7074c07e44f98ff213e407e457987be0f9409a8453074d145e11d81b089370ee41dd80f68923124424d83b901ed02a604580870e5602a2206c40d08f912062fd8a5106aa293a1b9c5dd034e294452788ef11a6230a020c041008606c21a9cdfd021315e47088108866b0cd42ee88c306a5014602780550361012e025805103610dae3898516867f1ae43cc85fd0f190cd619a843d090213b427988d70c0208dc46985ff149e0dac1b9833f14ba113430185e91491180e418854905d518062408335036201542ffc43d11a6293c147835a8bfb1cf439d80f88bf737cc1bb8df48bd7157452445e98bba22f44778a508bc7209c2e344279b3e2ac46d0419d884e06722efc8bd0bbb216c52845d79cb239822eac8d31191174e35f89b51232262a2e8c5c501f220b445e45cf8bd22f2c0888bf28b6717842ca872d0b6517364da811b1305172e03380fa809b06b402681b28b933a3419645c7918e2b7445e40098f9a0022162c1dd0589035e52680a301ae08422e2c85510b203e22e1c82d10aa22fa2d9c8590b660e5a2e0c33105060ae429145bf80620b8a1a7cce3069e32f466345bd84622a1c114425b84b62922177ca0f05dd150e42585428ac7158c2ddc6ad0a9604722dcc84b11a622fa2dbc6ad0635132e0e584ca859b111c16642d9888e0b621a4c43d11a60d24527458f883e03ec4b5858e8b5f10f446145a78aee39922d2caa506c1168e2ce80fc8b3f284c4ec4599949e0d9453d835e869b1eec1a6459791de29222c9c95515ce253a16cc0bb00660b62166c2bb0599164609881ac8b1f000c07e458d851e0b7a2c5c7fd07e1162609883dc8b0f0e142be4583917a11242c14585936a14922c1c82d047d149640f85248b0308144ec457f920a132e50789d88883110426542f18c8a0bc22bec28f088e0b8a2bdc8d7118101660d68059036114de14482ea89bf01b407d44a3949619dc4cc83a688f71efc25c426994a612c413441e7888e079a11cca53142208e2233ca5308f60f14233447b94a612dc1ff4467834e128a22ac4b30a310f4e25b835c84ff293c13f83d286df) (ReplayFast.packedGroup 6 0xcae6ff810886470a3c32f41d191de07420fbc1dd03be07dc191832b01f51c2602782de885b27a442b857e84cf39b47318e75085a3a3c13341f183e2294a17fc2ff155a0c020f9c1f30e0f2c6c4c24705936a262a2d2c91b136a1902016c57300590d7e52785a506bd0d3e658856d199a0d3a2bdc81f0af51bbe2ed86ee8e070a3c1b3413d81f60b1409e47019332261237fca5309660eac1cd469f8d3e3a02035c00d034e01cc03546a794a223bc353469d8716292a334ca5310ae0be2157c8d710ae0aba32dca53141e19a22dcca5309ee13521eec2bb07b907c626781f087bb29441ee85e714a616e44258a53105a196c17c440f8266103c1ef4549856601020aac1550d3912d63df84b4860f294c0e5830687bb05b41d8846309ee111c21f405b80b60f72221c1cb0ca5012602480f6880709b4239430f880639b2168c44304230c3c1a541f586160c440fa40a3814608420fdca150a5107d60fd81f48503054c16841c594a2071414080fc869b29342fe834c85b7152416d82ea8dfb18741d94041858a010407d41c1838206ca183ca0f060d18ee3cc863a88cb07740ef82cc8323064452e42ef94a6210c1774137825e04dc2324683848e3a220ffc8ef0be60e3a0b4c17102d107ee0ff81fb01f5010603a8040874716c41d141cf949a133c0a281ce880f133c20342b383ba0aca27dc68309f505a60b480f6856704cc15946fb99ba0d4237cc91b13051bde02880fa8daf36b423846a78b6a0e921d0cd8b06b21b5a0bcc8ed14321f1c1d0416382c605e220cc3a515fe0a82056c5f30831024e04980ac870318c46cb418b8702076a0adc15b031518fe088819a8b3f36b435641b1896e01ec0d843279cc639d4747832d048a058c0bc86b70552091c74443219bda380213fc8ef0be6230a0fbc1db064e0c820fac1f703ea1522101c097012209fa0fcccd319aa080c0fc44ad89ca167a232c0130c7d090e3cc84ac832f023c3a0819682830ebc0a0418f88ca063a0a8c151031d049e232812682c7090c0b1415b8486056a238c6a708e11bd63538dd68d5b1a9c6ea412382461ab21a8ccf706a11aa664986a88ddb1bd452946618dda294a28ec61d0a3919462f986608637021418d4015802200521cac72b072913763e684dc8c0f114c3284055826a181a029c05500a51bd625b81a7080101be03781ac8d3f1a7c741434d949a16d41a6441f883e3a020eac8271305010e0e7804303a90cee66e833a86430c8416246f39bba379a056ca49012a02b2378c8cf0ddf23bc46146ed8962069c1cd46e98966126c1cd43198632225a372c5e10bca03e22f1c8eb0bc51066477841888271a3420946e38962069c30846e189360e6a14ec29d04f51a1e04b8686855f207c47782ae8dbf23bc0c088c284cb0cb4154826484cf0cb413346dd8db2109231aca1b0ffa245c31a45f98b62096a29cca4d143616d43e286910a710dee2fc861c84cf0914154824306f6058c1338178882b06941a543c1905e20b41e04341882a0d0236dc1931cf1105636084148db335dc6c58359082d1b5e6c986b08dab114c1f046d399ea0d42368cc910d511b364c38b17130514de18585368d6336a435845438bee150a0b0ccdd02c10c8619081da8d97066c14e46c99ba2379a15bc30b056d05866c98cf102c235fa20fc41f1d051b1e14e8cb28d830a7419c46b786f6099a359cda90d62374212ec25d13b1140e2d38ec30a051a8e4f389d88bf733c40b0453d853a32cc66345039cf23a34196853c89c7140c358418d831a0d0206cc0d90bf50dbe24185a709c60dba20fc41f084203ea2c4c4b30b111066467881f1191105e20b84188d371cac39680f88d0f024452881c50b5609c22cec7f90b39143e525824b0a1d19ce09883ce8c4318742dc460b826a0e9a0a4c7f5029112b639f84ac876f1d0434583b681ab056407e855b01a916764b5894c85031fe4140454594961c3c33983f48a271a1c4b684c48a0f0c3430543b392060eca17aca4b0e26153c17a400592d60012281cd8b1aee0d6428943958d7e1a2c28142cf91a61882165c1c50b3a0b3a132c24506f6141a131c8f9074106e641f854482cb0f3c0dc81b2829b1fa4165414784c6051c0a68264815b0bc4056855b15b20e5209ec13d02c9189634d86a30c491a7e4b2896914bd1a766e98de68a0f090c1338506885b39b473a842c8897112c133455191a620fc2a844a994a612a426383fe8aa3176c47788c489d720fc477861e82ff1a7434f817e891b1a7c24640e5993603942a8436f8d3e0dba20cc69d083111c634e847084db1a74136411781ca045a0c6c0e5193606320c2c0e5030904460728110853b326c14e445999361162005cc9b0016329c65d41878d3a326c07284eb030d090e34f824284cf1a7c13346b18d3a36fa356cc9b19491aa664d8ca28d4f1a746e0406985d600e403482c48a8b209c2a246a58d0e257c26244db8eda136a351c38705c504e609c83ce8a8b234c2f3854482bb179c3c6415599361a7407281550832109c0ae453d8d3e113c29e46a191e6209c46041f983f2297219dc33b02c10176098866680a701b402e80fa8077014c01d85ca884f109c6c5469f94a23b5450e8ed68d3b36d42ee8db68d37189456586288adb293465f8ccb0ad90bf652982fd07f90f861f28a9307c119be6fe866e8d33)) (q (ReplayFast.packedGroup 6 0x173e36583388b831b0c4da898e87e31ff41f84107820e13822d6c7051be512865278333094111b6529839b12360ec438f446b88d611b42138d968acb1ffc2b2419b82fa066a2aac83f0ba903d663f86d081d703d407580ef14bd14fe30e829f0ead09f615f827c8a5f246c1de85928a3b12fc15942c1858216fa28cc3ab0a31135e507884313b10926124825314b911e611d822e879b253c58d894c87970aec297409b811229243e2851d11de026a1e4c8d9022d0e8e38983d087430bdc3804369822e230c42c861c86bf207c08b414b94921f140a542fd920626d44a942e7936a19aa172c8cd1185098e41f8263149d0aa61b4828906b5046638e8a528213362c3188d9708d614fc13686ad1bd611e420684831c02067c2d38e791d1a0cb4122815b0d6e0aa47448e751cc204246fe81191bcd098e42b885b09a905763cc815c83d316d447781e882bb1ae40ae422781fa136c2d68768842b187408b420b90b20e8a0eeca53099e09aa0eac7bb067d070618587548367293c03d84b7041506b652987450cb505fe52987470cd104666bf803e822f230458888be81db207c4cb85d680ab17142f1404d942a1f0c4d88262807f0e846e840279492009c09b8a4a804f07041e58a5307720eec2e781a30246002c16a8bdf17e629242ae81170e1632dc22d83b114a213ac52785c111de15ec1478215044e04646bb8dc91c120eac7368e9515763b0c48d87850f121e0426b81d51b160d641e685dd10b2215417e874f004e0e1c1bf88c1106220bc3ac861d0cf617f40648ca9149601345268cbf0ada32c42668cc71bba1a9438a82e70c46008c2aa8649093600fc2f7835f035a015463282e51cb203b4072896f133605fc1318704804f293c14783bb1576013c1ae803f0936009c34c80ff00460f2433d85fd017606cc52681dd03490f362758a4f0b8223bc2bd828f15761bbc45e85af106220b441787590cf617f45268337034a02ec175802307920f32382c7051be91c56185831100951a9655d83c9089a1c521e6c5ef09350f1e4da86a4809b3a041c183c700990f2e5248a5110ae17044778583026e292a0d6c3cb079a06b23acc82d105e19ec2fe8a4d0b4704cc2d141d593660752030c6b90c75009e030802701ed1d5e36189b5130507065248757038220c42e0854114a11d5e2e08227038220c43ab85df11de29423abca53073612c4527811311de294239fc9170c811c6e4ce873e8ce7177c0898269149d14be223852e8383070452442e38bba178c5284195832a297213fc28f05d60bb438d422388a6111c4c541c1842a088c1138757149e1d6452984b107361774528827f03fe170447788bd105a20bc0e081371495070608c828f087a294c258826b0cf617f452684cd066e0704104802305c602ec226830d034a04cc38a41c18ce604c40e0475f888e118c21f475d90ae1bba3adc2eb070e188a312c6e90c49188e17385550696188a3acc5c10eb21d1c3a2861d0a8229423acca4b0f3217042b54653853e194a3abc75714910ffe0628a1307fd1d5e2758a508273294c48a839c825f04bc09c411d905e04720a1c13102851d5614482e88ea704d4107474f818a283c17e474b8ab61c4c0db473f903e1cfa3a4c0c507fd00b6059803100591cfe35c85d683a329442da8a1b03a11cde39b81770e6a20bc2eb4737922e20b44c6473582ee0a7c4c5472f94a6133452984f307fd1cae3578729922a26d44c542418d5e26d44c5410f8482043a137c45304de292a20cc41914a11c9e1c8800309c10a8603d82a0829f053c529428d851a04a41ad472594a612c41d581f081af2944526821f1426035a391c9b502b109d62b982748e43114c22385d68e3f26cc4c1471d941e0e7457a839e813716d404d46a39426210c48586a28e2f1abc34142e594960b941d340a7818a029a374c5550c5100f601e80f68d9705f43654695897e1c5a072c0e51495103e1ab8aa7081d031650e8a50816b031405a83f687f30a6c1fc8a4c8d2729242ed88ef04b5197e15d86948ab3048c632812485b70aec16d44ff811613fa016c0110059110e04384428a8b1ba452945318f32156225ac3b1123626d434943fd8a8a292a193c9070cbd0b4615d82d0826f176425a400f801e04da133c32704cd080e04c820284d7294c13583fc83771af40dd43b590ca14c2095c3b5025513862708df2873b0e74529425991ea26c412c471b88a6175a12ec25504b91c6625580fd0ff2164a11cc23914a51a0622380388473087c11c420b8d02293a0b2c20b04320592083c107072119d633a813a87ab26d44c541ab83560f522f7c073035915662fa855889c337d424084e085f729242af85ef05f51276527828f09391a06141835c8947292c3d084a289ff1a0427f471780f206ba305c5f50c1502b641f80ac8e2b076c0d9471180660b82383c9150e19175e3838986891b292c3cc86ab0a69075e0eb8a4c85db111c17642ef9d82064c17785d709191c3e42c85e28e1b26cc4138640893f059c098849e8e171b441c58a4a8d9731dc5258c6507161b2a2bbc23b096e15da150c4b700b109e648c89b504f10a061d2828105411c1645288ad14bd1a0e48187048a8b1e842a2465f8fce162a298c7430a6115964df85648a4b26d448a852483771d140dd41eb81f60a2c0f5442f8d6e099c21786830551) (ReplayFast.packedGroup 6 0x19bc122445d8c3a11721bac28f09620a9c1ba80030c3119ee4cc899d08a61c2230cc61909bd19463c5841c8b9739643ca42459cb209120b4c16914a213ac52445c989621c0a0cac4e303291216258858c88f73744231c47b1d023a0c2108477081a379c25c819f0d2e121c23d844f1d06058c4b6844308b71c9c3bf4169949605a43288a48877700b452781a70eed0c8e6ee845a831311d419081890de909461a386ea83ff12140b14169949e094452984b107760ec40ff8385088e0c8c23182bb0b960ccc19881690ca507fe1dd8a5309ee0eec5288a49149e09a42ee81fe848b12ec28a832d088609140b145bf9cb2379c25c819f0f1e1a5c730848706a6113c6fa815b115e110c1c185c88a3f110c0b141959ba211ea0c8c19500060642281c44f0f2111ee23b8de7081a12e4281435d949e0e141ae43bb949e294c2588a51149217cc477871b070a0a3c1dd85dd06660cc42ef8831105e20b401683430cf6069c00781030c3a16c428f8270877709445278a490e360e142f986b914a60d941e980710776114c2eb882f105a19ec23d451f872e0d6c146851e801f003c3ac43bb851e0e1425883bb09be00ce019831105c10eee14783bb093607b42df411198ca04423cdc4f10a07120c0cf85028f2b39843c7436f88e613c4206836e8f231e440ad4603890e180a3c9cdd108b51e4619684428f1f396425d8515065a110c0ad8245848a1e3624385a7048e39b23bfc353065a398428a46fd9cc212ea0c8cdf31bea13841ba836d0321116e23b8de7081a116c37ac483033e0d1c34b86eb82c63a342424677881a067c24186970c070d1c746815b090b0cb42254193832612122e0c1931cf5169e2d384848977169c73d44b99bda380a23bcdeb08ed116e6f58e028017002c22d43479d820d1a225cec10895113e7618346888b3b0c22744439d86112a1cbc07d072d0fc61f880f8836f06dc52943d38efe293a1e5c3d3149d026e3df8602810f0214043809a875f0ea41e5438989de0e22072c27701c9050e1d78142805b003401643ad8116110a13bc17d04ed0dee2e288bc84a3292c3ca867713321ae41d6890304a226d437585c10dfa0dec39984b885830a3c1604389888a12ec1c4810e884f153c31443578c62109c37a41eb896607ac25983568f170d6420b478999aa1adc66943158032006c18a436f833e3b0c1b7478786762fcc19c47858f12175a363ccbf0d8e29323c0c6b10de91b8652984b10dc11dfe14784b1009d1dde3ac8071949e0e14038835c87030e043bc46ad9afe1ab20cacdf31bea041c1ba836d0329172e527828f06ca0bb4340804f0b951b1e36387768d5b1d7c3564365949e0a3c258836486bb293c14784b106b90f9624d83e481a3015452840cd819a03440da477d85ae123a1a0ca4d197e0a6c1a0477b896615223bcc3590b3d1dde6638775853619c233cc3570cf11dce3a581c487a701ec1e947719062098445e47499afe1d2212ac3b10831001e00382548c7b26c431e422f84662a6c117476f8dae109c238462382fa188c63345ef98ee17ba356c59f0d5a109e2138d928edb17cc2a04759805a03da368c30b0eb11aa619a87008ca713dc1d8843e85b320bc329861c823f04d433b84b1023d07de0fb82d8891f0ea41f0417d82fa1b44354848f033505860b086b0836f28440db45fb853a19c42fd876585361d923b5cc65022109ee13d856c8d7b133c35e476983361b023b3c8eb10b222f23b2ccbd0d810f8e2d88a48856f0a2c15b43df87c62a9c1ef44df8ac6016c26f4763949a32fc14d8cc70df5044608886d10d52123c31f45ef8ac231fc354862318ce18fa22cc4590bdd0546005827b08b615b40a846ad9b5e1ab237acdaf0de911c66d784708c6336b437a446b8c6211aa3afc6311b3118ae315846a8e9318ac6cc435199be0d422fdccdf0bf515662ac8cb68247048c65a427b824632da005c12300150396072827a8673039419c427781ca32ca0bec17d04ed068e0be81a28223044413b46038e62180a295c52b14a5106615d875e851b0a34527428188320a022eac6ab0f5e1e443c644ff803a17520f4c1e914a10af65078748805b0af4016426f888e09ba047c08f09fd11561d5845488871d04221420b94a223bc105400f82ce003a193c81b10aa0c9a2f7c45b0bdd054636981508bdf17bc0a847618d5e267440f8984863720ac18d45618222068a18dc5610635186e30d83e88eb30a2c1a5474591de174229fc73b0e7a14fa31bc55b0c6d18863a286208eab24542db474f8c3a263a38ec84314a101ae009806a83331a340cc458987761622290c28f0b7d0de64c98378885f39647308515065a09142178162874b0d6c29083a480eb007c00c823b058a01d40da471394a6069c26a470b8ade16f2382c035074d1a6634c8a528ccf01ec333470194a612cc1d581f08d7b12dc27b83bd094d196e32d8a4e807700ec215449d949e0e1424e46038d7a180a345ca4d0f8a1a2c0bd46cb949223bc0a542e591ca0b92151ca4f00e60a8a153c2a714a11b1615d816d0ebd17e62fc8a488a57284c0dbc21f073d0316295862681430314507826a813f028404f81b68d6f1de40f18a4c8d4b292c4cc813a8d330ef40ee466b9b160d64237465b870a06ca1f4c6c5105e0fa2311cc77071603d22f7c34f0da5175600c801f0095)))) (q (q (ReplayFast.packedGroup 6 0x294c2598a4d02aa37745ef81a31952048c0b7834f001632c43b1818f1aee18ac6e4826d039a292c35783591cda32fc663829b14a23a5472c8e09031a362c33e859f08c63744271818706750636413828c82ab05a452681cd14960e2c5ef81a31952048c0b7834f001632c43b1818f1aee18ac1ac8e6d197e331c14d8a511d2a396463b83551bba38242758c65030e2fd419d8d7f0ebe1dbc239840d02aa35dc6bf83551cb22f7c0dc84e306ae0dbc2318e811d06374c4b6896b0db20ca40c6415599d21a3c1a286b106ae13c41b7819f1d023a0c2e5896d12d60d4c1948154839b093452941bb8e821a2a0b4c16914a2284c42b8a4911de176c3e285b50146292c3578722833b1394334418390ae18d448a87550a5505a66548bdf02de32c465f8cc7149a0a6c0b481830675061e63b836c83072f7c2e7416994a2292c42b81690ec2207c1564169949a05a45258ca917be05bc65881a302460d3c3b1800b031e11ac5288e5918ee35dc6bf875f07a6061c5278dc90d5a08cc123845505c638246328ddd09c6066c23b8dd1081a379c25c819f0b4e377470482e3075612cc357838b1d2a39646548915136a1d543948983044620c40c18135033a20b4507891510ae179c11f81bb05ca05742ea89d90c3a1f0427383e30b2e03bc0e6419d99d20d0436c841d065639842e0842f033a37cc240833d0b1908ce5288ca917be05bc65881a302460d3c3b1800b031e292c6bb81871b921ab42358d7f0ebe0f4c1c58e951cb231dc736870709c6374411989150d5e26d44c1882d0e52266c1bc87550e0e39b442b8e950bce08fc0ae85d50f8216b470482e50d3e3774084423399d23824632819b06821b6421284b9033e1a5c6ee81959cb211dc20e840d0656121c73082330a2a39d40ce82651be637d42408e89115e0e0a0c3ca5109d629220b4ca4b14a205a442b8761103e0ab20b4c40b19d2292c1c58ca917be05bc65881a302460d3c3b1800b031e11ac5288e951cb231dc6bb83591afe1d7c1e981871b921ab40b4824718ca066c1a083450d62374470482671b16377414c416994960e2c2058d771afe32a45ef816f1962068c091834f0ec6002c0c7846b0ebe0f4c0c38dc90d5a33a45288e951cb231dc7368915136a1c1c2718dd11c1206547408e830a2610843938c6508ea066c20683410dba05a20c9c47506a610340c941698972067c72c8e6d02d206520c3ca5106aa32a45ef816f1962068c091834f0ec6002c0c7846b1aee35fc3af83d306b2102c6748a4b0716293414d8cbf1d2a396463b8e0904ce13ac6c584e317ea0d5c23a840d18ca066c1a086d91ba60c840cf82ef06a617ac0c341699d021a5c2898168881729440d6c91502fe1d5c0d6861c864f32a4139869d064d0f4e1ac86d6877720fc2f143b9904e26ec07386f485970b2c07e43a186d61a92128c3590a0a09421a8c6fb0eca0d421b6ca4b18ca0e2c3b4414382e6050a0c9ce6103250d760ef86948097168c025434786620ccc2b743278d820fe434742518682105a10ec9990439064e2e0819304a1092e12586a4853311dc6f3840d0972067c2d3834702c6112c1968e8d09763984328832a851b0b8c236426790ae178a119c48704cd07fe4e582ac832b377423b8de7097219da0b7c1a30c45001e003811914a103a618880e8801328340044169890e180c1a38e811d06056c210845b089504665298857122a04620b3c1810a8104fe1a381fe8207067c34b847506a6103473084871cea3a3c28140ed91de1932065c9990e2d02263e488f50c79010e41f86f0805b3a541964007949229442758006801f209c38f4007949e05a43c5824f06ba022425880ed005a0e14147800708a600cc08183310666069c2b9800f09361bac09f84890086137c0d2835b01960b82081ca4f051e0e14258807107a6166424d84de800f001c016878b149e1274249849f034d032e05e80cb0465001e5278089051e0e140b4802d09621e2c332824f1496292452888ef0dd616f437086e3034e0eec0b78857141e01c41e9859900020ae41dc8379131611fc0b38491053226c432c808b099a06ac27d84cb114a001c1b640ed82d21e2c332824f1496292452888ef103e26742eb877f0d761ad42e2838f0bee102a046cd770d5a0652044c1690f16293c5258a49005a0e1404481030776069c0d9408994a21994076828d011a022441686af07410a36527838512062944477818108ba04042d8885904e222f4418807b051903b648188ef103e03b419385330d6a17b4296435d82d21e2c3328a4b1492294447785b5143602a40e8818106ba05a45248a4b01520744528878b0cca240c2d9845c86bb0da421e852d005a0d7408088590e5a1a9c1cb88bd10620a32296c38f03e61aec2e2428d949e0a3c1a1828c86bb293c14784b1070a18740bb85df0bae01c41b283d308a6126c38484df155a1c42146ca4f070a12c4147835d051a0d6c1988377001e03ea0e8ca5110aa07420b3ca4f051e00b40b3852d034e0eec418861d07721dda3c5ca510a7229223bfc16d02de175a3bbc299041515ee2ed857a8ecf1ed43e48a5e8e4b215c2ee87248eb306041c74703811e03f237ac29f0c811b861278a4f0b7a1bac0b581a700e21b821bac5ed0ecd0db61b683748dd7059c2de41f3933a207c0f9466f93d6245432c84d68c33) (q (ReplayFast.packedGroup 6 0x1bbc1c384a10bb6150441882e5141e03c40278915149612cc35381e9095a139407780890662126413a849f06e6008c161872a811f32fc663867109c637446f384b9033e1a5c0ca86d90d1e0ce45f940898b6a02241c388d9105a176c1a4836300fa0e5c45781770c3a0de40478a5f0a5203f43cf842681e329345248a510bb615042728036818f29342da88571422176c48a85410dde17c4172882d09ca12b446c8349072e05dc07c837905b2031c1fd817b01e21d9a09bca49055e294204fce5908ee1034736809e825732a434e85fa81bf35fc6c980df06b21ac2081ce6d1b1639643bc846306de37441c1820106b2058205cc8ef0af5027e6e8809e80e7294c1d883dd04aa04ac52781710411013e27b804e80d305b41be8418809f0ec4362403f817201a401f804f149a294c25983ab03e201cc5258a490bb60cd452880a594a6176c2f484f7105a20bc41885dd075613ac3778a4f070e163422985d3048203e4051c943128a082a034c069149600fc529807309ee294438783b880d301cc01f8a530172013c27b8d7717be068c654800b024605bc1a7812706b2362c2378cb118ee292c632838b03360a741a8867d0dae29242ed80690bf633a409b873b0e7a18742c7874514a101a63e28d8b1aee19f452984b30756103c271863114a238243578e951cb213ac6e48dd11bba379c23b84b9081a1c8c0cf87270c31013e039803f14a613dc0278a4b07721c3c528404f94a202e41ac8d7717be068c654800b024605bc1a781271b1611bc525838b18ee31940cd8cb1053a0d4433e86d700e600fc52984f714923a5470484eb1b92167c027829b00d2294c27b8e0909d637246c586af0716176c4da8e9519521f1431a812d067e33a42fd84e31bba037a034ccbf030e0cec2718ddd01bd013e357838b136a3a547368e591952293465e80370f8a04b429f874b0e4633a41c885fb08ea138c2068dd10642067c34b8245090e3984227835302c6109422186d9065a0c9c746403f807e099c528403f949200fc2758a50807f294452485db11de215c525803f19d2160c09b403f81720d646e48d8b1aee2f7c0d18ca9024605bc1a786d30cfa167c52485db10ae01cc4778a4f0b5e1504005812708de09b47048cb118ee39641c585f1105a00fc1238c65033617ec2718dd1009e20c425f828f0752111c27a84ef12ee0bb4340865f0cf207d403c80a2809f3a5402788ef149e215c2d78831097e0a3c24a84970cf61caa027c915036e0d046ee8298807f292470480730bb6150441888ef149e02e442b85af0d5e0e2c1ac8dc91b1635dc5ef81a31952048c0b7834f0da619f42cf800b024e11bc13684bf051e32c463b8e6d136a2454111803f0d5e26d448a822310ae176c2a0882d0be220c414784f70872029403483e0807f3a54632819b0bf6138c6e88103020a12040278497030600fa081c28f0072382472c858d083e1254191400b8246002a079c44705760a2c18582ea81bf39b472c838108f500fe6c58d7f007e396423a840d1952062406f825104e5037e72c8321084a03760cf83530d2e39842438515027d036e6bf84f11b26067c35886c9032502e603980b914a613dc52580d98d5e07ca05cc52514950296526822d0471021e7368e591be637d42408355115e0e0c6e4879280e7021c06e80730752292c52480a505760ebc147844703ce05cc0ba848f026a1c4c05c806914a102e65288a4d0bb61abc42b85f111de1d742a085b503760b942e888d912ee081c106813a80d3176c223828f097e215c47785410b5e25dc2c6855300d201e405140a580e6292446b80a5055e2942052c6ff14a21774377407381ba12fc043807314a60ec452884d504c60ccc198856f1492029439784a90172021c0398a51149223bc2ed8a530762098c46b88c281730aec147844708821bbc1c3858d05d6141c19b40a59492021c0398a5301ba0ec45288263097e0af45258a4d0d221f140f486a7016a26d435780d4813f379c0c68321020501ce0398525149501ce0398a4d0d2228445258a490f8a029448d8a5110ae00dc34481d10d4e027c10f40a580e6293452487c50bb608b406e80871496111c14782bb0d22284425f81e70d5e26d402d8135025a02940ac83ad0562072c06c80f90fea04142d480f30b1a086c564843d017101ce5258525010e037452480db14a223bc42b828f05762ae41d885db149612fc21d86690a8216bc2c189770aa615f429b82eb00720c3416280a300f201cc0d2837d0266168c01183db046e08f4114841b04a60b6a06dca4b0a4a292404380dd097e0aec22380db0bea13fc2c6843d14a2215c37740db922a037404381e7026a0aec52584470d5e0c9414783e1097e016c4da8a490bb62944507851301e6001606f80db000903ce07e82f1020a06943ad404b8bea012a05cc2f101fa02e4313409f816a163c1b5809e81c316ac12d40dd949e29242758a50800b1fe406e8004814706bc0da85f50ea5021e0b48a5302aa12cc5288a490f8a16d404383ab039a1bfc1ff8a4b0bba1abc2ed88ef09ba1a4c35382e51186028c32488d90442183c342850f01e60fda043ca5102aa29242da87c50d22286c52586af010e176c47786930e46149c17884f904f20f342e280e0831b39b46f9848106aa13f42df415582aa26d452586af133a207c4c3415582d2) (ReplayFast.packedGroup 6 0x8c5ef81a31952048c5278c6502fa0d3c658828f062a37246c5814102da05ac2b98ddd1d2a1c4c37684a109da13cc11284cf06fe07e46748cbd08b21b4c663846f0ce209b452983ab008e294c14782471cb20c3c1f6808d05ba1952023c305058e0fbc2b1403d88121134085401b807e002c0178a5308d2008402283110046293c525828f0282294400d80270bce292401e84a106660e1c38085c3022e293441781d4803700fc005802f14a6013c74a8a4f1bba2944704802117be068c654812318ca05f41a78a4b062a006c00c84bf1b92362c72c8ce908b21b4c237826d14922fcc2ae88ef0af6022427183811ba211dc6f3840d0972067c1228e6106a60cac393841d0f121b643478339197a07340528700807b07b401e402f801600fc0a08469004201141888023149e292c5248a510bb60c4414782af0eba17c42a08387106220b434080bb007200bc22980f7020226d439a4023852e0ae418240218042294c0058a49007e176c011804700921aa40e640499496294c526804f00c1011e0108a53004637745288481149238245ef81a31952048c632817d069e0d642ae8dc91b1600fc72c8ce9009e11643698e9508de09b4239840d017235dc33e859f09e2067c1228e6106a6379c6e884e301122fca011ca490bb6002c52784bf0042294c1d5840f007e11a416b857101f604c414a804d080e29442b386cb1499008652480210016293c52584bf007e008c03c8243149a093c0ef81a914a2011c2ff875c8047176452584bf0486293401183ab14a223bc42b85830cd1008e16b8469081e03ec5288295056e17c42038129004619a2010c00b007e29240108a51149e01e400f84bf0eba17fc1bb8047013e2934127814503ad0086528803f0016293c52480731aee0a3c02d8e9505ae176c7048dc906b2362c5ef81a31952048c632817d19d21164237826d069e1b4c0a08cb10aba12fc1238e590eba17c42a08857070e20b40248087004207f4099840f07b6246c22684510a56293465f824f027a331c16486711bba134c0c88068810f37241ac8d8b034632a40918c6502fa1164237826d069e1b4c2708bf30112021a04fc85714261a9a043cddd00d10126527828f08d201341df84a1009101ce1578a5080d30e0406d405b888e1df2026c3ab149e12fc207828f03d6069407d8295060a07b416384a080470a1c11f400b9492002c2758a50801729440118073149a2f7c0d18ca9024631940be834f001632c43b1818f0cd637241368a4f097e0a3c0268a531492176c7048cbf198e0a6c1ac8d8b055e1d742a0885711de19a46bb83871062160c33e8ce90b3e19c42718ddd010e3a542238439130225dc176865f03ce016c30587148047294401f8073149a2f7c0d18ca9024631940be834f001632c43b1818f0cd637241368a4f051e01345298a490bb6382465f8cc70536292c1ac8d8b055e1d742f8854110ae23bc3348d77070e20c42c1867d19d2167c33884e31bba021c74a84470a6226044bb857d0cbe13a41d38023019201a408085d0811f13942914089995231940be8cb1030a04aa043ce5908ee103473680871ba213c46f380dc80fb1a443e2863680e729440268a531492176c2a0819d14a501360268a4909d62942026cddd14a202246e48a4f00e62f7c0d18ca9024631940be834f1962292c25983591492362c01f800b009e085c74a871b1c1235dc093846f04da01845268cbf0ec60a6c27f85a3198e06940478a51009a1ae438d88ef0f32176c24b8915141e215c2a0875d06f216bc2c18831069205744ec80bb00fa1ec407586e90c5e09c2047c0df067632a4525803f009e018465f855d18ca2f7c19c8bf280c3294447785db149e0a3c25987bb03a201840ea873b01fe20bc1b487850bbe0e1c22984a10b1207b424d867a811329246e4807317be068c654812318ca05f41a78cb114960d642ae8e6d1b1600fc72c8ce9009e11643698e951c1211bc1368a511bba02e46bb867d0b3e022414d808f08c63744271867101ca2fca047c03f1492292c039804f14a223bc2ed8a4f051e12cc24a8497122a215c2a085af106219ec12040899cb2382423b840d01723a542598cbd198e022424b80c68113118c6e884e30ce21e2410081fd07f21c9c1c1879a80e7292452884eb06b237246c58ca917be31940be8cb10346048c1a78a49149600fc044808f01de1d8c52680730e3635dc33e859f0016063c335826d1d2a32fc663829b14a237742ae8e09013e138c19d833917e503be527828f0bb6294447787bb03a2018419f873b01fe20bc2ef854505460e1c1b4408f9492294427583591b162f7c0d18ca9024631940be8ce908b211bc01f804f1d2a0d3c3698089149215746e4826d011e03945f9408f9bba29446c58e09017235dc33e859f013e138c338878903fa0fe439381028113292404484eb14a102267048a49007e022412c8ca917be31940be8cb11496090c65f8cc7149a0a6c0d18123069e1d8c35c85d9001604dc6bb8127122a15747368e591b9229446ee885711de1bbc172858311b2057402787b11d2a0de42d6869f02121e1a044ca511bba03c414d83591b162f7c0d18ca9024631940be834f001604dc6bb812708de33a4369867d0dae00fc0278e95196229242ae8e6d1cb238242758dc90b3e023c5288a49007e13ac527828f10ae))) (q (q (ReplayFast.packedGroup 6 0x294c27b823b00c216e205dc6e5014902de32c8580806b00d41f4409f8d5e26d4091409d94a60ec4134826b06660cc40e4870a812712c40d3851880c30d1c11540558bde31dc5258c65071618fc29e404980920274524404994a2046404985b3149e20fc52580610152012430e8054813b294404e853881272934049809d1491024e0498a48813b294408c84b7001e13dc4da88ef0bb60aec04e869914961e8408f86af064a07bc223828f0762029c13188c3087a154c25183a70af212144ba81050189027652885db11de17c412b85d104be292a049ca5109d6293a03cc15f012501ce2b7822a8093234c02440398ed61562017c4f1005e0d5408e400f801e002c0658a4a801f003c5288a4b00e61cc43998a490c3a00e2039ca49001e1e5c2f3856a80ab0a7c09480f8801f294408c800f0b66286c09389b50d2202ec25b8055051e01e448d8919122a245c14f861d02361b94525809f0f42039c2a585bb07920ff42bc856700e6167426d80fd0b3602dc31488cd0c9e030c2878969021a1d343a882270dce0fd203cca51001e26d42d98a4b01521abc30e898280ab294400785b3072a0f0402a407387e60fbc1f584010bba171c13082fe80ab240c50d85b70b9a0c0c1f887fd12520b9a024c5e500e5011e03c8a48801f003c06c8a4a808b20c4390403991de171c2c785c4801f027472c8d7706b2294408c8039149233a45ef81a317e61574088827b0da632fc6328045149629343ba810b0e92049c007824f008e054431584eb1b92176c4778e090d5e0384024870f00aa0c6c14f40499b16144435980e5009200bc2068e6d033e040c392802d0242377437786931bce191c307835307fa0e42024cdc91bba012204ec0cb149501262cf80eb081a1acc078802f1bce01241c1404789d6176c47787a1023212c41478915141e215c24b848b008e095c2a085f10b5e114c416861d06ca1cdc0bb8659013a079427d82a712920c62024c19f09020422023c4eb0bb623bc08c8857092e12542a085f10b5e20c44168659085a1c2201ccce917be068c524855d17e604440a88d7704f61b4c3158a51024e011c526811909d6372470484b11bba00e47368a4b06b232fc6328393008a038c3ba86ad0092362c28886b3005e067c0d080dd0196396206ec6ad0a2203fc3598e811d0600bc6f3896d0842067c39381088093209c02440c58a26001407e4047824e2924525828f008d01264d982e30c221902023c72b08a624544da872b0eaa19044cd8993026d003e52580d9001d00e61d581dc801f292409d8a4b14a204643d086af136a2f7c0b78c77024e33a447781230bb60d6400789191bba382427580391062163c1bd40399b922464095891b17be068c0a8827b0da635dc31580cb051e12c472c86af071631940cd86c701da175c2ef867a801f29441ac85db02762f7c0b78d77024e292c065828f149a39643d086af071626d463b898b13060de4111800f1062362c01c899b0bb623bc3d086af136a10f42d7836909821c9434682ab098a1b3c1b58967018a07ec0e9403985d6154c01c8049008e041c6e48e0919d22f7c0d1827b0da619f40a8862b0b3e03742068ddd09e2067c01683531bce1acc28886c718ca066a076c973104e362c33e859f01d6103417a839101d904ee5258a510d5e26d448a825f1306187412b8a48826f176c41688310f42097c10286590c3a1654312864b0c920a4c26e825c825710f41b440f38f0203ac078840d1b92120c1aa80f281c7038c356869d0d8d01562db800f0d7e0152084c353021204aa070ca490c8a0382095ce590059049e0938a48825318d41d587fd143626d4137858b05ce0a4420883e081db144435984f11bce067c1a9802d8dfa1e34076802d02c503be4c58987105e0a7a016c44301de00b41238e6d0a15049e52784eb14a1048e18f8acf02b1040e526824f039d03fe33e85110f0203ac07f840d1b92120c1aa810281ff1acc072802f01fd02e647785db0aea026c05c40f18f021acc072802f01e104766e486b2822f292c1b5867501f903966ee80e481ff103424180fe8217176c3a486ad0f02372428888d30d42362a078c40d033e03c2084c6db090e03b40b18443056a03ba079c4f101da067c079816281e31a5c2d380f101de147a081c4f101ff03b40cf815b01e71a5c07784428093153c024402d9d1e00b2078ce8d088903be746802c81db3a5422740eb8dae11da072c47108ed038e136847681bf1b5c23940dd8dae11d206dc0f308c9034607982cc814f283c05340c9835a294a063c0ed1491002647c8008817726e40bc40b98e661742052c8d706bd01862d98a4f107e234c52587a10b4227ec0308999014a078417b82030d3603e404e8702814b293c4fd814c813f151c2ab811c811b0b2c52740898f42234c52785a102ae0bd407140878ade0eba03cc55f0295018652587a100c101262ad804880e7152c26440698bce1d1c31040618d76181202dc63301a90136529890b073d012632383130745011e2d082ce808b09dc663403f8d7e104a01ec81f03fd00be37984b880471adc2844021813e2942005ca4b001626cc4138021149223cc2ed831b0046294c27b86728047190448c80d08043002c1338a50803704c41e7400b801629242758a508017006c704803f001611a40108311007a00bc52983ab008a) (ReplayFast.packedGroup 6 0x1d8452540278002003c11d8a4f00f612741c2828f0082125c0d3856905aa18e401880290076034a00dc01b14a21db4524401b80de00040078015149e01ec2598831103e12741c2828f0cba0ccc2b4823b0542014404e8070802b29242758a50802720b430e86df10d60ed2003c06506c1000652884f7000e002c0008a4d0026005432b8857149216d447785db0732185446140158bee29242728540802729240008036800f292c5288001149a215c0cb8a51149a29243e288ef0b6a07440c0804701ad00065248007000229440058857120a283c34488ef0bb60384525836b120a0f1c35786a505e219b42fc808c80030ec411d84f7000212bc0098a4f002a2944507871d0d0e1b0c525802d136a048a00ac71d09ee025c11d822b149604543a5805f136a048a009ca5110ae23bc00980110121004e27b823b00de06c4000801b09ee004c0b980148037006c00681750029006e25b80f7034e01ac0e184a6802b005400e4001847601bc05980b1000212dc03d8a5110ae23bc04880708003009c3328a4b0bee001c27b8a4f0e3a015c00d80010b7a294408a88ef010600cc22480f880af08ec27b866500ad0246528838500f612dc00b865d01720afc252828302a60d9c45081aa80672944507820b02a600ca041ca51141e1c74343868d123e1a241b589b50555005627b8027012208d2003c015149e1af4199865d000d01be002804880b7062c0fb4015802a292a02bc01b00e5005600a80830e3a01bc40f8a51099e13dc1de85010cba050c41883af088e001c4c0817502020ccc30e866d00ae016c05b83a080df293452884e50d45015e2598005018601d41598414802b020c41884f7001612cc11d8005002a0ebc4bf8981000e05cc0ba810100de187409a83b7149a024c02b408394921544528405f94a223bc01c4057949229444778a4f1096187a01cc51b14a1006e01c80b1000e0aec27b80b301620b4c10c8091007218e40028447096604c429d86530036059402f80570106051a01cc447057602cc05882d3043213dc21f80b301620b4c5278543007102460af8a4914961ae45288857012217cc2c1863a80a7293c1c282bb0762111c147856301d2014c1ad4073845e16f40b982d4808319740d9401f94a6072c1ce401d847601ca00cc019003a007c02040c384760f5c1ec828500de03da05cca4f034e196a05bca4f13ce0782032c065079502a64ed8a528147215c52940798a6a17d403c8230813b0694215409b94a226d415e81230e96143204cca49149a16d417d834c812f057c3df81d8812323bc528407d812201f202dc09100b5023648289b50c3a0872044c5f70be608ba043c005047604cc333407794262942038c59101ed002e024800a80b7293c528883f11a6012400580970132023202ac71914a100d64778034807f113410840358bb61552016c6ab0f7e1dca003c4f7010d0016528802d141e215c01f89b5122a292c357822304be149402a8005106220bc416861d0cde02dc0808a4f09860e1414780c30a420d0c00e8a4900ee0f9447785b10749001601680071496245412f800513d6135c39c8a49141e215c35789b5122a23bc2f8854102ce10141f887fd0292219c44b85ab00b5001602a803f005a24545258007136a19041d882bb141e1abc1118525149e01c41c2828f0ac6121413f865f000a0414524831306d603540628541159e00d201fca4b005a00fc4f489b5122a1abc4cc874f10ca1ce42bf8a50802b1974142801480e3293c1df84f7010e0ccc038405582322942022c609041d00e622382bb050a00cc179834a806b18b41e840338cba0a1413e402d805a29242f98a5111de026c05c861b06d100b604e802d0196292a017c83f0d0d00b61ac809d000e33a40548c7700722944632812514960e2c07a85590ada1b4c0a8828f1cb20e1470480891aee18ac52480351b1619f401984811bba037c2068bf300aa14443c0802f033e00b41a98de70d6613ac6e4403399d202a40038c77013a00e45288c65024a292c1c580f50ab215b436980891aee0e141478a49006a362c33e88ef0d5e26d401981510c560d6452984b11cb2382420f804510622fcc02a85111bba03cc73683ab05be114c11180a301dd030e258858d0a42126a022c9b50d5e12c414786410b4a1c8448b891909be060408985df06c900d604486af104e15941ba870d0e420c4c14f803505c100ce1a18045006502a652580071492294435787c5136a1a4450d80a903a2027c3a5812d0d3617140f482268113207c26c403994962944527803913f61abc4cc80888073292c5278a5109d600e400380c319d22fd402a40399bba293c52880c31b8e02740038e5919d20eec6c5835909d60d547048bf50ac217bc01c81510ada11bc369840307021034278819f005a0d4c6f386b30a2203646bb4055997e293402a87748187030c52540d9903e1362061ca51013a293c4da80a90b66187439f85b311a61b9410a409d94a613dc04e83c3078a10ec31c409d81b2030c04e8a4d0576294c27b826b098e0e14223828f07120b0417682d10cc20c340b982490b79027652980d909ee02745288539149103665288a4f09d62922044ca4f107e0222061c81f1496036452780c314a10366467867f080a2922061c81f14a612c426c84b50b0a185c48b89190bba2924477875880c3)) (q (ReplayFast.packedGroup 6 0x2942000c0010056292a000c00100120e1400280750a3a034400b40038006002c5284003802e0004004801b00ea000c23084571062001411d84470866207c21b8431006e016c11581b5017e02f40688643025e0b52001c82f000e1874416881f10620034527800100122944002801f0022130c06782b31492005c004800114a223bc00d8075047600c4525802f01f6230c00185f7011200a423e815f0e4500360048a51001a003c1c2828f14960bac0bb89b50445001e2f0808b105a2944003843d0dbe2922003c02d14a2001c007c00900020c2c188800504761524261801c800f0004004881f14a220c4002823b0066005401180ab09860a0400c82b301a2001c524886911de230a000ca4d0072292401d803d000e00940138a510042003c000801314a50096524803b00722934012800f14a100f601d8a49007a003c528403d807229344bf80248077176c524403780120e3401b40398016294201bc4bd021d00260048a48806700040e3401b8002006a013c001004d00b60008600804b0004012402b800201aa014c0010071007e000801e804300040104023800204e200ec00107390056000866880230004183400f8002015a006c001029d002e00080a28013000452880650092004425f828f001e111c0068a4d003a002422f83a9001604d41ae83e705ae0fcc340802b0622084c182400b8002002c008800d149a292c4cc8a51002a10f4034401d8576003a00ac00f0576012425f828f088e1a0400e40098002003c005803314a2071c0048015004602a4016892f126a0bf42c9868d0ffa0c5c17280571302092c52540238002002c52881c70a99007632f85370096083a00ac00101462942008ca5109d6293a006c0010016294447785db0146071c026805f006e00ec2e8400194a229242758a490bb6293c0148011000229240148a4f14a223bc037800d0b6a011c0e88691143617f404c866304760052006c041149e00a41c2801700de2934006823b0051003606d81b0800301ec25b801709ee08ec0588073001a057c00b84f714a2292447780010b6a031c3488a1b037e0fdc0578023095607a43fc852f04c50036526803f001a02cc00e4029802e0ec40218a4f008a013c52880a1096e00a41988333007a005c000856f1496240c1e386af00e20152027c4f7002d011600b84f70105010e5248a51007a293c0008a4d0f8a031c3488a1b008a292c4cc8042808b000425582fc8087292c357801709ee29441de82630002020c0508a4d0f8a1a4403e86a703d202d408b40418002292c35784d0807f01bc11d81b1002e01040de85bd00e605cc1e18058807b292447780e0805f235446780d0802b078c0d840019496005c524804f00de294427b80a70576111c1d88001149e20fc01e84b3001623bc017809f002a07140af87c50006022452680430da21dea00ac6af013500060008017076200fc005806f00f600f4259844703ce0e1414783e102620aec07480150016005c2238a51058202b45244015834e172403680148003005c005807b008a12cc1d8809700020cc416a403f801601bc03d803d036a001c2598052807b08ec0054031888e1b4200bc007149213ac5284007801e293c037807b097e00c41c2828f0ad2001c00884a1002e08ec022805100c207b404e4017800e003c03c8a4e800f293c0438a4900de003c0188a4f051e0e1401e8343007e18042b484bf00f608ec05b866700a2005403f8135034a070429b801706e211440108a4d03b609240608031149e003c1c2853708a6292c147856900c61abc303831d0612001c0408478807b292c3008831136a1902018c03d001e293c525899d14a202940188135012500f6525899d103e1abc181803d004e02ec52840458476030a012c82d004a023a018c60d0089001e527800f070a292c35c81c1000e1e0c38240258116021403b400780360e14037807b096e001c2ee833106660a241ad8067004a09843b8838f05d200c407b823b00b9009600d838500f612dc144835b00c601b403380070666009400d838500f612dc144835b00da019c003833306620244418881f05d214dc046803108a603dc36183d512361a0c04a409180360e1403d84b7000e29442ef88ef1491009618083091062009452589b50d720ecc048842907c9025609883de8123261c36686f90da9023621184350a6d006e5258005011a293404a8601003626d40358a4f01720874048861d02fe294205cc2bb0016161c1c280db019902560648a50802f0aa452740118022005c05c4079847600141504071891a01e2030c00500e1015602a800a80030004030407780ee0cba047c077011d01f604a807c810f021c00740c3800a017205bc0050a2d02c60028516812f000430b4075800a01d2049c0050aed00be0178a50800b0014024401b8036294a01cc03914a5023e0478a5280ef01dc52940218042294a004c00914a502460cc8a52811b184c529408380021a62035c52514a501a63ae8a5280cb0abc529405f8be2294a02cc0010411015e2a08a5280830004233403d854a294a01dc74114a500de3a18a5280672414529402d93c2294a014c0010735009e4918a52803700044258a5100d20be200ac0590ded00060378001001e0054527807b003608ec150805d004e00f4037801500360004007823b149e0a8403d805d004e) (ReplayFast.packedGroup 0 0x149200045278003006a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000880080000000000800020000000000000200440a0000824100040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000880080000000000800020000000000000200440a0000824100040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000880080000000000800020000000000000200440a0000824100040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 44, 50, 53, 59, 77, 79, 86, 90, 101, 157, 175, 219, 231, 235, 250] 0x4000880080000000000800020000000000000200440a0000824100040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j15.mp hpred)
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
    exact (j14.mp hpred)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
