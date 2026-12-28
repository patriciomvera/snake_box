import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ba1742a84d) (leaf 0x122894))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1e23bc758af)) (.fork (leaf 0x15226444809) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ee35c69857)) (.fork (leaf 0xe21bc3384f) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xee19c1b827)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da3746684d)) (.fork (leaf 0x1ce1bc34867) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xf21d42a835) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ee3cc738e3)) (leaf 0x1822c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ce324638c3)) (.fork (leaf 0xe619431823) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf61dc3a873) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe214426811) (leaf 0x2023f44087d)) (.fork (leaf 0x1da2f45688d) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ae35469893)) (.fork (leaf 0x1d61b435863) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x12620c09803)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e23a473869)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xc157b2f4)) (leaf 0x17e2dc59837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 4 7 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x10aa13) (leaf 0x124898))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x2023c4768e9)) (.fork (leaf 0x19a2744888d) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1b235464859)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xde19c27847)) (.fork (leaf 0x16e2bc538a3) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21a433865) (leaf 0x12b826))) (.fork (.fork (leaf 0xca12422843) (leaf 0x85)) (.fork (leaf 0x17627c4d893) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ee39c638a7)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13a844))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb8569236)) (leaf 0x1762dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1d234464889)) (.fork (leaf 0x1ca19431845) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1a62cc49883) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1d6394718a3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x114e22442))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1de2fc5782f) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ea35462855)) (.fork (leaf 0xfa1b435865) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x14227c4e891) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1021fc3785f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xc8589310)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 6 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xfe17c2d84f) (leaf 0x123896))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x19626c45883) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23646b8d5)) (.fork (leaf 0xde1ac2782f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ca2b452825) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1de33c6584f)) (.fork (leaf 0x1ce1dc33863) (leaf 0x12a824))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023f4768dd)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1da39462865)) (.fork (leaf 0xf21dc39837) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xb4561234)) (leaf 0x16e2d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19231c62889)) (.fork (leaf 0x2c43883906a0cc18c21022) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1a224446889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023846c8a1)) (.fork (leaf 0xf61cc31853) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1be35c4f897)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1b235469855)) (.fork (leaf 0xf61ac3182b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xa212422809) (leaf 0x13a2340e80d)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1d638c6586b)) (.fork (leaf 0x10a17b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xc4d82302)) (leaf 0x1822e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 49 [51, 53, 57, 33, 17, 113] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1aa324628c3)) (.fork (leaf 0xd619c32863) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fa3746a89d)) (.fork (leaf 0x10c16f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1b235c2c857)) (.fork (leaf 0x17a2c4568a5) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c2344678c9)) (.fork (leaf 0xf21a432849) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x79072)) (.fork (leaf 0x1ba2f45089d) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021e43a869) (leaf 0x13b846))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xbd5732e4)) (leaf 0x1141b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d633c658c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ae2644b893) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e639c718a3)) (.fork (leaf 0xfa1d439865) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1de3ac678cb)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1b43284d) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1422741081d)) (.fork (leaf 0x1422744c821) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1da3ac668ad)) (.fork (leaf 0x14622c41803) (leaf 0x13666527e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x121812)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 3 6 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1822fc5d8af)) (.fork (leaf 0xc217c2b81f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1de3ac7386f)) (.fork (leaf 0x13623445883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ae31c4b857)) (.fork (leaf 0xde1ac3384f) (leaf 0x105603262))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1be3446784f)) (.fork (leaf 0xee1bc33863) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1b22644b889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1ea3b4728c5)) (.fork (leaf 0xea1942a835) (leaf 0x11de34270))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xb255d2b8)) (leaf 0x1e22c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ce33c638c3)) (.fork (leaf 0xe619c31843) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16224447889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1101df)) (.fork (leaf 0xf61dc39863) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x109151) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d61bc35863) (leaf 0x12e82c))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1322240c809)) (.fork (leaf 0x17e2844f88f) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1d239c54869)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xc357f23c)) (leaf 0x1ee2fc5b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 5 4 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1a632c61883)) (.fork (leaf 0x1021842e821) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x15e2444788b) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2402803002103c0700c010) (leaf 0x1c23746a89d)) (.fork (leaf 0x10116f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xba16c2a853)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d21a433865) (leaf 0xf15db256))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x5602c)) (.fork (leaf 0x17a2744d895) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1021e43b875) (leaf 0x125643484))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xba56d236)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d633c668cb)) (.fork (leaf 0x1ca1d432845) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d639c718c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1be35c678c7)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfa1b43582d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xba16c0e81b)) (.fork (leaf 0x1822844f891) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1da3ac728cd)) (.fork (leaf 0x2022043e861) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xca58d240)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 8, 48, 80] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 7 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17e2ec5783f)) (.fork (leaf 0xbe15c2781f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1de39c5786f)) (.fork (leaf 0x15a2744688b) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1b235c4c859)) (.fork (leaf 0xde19c2782f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xba15426845)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1ce1bc33827) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023f470881)) (.fork (leaf 0x13e2744d81b) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1d239c638a7)) (.fork (leaf 0xee1cc33857) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xb6565234)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1a232462889)) (.fork (leaf 0xd219431845) (leaf 0x12789e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x340580a012223846010) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61ec39833) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1da394568a5)) (.fork (leaf 0x17e2c45782f) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ea3646a855)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd214424809) (leaf 0xde13c1780f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xc6d8623e)) (leaf 0x1101b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 6 4 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1aa334648c5)) (.fork (leaf 0xe61ac32863) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1e638c69873)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021c437831) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe214426849) (leaf 0xf61cc35863)) (.fork (leaf 0x17a2c45682d) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e234467851)) (.fork (leaf 0x1d21a432829) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x640a813024043084)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021e434839) (leaf 0x12964b276))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xbf57723a)) (leaf 0x1ea2d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x19a32c4684d)) (.fork (leaf 0xde1a433863) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1ea1d439865) (leaf 0x1378be))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1d239c728e3)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ee3646b857)) (.fork (leaf 0x1da1b42682d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x15a29416825)) (.fork (leaf 0x1822844e821) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0x10f1ed)) (.fork (leaf 0x18628c41803) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xce595242)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17a2b44e83d)) (.fork (leaf 0xc217c2d84f) (leaf 0xd159b244))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1922a444809) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ee37c6b857)) (.fork (leaf 0xe21bc2782f) (leaf 0x131832))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1a233c6588f)) (.fork (leaf 0x1ce1a433847) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x112a23)) (.fork (leaf 0x1422644b889) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d239462865)) (.fork (leaf 0xfa1d432835) (leaf 0x138840))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xb155b2b4)) (leaf 0x1e22c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ce35c648c7)) (.fork (leaf 0xd619c31843) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x12223c46889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1e61ec3a873) (leaf 0x110619268))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1da2b44682d) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e635469893)) (.fork (leaf 0x1d61b43582b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x18620c21803)) (.fork (leaf 0x14227c4d897) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1f23a473869)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x11e88c)) (leaf 0x1ee2dc59837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1c631461883)) (.fork (leaf 0x1021842e859) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023c4768b1)) (.fork (leaf 0x15a2744680d) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1f23646a859)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xd219c32849) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xca13422843) (leaf 0x87)) (.fork (leaf 0x1422744d895) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ce31c53867)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb956b236)) (leaf 0x1e62dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ca1a432845) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x13a2644a893) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e6394718a3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x115623444))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1ba354668c5)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xda1ac3282d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xee15c1b817)) (.fork (leaf 0x1c22844f89d) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x120890)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17e2ec5789f)) (.fork (leaf 0xfe17c2d81f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1de39c678af)) (.fork (leaf 0x13a2444688b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1bc3384f) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1722dc1c837)) (.fork (leaf 0x10f1a5) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1be33c6384f)) (.fork (leaf 0xde19c23827) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13e2744d88b) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1dc39857) (leaf 0x1398c2))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xb5563234)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b232463889)) (.fork (leaf 0xda1a432863) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1a228448889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d639c728e3)) (.fork (leaf 0x1e61ec39863) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17e2c45788f) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1d61ac3182b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd212422809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1021f43d85d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x11f88e)) (leaf 0x1f22e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ca334628c3)) (.fork (leaf 0xce19431843) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ee3cc59873)) (.fork (leaf 0x19e27c4788b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021c437869) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd219c32863)) (.fork (leaf 0x1622b45282d) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c234467891)) (.fork (leaf 0x1d21e434865) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xae12423843) (leaf 0x610a212422843084)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021e43a839) (leaf 0x128649276))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x11d80a)) (leaf 0x1ea2d459835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e63ac718a3)) (.fork (leaf 0xea1cc32855) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1ea3cc6a8d3)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1da1b43284d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x7a0d416825)) (.fork (leaf 0x1c22844e891) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14624c41803) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xcd593242)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1822fc5b89f)) (.fork (leaf 0xfe17c2d857) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1fe3bc758af)) (.fork (leaf 0x13623c45883) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1bc3584f) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x720dc1a833)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x19e32c6384f)) (.fork (leaf 0xde19c31827) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b22644a889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ea1d432835) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xb355f2bc)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe61ac31843) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23d4798e5)) (.fork (leaf 0x14224446889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023846f8d1)) (.fork (leaf 0x1e61dc39863) (leaf 0x11161b434))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1de33c5788f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1d61ec3786b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x19222424809)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x10317b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xc3d802fe)) (leaf 0x1ee2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1021842c821) (leaf 0x12581a))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x15e27c4888f) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x10616f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe214427849) (leaf 0xee1cc2b853)) (.fork (leaf 0x1d22a453889) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a233c66891)) (.fork (leaf 0xe21a432829) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xca15424845) (leaf 0x6704e)) (.fork (leaf 0x17a2844e895) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1021e43b859) (leaf 0x126645274))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xbc5712e0)) (leaf 0x3643c85b0b416628849032))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d6334658c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x128820))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d639c71863)) (.fork (leaf 0xf21d439865) (leaf 0x11762726c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21b43284d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1822844e899) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x20220430841) (leaf 0x13f84e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xcb58f240)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 3 4 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 7 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17e2dc5789f)) (.fork (leaf 0xfe17c2b81f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x114a27)) (.fork (leaf 0x19a2b44688b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1c23646a899)) (.fork (leaf 0xfe1bc2782f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xea1942a845)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ce19c23827) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023c470881)) (.fork (leaf 0x1762744d88b) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1de39c71867)) (.fork (leaf 0xee1cc2b837) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x11b806)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d232462889)) (.fork (leaf 0x1ca1a432863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16625c49883) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1e61cc31833) (leaf 0x114621440))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x17e2bc5382f) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ea3746a855)) (.fork (leaf 0xe21b43584d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x13a2540e815)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1021fc3d83f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xc758730c)) (leaf 0x17a2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ca354648c5)) (.fork (leaf 0xd619431823) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1e634c59873)) (.fork (leaf 0x15e27c4780f) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1021c428831) (leaf 0x10e615428))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023c440871)) (.fork (leaf 0x1da2c45682d) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ae354698c3)) (.fork (leaf 0x102169) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1d239c72869)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xc05792f0)) (leaf 0x1722dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1da3446684d)) (.fork (leaf 0xee1bc34867) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1da3a4728a5)) (.fork (leaf 0xf21d432855) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ea3cc728e3)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1be35c69857)) (.fork (leaf 0xe21bc3584f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7e0dc17827)) (.fork (leaf 0x16629c51883) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1131ed)) (.fork (leaf 0x15224444809) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xcf597242)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 4 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fa2f45689d)) (.fork (leaf 0xc217c2d857) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x19226444809) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ae34c4b857)) (.fork (leaf 0xe21bc3382f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x620bc1682b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1da3344684d)) (.fork (leaf 0x1ce1dc34867) (leaf 0x129822))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3ec3f87c0f71e43585b076)) (.fork (leaf 0x110197) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea3a472865)) (.fork (leaf 0xfa1d432855) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb0d5a2b2)) (leaf 0x1822c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe61ac33863) (leaf 0x12681c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x11018f) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fe37c6789f)) (.fork (leaf 0xf61d439863) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x2023fc4087f)) (.fork (leaf 0x1da2f45682d) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d61ec3686b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x14620c11803)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1f23a4738c9)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x11e80c)) (leaf 0x16e2cc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 123 [124, 121, 127, 107, 91, 59] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x19631461883)) (.fork (leaf 0x1021842f851) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x2023c4768d1)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1f23646a899)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xee19c2b847)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf21a433865) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x7)) (.fork (leaf 0x17627c4d88b) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ee39c53867)) (.fork (leaf 0xee19c2b837) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xb8d6a236)) (leaf 0x1e62ec5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d236464889)) (.fork (leaf 0xea1a432845) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1e6394718c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1de2bc4782f) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ea3544a855)) (.fork (leaf 0xda1ac3284d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1822844f89d) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1021fc3783f) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x120810)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xbe16c2781f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fe3bc738af)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b235c6a899)) (.fork (leaf 0x1de1bc3584f) (leaf 0x107607262))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1722d41c835)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x19e32c4784f)) (.fork (leaf 0x1ce19c31827) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13e2744d893) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1da39452865)) (.fork (leaf 0xf21dc2b837) (leaf 0x139842))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xb4d62234)) (leaf 0x1e62dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1a232463889)) (.fork (leaf 0x103163) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16228448889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf61cc31833) (leaf 0x13583a))) (.fork (.fork (leaf 0xb615429843) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622bc5382f) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ba35469855)) (.fork (leaf 0x1d61ec35863) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb212422809) (leaf 0xda1341680d)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1021f43d875) (leaf 0x13065927a))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x11f80e)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1aa334628c3)) (.fork (leaf 0xe619c32863) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15e27c4788b) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021c43786d) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe214427811) (leaf 0x20238440861)) (.fork (leaf 0x1da2c4568a5) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a233c64851)) (.fork (leaf 0xf21a432829) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2102202402803004)) (.fork (leaf 0x17a2744a88d) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021e43a859) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xbdd742e6)) (leaf 0x1722d459835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1d633c6588b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16e27c4c897) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfa1d439835) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1b235c6a8d3)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1be3646b8c7)) (.fork (leaf 0xda1942682d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x14227c1081f)) (.fork (leaf 0x1822844e891) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x18622c41803) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x121892)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1822fc5d89f)) (.fork (leaf 0xbe16c2b84f) (leaf 0xd259d338))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x19623445883) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ee35c4b857)) (.fork (leaf 0xde1ac3382f) (leaf 0x105e04262))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1de2bc3782f)) (.fork (leaf 0x15a29451825) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1de3446788f)) (.fork (leaf 0xde19c31847) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1422644a889) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1ea1d432855) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xb2d5e2ba)) (leaf 0x1622b454831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe619c31823) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1a224447889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x2023846f8d9)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11161b268))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e635c69893)) (.fork (leaf 0xf61bc3582b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xa212423809) (leaf 0x15222414809)) (.fork (leaf 0x1be2fc5089f) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1de3b47586b)) (.fork (leaf 0x102a03) (leaf 0x12de54278))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xc357f2fc)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [23, 55, 87, 119] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1c632c61883)) (.fork (leaf 0x1021842c851) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x19e2444788b) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1c23746689d)) (.fork (leaf 0x10416f) (leaf 0x1338b6))) (.fork (.fork (leaf 0xc214427849) (leaf 0xbe16c2b853)) (.fork (leaf 0x1622a453889) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e2344678cd)) (.fork (leaf 0xe21a432849) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xca13424845) (leaf 0x5d03a)) (.fork (leaf 0x13a26c4a81d) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1021e43b869) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xbbd702de)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x19e3346588b)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1aa2744c895) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d639c718a3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1de39c678c7)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xda1ac2682d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1c22844f891) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1da3ac728ad)) (.fork (leaf 0x2022043e841) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xcad8e240)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 7 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1be17c2b84f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1fe3bc678af)) (.fork (leaf 0x19a2744688b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1de1bc3384f) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xda19426845)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1ce1dc33847) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023e470881)) (.fork (leaf 0x1762744d893) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1d239c53867)) (.fork (leaf 0xee1cc33837) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xb6d66234)) (leaf 0x1762d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1b232462889)) (.fork (leaf 0xd219431825) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16625449883) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1ce394718a3)) (.fork (leaf 0x1e61cc31853) (leaf 0x11462126a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1de39c578a7)) (.fork (leaf 0x17e2bc5388f) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xe21b435865) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7a0d40e815)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1021fc3d86f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xc758723e)) (leaf 0x17e2f45d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 6 5 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ca334648c5)) (.fork (leaf 0xd619431843) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e638c59873)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c237c6789f)) (.fork (leaf 0x1021c434851) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1d239434865)) (.fork (leaf 0x1da2c45688d) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1a233c48851)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021e42c839) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xbfd782ee)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1da344668c5)) (.fork (leaf 0x1ce1a433863) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1da3a4728c5)) (.fork (leaf 0xea1cc2a835) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1da3ac728e3)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1b235c4b857)) (.fork (leaf 0xe21bc35867) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xea1941a825)) (.fork (leaf 0x1c22844e821) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1121ed)) (.fork (leaf 0x13224444809) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xced96242)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 4 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xc217c2d81f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1de3ac738af)) (.fork (leaf 0x11e23445883) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee35c63857)) (.fork (leaf 0xfe1bc35867) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1622b41882d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1a233c6584f)) (.fork (leaf 0x1ce1a433827) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1141f7)) (.fork (leaf 0x1722644b889) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d239452865)) (.fork (leaf 0xfa1d42a835) (leaf 0x1388c0))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xb1d5c2b6)) (leaf 0x1622bc48831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ae33c638c3)) (.fork (leaf 0xd619c31823) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14224447889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x1e61d439863) (leaf 0x110619430))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e635469853)) (.fork (leaf 0xf61bc35863) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x12222408809)) (.fork (leaf 0x17e2844f897) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1d239c64869)) (.fork (leaf 0xf61cc3585b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xc2d7e23c)) (leaf 0x17e2dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 5 3 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x19631c61883)) (.fork (leaf 0x1021842e851) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19a2744680d) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1b23544c859)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb215c2a853)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1a233c668c9)) (.fork (leaf 0xd219c32829) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xca15422843) (leaf 0x4f01e)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x106a0b) (leaf 0x125643274))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xb9d6c236)) (leaf 0x1e62dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x19e334658c3)) (.fork (leaf 0x1ca1d436865) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1aa2744a893) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e63ac738e3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13683c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1b43584d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x4207c0e81b)) (.fork (leaf 0x14227c4e821) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x2022043f879) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xc9d8c240)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 7 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xfe17c2b84f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1de39c6786f)) (.fork (leaf 0x19a2444688b) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x20230440841)) (.fork (leaf 0x1111a5) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1de37c6784f)) (.fork (leaf 0x1ce1bc33847) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023fc70881)) (.fork (leaf 0x17627c4e89b) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xfe1dc39837) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xb5d64234)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1d232463889)) (.fork (leaf 0xea1a432863) (leaf 0x12781e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1a22c448889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e61ec39853) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1de2fc588af) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d61ec3582b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xb214424809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1021f43d83d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xc658523e)) (leaf 0x3703e0600b916c2d054038))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 6 3 (by decide))⟩,(low h 92 [91, 90, 96, 84, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ca354628c3)) (.fork (leaf 0xce19431823) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e638c698b3)) (.fork (leaf 0x13e23c4580f) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1021c437851) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc214426849) (leaf 0xea1cc32863)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c234467851)) (.fork (leaf 0x1d21a432849) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2402803004003004)) (.fork (leaf 0x17a2744681d) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021e434859) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x11d88a)) (leaf 0x1ea2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1131cb)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16e27c4b893) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1da39471865)) (.fork (leaf 0xea1cc32835) (leaf 0x13783e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ee3cc6b8d3)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1b235c63857)) (.fork (leaf 0xfa1b42682d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xda19416825)) (.fork (leaf 0x14227448821) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x18624c41803) (leaf 0x13766727e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xcdd94242)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(bitC h 36 1 3 (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xbe16c2b81f) (leaf 0x123816))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1de3ac678af)) (.fork (leaf 0x19623c45883) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfe1bc3582f) (leaf 0x106605262))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1be33c6584f)) (.fork (leaf 0x1ce1bc33863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x10210418821) (leaf 0x110a1f)) (.fork (leaf 0x1b22844c889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1da394628a5)) (.fork (leaf 0xf21dc39857) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x11a804)) (leaf 0x1762dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ce33c63847)) (.fork (leaf 0xe61ac31823) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16224446889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023846c8d1)) (.fork (leaf 0x1e61dc39853) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1ba3544e895)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x1b235469895)) (.fork (leaf 0x1d61bc3582b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd212423809) (leaf 0xba1340e80d)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1de3ac6586b)) (.fork (leaf 0x104a07) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xc4581300)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x19a324628c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x12589a))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ea3cc59873)) (.fork (leaf 0x19e27c4888f) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ba3546689d)) (.fork (leaf 0x10a16f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xf61cc2d853)) (.fork (leaf 0x1d22c454889) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1a233c66851)) (.fork (leaf 0x1d21c434865) (leaf 0x12c828))) (.fork (.fork (leaf 0xca15426845) (leaf 0x6a054)) (.fork (leaf 0x17a2844e88d) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1021e43b839) (leaf 0x126e46274))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xbcd722e2)) (leaf 0x10f1b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d63346588b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1aa2744a815) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e639c718c3)) (.fork (leaf 0xf21d439835) (leaf 0x11762744c))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1da3ac668cb)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe21b42682d) (leaf 0x130830))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1c22844e899) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x12622c41803) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xcbd9031e)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 3 5 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 7 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1be17c2b81f) (leaf 0x124818))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x2023c4778d1)) (.fork (leaf 0x15a2744888d) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c23646a859)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbe15c27847)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x5)) (.fork (leaf 0x1762744d81b) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ce38c53867)) (.fork (leaf 0xfe1dc33837) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xb7d68236)) (leaf 0x1762dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b234464889)) (.fork (leaf 0x1ca1b432863) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1a626c49883) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1d6394718c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17e2bc4782f) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ea35462895)) (.fork (leaf 0xe21b43582d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xba14426845) (leaf 0xea1541a815)) (.fork (leaf 0x14227c4e899) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1021fc3b86f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc7d8830e)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ca354668c5)) (.fork (leaf 0xe619431843) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19e2bc4780f) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1be35c6789f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x134838))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2023e440879)) (.fork (leaf 0x1da2b45282d) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x11620c05803)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1e23a4738c9)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13c848))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xc0d7a2f2)) (leaf 0x1ee2e45b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1da3346284d)) (.fork (leaf 0xde1a433827) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee39c6b877)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1da3a472865)) (.fork (leaf 0xf21d432835) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1de3ac738e3)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ae34c63857)) (.fork (leaf 0xe21bc3582f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xde14427847) (leaf 0xde19c17827)) (.fork (leaf 0x1c62cc51883) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1e23bc758e7)) (.fork (leaf 0x19224444809) (leaf 0x13866927e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x122814)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 4 6 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x206c54a454f928a18ec29b44a99dc612a4772454d9e5a162c797453d91462d34450453b9e7a0a1479f45398f561ea41054533919614ca29bc6d116a61b4a29acb2b07c1059e0b3820a8a672324105452b915222ac55e452786960f9224ec49d155d141e556831b16420c5a18dc31b155913fe14285bc89f711b423a8085094a0842268c14d0499132e3918764898f0ecc1d78210898b25bc4b8820a894722b44538212894329cc558449b921e126a24ec19b11d6126e489821289231c8c4b88700891b1db45ad87668917227c556419b955e239c0cd88ea8913272c3b5447b86420c9c10844639ebe3dba16dc2db1b3d114e16d8d9c88a30b6c6cd444585b63662221c2db1b2d0a5614a8cba885b0a5465c4425852a32da211c2951969107e14a8cb2853b0a746564415853a32aa203c29d19510f7614e8ca687ab0a7465242b7856e323a1e9c2b719190f3e15b8c8a879b0adc64443c9856e321a1dec11d18fd0e5e1698c28872b0b4c613438f85a630921c5c2d318450e1e14f8c0685970b2c5fb438585962fd2166c2cd17d10b561668be685332f6416a829917950dd616a8bc686df2a94340435d94e60d2642689a6868f231c20783de86271db45a6876a86230d8c104430b8e3a1daa184c2c706290c0637486eb15790b8641d89b910c90b7e6d88db30593213c1648aac85b7364c1108d9485b325cc4ba820a806b0bcc01a82fa859f2aa43a68b450e950b0e5ff8c01012319bc0488aae856f320c10f8c84853b32843948ca2852f324457c8c92852b32bc11f8cb085271a7c555428d98de31b45788c4281df315c077411d823a31a462b828f023a0b441698c69051a30646148c3b023a0b4c14f8c69051a31ac6278c51188630dc61382d9182d0a3e6168aef185d0a3662b8c0f15c6304208ec2db023a0b4c61582d1183a0b3c60682cb17fa0a541498297053a0adc147828d1eda3dac5c6428d851a2e6a147c28f17510ade15b8bb2853b0a745e04297852e2f42149c29317c10a561618bee823b0b4c168829f05960b3461f8c41185e30a460c8c1b182230245fb8be905be0a6414a8bc917962f145dc811d176d0b7e5ec8bd50d990b6e16982d1053e314c62a8c4305ae30ec6148c1b05b3301c5ff8add18010b5e6218c2d15d630ba16ac2d5176a085c5db42d5852a2ee2169cc1f047a3082168c29f059e302a14fc2d105a60a7c14c829517b62f745ea8bc917962f145dc811b176d0b4e1668bea85a30b2c5fc42cf859e0b341618bec859f0b2c5fd42cd97c6088c5f242cb97e208645f942c385260a7c5ef4293852e0a4c5e74297853a0a5c5df429d856e0a745d842b7856e0b0c7b58f6917150b0e1468b98856f0a3c5d3429f85260a645e64293852e0a4c5de4297853a0a5c5d7429d853a0a7c7b48f6717110a7e1468b96853b0a3c5d2429985260a545dd4293852e0a4c5d64297852e0a647b38f65170d0a661468b94852f0a3c5d1429585262eac14a82971ec63d845c14297851a2e4214ac28f173d0a4e14982951eca3d8c5c24295851a2e4a149cba1051f2a8c5ce428d953e2e3a145c0091686002a144c0091682002a142c009167e002a140c009167a002a13cc0091666002a12dc009162e002a120c005159a001a11fc0051596001a11ec0051592001a111c005158e001a110c001158a000a10fc0011586000a10cc0011582000a10bc001157e000a109caa515422ae2108caa3153e2ada105caa1154a2ad2104ca9f15462aca0fcc00b153200220fbc00b152e00220e9ca8b00150746512800a8397253c00541c1929a002a0d7c94b001506864318006833f2184003419d90ba001a0cdc85b000d065e42c8006832b215c003419190aa001a0c7c853000d062e4288006830f20a400141778e5e001a0bac72d000d05ce395800682e31bf4001416f8d12001a0b6c687000d05ae342800682d3198400141678cbe000a0b2c65d0005058e32b800682bf194c003415d8c9e001a097c64b000d04b632380068257191400341298c22000a093c60f000504963058002823b1824001411b8c0e000a08bc0070c0a001208ac0070c060012088c0070bfe0012086c0070bfa0012085c0070bf60012084c0030bf20002083c0030bee0002082c0030bea0002081c0030be6000207ec0030be2000207dc0030bde000207bc5e3001103d62f0800881e7177c00440ed8bba0022075c5b90011039e2d8800881cb14ec00440e38a6e0022070c5350011037e211800881b70b6c00240d985b2001206bc2d70009035616a800481830b4c00240bd85a2001205dc2cf000902e61668004816f0b2c00240b585320002059c297000102c61428008815f05dc00240ab82ea001204ec173000902160b8800480fb05bc002407b82d6001203cc169000901de0b3800480eb02f4002406f81720012036c0b7000901ae05a800480d302cc002406781620012032c0af00090186055800480bf01f4000405b80f2000202cc0750001015e037800480ab01b4002404580d6001201ac069000900c6033800480570194002402780c20012012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x124610f84908513143414584110b8a17920d4c6bd169e1b0a0bcc3f50512139c2e085d8817b02f406c8470829f08fc253814f03be050c0bc41a79552069c57a81a88fcb207c1458a1b12862a5229ec53d155902fe11e80be86f30de455747e3844220b23efc28515191f7612088648f9f226455647cd851217623e5c7e715551a4611e86908f9323b455747c791d22aba14dc22105350dbe054836e8f8723ac5574659844619623e0c27912a51eee44d8aac8f73227455647b7843e04da1bbc377155d0dee1bd8aae86fb0df4557438187022aba217c279085d0dfe1bf8aae8f5f086404047a7842e00ba16ec24105b914fe11f817885030a0429f41ad835a2aa23d2c1a715511e7611180708347068c554479b83522aa20d5c1ab15511c0610f87008e9b1d34554431d863a2ab23c6c31515591e2e5238ab08eef0a2c54a4773947e2ac23b4c7e915551d865248ab08ebf2914558473994822ac21e7c7e515550e3e3f08aaa859b0a2c2f240c5879e031463b828f98da31bc37340c58e720e3c62b828f071e315c39c80c5059a3124618838b0dda0b0c1c282d50df20dd45e18ad117890a3e6218c47051e0b32062cc2d018a30ba3acc7e3155517b655587f90bd906960d28aa88eaf2ac453a87a30cc11d5606680cb04111d3e677877919e11d2e1a584c707051d2621e82088c27085c43586390c251d1e48e892315790c5e5568315062e0ae402a82108e87281c39fc9db16de274a37cc6f917ad0e3e1c78c608a9b1534799473b8a9a3cc239cc38f18c50b0e1618c028ddb1bb460947378302060c188473593fe276a399c03d00ae0bd226ec25504a6084415584dd05f51cbe053827b04851cb61158afb045d1cae7868a091e1d1c6e70183291c091b4e10c83570da51c6669f87cf1a811c5e72a89151cad1c5617980bd05e91c4e3c381f30426090410847119af20adc6bb470b9a96353469f8d411a661c1e58a8d2a8e0b380c4578e048e07247c55e46ff87be2ba41f346fd902a1f82289c513142e2ab237dc2fb159e0bda362c9eb0d3d197655784c7077b2abc1a583ef07010e5655684130cb90e1e50783198c1e274a16bc2af0b1211b2169c2ab094a11c2168c51102fe136215bc81915550a7e3938764853b18ec31e829786322ab214ac2170c2504761d883ad157503be14b86fb052a0a741658c9f056e0e541c3811d053e0b441698c7f18da320461682d701de30bc63786a5180103be6038c1b01de30bc6378c110d8903be6148c17184e30f462780ef18c90e1e1c38c37077a0a346254395877a0a341ca8c4f18ce047464046fb997a331a14bccdb19b21bec664829719951bee1658c9b082a10b41e9ccbd19890b2e1e986fb071e319c165839518a11bee63e838f18c2315c63d8c6f15e631b21c7c2cb189a312c16b82cd853230ca165c299070e30e214cc38f0df61bf416582cd0df20a6237ec2c318091bee3768c148df32f5431e8bd28def361412d8d868deb36fc1208dc08de73a3c20d8e908de33c0c27a8f048a9b153455846ef9e9e0a247a843979eae0a2c7ac4395870e30f41cb86ed05a230621c3c3950dde0b0c1c346ef982e1bb660780a918211bae6368c6f0dee1bc410946e99bfa38447098e031c0a37dc5928dec8da7022404046cf955e0d3415183808d9b2abc17782eb07011b2e10986c9847a084235cc43b054e11da35bc2bf05351aae41e88ee8d53187c3a746a784420a9414d469f93b62dc44ea45d387f20fbc2e986be8d1f231433386628d1b21a44f489d88d13132c10546878ece05cc0b182128d0b2abc3408b7511d91a064728aae82e71d940b987668cff0d1419d82108cef00f41a282f48ce301e4337c09f042119a672a8e57076a2494557466583e6068a330cab1147e2dd4523431186be0c4232fc07500da08a232ecaad08f6084402485068caf2ac45398967147d02e61cf80b90749194e4af8961041519463a48aa88c9f1b540b5864b8dc2084a26ec25104a6095c108833709ba2aea323c1fb03fa0822042c2fb006a11d423680d90109191652a89571491021604282108c871ff41388aa88c830fdc1fc86c08c7f2b7c1164629955205fc311caa90282077c0d5461784a6050411744dd89ba0ce417d461183fa0202307c87110e6082a306c4e5087611b2305c4a5094e08420b5c6d502d61b42304c47b05e9181e4738aae8c0b094c12540798486092403c860384aa08422ffc6f30dea2af22fec9bb136e26d44dc82130dda1bbc55e45fb9dc626f477245f989360e842fbc921124e084a2fac921123e249c1098781157917ce1148adb045917c615e83bf074117be03b82108bdb2aac2f5c7a90fc517a62b089b08bcf3cd42d28f368bc32aac3fc85e08a9b3cb4797854d14b62aba2f1c7f90fc5178655585df8d2e177640a87e48baf16241bc45d593862af22e9c66b155d174618b8aac8b9f33d468545cd9a7e09646a045c98dc61b942b045bb96961b6a2dcc8ef155d16d62bf822c8b6726ac5b589ae8b631c2438045af9e2e0a0478c43b59caa0ed472b45ad9dc63b944e389c9042516a65278a488b3f0f8c59483de8b2f389c71e458b9d3a09e474f4581941e277a2b8cf390ae115f65568511062d14ee29d8f428ae314ec7a0456d936e26d455e441b928a106c556456194de299c55e45578dae2d2436c455394de) (ReplayFast.packedGroup 6 0x18ec3e742c185820a6a200c40112662aba51fc0370f4d28e60ca89a69467102c37f4a2d815608424f9ca7113e528ae7768eef09523b3c76b4a298b0a1f322c1c08f14110b5627885830f990a6671a8e491cbd0a3614c828d05a9289e7068a259bc237da511ccef03ce33c250fce55078a395a0bbc71d135e05dc3b54a1b99de1e1c6784a179a2e347a505c63b0ec928260a3822693f725cc4f745f79caa17dc72b49f5828e11ca4f9ca0b0eed27be41987e28f732ab43dc8b69091527b6677877f19e12766380820a93a33934731412f8222042c0978686939f36841588da291fb014447e49cb9a3e34ca318caad0c62283c245461d8c3a082a310c6210dc21b024e1c6df0cea1b5a4cac4e505a1263e27e84d893170a9410449898b4605643974987917222dc55e45d387ee1b7c2e94977818e0324104497589d600fc1794965848e2bf41244961852a082a4adcaa90f4a2bdc0d64953955e0ab41d7838092a32aa4275814712a2060c0d24951955213ac0a382a5129206924a7c61b0529253632187ca9297094c0a689169293060410449478152029c36849458f9e1ee40c78686926f187414a45fd86c6031c2fe4935941e274a498c2f516360be2496c2551257027c1234925937226ec109491d856e1f2a48dcaa903c600f40d3491995be0dfa48bc24b15ca093248ac9eb13bd1d2621d874884eb09d413e8aba920f051c27982af05ae2cd423547f190161fc41e7490585460a6a47ec033019205f43d348fb828606aa47ac03711bd23be153829a91d3077c0f184c691cf2aa4279814711cb068c58181a491c3077c0f1821091bf0abc46dc4f305e517f605280870bf92366554803d03c61e6a465cab114aa257439c48c792c625941054847908e1f8a41cce631cca0ed47248e2b1c6920a675f8ed8904b3afc76944459d623a1422248199cb639ba403ce311c95200e7188e449003382470f42df85be37ca3fecddd1be51bde6ee8df88deb1bdc37a47fb9a8a355a3facd451ab91fbe68d8d2e8fd7346c69a441f883e342a027c04f19cd1fa66678ce68fb3013c6704713999e3382388c6f9105239c237cc443104a3972221c4431032391a221c443100e38ca221c3dd100638821eec3851002382a1c2c2df0e2237d216fc2df070a0f742218da885bf0b7c6ef43858df20e143fe8d6e8df31be43fd8d588df31b2c3fa8d468d971b2c3f78d308d971b2c3f58d1c8d97107c3f48d0c883f0f2437c8cf68793013c20f8ce2809f0f541e48cd0805f085c027802e868b0d1445988bb06761b2a377c77f03d61c4a376caab102a1a8c3f045b1843e25943d485b08d072a3c3ec45cb951e1a0a25ec5cb09790a6614c883885ab0a6462e82d50dde31d21eac29907aa1bb462f454d905a1532418c611106122b6416883091573b8477948a99dbe3bca453cee11de1228676f8ef0913f3ae4766489d9d723b2a44dce7b08a521ee7298e6890ef394473448759ca6399a432ce511ccd218e7138e3e90c337fc70a485d9c02385242dce011c2d21662128de885b7358c16d48579aca0b6a42acd3d1a9d214e69d8d4e90a334f46a8484f9a26349a077c0ef1a0520ee0778d00907331741ea429990720a6461a4839986231221cbcf47072d10b67a28396882b3d1c7a543d39e8a3d2a062c0c519d50dd60628ce881df03140778cec85970dd466940c590720f4c2168415018a0b2c64e483986ea335a41ac37519a90e5e7a483968a773cec29d454d9e561532418cf290a991cee792873a8c233c04308482d9dfe18422facefd0be91bce77d85f488a73a3422944519d1611422c5ce890b161bcc74b458b8b163a92414ce59104b390c40cce2f100f3874401ce07100337c4388c2df1bb510966d78424884736b421144079b56101a37acda707b90b7e22187110dea369416f8db48deb1bd46e147119b9a373a16dcd7505b50f366b983cc871735c41c546f79ada0e12221c7fd08861bdc6b587111af51bde37b8d888ffb35543fdcd430feb34b43f7cd190fd734243f4ccf30df3337c20fc3c919990f5663982d487931bbc37c841f07aa325463883c88df332f465f46ef98b61bb66188c4485872f14161446397860b0a1cbc463072e1bbc7aa4397872e3d72231c4630dda1bbc7a946ed872e3d6a308c6111e2a1bc478546118b5e3c7a2fac5f51e261bc478445f58b5e3c72229c4530de63a6a229c58b1d51114622886f31d3111462c58ea6888b11143798e94888b162c7514425884a111416f8dbc888b1bd46e544259b9a375a211c423084a0b7c6dd44258dea3722211cdcd1ba9101e203842305be36e2211c6f51b8d101e6e68dd287bb0f7420382df1b6d101e37a8dc487bb37346e842db85b60f743888d8287bb1bdc6c843cd88a60f343888d80879b1bdc6c7438b88a20e2c3888d7e87171bdc6c64385888a0e143888d7c870b1bdc6c5437586ea10940628c99080d0dd665e8cc285ab0b5421183dd079a325a16accbd19810b0e1c586ed05860e1416a83750df1061649285f4814308640508610826f087c0c28153026d1c0e72a8e570cd21c0a355caaf12361aaa35bc2210d6d1aa655487750d511a3e10c868e8c7f094c0a0863f0c2d1916554803d0cc917fe10c80a5010117f610c86108bcb191455845d9829a18122a9c9b5136e17fc2fe44e78516154a170c24105c1))) (q (ReplayFast.packedGroup 6 0x1a84351820a97772ab402984130f192ee60f281e115752e1e1088603011a01a6034806f170e02fa5dbc3ef055e00d25dac34b08162b725d9cccb0fd22aa467c8cfb1446337438947c387f21f0a26fc4df131d1dc6554814103d606aa3a6ce5f1cc21c5c72088028e1f2aa43b8870f0e992ec61168b5b013a11ea5d7c727140e269a5d6c04305292eae41e8a889753183c5a64b7d87ea2aea56ec3ef07cd2b6e55a89ee90ab19ac36f86c090a308b456f822e86ff2abc1bf8adf07011c1e42a88511a7e350469b87069487004400b8311057e102c1cf489f85261d6234ccc570d320a3244ec35f157d00c623881ab034a00c4305489b9136227a229c453113d101e229889c87170e2c203437586ea33f250cc0c519fd227e56d889e8e232b6c764458b8b16396c73a4425888a273c16184630e21108e21189cf084a37aa4d5c4231bcd1e162118de48b17162c56e44519cf211423c0c3b5155e17dc3c287810e052016138880515510c562d98aad135e26ac50c82c9062927be0838b7c92e704244b9860f05621f8a477c2090e9223ba3f6c6970fd90d4e1a98a4291f723ec5544651821a1942433c86713dd2e9e20583e493f721b44fd480b8d2e202c37186d4974b138c5d1c4f50d3d1fc63f88aaa94832ac452a895714812c864378ac0956f12e459049f3887623ba49ecab7155d0ff649e89f285ab0ff416a4ba1886a0d7c16286a68fd320d43f444f194e61d82276c4f109da2aea5cfc7990e712e761128b9b828e2aa25ccce7708a12e5e3078aac972b257452a8760972722fc5584b9192ce2ac2560c63315812b0e3198ac2971f0c9417d4b8d8c2a0a525c5c89b11390d0e6ec8de0867f0cfc1a18aba97130f2420f85cf144633725c3c06100ca08aa5c2ce5f17072b74739858a96ff008400c860301362592037c06d00ea08aa034c06900de08aa5a2c6bf168a1b025b5c06916d50d0e70183431c092df632988370fc52a3e29d85f5151d0cfe702833f1c052c967018b251c09206640c844496e72aac1e78759056e2d841244b718bf63b5c5b7cebb1d852dae037822896d32aa40d68ad303551da6555838f16aa1da21a4ca0506912d9650389d296c7035c1084b5b844e01ac1164b599a663522374c6e90a4d180e1298602963f2ab414b8b1f0ba123be15f834d11dd2d5e53985e496a70a8c17e4b4d8c722d2630c829496870bdc58c82f496830f0c27f41ed83da07c455d4b3f81461eba590c4b70422271c5904b3d8e2a1ccc1084b3b95b63b1a59acaa903022c8a599c66b04252cc61d28b1f07452cb616482c7165726c45ad89aa96472aa42758b229653088c1df8210964700fc0d24b218446084a58ec84b0fc52b861258ae1048d2c5e136822696270adc4078b12962b28541ae4b13814e090a0b3c129030e059a588cded155a383470787051bb21ff226dc4db131d2c0e6778cf103d607cc1084af988322466053839e8d9f0d3415189190d9d192e36f864a95e70abc27182f295e30aa417d4aef8c761b52575c4e305ad2ba6155846a926f1a8c31a893695cf0adc407824a86ef2abc04783770b122c9c1bc4a8b847e084a544caaf14b61f1a2a6c72b0a99226e544889a888b2a2c54484448b172a242c5483588c620d237ac9cf0de9101e4e784068847273c2114859939e21621bac46306e90b2e23182ca809f0b0c231804e818b118c062438588c6273c161838485bf0b0c23189cf05bd110e16189cf08c6110a1eec2c308c6273c1ee8e1e8fb30b0c23187d8883f118c161841e8793118c16183c887ab118c16183d4851b118c161828c909f03bc42748ad8e5622b2418c72b106117d639585f495c71cac379489f9516227a44eca8b11391146544845088a72a2473e845295bb2a2c75a4adb95163ada56ac69b0d3a082a568c69b0d3a0b62567c1570f6d2b361048311058a0e7a3f6c7f70fd92b2e55586ed102a082c564c6a1071d2b1e0d2803103552b1655782af07de0d2c1bc46fd8dfa2aaa561c69505292b0634a894e8eeb17346a546a993c2279c55e4651822218b4327461f95521aa430f87750ca12afe20583de95730c942178aba8fdb20543f649ef909227ba55bc7c716ca1f0a55ac8c3118a082a328cb590ca12ace554803f04da239a553ce03068a3812552caad0c7628543e743c19a7e09a46a043b987720f0455d4377955e023c2c48376825f2ab4507812f0c611a666168699185d0a665578e2d076a0a62550c5a302b2091254ecaab0fc31e8c55588110fc12a6e161846307921d3c2e7432586460c9455d42bb88f60aec18e4a998116095411745838b12160a54bcaab079e1da435185388a4f2ab438d8e1087e70fcc2934a958e363832549c72b1dba28ac45588310de62a4629d8a8f8e762a162b88a869077219c435820a8a6b14d41f140ef88c620ec5478cdd151a2a140774a8f86ea03ba546ca2319912a2e755896d1d59118e648814919250b0e54582c30c4a118a545caa908c6010c1614a899d02100473f4a879e9a0e5a542c2cb01892a0e28484d895031d3c6654033955200cc2728a63828e069247dc1df11f520be41788410fc528e651c89ae94bf1b8c3728abc94b72d3c2dc4a57842618bc3274a49955a283c31d894493172aa42798aa9028e239c23680371315291e4f889de948b21344d94a43854e0b02499caad141e) (q (ReplayFast.packedGroup 6 0xf561f383f90d0202443368aab1aa60f544ed84e30d32080440a83cf100a0e9c12a872c8d3320542f083cf155220140a3817f0e5a2f5c322860287ab273477a8c1483ab067434c81d518860f520eac3f703a9305668b884f0b9a214c16d885910c2165c4328835018a34446918d371a96357c1e687851bf638447128e391c9a398c5cc8453114222b429d8a870ae21cec5f9cae31dda3b6c59d87111d762e0c4f58e5f176639246878e3502022fcc7114c13879e0e9e402811504821f6c3fc8aa9028e2da447086ef091901b612a809f122e0adc1e788050ff21cb4554808300da051c1d387b7057e0822608c2e1181f06440c58a88981b2ab442184089803205454b42e186960b8456fc3ef07ff0f945ff42e195560a4c60382e115560a4c5b5820104822ac43cc87a30f52051c56f8115022213ac60083ef0482210c55683ff181720142ee43ff89d618fc1ff8019083d30062178b2a95bf281c51c89db070e1ca427a8aad1806180c600891715be0adc1178c09900a0f3a603caa9180b1fe42ee4c03807a0c9c5a14c0184821ee43018805122e2d4e15b83ce883f00f430442e195560a4c3a184eb028e0b8455885e10f3220541f7820110862ab41e788050b122aa427581470c7e1ee41138b5b08f62b1c01e808916a62522170c18f03222cac170841e97ff102c1f48bbb8c762ab25b5caab16b31eac5584b0b96763b6a4a4c18312912c2631f83fe95331fec37a47b98482180c5c3814504591896312804315511e0e03d80af122d175615782fa89db200c40c442f924a107e4e382af0b1211aa204c63909150ffe3018211011a08ba0cfc3a715ca0ea20c7c18f033e2caa080cd170b9a347c5ac4045833a08046828241008a173c6778cf10e9e2c245548cdd16060a3c20f8c5715522ac404d81ef03e607d43c48783032208040c58aab0f32051c12a876107fe0d9413f810101f203c42048091011a10bc3404409817e1cb413783b887ff2aac34b8ab10f3209543b087a3102a026c100824100f209343948a39142a284c55683cf100a1ffc3968b5b011a15fc2c28aaf117e168420c8abb081209e42ea41a1828e0ffa0c8c19103422caa217c40107c9102659582c9155620541e78761100a0d94117806d074d0ffe1368a9887d3106c2058aad142a210c595819f0f750dde1ff8376828723840a1879a83ab104c0cac0c307c904665cb87b8808b2fec2078bf50e2633745fd827b040209040228053008e07545568a1514723002022cbf50e2633745fd8ab104f608041208c0917ea1c4c66e8bfb1562065459589c7034209ec100818b0482029c08c8a1514721ca40b88727122e1cbc2d0859315561eac1c38ba51296095430182510a2211ec18f82bf180e0fa42e0810f08120114602411998160904558819517760afc13d820115561e643d1894b02320a4c1eb8755027e054c48b872f04aa180c12b82510b420e3423d842f09da2c7c5858c0314721fe43ae83ce823309ec4a580a7021e178455484f3028e300c2e8831716fe2dac08c85a10b2616141924bbb84f6080418d8bbb064e075c5d78bfe9817302c3948a071471302e5558ab104021e8c3b0836504f6252c48b872f04aa095c12885a108f62c7c2828b7d07cd30265568a1514721ca40b88727122e2aac2f087ab174a2aa41c381470c0605fc46c4c07819603343aa8749026f04fc09b4c0585022aea1f4c3e9155e0d1c5444c03839e075c46c8bfe862b14145be419584f6080412082c910860654556840b00a62eec18d831503ae0c9c600c72717ff180c48b4bfd955a14443c64bfb833a315c14783c897f3180c1264bf797de05a43b04bf587aa06766168293185d062e0c5819d1655229631d893f11492fce6ad8e0d071628925f8c7851bf527d627289f497df21b4437820a97db02441134beb841202941cf426188f6098419243d587aa0a3a5b6c9ad16da26ba1f6c40507da0f8a217c121067a10ba1bbcaaf055e0dda5f4c2ab05a62bec23a4be78d821afc5a28043100a06925bec3eb16f92f661df892117b1009e5548039004e068a48cc5a312312f9616385a315f12f8e55587f70eb12f86701867f1c092f7e0538b2697bb0e2c6a48d5a964f0e7c59383a097b704f4236437986f201b41c0438b94320e2a212ca1908491bd650c86f4879b28641e648579432215a16dca1905b50e1650c838485bf286416f43dd94320f72526ca4d14bd2f66545821097af20543b34bd5856a0a6a5e9c967140a277250bc74909c61362204c4090242043a026c0cd009a1e9a24fc159093d08ee11d82350e59019e1d48067073d0fa61f7834b07d11ba66fe86e8894f051425384728e33352c3858719142d2f462c48226979f18ec40a817296f3380c45d8e049353269c5bc89a8956f3ba477585fb1d7620923b6cee31dca272455b45138eda1dac31e85130f192cce5998aae975708b4114880501221aea599cb330939243e557890f17552f3612b825115752b5e129815115c10a5e556831d15ae0a5a3b9c3650ee52f2e48b82530ce12f26053840f073d28666b488051acd031650c80c5178e3392062c0c519f92f1e6778cf1161233725e2ce1b06ca386255bcee3156e3b925e1c69d129d111e0fd8447159d2f06047826d044e2efe5868224835b2aa4020826d03592ef655487a90f56258402181a68d43) (ReplayFast.packedGroup 6 0x13a16fc19d07fe0b7a221cbc507fe067450c84428a4306743ec43c9833a0f22146c19d051912f61ff85ce89770ffc427448987fe03bc6898d2886e7179c29d428b8bce15c20e9cbc51c45072e1ff8d10835f0ffc687411b978a3892058cb7d1576100c1f340319562132426784cd0062038c26f8b9b155a232c3d487ab0c1e27bc08d403185c200c43188ab1100a1fe43f987ff0fb6259c5588147099212fc3d587a917de308423685850b1a039c3d18201099e069431381ab140e277c3b089e30b4a308c2b0827918321434556861310ce14e2018c63115620b844b384cf097e2ac440281470ff206ac10087a30f521eac1b9858d0b0a15fc5cb85890fb62b1c3f987ff0992281c3b085a500622ac40a384bf09923012018cc25155a183c4ef80311562051c25f89e113222a240e980b1140e024460889290ac102c6117825509ba0a2c3548747039606bc377853d13421222018c471006202c407a80f7046a092c3948a0a816302ac55684bf140e13742908529097a12ec17d8b7d016207bc1258729091118c65588147097e13244b3863093df040c42489ee98332f346138aba8c63307c60e44bb81b2084425d823d132e27244e38631042500c62388c190061309628684dd184a0bec5be8c27816207bc12587290ed530961928321016207a43384b9792ce143c0db81b30ec213742d2824a86e7132425f8a0708da11dc116822702f2306c07584dd01220dcc200850d172e3042611c7ab0f522fbc4b38511155a219c29c894f929e18d2610ca0712ba27a44ef4c1f8b1a1ce260ec46d148108d612a86030e82036405d82f707420ea401b82350f6e0c4260dc2fb006a036430144dd84a22df401a84dc983311fc4964c178c4a1d140d24c1584d607840d54c1393d2257443485809823257452a89df181b26443034c0592ce29cc3b085e50b1a11b25e8c92f0c4e1aea5dec60f02352e6e07084c9097e051c23845bb8b761b5a576c84d13610f861f08aed07cd2dae38e89bb16d92d365be8b8e968f04f43db402f806e0334017404d806e0132499c93f12652c8e0a587b68c630c1c45d863093871a5c49f89c314ad046e1058ad50c72046c4b040e788da039c23843dd87ee25d21c2c3ff178a06741c288010dfe0f72548c5e710622a4257dc62d0f0e2f5a547c63b02d625124e6c9670e85220631d8a0f0ecd1fd63fa838a8eeb1ca43b2475b92ce1d5a3a0c0db015e0842399c47b12610bc627982f08e17051c5e846ff9bda2c946f746999a721c2a30ccab112ce1e2a134c6bf168e1b0a132c26904ca084208dc61b024a046c5d684f305ed0ffe68282011a0d0f566958d370ee90e9e01e82f4823303f4556863902310b8655585dc808b011455841ed956a1f8a0b3c47515f611c2036c6030e5901165038a3902e20b845578c11156a063c0b38c0d15561e641708aaf1822230c0b38b6509c6281c51c8171156a277c3938729032208040c5824115aa01146ec8881148e2f0c3408aa90eb602440a383cf074e20143018327158e133c1ea404595560b845578c111186281c51c817107fe2b546218d530e4e34ac1008d050f32345c42785cd10a60b6c1b28ab503aa20d40628d111a4634dc6a58d5f079a108c0b38f21117e39045e28e2b1cd6063c70281911cae3cdc08a81110b5a3b3c3c2885d0b2e21940368def10862d345958ccb176624946878ebb020201145c58d5b0fde22841c587fb1bc21bd437486f71c4a383471c8e231c9a38d47318e491732397c59d8b831db63b0c7768ed710623ba4547406d9d9e045408885ad0322395c1708aaf182222fc7208e2b178a354c5038a390e4e34ac1008d0515561e6468b884f0b9a214c16d836502e22ad40ea8835018a34446918d371a96357c1e68423031e38143c2885d0b2e21946fd8e111c4a38e47268e631cd62e6422988a102ce230c5b282171e422ffc394818b1e6e2b540368aab05c22abc60888c3140e28e40b88ad50f32059c5b284e3156a1c9c39482010482024430c85c10b8a135c26683a70c06095c19383d517862d245de8aa90e660fac0f6461985c22abc6088a0714721c9c1008aab0f320d940b88ab516d6230c0b38b6509c62ffc394824107ce0fac1fa809115562b541d3860304ae0c9c30c8aab099e0f5434c46198dfe189430c86b3034e2aa41e781ed056e14344e646ff92c230541ea406d8d020fe41f384d7099a134c0368aab180901b65d98d0f0202356c1c58de11bee38347118e351c92397c5c187111db63bb4418853b150e15c439d85f51dd23b5c7618ebb00da26e45558b2b165a210c3c688150c7a304a1ffcaab1822281c51c817105c22abc55a816713be2d941b28bff07ee1bfc1ff84d70526205431983cf052a20143a08b9b1645305628684fd179927362d082cc87ab18f431c8b1e874f245c39682b71811059e5038a3902e20b845578c11156a3c8445f8e4106ca2ffc5e287271a5638ac5b58e6b031e38140c88e57040234140c58f37022a04442d68ecf0482183c5f78167024e2ab46f78dd903aa0f545558b6b140e28e40b88bef1bb2183c6f78aad05c22abc6088ab5024e059c10b8f21117e39041b28bff0e4e1ca4715818f1c0a064472b8f37022a04442d68ecf139a135c2698799155a080403683a70bb927365e28d2b040234143cc81d51cd63bd44ed8d531829)))) (q (q (ReplayFast.packedGroup 6 0x1fe4671c697079d099e108847b00960c7a131c26704c60842034c08b00d1338654c8b7899bf26d44db830099b7131458e4b8184a62e0266cc67119af012c66ac327163d2e060a285f292df0d94519486792de219a3afc75f17021ce2669cd4919011e3e34b878e997739246f18cba83cf079c32c4cd19c22325a667c7051bb133360ef8b68998f220c4ee4cc587ee2e9a636caad1bde1c6c6364cc3812e0822660c26d14c532fe2078194997b378461c4cbb9bee30da20ac4e5028e162423b43fb8b0a0fea1cbc415072d2a96556884d127e2a925e1c639178532e6164884d179132de086865088a3397c2284cb585321142659c7f30d7d320e40a8c82996326ac6fd4caf8072069a656ce6108a132664078633053d32160c089ee975319ac64244478302111a576ca7315d9273e64c842c867737646308c7f1c06381419d87fc8efb273c109477b8ef61df455e495f92be2ea2655c28d0e2532a67088c92994f0fbc1f04ca59c9e398a651ccef03de33c219ec79915a22f8a130cbcd067a0cda12fc26104be0c9206fc3eb07ca037c17c4c6398c633ba650ccef0efe33c2315c69d01f618aa4a7c10302122b6a34ac86b0d2a253a211c8570845327e16d8422993b215c42c4c9b85b6216220ac373082932661b983d2992f046c29e4c95823638ea649c11b1c710dd61ba81ca992303140e54c819ac20f3260bccfb035d144e1898512977b32045584a4794922aaa3c7c78f155525665028a468fc725643f14ba9917a2ef24fdc0fd175125ce60a8aa889f313e460b411981f60462367c10712e510d63678aae86a710d41a9493790d624da26fc8c313f50a6626f8298985f01d43a047d98fb23b92159c2b30535028604480a0812f025c6174c8f82fa05ec104404d82fa013205fc08d017d32363ff87f30ad9314e6298ee28feb35243fa4c8b932226345444337866e180a328c1110ca1322671b8c79100d1a4633a8690990f207c5604c8592261f22641c6330ec93206529876092672ab430789328aaf19e42ab4933955a21344994c7f9c1e074a524c697184517c62f88a4898fb0d2c63dc3ef07c931e65da8e2a85a70b4c1084c29858e30a263bc1e30f3931be63786f498eb3b8c77285ad0d9312e425b86c885e300f41784c739372210c4d84c718e223b6a45bce03116e381219dc8b306761bd461a8c6f988a1fea5bccdd9155a37bc38d8c208e77380c7028b790e752c960e98b25162131b66fb8c6098d70a4c1c743bb9caa395c1dd83c3157531a60f582108f97357c1e6478f8f1e1fdc3e54c6799f206ba5bdc9d716f6274a5f5c31117d531961908af098c71bbc6784c619c1a074a180c30112490cde19b8bcc98bf1c4c25e4c5d9c6a392216ec32105b9316e586824498b307ec62ac1530e5d314e6138ee498a3103c627c75507bd31363d18768967f1d5459f4c4b84522bd41154c4984d62da2623c8151415311625e87ee98830d2c61fc4c7186130f672a8e57143e2f623adc75b156130ee6f18df697b3249c5ec47758eea091a61ccdf71c9230de70681d31c692a5654a81d2986b33bc6788b03047a1dfa619c037034930c61d483a5057219ba617c0830f5d30b605285ff0172020c1084c2b807a0c9c17b4a29969a2df45144c2980ce11ea569ca2703a50be617d8ad305f11aae3558212984f12dc25c821096270adc4078b13161a029c122474d92ba245226fce371c921d3426f8e5e984b1a8410586350529291e4b38a469847205437e8b5f079d0fee1fd87cc98431ff42e7483390662c7260ec3f705e52e7e5588a59173d111622284431c821c5c40c4c1981360842608ca670ec100c60188c0595521782523c869148d1c3e55489eb0e1d2ea607d8ba89587271c3ee4a9b99ba2b0a05bc0b71535289e6f78aad1bb21c6c5134ac38a422b0a5fbc40107c52ef641b8846952317d45484b9b928624ec2b64b97943e08445c6ce55077e395a5c4c9e910d2277a561c4bd15021be254acdef155a378c6fb8a94958325043bb4abf9caa395c50f8b290bed2a6e06b83a08fc720dc42487e29527243c5994a49878a08423c3c5a50bc91dfe3bf8787042528665568a1902e2282a223c13b088d270e40a89c284cb34fc1328d408ca3192c328862d146f2d4436d462b8c562e341054a19955a24fc31d86d102ca218e307886293df04ec3db412b939e1b04095815d0ecd273e096815f0ecd25160b2860f128927160a8853e9383051c0584863955a18ec49f816b149120061b28abe8c4f2d14360862703490b7e16f85ce8fb327044e28abc806300c4555473b9166084a26fc3b51c55137631c8bac85a33b3c76b8ab682f31cec145403180621a5a058c58d14aa11b2018c0310fee2ac43cc8758806300c437e4043900a1d62018cab10062230c46284c9099e13343d48043156200c44618539146228dc3d48b7517ee2b02021c04301c6137c5de8aac80872ac401888c30a721ea410088bf118a0d940a384c9097e133c2ee88050ff21f6c0d281ab158e010c0bc85850afe2b0c26484bf099a281c3078127155a0b44286876703de02c20bcc47702f208b407584dd01ea03cc11a46f987fe06745c44425978a06741ff8424888b2f140ce83ff143211144e782c308c61be473746318bce2a4a309c3ff033a2a6a2e7cbc5100114f65e288628a532f142cb404f833a) (q (ReplayFast.packedGroup 6 0x31b45928c60817f09541d980be865b2ab4196831c967f0c4466145d798c231fc37f87fc8b0f2abc04485d687e3161c13783f11a99261e4c3852b1685004e00a8013167d185e13686169bab2aac6e9c7a90df927fe10082930df90a5e23d829693c727fc4f189de9ba3024404386be9b9f049c246491f9caa247c72b42cf955227ac1674dcd9bde2ab438d88609b9713940a3822701222f9a13fc27f05993726196832a86132ab420583089b6318ec6d84dc792ba1a7a6e2c201034208426e1caad057e1e326e0ccdd0e9e33926dfc7190f950bb617682e908d936f6556840b09c1119e2338469183901f6554814100fa08b267cc4c7187e169467c4a9b95361fba6ddca6f02ed33e6618819f15ca0b2415c8cf917f102d615f80b5033d36e63f987ff157936de50389de8bd315b42f44db590b6217437f8dfa9b672fd43894db1927e1b72672cce518cd116622c8ee29b4f2ab401080231b4d239655488e5034607ac440477592ca1dd23bcc1f50ef22aa25f4cbe90c0536be69b8d4a9b5b16946d5c955140e26ba6d4ca0f141535a61a58d689b4f102c4ad4da593d6276a6d1ca070a22276a6d0c2bf12091e2e2d2878a80fb01f404e81aa883f18fc275841f18ca08426cfc95718e5174638e8c8285772ab423d85190ba20aea348c66b0d21280e40a8cb6903729e440d8a03158136766368e3489a3094c2684d638c1e3602620c40b1881256e6b18aac91f72aa42798aa911f623a4263803d12b5366e2c6875e9507138c5414d99855e0ef24a9caaf0696254a489c4e3056700c426c42a185420aca348c6df12261a425eac40b07cd1bbe5ad86ee96470a845ea4acf9562259c278413982722c8a09fc13f159d1df65e7877c9b2f082c41d8bc29b2b13ac60145e38bc62aaa6c9caa909d6077c0d34d91806e23ba306c2a50c192b362d18acc98672aa42758749028e30ca1bbc377155d1ade15286b69b1f060c51f4b4592522d126c6c9691065362e4b38c5e9b13103c63e4b4784121d245a34d87814e2fe215dc2bb042136165028aec9b0735bc5534c5b98b6090a6c0c967140a274a6bfcb83076a397a05fc09f017d257e438895e9afb168c5f54a118c76285426540c18182036c23544e79422139a0eec27b00a607726bcc5c51af1139e4a184e69af70b24426819e8d8718943614d79881a0b326a3c4ad0239160e136858289db0e142764a9b97ea2a6a664c5891a8d184e30986f915512c1e1888c508f871f0c15882f292c3082c319896086eb0dd46778c910596332c6648b0719e135de27a89f689c313845564d7583fa30b2679ccf31555336e0838cda8c57040c3154d6783fa359a3f6c7990fd935066a08aae94c71fe45314cfd99fa2ab2673cce71555335e66b8aac97532ea4557433d867a2aaa419c8bd10652dde558878b16ee1ce209bc43d026d219e46188669ae70fbc47a44f189e22ac26b8c01d00322c0a6b7c023003e2c0a6b6c5a3074135ae3238bf8875f0adc408824286ff2abc15483af06fd32ce3718cb28c4f1afc4028626971328145c44d69898e067a6b3c0a50da528b62398a2d0355017e02c805f189535964928213108a2caa16bc14705ad294601e8a5085af13cc16b48e591ca2aa2528c327126129365288a4c98bf281c4ed4a9b9536317a6b1c47b1ab9340e6818ab09abb2ab418d8ad906391d7e3af8ab0980330045554d59955620546abc5390ed10a9e2c482a70c192a467748f2115210ff640b83fc9aab02240fe8226848b0e441c982449aa3094c0ef853e829f094c0a74d4584aa35126a7c5c508220f9a516cac7145931366268aaa9a9b17043e64d47811a08a26a2c08d0449350e2758b428f1f1e3c5554ceb882633aa6a0c08d07660df25b7c2010f32185a30fcaa90ff2187a446c2c9111a1e322eac4e30ba918c6790871116ae2dbc3184d3f88f6097c69ec08d189534ee555869717c5317e66e8aa919921d3c62f42f1864e0bc269cc2c9109a0e8a248c7a9092113ee10882ab09f50f061e08b028bdf39845c14339900a1fe40448949158d015e02b85ee84c3094c12a826106720d04108441f89d6006400d841e86570cac5e64d3580ae0c6a657ccaf0421098e0a6826297b713945ed408586f20212698c7990416231c38689d89a5f09ac11645f384da180c03481410be518360a3860c8e33347c1ea8d390e3134b639487270485349e4028d1d84021d6268dc29307bd24661888918984b182c4e2c2110c062712457c60f1849122e457848a9a3317f467a47d98fb23b8a67ac74919e92c0e5818d138e9e2aa25cec7f70b12023440287f91739298e554880514c52bce1f78af29a1f08043cc8c4a9a1b0e9420d87ce998333045544033955209b40194d0b8032006c00e839499b3252427584d889c3252c67e8cd887f72e04034427389c2170413983fa962f051c58b4d0996f2200a683c3f712ee2e9a681c5390e7133f61908cfc9a0314a44324cff84220ae418f425f86420c9c12f43318c060cc45e6426382fe23840ee425f84c6097a67ec2b9063933ee391876e99f31ca44d44cf795621e6452c875e99bf1b540b58cde80d3180c034821095732df455c413783f604da67ac2090c8e04da679c7f915aa1d62304cb7d0c1133b615b8ce68ba3012c2e84ceb8eaa0f92674c97707c92d5e55888bf16ad2e565ca8ab099cf) (ReplayFast.packedGroup 6 0xb7e6f68aad05be0e12547caad151d2f6e5588aaf055e3a9455587a90f562ab41f78357180a0b5c4b6838709172ab42c48a1505ae0fbc153874917b600dc31d883b1b2e33cc424848a969318e45a44557955a18ec4b38a0f12e229cc426893f12661eec2ab818f0c953aa640c88249d4f3a640bc4ea59556161e3b4881486af2abc1ab85869b8337c46e04ea39dae2a467228a909d3b39041da8e9c88ab3b8c6298455176d078663888031dda20644188ec505a217d40f04e97939e2b4c74b4e9d90ca3a72745c451080e3a2a743c8ad1d0d07860bc8396837b2ab40f081df037e06f412e8b1e951b2a345e34ea19dea2b8a382ccd11c420d0e38283429d3b2e2c74e4e9f876a3a4643a8ca5080e3a42747c8ad1d1d3a1e7438396967f21d46528e8c951b2a34672404f967e2a340274e899d86229c6ff8a2b115a3a2274ec9d11d213a6e0bc89ce9d332e145718ec314553a5e71a81791c922b8c5c28eed1d2b3b0c6ff4ccf9bda2ab44308ccf1c153a4e43b8e49171636fc748c8a1173222b45858e8f872e3bb47434e8d97162e64745c8a1161622b47768e89939e3a1e57181788b17397c2c54825904a3baa453c711114d39963888edc9c8b2cec4534dff96763b726e4ce4f1cc921de72688769b7f39347324da79bfe1c1a456cf21115920c6790883082f33c840bc4d0d96623432586cb0d155112962d084a49b333664557432b9b920caa626c0231b7d04160828aaa950710c45414b498d3a2d22309cda7155909fe2d0827e89d3313455544379bea184a1f8c4e907e104fe21b813e8c5721cc3154e3f9c8a39c26facbc71be9013e0278c669af314a443a4cf389e638fa0a1caa909e633cc0a18210894b09f46bc449f8862168c15e84a5093d2a8613d8aa09d0b0b1c6be4e839c823a0a2e9cc530eda174c5284e8390721dec7264e1f9c8221dc4328e4d076a38ac730477b9c2a387c70c46698cd2247c3bd4b9b9736337a3c0ca0f16f51dee3bd87809ce337b45568cb11ce13a0623d804b042139fe01f84f3054a30726d3c2b91b4d34e61b288ca99ef0d9467b4d0d955a34e46864e7d88361b5273dcde31bee2c9216fcccf05bd39e639d8c209cef008c0108be08e77042c086873a9ceb045408b873a9ce7006400d8be09ce332a46678e609c47388c5c1459f8816167a22cc5d71c69115e771845918a6115c1bc4e6f8f322ac2736c04d160d05d64268a05136205d41a4403b864e00ea131c263042139a66998e589ccf318470c4b63976e2d8c17c4e4599623912730cde11c250c6650283188d8700fc3614e5d9a361d6272dc17f1b01384e6fe8e129cb3354c7214e538696329a728c7551b112f6e15788f517b5331e43c8cc68e8b1d144ed4e4b8bb219c2019caa9041225240194d839bf22a646ec8c211b060e12723c81515dd059e305816698df34ac2e68c6e9c8b1c6c6544e438b9a2f7271fc2af05f926063b08981165538f671b88069c67378c6f78a951bee38d470c8e4f10f6101c7318e650e2e39047244e31856e203c124404b83c6012c3ce4e099bc23822198c63d0661097623d825d064938be6f186f68a1737e41474409955a2854204449f8a16127a60ccc1917f11df631d877d15dd38a655484e5158d389e554817f09d6246a711ce4105311cee39d871b155938866688e1f1c2d37065e38dc1199500ee1fb803a97bf0b1c2d1841917bd34f612a8d3c9c2732a47098e1f8dfe37da5edc2090e922f6a37dc3210df5097604f859304ba0922679c32105560bda332caa909ca1992082c105020e1eac6794be984aa182c5f441678862059a6f9c7f9155213945314c17900a09b435d4b0d91c2084401581a69543029c4c48b0d15412f1e6f98c67182e2f1c6d94e1d988a1fd201dc03b1261386e0088ce89bd72a645818c449b7f102c00e82b91ad12f062058c7c883b16245e0433180a61d92195c32b0666180a195c32b066109fe20e827e8b6b2aec5e685b485bb0aac16e4cab9a5617346998cd2967f2cfc6338c17178e32aa25dc4bb1b7d379e6ff8e010e0e0f546f3404f9bd6013a709ce13192538667098c949c2f384c64b4e159c223252707c9ab1b6937f64d58dfc9c171e146da4e098f0a37f21bac3751a49381e6488d229c0332446924dff99221222309c6130fd537e630987ee9beb184c6904df397ea1fa26f8cbf510692cfe14687e8962b1d5459f49618d4225824b8c97116292c764b48b1c827f07ec09f4c7f92ba36925c4c955171118ae07e862a8143032c0504103820631fa009c363002536361498c08978721b46c6486b90d62f0a3bec16b0ef936fe3838dbe9bcf1f2c64f4dbf9b7e327a346ca0f0d191e3e2f08ccb059632446f3878f1be1379e6f38df19aa6326a3c7c5e119960b2c648881d09121c1c691878f1a2d37ae14688349bd3257436246fb85561bea6f3cd2b091217344294da1992212246928706869b0d346d04de58b1a1d82177c2ef1bb12b362238acc8f17255c3c546198b4a18626efc815142136165cb881881430d5c05040b7855602dc17b4b158e462c5258ec8711639309e3058c271b0931364078c4c9bbb13944a484d89bb71c8c2d84dd7932a30124f2c9e50e69336e66d8a2c968f25245a34d4d90ce082a66dc0d508d9330e557834b06fd0fce20583f298ff04242998cda98db2aac34b8a9c964b))) (q (q (ReplayFast.packedGroup 6 0x2de2d28660815713a45558aad141e02ac08c863b0d2e20545eb8c47179e02dc4ae8ea50f561ea450c860f151e277c4a1893b13c2279c1e78db902da1ea43d58581155225741c3844714aa168c507860f13be279c4f08201102a1a5c31d89a3133626944a78539115e085c35783110db602a43ba8d0d04b206143ef416d9b721fcc52a86970bd232342b088430426192c49186db02da1f7a05bc119155a02ac5558a0f102a1a5c05b85870f561ea43078a8f128624ec4b385a30402283c6238729125a1ea43d5860f0c762f5c40a8697070e277c21884f503a217841e78aa9100a36e40a38a4f03822ad45d688e50cca0b4a0e0c9a30ec102de75d8ded1a2e310c6e08d1f1be2381c38c8cab0b9a34ac6998119051e315c54d87f51962369c2118ccf155a1c140558e6b1556283c5e785f719ba148431d8bd7102a1a5c16f89671bbe39044328b8b016e169433087ab17b60e1c3078dd913be2a3c0e8893b0382230c55a88af169218946658af31c5639c44e88d531a26105471e891483832ab427386970ec2293c6dc83ce816f04645568aab1bbe259c16f8a0f179e18ec5eb88150d2e02ac0e088c3118a2dd455a88af1b2e0e1c3078b490c4a138c5478aa90836051c3b482011462011432586db01521dd405b86030c8a30220e0c119155a2aac6ef84e712ce02ac507863b17ae205434b85870f56183c4ef8a8f03a224ec1e787f30ffe36e42b085a882332aac5568a0f015607b452a8c1312ba24cc3b482010f561ea41c385810c1e2aa40e085a315ae086c45f895f0a722b5431c8295175a04641e781730d6a0d146a18a9284371da43d5895d0f520e1c2c08aa90b46283c279860f0402086c5528ad484370f3c402821b154a14e20e0caad18261da43d5895d0f520e1c2c08aa9141e13cc30789df040229545ab81c1081e16943c38d9f02ee0d944618ab504262b5431c8295175a08f433583cf0d6a201420483ef1ca618fc59e84d7034d10264bf899116561a044938d7a83831da40e080a7155a103c3b487ab12ba1ea42c08aa91826283c279860f13be08041b288c314622ad405c8cb9074a2b546cf81770c720a544d88409079e084c3ba86b50d6625ec49386030d0a0fbc33b41c192ba2ab450787ab0f52183c4ef89e10fc62e5429c8ad514de299c31c83cf0eca36e44d087cf0382102210dc0a7081e2aa42238ad7042e18e456683110ece1dd406580131aea086c3224aa59092253a43fc0371be507b64b3893303da20a65558aad126a21c44398d56891733746218db31a56283c68b8c451ae235bc6238729183107b64b38aab155a24cc3b487a90f56183c5078d171886370468f8d2b1a6617346a98bdd1be2381c38c8cab01561784554848b1c5639c41008cdd199636cc6f68cb11b4e108c66787051b0639ac6248d7118de2a946218dc11a3e34cc5ee8e7b1c6a378c73984a90c1e283c4ef8ebb1c8221dc5c58e83173239244148dd910d621fc6cb884903d920a675d8c21100617bc7618e6514562a444148819179e17da6c1caad15561da43d487ab0c1e2a9468b8c431b82347c6958d330b9a354c5ee8cdd199636cc55680ab15561da45ed8d131c6a37646f08ded1be2381c38c8cab1962369c2118ccf0e0a3aec7208e1f1d0639242038d4d9cd62452624c5a30862029c2718be90eea18ea48acecf1d76345c5cc8b0b0f4a22a46b88e7318de308448a448b8142122a5edc7a90f56219c6cb49339556205248ac8030bde3b0c5158ed710622a441cb8ee31dca05e44e485f50bee3aa23d2cecf1d762c2c61e8c75170a3bb47618ebb1d9e31d47514751942a132c6a646b99c923a2a2c0c95d0c1e27ac2c045d5900e37245cc86b90e2e21d45c285d48d73390470f8803171617bc318cec31d1d17565c586308aaf2e2c5cc8b0b11523a344568ee31dca273c25c89c902f22afc74c44c39c82387c4018b8b0bde3a2220acdd91bda2ab466e8d8285bf259c556897114e605d42ab869312650b3e12a8cc881572ac45ed8aad015607863c0811d90e603964388d58817f1a5c40a8eae815702fc2e285c117b62abc55583ef155a304c16784d309ae130c0f08589055e2edc2ea81471b32197420a80e50156312408e41e192ae28546ed81050c1e245205fc7511d9e2f6c2fd8aaf188637c468b8e071b4e370438c8d1f15560ed4716834b07de1a5c2748cab1a5634cc2e68aad1aa62f7473886b91c8227442118ccf0a5221d47358b9908a622841bf8ded19ba394c1f38c5708360a3c2f085210e12391c6658a990dce39ec05f8e351606392416f8b8503c11ae63a88bdb15562abc5568957142a2bb41ae8b6b137226f439489c31b12028406687a50402178455484eb0b12051c35c8b468f4b1d445ed8aad12ae2854576898316ed1d465558aaf155a1d441f7834b0d2e0dfc27485a30bc22aa427588150c76283c26b8da917ae1bf41e7872904022014496863f042200f40f987a49d5f19d436f8db0870b0a3c1c24d139bda37646f08df70b9a34ac5568d171cf60cec6898c6e9d5b17346958d1718862a64285475195562abc556834b1ca60fbc34b83e70c76205420d854f02d6283c6ea89450df91c266228a811bf116c67628e64859f2aa4507874d020a21cc438860f0a7216c438487690ea20b3a755cc6f1841360e1c289ed1b053a3e73288a71d1d) (ReplayFast.packedGroup 6 0x2ac5548aaf0862111c28484e5082613640c185cb0b4210c428484e5028e259c5398657159e379410089c113ea129c24380d509061214570860304aa012423d831e8b97104c16389188b430d9445f8be48aaf122c267c02f160d07465548967155e0744539816d1556198410088bf1bca281c055860d091600bc583843d190a1ca44d3884b0a72320a245c18303022c1a0e8c4e903a110967678ebb1a2e310c6e08d1f1be2381c38c8cab155234ac6998cdd1996390c6ec8e6113a22b4c71a8e4908a22c2c4548def01561c6c2e68ead16f2200c2c58ec31dae28ac4188a91139e3b8c7728179138e12dc4e485f50dd630d4212882487c7293c608436f86c61cdc50b41d1940e259c5578aab068a074449783e3171a1a5c40a83cf100a1ffc2ab822306de18821f1caaf03a224bc055896715522aac0b683451c56345c6218dc11a3e37c470387191956369c2118cdd199636cc6958d331cb2383c2948d531cd610647208a071d9e3aec4328b8b0d2e2c8440a86fd079e37546ac8bdb100a2ad443684df105e37bc4ef8e3f13a22e6458583e305921a5c7718ee51392265c4cc864b1bca0cc46e584cf0f190f8e7768a911dae3b0c5c28e491c6a2a546378ca1110621521b7c09100d907467158d171886370468f8df11c0e1c646558da7084633746658db31a5634cc72c8e0f0a52354c5558e6b1d9e2abc75d8dd91bc2387c6fe8b8b03a2395472b8a1f0986249c3b686f7164a3a0c5cc8b0b1dda2a4476b8ec31c462de434b881509ce0f3c44087ff0cd1074675d8e6b1c56345c6218dc11a3e37c470387191956369c2118cdd199636cc6958d33155205b472c8e0f0a52376470f8b8b1cc202ac557896715560d146a98e41140e13940a389d10bd202dc3d587a90d2e20541e788050be22aa45558e2b1c8239ac0b68d531bb233746218ccb1b66345c6e08d1f1a5634cc72c8de11d7637c470387191956369c2118e0f0a52387c5c58e6113a22e6440a8697079e1ffc3f98805140e17a42d085930b4a02ac38d85cd083213940a38aaf0c76183c3f2888113be19140e88d7713f2172c1b78e491c6a318437b8c6f153233bc651877914522df415583e301f2122a1b7cebb1d9e2c2c5c287a51d86042c0af8ed714560dbc54886dd12761f622f8cdef15a638d4724891515f6068c5b480370302135439b86b7160d13b67678ebb161622a42e68d2b19ba310c6658aa91a2e3ab437b8b251c6a39245c28ec31dae28ac4188a91139e3b8c7728179138e12dc27645e99cd6390468b8c431b82347c6f88e070e3232ac7158d2b1a662aa40b68e591bb239844e88b991d76369c2118e0f0a52387c5c58aab014e02ac20c84e5028e2abc5218697102a0f3c40285f10e5234b407c80ff1b1e17a41ef45f18eca1dac623862d0c8a2b4c62e87a48bd30d8c5a344ed939217d461a86eb09da20922d4c0b7148505b655884e91886345c69585cd1b82347c699816d0529086e621821a85bf310c16f4385807a33ca16fcc5707090b7643a8b85171618c20b6c5e115560b7c0558cdd1886332c6d98aa91a2e370468f8df11c0e1c646558da70846383c16e816c868b08042c342dd8b460b1c6a984a91cd6051c77a8ebb12ce29cc08e89cd1b1637bc5698dd909ea32c438d8493068a38545578e2b117e198471a8de5040217542438b79125a31bc6b88b030c160b722c0c80510a10b7e0558d171886370468f8df11c0e1c646558da70846383c4e68dd91bc237f41a2816d19ba332c6d98aa9176a38ac7308d53139a2ed4557871710ea22fc7158ecf1cd63bd475d86570f561ea46b18ad31c6a2cfc6528ee31dca0b7c4e384b7186a31ba2abc5f71b760c2e2fb86690615124e2c48906890f121c249847285bb030416e416d82da2ac2261cd17143e2e342e68dea82db05b455543458e36334216fcecf1cd63aec5bc8bb51912155c557416d89d217340b68c57051e02ac16f8d171886370468f8df11c0e1c646d38d2b195634cc54d84231b9a1fd46f78cb11aa62a646f18e210689102631e8bd682db02ac6218d1705be05b45ef8e2b0b46173425486971cd637bc7208ef51d76370468f8df11c0e1c6466e8d5309d2178437e84bb0f9634ac66582011b9a34cc6d98ad70a522f7471f834510ee31bc5c58d71172e102220acd171cee39cc73a8265186a38720b6cdef1b82347c6f88e070e32369c4b389cd1bb2173438d8bb5193a218455787571a5632ac6998bf102da0a52204c9d11732391445689cd1d2d05b67358e411dea27346ec8ad30e362ed46f0877b19a22abc715887702d90d1675d8e411bde32c46f18a950ef621dc74184071cd62e6477a89cd1bb22de45da8c89155e38ac26184a903090b7e08e8ab085a72c8426f820a82db3b3c7208ebb02d904766c0811c815702ac55842959aa62f7210dcc57051e2a6a0f6c73b14363aaa0e0ce351d2101f627181a5006e1894714860d0c8e01f45ad822d044e084404882410556192c2358be70c8224bc60d41859c8238d47248ecf1d7632d44018b0b115222b41cb817915c63bb45158ee31dca3b0c25c89c9157e162a097cd1713a236fc72a8e57143e39244938c63025e38d20b6ce831c6a39242ab412f98de39ea08cc5a3014e103c56b8d6d164e17c454440ab955a2aac055862b0d2e205437e87ab0f5214e43078849025d)) (q (ReplayFast.packedGroup 6 0x186c4f1829c8b03094469744fb8c4a2eaa278caaf069616246a0895304210cae556840b0a222ff458f839b07320cac4b2429d94be1b0414e81a889b32abc2c4808d07660d2c1bd41ef9552184c556895b03de2c3222bc21108ae2ba226ac2010cad131610085e288af2ab423d821101763572204cea90be90ab61568aae86df2abc7678ebb1cd60fbc22b8e9e86172abc6b984c4855b0304156838083eb3aec43a8b8b1d9e3a441858e7918e907be15f8c8e83db2df45284031956207b455588151bbe1024055836f006207b455588150bc22aa434b84d509e6051c6ef8a150c7617142e0876917ae135c3d58bcf079e37cc3078805084a189426e896100fa07d40f78ab510921b3c2bf8b4c88131da44b382dd8f560e1a117c4f3028e0abc2c483ef05ae35cc26c846b1836017c3a441ed95561a5c40a803101560dbc2f08aa90e3637646218df11a2e121c7038dc10e3232746f788611aa61f2c5f88cd103da124c7158ca909d22abc68f8d2b1a6617345ee8ad31c6a0f3c3ff87f3100a1da43d58201095233746658db3028e3aec204822f1dea362c73585d516f22a64637821b19de33c44f68a1b0b421e242fb83e31aee32944fc8b990d060b7427882590fad13c67248e41159e1a442c686ee845f20145548493155e135c223822f1be600dc276c40b17423a12253c8bf09e107b6055836f0e3637646218df11a2e121c7038dc10e3232746f788611aa61f2c5f88cd10bc22aa4279814715561a5c40a8d1f09d234ac2e68d3317ba2b4c70a84d50ed20f3c100880503da129c75d836f1bb2354c68b8c431b82347c01884e91a5634cc2e68bdd1be2381c38c87cb01561c6c2438c9d1bde21845f88cd103da387c6f08ad31d06101c7208aab0d2e205466e85e1199636cc1e78a0715521354279814709a6135c57584251c562bec71a8e491a99129e77a8e6b05de38ac1f78c0318ca2c220f6caab0d2e205401880ab06de345c6218dc11a3e37c470387191aa61f2c66e85e1199636cc38d8dd9090e32746f7886117e233441e788050ed208044b38a07155213a426a8d2b1a6617345ee8ad31c2a3b3c2798147117e1c5c5678a730b1a129c0bb8e6b045a38ac12c869103da3bd426b807c89b30b5c6b98d670e9113562798147155e0fbc6018c650c061da41e782010b01131655782af07de0b5c1ab874885df3aec720887717163b3c6ec8de115a63a0c71a8b9905de3a4a253c2af11ba238c1f78bb718ca0bcc5848625182d121e7038da6890b1cdc0178acc89070fac5be8bcd1a5d0dbe1b78ab08813267c4ce8c8309890616741818486df02ac5558031139a102c1b782d3980a13940a38ea517b61eac3d48697102a135c2668a0716420b4c24183cf0a720b2442084250f1a1dfc2044483925e19ac36f862683db37bc6f08d9d1d7621d45c58d171d220c2c0f685ac884b20143fc81aa870b0c9c1c244158c3621e4419853886df2abc0188339939a301426982d686173aec652880717322e145858ec3115228ac74342ef9c922c2c7718ee5115212e44e488ad157e3a9c1cb42eb9c7e1054654416d87de0d5a018c5e1155200c40b68aab0d2e0bac21e8815155200c40b680ab054e051c55586970b12167c1e78d8d1aaa252447780251be50bae15384e5028e2aac40a858908da0f3c15686fd100a13940a382010e16214419c860280632ac42f08030853b20145f641d19c8238d474186b8806305b40558031155e2aa455588150d2e0f3c40281d10ed20804117c8bf0862142455484e5028e259c5038a731bca129c5ad89f509f611ec2428645053a2f5a0e8c44708620b1c28484e5081613640c187370d4e35f2018c4e900622aaa06acb0305bd00c60b6803112da205434b8aa9028e2abc50384d501aa22fc5398de502ee01f460440d582da00c426484d5140e035440a8697015639ac7158d171886370468f8df11c0e1c646558da70846173462b8ccb051e10dc695821b0fea383c2948aa909ca051c5578ebb1c82102c6a983cf1d5a20146f98de303562b1c7098afb10ee30f45c589d1173213b4177803706de0f9a018c483015605b45548a0701aa205434b84e5028e2abc4b3803114e632dc6f2817708da27d424d82b1090e084c2058ba90d222fdc12c8d8d13fe08b2018c16d1552281c06a88150d2e39ac7158d171886370468f8df11c0e1c646558da70846173462b8ccb051e10dc695821b0fea383c29484e5028e2abc75d8e411aa60f3c75688051bc6384c43b8b8b00623aec7358e411c56345c6218dc11a3e37c470387191956369c21185cd01aa315c665828f086e34ac10d87f51c1e14a455480ab02da354c7568de31c2621dc5c588150ed2080434b83cf0ffe201420589670906281c2728147155e060c0c0873707be0744110820900b2016c113822f1bca1694537839f01720b2430184df044630ac18586cf084900c626c8df303562b1c0188afb187a27445cc84ed05d63762243c845031e2b0a241c0ab140e39ac5578365100222fc46181d19d7639047158d171886370468f8df11c0e1c646558da70846173406a8c5719960a3c21b8d2b04361fd47078529155202ac6a98ead1bc6384c43b8b8b1bfa20546c68aaf02da1da44ff8d59042e2c8464185d11bb21ca435b86f7190a082459280591d062dbc5cc8abf09d90356274816d03a2) (ReplayFast.packedGroup 6 0x199c462868f0c4e307c363894d041d074610585eb13c6277c3ff8db910fa297c49d87c117ce235c4678738838321a42798147155e1624157846b1cb62aac34b8959036313cc0a388d9155e0abc2c48d99158a19741d683b111f612b454e81f482db2abc157816c830b2aa44ac804a827f39243d2404b95622ab42058aab0d2e0914018804b027e31b40a782bb02b2059e2d1892c827f00c4556804b0a322aa4555840b18da1a5c67384c5056e168c27040b782f604fa028caad0a32014418440b589c6059a025cdef155a00c475d8c431be2345c7038ecf0e362ac460284f312ce2aac6a986970722347c0e0871909761f2c430840b053a1d5c69585cd1a662f746588cd1016a006400d8327007a012c1b78a070dce061447381ef04d607f45568cd70a0a147477a803d064e012c3738ab1140e006c00c89670816390434b84f3100a09bc0d483bb198e1d144328dd9176e294456985d303de3784715840103a20d8c6e883d70bfd02d60188ab1180a070414e8aad12ce2aac3ab81dd016a15fc2c280b71dea1c6c6f78c431be2345c7038d53072212ec43087190f96173468f8d2b1a662f746588cd10b1238ac71f82ad006207745588c05053a259c5558757016a15fc2c280b7139906163fc8745035102de3098aad081613cc0a3851102fe1784252897316d2239c19288e1006e15f46ae809f036206d415f8d6a816b077401881c10c262ab45588c0512ce2aac14e87570c061c6c6f78c431be2345c7038d53072212ec43087190f96173468f8d2b1a662f746588cd108161a5c51181471d7608b4112820103fa07ec05b80b502fe178410740b59dea1314665898b11ce00dc1888647016a02cc1b88d5d179238ac1738bfb1bb22b4c6378de11c662de40c2420f9866262a0eec0310382184c5568ab1180a259c555829d0eae180c38d8def188637c468b8e071aa60e4425d88610e321f2c2e68d1f1a5634cc5ee8cb119a22014137826b03ba16241078e2b1c7e099477a82ad03ba083c018861315623014301880504de09ac4e682658afe00c45568ab112ce2aac14e87570816144425283250afa357402882bf19ea02944b285a51bca230c60041dd900a2aac34b8d1d03ba3bd46028805006207043098aad1562259c555829d0eae180c38d8def188637c468b8e071aa60e4425d88610e321f2c2e68d1f1a5634cc5ee8cb119a21a5c279814704ca1a5c4978bab10f2220c4ea426584ca09a41678e2b055b39ac17742699562259c55587570422252c5a941dd95561a5c6938c050c1a2ab401885111562259c555829d0eae12942f0826b04de2014309860308161a5c2798147045202440ee822901221444252817f04d609bc402840b04d22f443738d93034e3a040f2809f0cbe0ab20eec1dd013e020c4b28cf50b260144192857c83bb3aec556871b1bde310c6f88d171c0e354c0188ab1072212ec43087190f9630144b38aab053a1d5c2e68d1f1a5634cc5ee8cb119a207046ec8e1f15a6378474184071c8208bc7158e351c921784665817f0a22184c34b821111c2050c0a686c303ba39ac3708bfb12290ab64b2859315710a760188aad15622aac34b8c0509e6051c55782af0b120fbc23583bd158a0e1427883b1185e0eb42568a9d03ea08b4122c2010df907d6137820d04ea1e0a0e0cd1700622ac41c88d1f1aa62aac5568c0512ce13cc0a3871b1d9e37bc75d8c431be2121c7038245117e1c5c3ab8d2b07aa17343e584231b9a07d41118e6b06de3bd414e8dd9176e30ac5288d3317e238ac158840117ba33446548ba915a616b40e041f5980a00c45588967155609140a38a73117e379433082010b0213cc1ec8aad0e3637bc6a98c431be2345c7038031156230144b38aab048a1d5c1ea87cb028e1a5c5398661117e379427982010b0209bc156860305aa37645f884a706b238ac6548e6b090e108c6e68cd11036343c04885cd1a56294c1f1871714463b3c75d840b03ea2ab420581470a2205fc2f081370c1a1294195805119ea0c44041805907be050c1f284d305d907d677a81f515561a5c4f287f114be2d1455e41f599962f1c68f8d3317ba2b4c71a81f51d2231bc6298bfb00a609ec6c38b7f03ae0e643c643d9845a180c15582ad08d60fd414e8c1a8723310c5e385e119950dbe2f08e2686b3051c1f788dd09f6237a16ac201125e10545d542ad8556172c2354245956229cc55586971aa62ab4602896709e6051c38d8def188637c468b84871c0e2abc71682d707de0e142cf8d2b07aa1f2c2118dcd0a5209146ec830b18ca2fc477a8ca9055a2c2410084c50ee6332c1b78bc71c6a347c7348ad2848b00c45568c0515561a5c2cf8aaf07de0e142c48ab114e6259c2798147048a0ab60188aad180a2aac34b859f155e0fbc1c284f30b12051c157846b04de0e42122cd45048a2abc2c481471a8a2ab41f7838509e60abc235802309560ab422b8359080a10441ec84d505aa16d2122c603161208444708201098a05340d18773071e1b3415b82448b6b16042da45cb955a008c01084ab0962115c202841115750e465578589055e184c32e8ac5077a12cc0a684ad041a0eb41c882751795167e55587e115610996556871b195238547158ad307de2f746328264853b1a5c4b3892f14e622fc5e1881b0cae13541f18bbd1bca1ea43d5853917de))))) (q (q (q (ReplayFast.packedGroup 6 0x22a419f839702f20dbc5b8839887b338bc22c43bb900636120b3c5fb15620d64654830b13a22e6422988a1067e0e5c0bc836f18e22e147248c371c5e30ec6ec8def13d2059a06aca1f171a035440143a793a222845cc833f16160e9a1d8c60f0fc50e9e1b78e9a867b180c13083a6848b0cf41cb41f9876a35e20fbc1f903ee09121d7cdf1151a37021d6ceef10610e667778ea087233bbc2fa436f9dda3a821b1cec51dad0d666f18dfc867f3bd4456433d9dea1532195ccd110ed0c2e294887685df334443242ed9bea1a62173c5d71c6d06f61fa8482837306e40de4297927a0a5a0f3c95503cd0b7600783651c350b562538ab08137026c12a82b39c621dd2156c8150d2e2ac44ae878107fa371c31d893f10e221cc4f086d50a7229345bb429d9c7e39846f7868d1bb10a5e3e187c684ff2ac452a895d0b4624d443988710a72340c69c88c509d21da45508b1317ca1ca469880aa809f013c6e0426595562ac4274826484d32aac3fb8ab10f320cf472e8365173d09960538ab10b460b1c28485a11196080456b825d0f52106452a8aa90c3e1fe438785f9151220f441b82130a722b5411e89fb052d09765f283630832029c24241b19552051c2798aaf0b120abc5d0816d07de366426c8c8f198623a40d8891b1389091652f893b0f8108be72083b513a107d66218c570a15079e4f48db683cb2ad468141d1918a340a0e0c81510d618ec3a840df829a037a0ccc50d04fd06166128199161102d64ab89e9016905d66fa8d3282cf21a45e9413f900e35fa073c3b51949037e0a08d50816b2c846ac886d1b6d02162d28b2c80fb17343fa403180622ac2025c04d162900c60258085006201f42f08aa91cd6310c6f88d17090e06146ec8d531936381c1c887190f96382c2498e2b0a5213cc5118ccb1a3e2aac34b8ebb174217340ac85a318da34ac5508d3317f62f7463780df0402191c0fe817d006e02d4531809f123a316a06fcaa9092638ac6ec85a302b237c468b84871aa6326c705852909e62aac75d8167016a029412383af01be25b45f4803d03a1037e06f80e5841e2aaa06fcaa909e610c47138be8816b2aa40a78be11bb2378437b8b251c6a398405b8ba109e612a46478209123600dc1088143093e37b477a8c210ba90216557804b030a01f42498aa9055e13640428aab0d2e07d2042c2af09c62edc05a407d95561a5c0258967041e03940188c6d180a13cc51181470b9a34ac0c28dd91a2e310c09b81ef0b82134c26684d70bc2354c1c8891b12e6332c68f8d3317ba378403e80851bda1bfc63086f718de2fec026813e810b06146ec8c6d0b9a354c6958d170722347c6998bdd1bc2012c55584e70d2e37dc6308e031c0a22dc19f88b9050a36e42ee407d98da17340728d531a56345c01883911a3e34cc5ee8c431be2381c1ea87cb030a37646f08dfd1d76012c0428e6b00fa30141178e2b090e327470585291c3e2e2c55584f30bc2332c720814709ae25cc48d84d30b8207bc5118e831c6a2e6472487a502161b843158175009600c46368c051556021473581851bb217340728d531a56345c1c88d1f1a662f746f0807d188637c470383d50f9637f47418b991d7608bc7158487193a382c2948e1f171613cc2f084d71236390471a8e490f4a18ac0a384d30b8207bc09b8697009a0c446ea88151ab22ad41e7822110921b3c212875501ce037a0bacbfb18de07046f686971baa20547238d59156a0f3c44a86cf084a039c0f28b4c81bf037c5dc413f8622103c13d80530d6e191c58a894b04ba33fa072caab0d2e012c4b3820f006202146028c6d0bc2332c0c28dd9188637c468b84871c0e0f5464e8d530f96382c2e68d2b0722347c6998bdd1bc237f47108a231cd63aec09b817f1c4e08bc715807d1c82387c5c581751cda2fec63780e50dee2c940858e831c6a04fa072c03118da30146a98a231a2e02142f08ccb188604dc0c2817f02ea39b45fd8c6f1d7639ac6f88e0707aa1f2c6ec8487193a382c2e68d2b0722347c6998bdd1bc237f4710807d1c3e2e2c1178e2b1c4e091475d804b010a39ac6218df11a2e381c63683d5006230145558d530f9606146ec8487193a382c2e68d2b0722347c6998bdd1bc237f4710807d1c3e2e2c720822f1c5617840a38e27026e332c5118dd70876155c5fd8c6f0dee2c947418e35173239243d2862f0c561b840bf869709e6259c07288151b6e391c1e78889100a109427c81e6848b37b473d81c0827f2e6409f41c19c823b3c75d8e831c6a2e647248b0b0f4a22a40e0417589e60a9421d82b280fb00c4602817f0096021455585e10d2e051c4b38a73117e05d46f2807d1815083e6ea82dd0df907d64b385ed020a0c620f7c50f09490776152843b122502160c28dd9188637c468b84871c0e31b41ea8c9d0b9a34ac02581dd1c5a3b3c0f78d5307221f2c68f8e0b1a6614a45ee8e61010a2abc15784d912ce3bd42c48ebb176e115432e814508d6309c7358e9c810b2abc1a58967174a02120f7c9671749021655783ef055e162404241dd830a0c2c60241c18e7630844018e231d8628ac76b883115220e5c3b68179143e10220c2c04b155600c40e0818483a3302447341c190d236040e0869510ce21a4502896712b214e42738e5b0d2e24bc2798147026e198453381d10d2e24bc27981470432) (q (ReplayFast.packedGroup 6 0xc42fd8d170b9a2abc5c48dd91c56354c1478c431a56315c55885e1199605d45ee8cdd15523ab41ec871b1b82059c1ea87cb06b232a47208e491b9203546f88de71c1e0c2c2298697102a0f3c3ff84e712ae29540f28db713c21fcc3818e6b170a229c4bf8a15188e1ca45e787690c760bc47678c7104fe206440182df02de28c46cf8b2b112a193a0b7cab1155620543b482010bc22aa434b8aaf0f0e05bc4968c62823313e45d6811912c10bc6205805115060b1c5d085a3088e060c5f542ef81560ab65558ab10fd90a5e5ef833d180604ec4f78851029620145a98cf8820b1d34082860e810b014455885e1155213ac31d8aab102a139c34b840b12ae28546098bd709ae0f3c6c68c030ee21fcc3ff8c411ad22e6c042416f80a213ac5578a550c7619ac36f816b0b76223c0b2816f0fc6082c26e829683bb0774028417986c622a41d68179072d0a565588aab0f3234ea13fc363075a273c0bcc17907222ada0fbc1b119fa01e20d8caad009233520c2c9d11b7e130c65d4167875e0dd2028cab109d2014208ccab507610146523803100a2101205bc95518bd01465238031023e291c0188955030a01441008b77140e26344ed4051948e059c5568119155200c40c28b5700a202dc13d83ef12960abc17884f0830b014452380b7023209ec55481670b9a310c6f88d171c0e0f546958ccb178e272c6698dd91bde2fc4556871b15562ac424384231c160fbc73580311c8231341da80a705de354c5ee8a251cce08bc5cc8453030a2e14157858905e2392461b8e2d14aa09fc10883451a79059e5238119016e029c028834b1552013413d83ef006206c432382a303ee01440b341f7886a0ecc2798b63029a037c62d845d071a24120d8c119016e0144554827b07de252c0d880511552059e5558166836313cc5db84f0816f01445238d171a56310c6658bc7139617340fa87f51bb237c470383d519a602dc7168e6103ee2ab438d8def144a30dc07384870846382c0fc8e6b1732114c0d8813f1aa633820c2c05107de0abc27982f118ca06120fbca47155600c41568a471a2e34ac6218ccb178e272c2e681f50fea37646f88e0707aa334c05b8e2d1cc2121c2118e0b00a239ac720822f076a0c2c5cc845303622e1472483d906a506c608c8aab15621a5c19f81b11d9d02de6ec8a470b9a310c6f88d171c0e0f546958ccb178e272c66981f50fea382424384231c1604645548aab1cd601440188b571c820ed40b38aad1bde184c38d840b144a0bbc7338d53045e2a645cc8b7908a60b9c7248b85030a006405b41679562139c523803114aa1a5c4aa8d8109e61a7c439887113ce278429c8d030cc2234446988d514ce172465986a90d8207dc3128986829f34f415784f3028e0bc417d84770b020844259832480a301445238031023f25543a14051948e00c422a8a47006204645588aaf14aa2d5c028827b014e09fc6ec8e6b1556059c38d8aa11d9e310c6f88d171c0e0f542438c9d0b9a34ac21889cb19a6382c7208e2b023e053c555411f9bde2fc4654830b023e392461b8a250529047e30980531b7e2e64229833f170a395472b8a1f172e0f0c470847b007a335c3ce811f14a2147418a4455880a2aa213fc14d09a2316c100878a82cf2ab40a7ca4700622abc5588a5512aa2d9462f887310e2264c6818491156902de08c80b7067d01465238031155e2ac47358c431be2345c70383d5090e376464e8e2b02321734695895518ae0a3c02789cb19a6382c5558b570d2e390422a871b0816053c38487f502ce38ac5238031155e2aac5ab8e411bb2310c6f88d171c0e0f542438c9d0b9a34ac62b828f009e272c6698e0b029e1c243fa8e610616115438d8e6b0232288c6a98c6f07b2014413f8ab080a339241228dbf1732114c0284167955227ac6768de91b4613144a584e119ae168c5cb8ecf02ce0d4e6a98a98829f291c0188c4306a62fea028c051023102de7678519029e0b1c1334051867e3b3c05b805109d911565558ab104fe2ab2218ca470062310c5e38353880a332a13fca470062086e4aa869701c90466523803112aa1d0c5238aab102a02ac08c8031140e2ac44aa8c5f09ea0fbc6328c7f1552300c5e089ff1b1a051c5844185948e180c1f7833f1d9e06141a98d730c8d06160a388df1992061208ccaab148e00c45578b571c8202ac38d8dd90b9a310c6f88d171c0e0f546958dc11396334c5038ab118fe2aa410d8d5317ba382424384231c1638ac4aa829d065639ac66e8ccb1b662d9452a811903ca3b3c6f78245025e2e6444d833e848b37bc7208dd90b9a34ac5ee8cbd08610796558887310e2377c0f241199556291c0188b571562295450380ab12aa09fc5f285a1058e342c69c87610402268c08c8c83106e340a10dcaab148e00c45578b571c8202ac38d8dd90b9a310c6f88d171c0e0f546958dc11396334c10d87f51c12121c2118e0b1c56255414e832b0d2e315c7358cdd140e2ac463f8ccb1b6617ec6a98ead1c5e30dc0728e49077636fc21880d50b62226c1b788a702f2091206ace4108a2035465643bb9bde37647208cdd1886332c055871b0b9a34ac68b8c57051e3ab42228b791ae235bc1dd44319c822e142f784c31a111056193803d18ed104649f877c8813377c30743a797160e9a202ca0707c725546d2433f98e2) (ReplayFast.packedGroup 6 0xcfe4e68ab0862b25c4558410382062ac2178cdd515610bb66b18ab085d7367c55842e989222ac216fc86715610ace5768ab0855b304c55842a7956a2ac214bca9715610a5626f8ab084ff14cc558427791862ac2134c9571561098e3d48ab084bb2ac43d588c50ebd042607e8109043e340c1b28d06841b00ec27186fb07ee291c554826d12ea041404381fd00d907de20488710f562b2a0f7c7310edd07b60188b5704c900e600d8019015627342fe8147081609b42f0802789ca00e40138e29057e2522025caa90302012a0f3c815142a255c5398c730821012e1328aa904da012a0f2cbcd0e5907765398a13190d070629c8ab0837b0d7c59141b9948e119c1fd40278346009c69a41b1828e1072074c6e701d106b6100875e833309b40bf8629195d06160c28961008205ba0c2c61d12c105e66e1820882eb381c38c8daf0782339205ac041155209b405a81ac82df2aa42728cc082cf2aa41538032827300c434b8a02823335940184105955209b401f8950816b2c140d140ab87ee00fc3994085828e068a03ecd01074d012e272814719b627d2022c633091900c655884e900fa2aac02587f9010a2ab40228bb517820a4c5a9889f040231341a58295006201445ef80a70832281c26684d303620d3467c8bf90296394204dc749129204e2025caa900fa01140428aad178203341498051176a171414a83f1189a0fbc1a584eb00622ac45558419140e135c26684d303620d347288647043e04ec14b8b0901be1eac0214045955e2aac3ad8051010a2ab402285e1155201f420c80530a22370c67e8cd704f6098c053827b009a191c6b581530095011655780ab0bc239ac72080851bde2ab438d8c431b8237c46a98de710c238ac66e816707aa1f2c14a85cd1a56345c4e58bdd1c7e0c2c6658db3016a2e6444d807d00a22aa412e8ecf155e2aac558803114aa255c20c8a07068a026c46288c3020a13340d88cfd0c0604642d28619008a1ea461a80df15aa31bc1228b7918e205e440188191cae30f440a88cf119a04aa08cc3651556029c57c8e31048e0b243b48729146226a204dcab1052a00c44ab8aaf15560214556807d014e0d1450380511552097452a841914821e1c3d487ab01be04642e085c5099a06c467e809b0c0609dc15982470c7a1ca458f878d064a0b242bf89ad137a26145a08a88820b2ac41b28aab0062051c03e80a700a2138c0428aad083206641a38d1b07ce033406583eb07ea1d2435b81051226136c23482e9179a06f4531859316e504660428aad00fa029c5578ab100621e1c5218a55028e01440cc810502de10f448984db0562119415584691512160408c860304ae07b208ccb411c6208b45be8d8d0a69041603e848b00a1037e5f781e6816b38ac0c2409b814e2ab420c81f680fb178404d8051010a2ab403e851119ae2aa45e0861303de180c523858900be02d409b8d90816b0abc2c483ef155201441f8817f010a2ab42888cd71b2633cc473874b041a34fa04dcaaf013602ae3ad8aaa813701440428aad00fa144466b86130c0607bc55481471556291c34b817f09d620543b483cf04022014212822d0b0a06e203ecab109d202141568aa900a22ab4205807d176a31f41f883ef189a17140188051010a2ab455880b509a627fc04d407d9c8202146f785cd051e315c6218df1009e380466582ed1a5605d466982ad1552345c0fa807d196236842118dcd155a1c6c5fd8e2b05d60cac5578e6b00622ac40288aab1aa602d434b8815025e09141dd83cf173216c422981791d9e111c17884ed09ae21fa04dc589029d02165558ab10d2e374c5238ab10062041404280ab00a207bc5548e2709d605fc1f8809b15520fbc1578589028e13c41de89731a8e037a04dcaab010a291c0188051155205fc34b8ab1028e2aac04d87ab0df90416502810481572abc5558085148e00c455880510bc22054554876902fe1ea43d58147013701442f08aa909d618ec55588150d2e255c30783cf1b6e201408c8a62810b2ac4274808501360fbc1a58051052a02ac5e08bb5189a353c2e080ab07de16240288aab1562178440a8aa90ed20e1410087ab0c06070402f8d730e92053a042c295006205b4028809b06960fbc2c48295015627cc0428ceb03f60774602408581360a540558bb5010a2f020eec051087a27cc1f782af070a252409c865c82df0774267409b84ca2ac4555809b0f52161a04dcab1142a09fc177816f01362abc5588a5500a2135c555896709c6285434b88150c7607945e783cf04d2298c5d68ab484d32ac44b38aab1b6e278440a8697079e1ffc3f986fd0f56139c5578a55076217946458d5912c215843a3862b0d6a1aaa132c0310559026e5558ab1014e102c557805104d200c452a82650136087c3d48d390c32290c628409b881609a40188ab1142a09fc028840b155609a40188ab112ce0d1404d8365118a200430780cd019636dc3a4897f0d6e33645a3830d0e5236b457c409b95560144205826900622e245588a550332259c053834509c6285452087870f56290c30783b11a062b5410b8639175a2c1c04d82b3030210f409c825104ae136c304427f820a2aa20b7caaf15622aac6ef82ad006229544ab85e11552051c31d88150d2e01443b481e5079e1eac6db880502de135c08c8df282df0bbc5558ddf055a))) (q (q (ReplayFast.packedGroup 6 0x82a05ac36906ce0822056c24d16020922055caa302b5024e54f809280172884005400790be001a001c82b0005026e4138002811f208c00140878d16001a042c65b000501fe32a800680fb193400340738c92001a002c0070c020012004c5db001101b62db800880c716ac004405d8856002202bc42900110146213800880970a1c0044001826a0002022c133000101060988000807302b4002403380fe0002018c073000100be0318004805b01740024029805a0002013c0290001003e02b800f004e2abc01c82df001e2aac0178a470bfa205414b803115520d1c559803f00660d645088085087606f40f986a103d6371437e40319556003c40a863b023224dc018820a807300bc0824027804e1782018c00f1556285439181ef05d1009e017800f15560fdc1a58cbf102a18ec04785fd15520d1c0b3826d0d2e00fc07482a3055a25d2007caad155600bc02b800f004e17f43a44027805e178455480f7020e2abc0188b93004e012c1008057008200e4022858d159d011601780c7155203b42f980d3037a25240b74031805e012c07b85e11552009c10081a100a2015c007826d102a010401c8031005e102c0638aa904da09cc0de82b9020625245a3816f01a61cb411d8233046e0e8414483b703c900c6036821101a600c4042822103d601140e0404b804e010401780f7004e015c2f08aa904020684025826316b2003c106803901be00bc2058107155e051c27284d7099a2fbc0c28221052a00c41648211017a0c72020c02f01ee17f42f08aa9040206841318b5900a2015c0838aaf001e051c136820d102a0b7c31d883b091a06144b081810e6e010405a809b0cca31a2025c0270402178407b8057005e0fb4554826d04e613942fe85351466227439b8ddd02de263c28680dd03c9009e013802f009625bc6cd404b805e014402b85e1155203dc0838aaf001e205437680270b1a366c12e8277054e281c34484cd0156087c31e840b0bfa05e2013c1090dda20541c7802f01ee178455480ed010e09b40a3807d020e2abc02b804b005e102c07b85e1155203b4043826d028e01f40288057001e205410f8ddf0e4608241888ba7004e0afc15080dd0a2608440f5808480970a9c3508a410442012c0194109902a31aa07bc02f01ee2abc40a8e6f07e631aa07bc02f1cde20546358cf7198901466028057005e291c09c8aaf11fa2e44028802f0bc2139409b88fd02c603da028c05103422e4c04f810882c73464188843b054104e6523810682332d645644109840216a43234107836200ba081caad09fa0cb204dc74905420822042c02f155209b42728084801f00bc006800f002217840194051805e051c13681a100fa080460f4031805e191c30b808701360822017c0510bc22aa455581ed155e0fbc0178aad09d6205434b82650ed20bc41008b59079e037c4028d9518ca0d343018b9c805f00c455588150d2e12841328a1505da00bc175864b1b6219e4134884d062a040c01884a104ca2854176802f05d6192c55580bf04d20464159884d134e18ec0ee88150d2e21ac30a81e7079e1d4c64688b50cb1040e13f820b13022c72017caab020618ac0188aab102a1a5c08186e11b6219e409c85e11552014422380bf142a18ec49f884d03da2abc0178139006212841328a1505da07b45578051094622ec0b18d43006e041c67d820a805f1eec0178aab0d2e0bc2017c20b020e060c0174107844202841044103806212841328a1505da2aac05f8815042604241778107110e128c0cb810303ce07043b44107821200c442684a1142a09941348aab017e24944d98723020e2292084c0310942099450a82ed155602fc109824100a21784713860303da2abc40a8697079e2aa40bf880506be2e74108410783ee2ac207bcaa911c20662076c14704da2efc58b407d8116089202bc07d00ae2aac1a240ab955620545088aca80fb01442f0826d1551015e0288aab0bc20cfc5548a4709e600fc03e80510bc22acc555833f148e2e445b2805106a61784554803f09e620541fb871505ea0c9c2f98057067e178455484f300a200fc1fb871505ea0c9c0dc40578b1a3aec0d08147015639fc02b81a303d604246e782a680fb2ab41fb807d0342051c0d18b3d03d60d6203ec0510bc22aca02bc3531556178419f8051155200fc2798a47028e068c2c18e2b17221bec0d082f305ea29441528bb118a616342bf85851bca169473581ed1562259c2f08aa904da00fc0d1810900ae03ec08381d080af2ac40f685e1156627346ec878f1aa6337466582cb0eb634ac5238d1702ea1f2c705896705aa390420583f70c061c6c6b18def17e232a402b864705ba06b202bc1ed15621784554803f07ee27344988a470eb60684108805703d607a41258ae7091a0c9431e862d01da03dc61e807d06123b3a074c97719d203a473e435f9552050466643598c762054246435386ee01421a3caa904da04ec59a422584aa0892176c71d1376255452241e781f603f41768aab068e2abc1f78cc30696285431a86a31906326440a872906ee00c413282ef0bc224fc5d38bd51a9e2aa44a38c6b0b8213cc19e8201122e091c07c85a303cd0d36523841e833306645544119823209920b3c16704c90d1e07e80fb05da07b4082c5fd0bc22aa408283dc807300e455841e783ce2ac20eec1dd1561) (ReplayFast.packedGroup 6 0xb36312840105e5097653e8bae846f051c2bb846c8443103c09a41d58bce0884188409d955205045b4809d045906461db8210831f27a44ae89d48317105c166418782b2245a077c3ff1a2203ba09ec13d04b905a61b081298b3a0d12042c18701fa0fa479181691c560214735818f1c0a064472b82011e6e04540888bc506c2062c2e38ef515561d0c5b28a071bb2183c0948a3913b62ab46f7872703aa34ac11b8d53155608046828115022216b476788450bba39045af842a846f2cac49289bf05c21f6c11b418b87d20d842ce82010689061e0c58169010a06440c383e906c2167410085c70872157a0c3ca07147205c410589d3030e2a221a2c3450abd0fce72f83f287d30fa451e442b9a2e213c2e6885305b62164430859710ca20d40628d111a4634dc6a58d5f079a1e146fd8e111c4a38e47268e631732114c45082330a762a1c2b8820d17e50fa60b48c0e85f70c0c17d416986962b7c5558293180e2aac149820102d20fa45af85dc87d313cc2bd814707d22cac4218aad1806205460487b88813167420443e9822a0444217416987de0d2c3a18bff07ce171a042caab0322062c0b480850f8e0d2c10c82010f5616742bd841107de07cc50389db0e8613d42148ba707d22eea214c2af06ee00941794427855e06e21c1c4c7069e0e0a212c59d12550fa61b083e907c910862bb822c883f183c452423795561d0c4ed83cf09ea2d7c3ff87f90f5a27dc11b87b0883b167439743d39a4234cc1e944118b3a0d3c2bd856316720462204c4390b8e0d841504345966e159202ac7950f2e082a017caaf15120d140bc402b8056015417b402d805e00b417b41979c06065c70243fb8082090a1f9cb831d850fc618382f687231bdc1c843418e4e26ca0f8c1f1007a0d043ce403380b600cc1cf43ed9c6a393c43d8b8b114208cc29d8a870ae208345718eed1db62cec5cc8e6310720f7638b8e4087a717346a442898512207216ac5730f9906c67018e0503620b52162ca550589079e39480a90122079c1d843c384a608b21e0c6790da10ef6556851900a61e321ddc7250e010bae3c982ea8767281c25f89da8763231c4ec404b844e012c11443af92ba14e452543ad8cce079a1d3ca7b0eed0a7e31d829e874318dc31a878c853f207414f42dd927e0b721c8ce0d0e362c42043c6bd010e1aea1bec58d14aa0d62141c59d05050d7e329837c85d328341af409b9192026a0aac17b02a906162248184832f22cc33f88bb1515001e0cb8aaf000e296c174438d81c62aea1c4c29b04110df610587210f221c3438041318cce04c21bbc43f088208221bac7290c062b821b6c7a10f3e082a1b4caab0c860d961e78b610eb10d8e503896b13b50d7e40f877686bb0d542bd856a86b7280450681d086b3166c0ff81f2830b0d6c15182c082b73b8c772818502b50d4e0488228869b2c641be43478f4629dc52543458cce20dc105433f814e0e9219ac7f70cda1aea197c7a314ea292a196c927124a2ca2162c95714e6292a06dc0db04210b0e2bb82c482471cac091422588c60b0c36540ef81de0892119c72b04650666395819884431cac110431d8426249442189ac80071e7c3d0880f0e4e000c1058127053d04262ce8108862b1cac76e8a2b1156088437983118a76083454242f187ee14d2177c9e913b90bb6054867d07450bae53a8967149504b636b812d0da10ba600381970f8d0b7e36f86730dad0b7633e853685ab0cbc10842c58b3615aa159c0a9048507b60f68aac855b3b0c76b42a787a610b2039c29f0e4e01ca150c5770ad50a5e4f889d4852b1c9c503829f00e701cc3b54291940e0a7a0f6c84d140a07b2144c93f0cfa18ec36842878db62d4436a42858e5e262439489a68507251c1cf427f8b3a04ca13bc59d023109ce52a8579021109c6104864704d1055609d81550f6d09a609d817b0f6d0996162829a84c70adc1c7425d82a61eda12dc44b0892082211dc4410aee04120b3c27102cd026e4b188468007026c00189a6846f28744fe418d85060632068c42101a10256210809482c3169c0b041998c220662110c611044108ce4168220844b345469441999e560662110cf290331077679381dc841b3c940ee41239dee048c78886f11e0d048e2d78f1a822700ac089805502460bd41fc86be83ef1a7c4ed851b155904c610c813083e7159c597856283df096c41040ab8e5202aa0f6c8a3155907a612d829083cf086433141e58fee19b435f40938122024a0ccc1991e6507760cc8f30815f0514057822c83a324444868abc8383094412541bd940e132a0dcc43909c611b20d8ce03066a38120d6c28515ca0e242de41999e5e15e479641839162060a0c2cee3095e3b920c1c8b5042506065568a0f0996060442486888303183c44c41518b4619c40a88604810308640308083010101860308065045105fe227844d041105e655788eb16ce23b2038c22303e2038c03841058b3a04120bac723041505be3e987d11579059e55588110f461f9a0b1c96b12d2082a0adc4b5157504e61a78562826f15dc2b1413586c20f7a099c569161e157a098c6930cc504662bd810983fe1592083c57b0ac904160ff856a82072cbc1f240f78c7603b640a86970da103a64b3835c81bf10cc2b540dd86d60db410440d38b3a029412140c78b3a157a05ec8bd1182)) (q (ReplayFast.packedGroup 6 0x9429c81f2805b16740ff836115520eb402182630c1e239c2ec821f006e00f4108820906ee0ad4353402595520ddc0be8aa909e60ddc0dd802507ae0bca015c9650126020c014802d005600f4038409387a2100c17c80e31799020e4b280b90c0500a64b283a504a2095c0148bcc80f7009c55484a71556281c4e9806d90e221cc022c36d0ed22042013c59d03fe2aa4253800d155a102c56c84dd00f62ab4205800d15b21374554859d03fe133c28284a70b7e0d840048aab028e15dc27980271856158c3018045038e070c0be824f014a0dda022caa909e630ac3018147081616741b081a7182a00dc5a68377014a0e941dc806d008a084203dc1d903ae073c62f8bcb00bb13d448d4045829a14fa014cb7d00ba0be2013c55501620cba006c36103fe1674269874306c207fc2ce84d3001a2aac50389d3004e21c443988150ed214e40b4402786c200345558a0703fe1674269869713b613d45548aad08162ed417d83df080220543b483cf100a1fdc01381ff155204a40a3857717da1392013c237028e05a42bb8227146a28bc048805902ee13e40cd400d801a00245558aa9140e0d840ff859d09a61d0c4ed89d309ea21c4439802708360f4420782f9102a1a5c31d876902d606f2013c815008a00345038aab06c207fc2ce84d313a621cc40a876908aa00345038aab06c207fc2ce84d313a621cc4388aa90e86276c27a88150ed2015400480290a3e14c40c685bf028e15dc4c8898d0ac6110403d8189004e0bcc17b840107de0fac0718607179a0d4a03dc1ff155201ec1eb80350aee2aa40a3859d03fe0d8414983d7079e0bcc402802511021dc4118837680f70d841f2840107de181c04886670bfe132c1888376808b1da402a81470aee11ac07083e1045a2014671402988160c34449888f15f20e7c05480ec801b2ab420580091552281c1b081ff0b3a16fc269874313b601ec27a8193001a2aac556840b06c207fc2ce8a07155213ec269874313b613d440a876900f6064c69585bf0012310c5fa8ecf0bf615dc4bf8991131a00a42aa8799146a0b3459680e107c2132401940298aee2ab427a8c2b0b3a102c1b081930e3637646a981ff1bde39ac7208ef51e46158c01483e508020fbc7158607012219b411483ed171a180a006c2370aee0114014846b07ca03841f083ef0a4a14bc2988095031a0624006802705ee0bfc04c806704d6024a019c22d04d62d32014c40b07ae00a417c837705fe00ca03dca0715522aac27d859d03fe0d84556840b0012129c4ed84f51856205403d8aad08160d840ff859d155230ac40a81470aee26444c6830507ca0ffc20083ef0c0e024433685ff04520ddc11a82cc80f708dc0a38577060a10fc220846b07fe082407083e10106029403d8246860b15dc554814703fe2ab4205829307ae0f3c17c88050fee0c1404e84d5045913ee40787690f8a129c00189d289f30ddc0148134870f203c3b4879f0f42058c1c344358ce610d2278c1dd051513b62ce84ae89d71ff40cb85ce89cf1aa44ed44e594aa3032265c60f0995138e5c18de11cbe30e226fc037034d133e0db84ce89bb2ab415c83210635133e5568ad903c606cc0ef84d5049e027c23d84cf0421136e555880f0ed110ae59d8f2309b508c60528c2d0172180c02c823081b7356c1c5408388da15dc23580db0572020c10840db8752019c06d41938326050421582f689b73b6c26cceed15c6075226acaad04aa180c23d84cf85720c6a04cc2ff075213242674083810602643d744d392da259c09b4093812608c2268c91b0a3a14145548147182a134c1378b4d0afe164c12b84d108d5134e5548147182a147428281ab145206dc0d98257122d13464b284b1096619ba267c05d157513262c7806d075113164aa8b5d14f612b2261c2c906350b5613782d4897f13cc0a3857706c2102c25f826f09862d3225fc57706c212fc2c780eb068a0bac11644c38b1e12cc258806d068a08441d282eb00c112fe5be82d5171d12be1bb82a0895b279c354856d14da26ba236c577028e13cc1bb846c894f25b44aa84a589e608da251c97b0b710bbe4aa8a0505dd118e4aa8462827b081c09e42eb94b20baa231ca55065d0f0655684630c7624fc1e044a18c7a0a421dbc60f076d127e40b877687c3095c1288b7d18350a261f082fb05122ab2063c361018d124e02a8be288cf1e842334491847a2492246c71d13922db2217cb5d085d122e3f787fa890b02e403c447792f62a220ddc037147e06ec3cd4469909a0972233c67b07590b9617281a688cb2f34125446390c62ab2162c8bf058910be0888115085d117616f8a5688af2dac54944558f521eac307853910922b6a223c8371511026e41b809a887b20143fc809c887704ac30a87db0d7510d608a80050c961b6c5a582de886305c4307442f924a26c42d988430e3e084a0deca0708360c0c556863b0a9e06f44a2442d86c204ca0cdcbe70336192a215c47b05fe019a17dc2fb07cd0ffe01b87a7060a0bda1c6c7bf0f7a269a106c20d0515014617982f700a20e321f6c5e7178a0ffc21543158bce0fb2112c5e7062906760ce83ff0449105e26484cd0aee0d8408242cd828e15dc23b407d8cda1fdc0f2807d0d7507963fb81e5059a06a21f4c8110c9616ea1dbcaad127e18d43e743118c7a28fa0bac17516d9) (ReplayFast.packedGroup 6 0x29cc4bf89b080b724a43544027940e2aa4555800d09e6317c0db84fb02a20024597802707f2236c17c8625006e038c19183030a4a2f34019c3e50a5e14c4068818d00b600ca013c0091bb2332c16580c501de072c6218bf5176606bc69287071aa60b6c42c871b140e2aa4555800d1cd613cc62f81b709f60f546af83cd0f0a217469581011ab60e2c6f086e9023614f42e681ff1a2e274c2fd8cdd0e263b3c38b8ef5010e286c25e87ef0ff61bd401381d31c7621d415a8e2b025638d44398e4f16f2398c4038b991cbe114c5c188a10e223b6c7768ae303aa3c8c16285550a8a10ec048814701260af4114405b83fe25fc5b68729084900ce55484fb064605445e681ff13ce11ec0a0803300b61ca40a5807716da06245b48805079e06a440b855280b72b84123805b019d00ce0a881ff0b22150401942bd81c20f8215ac4f302a207fc61583ef0af6236c17c862501c60c8c1908bcd046a201457a83530d7504ae0ba8911121a25fc5b687230416199c095881710121aa2043cc5f140e00345b5808707de09d64c68456810f00340438aa882eb05e40e0866702e906de4f089e713a61fdc24981e517c629941e78125102e202419a855303a224a43548a6b0f661f7a043c8db05f21894194849b036e08f4335808708f605e4402863e836f126c49281b7042509c629c82c484df20541e042658e46282a11dcaad109a0eda096c67d14fa0b7c36b812d124a2db44d8871f108a192a11cc35507de0bea11bce4f18f238d211ac63f0af62e1a118c59d1c9504c633c8130844f26d42b681d1125205e2112c64b146e193a110c5771411087e1bb8236843b12f43f541df86aa2b720e0c979094506f653e884b12d22eba0ddc8f711f226a20dbc845036720f43ee41ad976606ba0d5c62d0db5069623a8af708dd066e1b0834482f7310c6658aa918ae0a3c37c413d82f604f208bc03705ed045608b8111022a0c720c9cb830e223b6c11288ab1d863aec2fd84d8832311c459b846a80531bd4013cdd907210036006802906c207fc2d18a07004d061e0cf8067032102c65bd89d709ea02c20bec5590a8a089a09cca0712ba1cfa06bc5990859025616c873e80ab1d541104029955204a4503800d016200a45bd4051878a2f62014c00d00aa1464556851715fe140c2cc812915562aa4438887306c20144201804503fe05440148bcd014a061c0db82750ade06b423c826504e2071c26f4051801a2aac094805515521464556836110e621c428b8aff0a06166404a81c7008a07fc06b8187038200f401a825707ea014204ac129001a015428c8aad15560d8443988710b32246c02281ff0106029434b8aff03fe166455481d9037e025437e824b034e06ac29c821d006e04e20a8c5bf07ea0b5206bc1510496070415e8257033e2df406b82f88273096c1ac40559552003409480b11556281c5bd81ff00aa2aa4094800d06c21664163840b1856019c0b34055955a21c44398139155a02c42cc88150ed2015424b83611792067c1cf80a9179e18ec34b86db079e1ac4356864b100a090441e89210f9215ec1f7863f006a2e1a0b3c4330c160b320b2c147084104e620d840f01ee205434b86fd0c76059421887648267203c1b68768825313cc5544105881e0f92014c029048e100c5e640ed8ca6276a058c433046d02662bd8138812713cc166407183fe1674269404b936e26d440a863b0daa05ac180402584060814104400d801a2aa450384a70e7d003655484a7001a00fc50389db09ea3072006c02506c21674006896d12ce04ca006c00d0e8500ae43482ee801b00941b085770476041421f8c510aee0d840128105021216740ff802b001a2aac7358ecf1552281c34b804b155213cc0a3846305d6059c235822d11ce02bc5ad8239007a08443a080bb0745012e025869703fe2aa425380710432274c4ed887110e6264c22a83b104c60262038c69715520ddc10b803708aa010c473404b8096071c0e1817d01a613b2025caa9028e13cc2bb846b1d760d84082859d03fe236404984d11c5601c402540998e52034a049caa9028e13cc46c859d03fe15dc1f78093014a02244b282530705024e1f78aa909e60ddc21481ba8097376466582cb018a03bc0e58c4317ea2ecc0d78d250e0e0f5442b88591a562aa45118bfb097a0f4c6b083cd0f0a37b46fd885b0a521a5c7208ef500960e2c6f086e91bee046c71c8e4d10f62e2c45080991c82078c0d981df125a2e5c7318b9916763b6c7768ae303320dcc153828b03ba048c77480931dad02665b48095900a0b82049cec31706397c7248e3503a62f84706404b9aa6356a015c025155a102c09a8293001a14742828aab0b3a00ac55484f3185615dc0a3840b026a024c23182eb046e11ac2ae84bf182a012c02c84f881272aa4279814708160d841a281330402081427c8377006e20444a681a4805707fc015407b897a3482038cee5097212dc016c6030422027c4b2402b955a102c56c84dd155213cc615860312ca00ac04f81c70bb20842015caa9028e13cc60a8aad08162b6426e8c2b0c061414267896516d2027c1378211169a0534259853e804b281c1b0802503fe1674013c4d30e7d00962df8361001200345558aa9140e129c0ff859d004e01ec27989d3005621cc43885771552051c2ce81ff0152027c0528697005a)))) (q (q (ReplayFast.packedGroup 6 0x316220813c815713dc0a8409d89ea0eca04bc639101e0a42013c02712ce25b4047c57703fe16740f94027940e1cfc01340878a5607b2013caa9004e129a03ec361020901de065809680c7167412440419bf63842019c2250c961f6c0d440279552009c018c03f07ee236a013ca0713a600340188aad08d2009c0eb81bf03b2073c5548a0700ee00340188aad08d2009c0eb81d9155207fc031800d155600c45568469140e009c0ff8b6b03ae0fe41f7803302220102031c2f901c604a401a815100c6038c23481ff03ae07640048337122d018e04380f5066e018a03bc4f3094a07fc0a385771236069c220843f08d600dc10482190c1e1c8c5b6859d096e180c12540638b3a092a01cc455058900c60138aab001a2aa401c8697060e0be41f583f507f211a4282851d03ae0764503803107de0fe42348b6b006604440ff8041883a270a018c4f307e2189401b833503fe2f340a3857708da00c41264039804e00340318aab0d2e009c28e81d7037e07640e78aa90072009c282851d03ae06fc0ec81db039e2aac0068a0707ea0fac03e807703fe2f3448b403985f20c9c19080390082009c555800d140e1c9c5b681bd101e29f455482f906060bfc5b581bf039e13cc62f81ff11b60da401b8b690c4604ec23d80dd047a0a241f2892502660f3c32881270fe61d543b7829b02be150c2a4806f05da2b0436e8939095900e60ff8603049a092c2c884f315520544192826b03d2188c01c847a80c72aa427985050a3a075c0df81d9039e281c25281470aee05440d38441087e3054235803704122d34102806301d612d4125872716d900c6018822880ef203c12e8077098501f617182e480ef106c209812c80b729e424f40419556010434b405987f2040c5fb4041940e003455587f7004e2aa42798c5f03ca279c1e788170eba154c5b64027955213cc013803f1839009e55484a71556009c34b402986aa31ea013c041140e2aa401384f3028e15dc23580e10a4614b40b084a508820034555805b087e13ec02a80e1088207fc503805b001215241f0802915c212e40554041940e2aac4e98aa9004e13cc00681ff094a051c2bb844108d6123402084f30aee051c23584a5088207fc1fc88db05f2306c01b830308da03741f280590452308a020c041013a01dc1f8807d011e00dc23680dd04320d14067860e813b281c0068aa9004e13cc2bb814708d612342528aab008201dc03e87171bb2332c16580c501de072c6218bf5176606bc69287071aa60b6c42c871b155213ec1ea8d5f079a1e1442e8def1bf6384408d853d008238ac71c88751d7634ac2798577028e11ac24680770202356c1c58a2703a638d47278e63080e129421f8441013a015440a8650813b354c6218bf5176606bc0808d5b0716289c0e98e351a2e2aa4252843f088217342798c2b1d763b3c38b8ef518ea22847358b9916763b6c7768ae303320dcc153828b03ba048c7748ed71d862e0c72f880716f2015404e40cf8e4603a204ec6f502f6122a047c0e109e605440ff80f30b220f845a6826b02c901f6070844109e605440ff8a070012152429283e10a5a05840b2880504d60f3c5a68ae7096602aa03bc66d17c601f43da849c808313cc2bb814708d607fc1f788f511be306c236862501120cd41144027955600340138a07155213cc62f815100ee2d3c1fc88db05f200d401b80e30a4614b42988161031a010419b85c301ea021e1b083e680832ab44e9887110e6124c0ff8271070e279c5b580291372270c2ce80a715c22dcc39488050fe60d24043857b013201040c4809d0155021e53c822680ef2aac0138aad140e274c4398871001a09c462f807706aa0fbc04385c301e60462043caab004e2ab450389d310e60e1c55484f302a207fc0068c5f05f200d4071833712fe00a203bc9d310e621c45b581750256126a02dcaad04de2054132403396d6126c0bc866b0cce0c74391860e80532ab44268b6d13621ca43918a7f15c209ba013cccb18862fd46a98cdd0e262aac0068aa9140e13cc4e98c5f004e212c047802913c2279c33687f703ca29941e788171012154c0e889b111e229ac02d402980520fe40438aa909e630ac17c83210c060c0c07188db006e189450381bd18be00245978525006500a638d8a0713a621c46f78dd918862fd45d981af19960b2c06281cb1a4a00340de83d51abe0f343c28dfb1c22046c69581011ab60e2c51381d31c7603bc38382db10b2218429e8c5f155213cc7358077056a170c11c4027955213cc013802907f2021e1b082fa8053003438b8dd919960b2c06280ef0396310c5fa8bb3035e34943838d5305b6216438d8a0715522aac2798c5f036e13ec1ea8d5f079a1e1442e8d2b0202356c1c58de10dd2046c29e8027047238ac71c88751a2e17340ff8cdd0e26021c50d80cf097a074c3f787fb0051033e2fd8ecf0e2e08dc7318e6b1732114c45085cd19ba310c5fa8713143612f43f787fb0dea2dac08886eb03fe274c38d8dd91dea38ac095821710e637bc5bc8c891cbe16741b0840b17060f7c3888edb1dda2b8c0cc8373054e0a2c0ee81231dd23b5c7628445095e032c62b40778e2e21d42e68d17037a34ac42585fb1d9e3bd47158e351c9e398c5cc8453114209d450d84bd0fde1fec37a8b79100e397c5c187111db63bb457181d51e46) (q (ReplayFast.packedGroup 6 0x3e403c40ef8aee07ca05ac1ff02d1021e6158c031c560c542308eba80f325b40a384411aaa08243a18d7280bb07fc3ec827902ca09440ad40318e862b4a005c1ff01f22aac5aa805d0b3a029c0ff8031155e021c0188aaf15561fcc3ff805d06c224fc2ce80a703fe1fe4402827b01de10744b2872904b2134c502881b06921a445b6890114d623e40db80790d3e13d40058a5f157a24a43e081c1030627242bb814715d1021e07888150c76283c1208da9179e1dd432582591b621bf43488679121205c4343841e80632aac3f987ff0fee0174207893f0b3a029c0ff87f9100a00c404c85c30b7e25b405a80ef083a2594394881b069229ac0ff863f0b3a09840db823502f604dc15c8869010d04de1f7818c816b07fc2ce809912da00c42df85c3014e03c440a81370c76283c34f877509ea0fbc05a41b7807a239a02ecaab0ff207fc02e80f98b8e06dc226844f00a901761b0859d014e103c05c81ff09a603c420e8033038a017434f40f1940a16740ff8361081e029c40a863b01f236a43ba80ff07be0f94696825104ae180c2e180f103e22df20e5c2ab042103fe31e80ff1a5a1d92024c59d014e2ab40ff8cfd03b218f402481ca83b307fc58f826102c9072e3018774832b14140e540c38aee040a03ec3f7018601f2076c0ed19961fe455540ed81da0d845fa8c43051a315c20783f7032904de0ff8a0f06c2167409b80758b3a07fc03a41378e7e25b409b41d7803200845c341d58b3a0d3c61f410b8896042a0e9ca15053d005e20c80a7057e005a0e5c5bf0b862aea0c5caa90156062a0dfc361179106f616480e0836f171c06340f9941603e469640f58b8603d203ac5c7033501960328075074906c62058cfc835f281c1a041ad924a03820a9c15304d1069e27a89eb0c4506963548734833b2ab46f781b110c101065568def036201020c9c6e512721b5a0c6c2a905f1062e5dc8b68831305141e1416b96b628b203fc16b0daa01fc109417f82a610720bdc34f098e0eaa06fc59901bd05d6557834b1a8105ce0ff823082c3095c25884fe82bf1674618413d8fee04f20acc387155503ee0ff82c2804f2244013408d81f6023202dca1300b5055e1b28aaa820b230408240ed81da06b2000c00107f5055652e8a611579053611f814c82a310e44ca414d8c96084c33a86d8827b1fe421e813c82970a8c3aa40b584c22bc2046caad140a08ea00bc017002202d42ce839e80d702340358c4a827b246c108413b9012205c0e841399926393473188651732114c71a8e491cbe064a035caaf00ea0d3403a806b06f5019e20582c700cd04d655f83f282670ccc140408981121eba096c14d0e5d04ae2cd8562825307fc4b241158c060452092c17f04fd046e0ff859104ae092207ac27d01e9043e2058053014e09ec3aa810e823312cc27f4115829a093a077c27b01dd042e1018154820f225c44a80e0820707fc2ce856281eb16540c540f38c7a014c36840ef8b36056412140ed8fd21d3c63340e98826313a071c96d13a503864d88b5d135901b64aa806c8163204422e40ad886616642b1409b821617da04ac3610129002620b8008812b103c2ce833e812716741038c5480db10bc08a403384f6029c207848480630d3c083402986aa329a013c60f112603ca004c009004e10cc09c8094801b2a6437b4009955200c40138029001a024c555809b012625745038aab004e2ab44ed89e113ce2aa427985010a2a003400480ab03fe02b4019855b0a8e292411c82fb07f20462019c027155a14640ff809312ba281c55589db13c2279c55484f316f6003452a859b00120d744878697102a00cc28c88150d2e07fc52a895d068e166c1ae80e10a2a140405580ad140e2b8403686fd079e1ca407487a9146a1fcc641802f15820742019c6fd079e28d43f98ac103a22a2441b83af024a049c0b98032805304e450380288137295404d8a0716f621cc53983ae815b095c1288b4c813721c404d40958012035a02cc63b103a0b72004c4cd001100e6219857706b10026013803908662aa42bb81a508fe11f40048aab140e02c4437886d0e7e03440ff81f3012a14e43b48ad10d1e0adc1594039823e002201acd17033a173454c4029925e20fc4f4873f13ae25b443780ed0cce0d641be857b0c0d00265238aa9140e009c01483d705f202b4183803903fe166c5558293001a038c5548a07004e02c401483d7015a21c4439803903fe166c59785bf1556002406580cd04b60164279853918d60adc01a40e3902a24fc37e80f7143202a457f81d9048502b60ff8027155200a45558293155a20541e7880501dd01b63aa815715c100e65038aa9004e02c4555806d155200a41498369004e2ab40ff80ee8053291c554800d004e2aac01480f5140e02c443980390127009c02ccaa903fe024a01ac2f905e600d40718037066e2b84056849502ae028c1c4402983fe2aa401380f5165e16fc555800d140e002455685010206016401483e507d62f34049854512ba07dc4f389e10233205434b86fd079e28d440287f3158208ac0e8809102f1041634d846682070c0c1e882f8812710cc049857708fa07ca077c4f3185603ba07ac433094903ce390876481df051c2bb8b5b02cd03ae205813481d30fe45fb830305f103861b582c081bb07fc27640d182662aaa067c1ff0811) (ReplayFast.packedGroup 6 0xd842ce8017010e110407440a1823a02d2015c02b15550236434878080eb1e0443980d08057081401c802a80bf1a5c40a800b079d00ae10281ff02fe017c0ac8aad142a21340c085c7036e00ac554895500ea317c0cd857b014235cc4bf83770119066e426897f165623e44808c8a811b04ac0f940758d2e20545568a151432023202fc20500ea0564102817f155a310c50781810b8616fc0ff8b7b1aa621c443980d100be06361b0804880bf2ab45078b7b10d237646f68df11a2e381c6e087190f962fc425d8ccf1a3e34ac69985cd17ba1c1470f8de106c239ac77a8e4119ba3b3c2fd81b71552332c6d98d131d062e6422988a103b20e5c0eb8ae31dda31c40fe8577018610fc22084611c560fbc6b982f900be08220c0c205016905661028075155a08140ac819a826313cc0a380391d9e07fc2bb8ebb03ca27445cc819916163b0c4548b8503b239241cb8e3503ae38ac57182d7055e3bb40c6846b1dca2edc364408d955a18ec046893f1bbe060405e8130833730145568205033605fc01c836100e207fc0b4893510e237b468b8c431b82347c6f88e070e3232ac6958d330b9a354c5ee8cb11b4e108c6678705141e1cfc34f85c31cd63bd438b8ebb19ba02247158e7110ea2e2c40a820d1bb23b3c75d8ded155a345c6898e35194a2e640cc8b0b1d8622a45c281d9100e0e5c0eb8ae31dda3b8c772848d096e271c25c8aa7186a3aaa0cdc20500ea2ab404b819a82b301d404bc09702b1066e1028075040a16740ff857703e625b43a18c05040a345c6218dc11a3e37c47038719195637b46ec8bf1155a283c77a8da70846333c6958d330b3a07fc2e68e410aee3aec0bf8cdd033607cc2e18d5312da038c62f8bdd10e239ac3828e1f171620540448e2b1ce208346ec8de11bee17346958ebb1a2e0cec0fe812f041508366d98ccb0ff21cf41e783130e462b52105cec317320662044c0ab0aee0fbc1578d7305f211b402fc26100be0222103c5cd19a507f668b8e351c922e142f78e551cae287c401892703f908164b38933019e20a20fdc9851511048e454812283c3098417c418d9dc61db422d82ce82ff2ab455781fb155607842bd817f141e0d5401589550d2e205413b810303fe046c1e7817b1552201431f818c84071e84307417f83c205fc55741e183f62ab406781e083fb065c6318eaa832b390c0ca8a81086d07ee5578589180a051c15782d7084e25b41f7835708da1d0c47a41f7970a17bc50f84eb100507c638e8a4483df29c417441ed901a07ba0eecdd91cc207720f4c58b1d85079670a83430ef5066675d819883bb2b4c0ee41999bfe28ac57181d703320e5a0eece3510ee39245c58dc911422e6421541998332076e4548e4509523b3a0eccf230465075e791820c81bf0fd406f403192aa00c20b0c16302c1070e40983a6811307f404441b38b860f9a091cecf1c820a644018b831d863b5c5158ae30332273c27881231dd20b447718ee5036620620e0ca6d0d51027e1fa85bf07cd019604f806512c906de4aa86c48147032c05141b3939212e455f4025804a07ca0d8c3db074906965f08c20833b22144458b7a80bb01745564195843a390a0c6c18d155d05462e3815080832abc1f78040831f21a40c74185830a33aa0c6c3ef055e06540c68b62832b0abc2ba837880832abc1578575031a0de4020407b80f60872094c0a70b3a04a20c6caaf055e15d41c04183955a0b1c20c83bc82ff07fc208417b92da13045d140ff92ae03fa0b8c0d905f905861dd820a8147028c369415b88020fbc303415383fa17fa044c0a506a2022209cc4f316850466192825f0231010602088e0825716942cd89b08237171c6d2411198ae0a3c290410183622ab207fca5501da0cba07ec473163611ba028c11100a206ca07ac51d01e903ee4b3832e81f315fc0b04015886603ea008c011002903c60fd8152811b03f404640ef955a02343078a0502c6274a076caab147a161a06fc40b07d6138428281c308c901f62bb807c81b728bc3b440b983fe2e02056c97d148902765f78296811f120429f408783fe0a8203ec36101bd01e63198815050d01be2bb843303fe04aa02ec519061101262bb80ac802b0054152846c80830f2c1e38bb880631fcc0d28db880172aac3fb81ff100a002c1298164801701f46218bf515561fdc69580ed020220d46488d2507aa32042448707084639ac005804900f238ac5578805006207fc07c4031811e02d44b68ef51c822ab420c859d014e07fc79185430aa22cc45f280b900de3b3c108819d044614a46a980db00ba26ac0188e570082325449385ad062a3aec22f8743010e2ab203ccaad1c82167405381ff1e4620141a7857b0c7e075c208809916622f940ce896d1d9e354c1da863f01b626ac0208c9700ba38b41b8870a80bb3bd406d89ab0062010409c404980fa2aac735800b1bde16746218bf5106a324424480ed1a4a1c1c1ea8d2b0fee0404640842303fe1ffc3f98805016a354c06d89ab1b6a37ec2938c9701de16fc2e181ff01f225b42a1843f00f2206c018805d192a25b42df85c303fe03e477a8aad083216740538f2300920d8455684190b3a029c0ff827b129605fc5bf896500a6043c08d8ceb04a2015c0ca8316809320543a18a07009203fc26e848f013a3b3c043860302c901e621f8aaf03fe))) (q (q (ReplayFast.packedGroup 6 0x38bc6f7808d1bb103065c28e2f08b2392205dc911121a0d6c27340af84c20fbc6e3818f09ea04dc19e40a592da07fc1e7869f02f620144f48c650147300c11a4013955620444af82dd0742004a044cc71115201f41cb81d70bf60dba040c6b10d5a05e203ecef503b101d670b887680e3385c43a40658bae3862030c36d02c1015e4a081ee80ab104c0ef4045809a028c10440418f0221c403a40278016136c3d085c7004e1e0200bc0d70896005a01bc8090fe60f3a017c95d155e295445f893507fa257c34f888f110e21cc4f389e10a720ebc3b48a69101204ec35489290f8205e401786a50d5a17aa00ecd0b072a0aac0b340198032006c00e8327007a3a0437382870ec61cfc09c402790e221cc407835f004e00aa016c769079e0804402863f005900861648d5c802f035c2248054802b102c2ce8065002e014c0968c590252043c6758057062e14145e64013808a2aaa008cccb1bea345c0ca400d80320082005c1ff002a045c2f080af01fa2cbc2e185c71dea01f45028aa91aa602ac147801109e6051c66585771886167408180711cd600dc0578015022e1784555807d0072281407e85c7165e170c0208577020639ac038859d1dea345c6218ccb178e347c6f88e070e3232ac24384231552354c2e68d2b1a662f747078ecf018a1a5c147801109e6051c75d871700c2323c39f80a51bb202244b28de11c56095412982591bfa38847098be10d2221d43b68b8b114207641cb81d715c63bb45858b99194a38d4630800d1bee315c6f6800b0026020408780910225020613d841d02e61ca40408b6c80c316742e18b2f155202ac27981470aee246c0308afd125a038c05289650c060aac0608191095602ec5e68403075501862ce80ab09e6051c2bb81730556030407c808103222db425580d90e52120c06980dd06ed00de01b8c8f0e7e0184052896504a60984088803d11ce0bd410a83d702a5044675d8d17178e347c6f88e070e3232ac2e68d2b1a662f746ec84870846383c6f08dfd1c42387c5c58e410b3a00cc5cb8c57001a04c201bc59d0b862cbc55484f3028e246c01b80a512ca020c12b83db0806054c10a818a806f167455484f3123600842e18b2f0156051c2bb837701c600dc4a581730f360aac06080f903222ee405d8403030d0086010892d15fa392a071caa909e60ddc01b879b036a238451f82ab07ae05c40c840dd806e0bf2040c2ab022101f600a80af0bc22aac34b8aa91022281406e80fd00fa171c1c780e30f3e080a030c0810cbe01840d8407d8d2e0da403e40fd822e05a2020caa901560044279816d01fa010464784de80fb051c2bb8b5b00fa129207ec4f3155e05b4157821e81d32aac34b80e8801b17346958d17079237e400680fc822f2aac34b80af12ce033c1074111896e064206fc697102210d206dca051286070a057caad002a30140a384f3002217840a8811103fe031406d85e1022230140ff81470aee160400a8117015d036e20583610b3a03d4038874301be019404180a5191e036c10440af83fe02ac55684f3028e102c309859d01ea037c2ce81ff0aee05cc3018afd12ca24b405740df94a2236466b81c701bd045e5568015180a05441b080710e8504462f08015180a0444555869701ba184c301836902c9044655588110d2e08041c740fd9a2e31845928e77160631ba074c7f902ad037601e836911cd036e01b81428197104c63d407d80fa072a057c39d155a0e6c1c98d5d023211ea03ec145015e03f200ac0db002a07fc0c64015802a036c2bb802b155601f450a80cb03fe025c2f08bcf0c76205434b8aa917ae0f3c0a384f3100a002c5ad81890c8a084412080c1165e270c3be841b02bd025e04b8aaa819700542e3407d819637646218df11a2e121c7038dc10e3232746a987cb1c162aac00a80db0aee00ac38d8d1f19ba3aec6f78bf119a2205434b85e11552332c0a384f300fa2aac07480150bc22aa4279814715561a5c2bb81b905560372074c4db140e1e8464c8163010b2d943e2800280fb34ac2e681ff1a66390c5698e1500fa178455484f3028e2aac34b88150aee2ce40dc82ab09ae0f3c402808480fb3bd41e78805001605945ad807d18ae09645578e2b1d5a38d45bc8e33100e3724074828f1d76310c38b869108a2318c0cc844303d103a673580e881bb2ce42bb80dc81d3376475d8e1f171639046f78dd917e23b3c75d8de115a607747418e351dc63b945cc8e49139212e409a819881b72aac34b8815002a00ac06585e11552051c2aa85590a8a03b41e784a501b6201415882ab045a05f4301809102b62942065c0150196033459780c281bb135c0ff8369010903364b68b390e85032e0158aab002a273420582d3155e005419c40a182422f32042caa9028e05aa00ac0cf002a02d203ec1ff0312051c5ad847b055e355408b846c802b2aac03e8361002901f6015807d14e6259c5da8aaf117e102c50380eb06c21a5c1f380a10802205437e8cb702ee036c0428b3281430d8406680cb01b9021e621811080fb02d455580870d2e1bf4100807c810f021c62b828f014200ac68b8c430b9a13a46f88e071b821c646d389cd1bb232746f7871b10c22ed47158529155e3b3c7358ef51d76347c6958cab1a662a6c5f887f51bc22b4c70f8e831716354c5cc8a9916162de409140878056) (ReplayFast.packedGroup 6 0x114c01c8a99018100365238aab00550016002800d148e07fc5548001003a2aac1f7800b12aa167404c8019005a1a5c000801d148e002c0bd80a51806319415b8172805b184c62f85df09ea201405140199556291c0058aad12aa1a7c4f3893f109a281440d869701ee012c485867913661c8c0774015927e381439d8e7517c206740a640059556003400a800515520074309859d15561a5c000801d148e002c4aa8815003200b2006ca4703fe2aa4000857b1a7a37642e68c431be2345c70383d51a56332c5e389cb19a607d43fa8e09090e108c7058aab1cd639041da800d00022aac01780ed15522aac34b8009155900366a98a991c5e0194038822f1732114c01c8b851c920b9c2ef802f100a37b431f81a48013291c055800106aa2aac1f7800b1b0221cc438853904c6010c00480af081a06ca004c57b03fe21440318917189605240f3400793d2276a000c001148e002c08f4001948e0074005895515560004004800700b616fc2e1800d007a291c00e800b12aa213450281ff0b3a262420e8089050a1ca447c8b6d130607ea01ec03d140e011a02dc0090169011e08d8aa8807b014c13d81ff0b3a04a4309894b1b7a19c428280a108290036523800b12aa2ab43628aa900bd001e0048aaf00021c5c5558e6b188637c45238d171c0e0f542438dd9193a38ac2e68d2b0016255462b828f009e272c6698e0b000e1c6c0068e611af2354c01e8a47155e206c34b800b12aa24fc62f803701ee391c2ef89e70176240c040403d9bde289461b8ca51732114c01c8b85100e2de454c81f5140e00ce6d28cca801b345c621828f18ae013c4e58e58800f2ab45028ded188637c45238d171c0e0f542438c9d0b9a34ac1478c57009e272c6698e0b155e1c5c0ff8e6b1c56007400589550b3a0034003811b1aa6332c5ee81f51cc22a646bc83d9194a2e642298039170a201c61080bf032d001e5238361155e002c2ce8273155a24fc4268a0510361a5c523800b12aa317c31d80f7102a279c3dd89031216337c00381f100fd0056523800b058a1eac3d48d62800b291c00582c50f561ea40774001948e07fc6218df11a2e381c1ea84871bb232747158aaf003a1734695800b12aa39042ce8361001a001413d8033012a2a84094841d025a06fc1118e73008e354c39482c90f96382c00a8a050002291c0058aaf14aa03b44aa8a05135a0cb4544897b1b8d00064d689bb137a17dc68080010b7e170c08d82611552332c01e81e3178e1e744e5812117ba016c5e68ded0a0a13bc099405b9cd62fc465489d11732114c2718038800300040634015881e0d840ff8aad01ea027c00a4005801237646218df1148e345c70383d5090e32742e68d2b18ae0a3c02789cb19a6382c555869706c2167472081ff1cd638ac00e800b12aa281c40a80050e36102c6a98bdd1cc20c2c05a811b16ca2aa466581f517f62a641ec8e491b7e2e642298039048a18ec4478aef128e0a0c3738083061e1052002ca07188637c45238d171c0e0f542438c9d0b9a34ac62b828f009e272c6698e0b1c8239ac7158aaf001625546f680b50236354c5548ccb17ba07d45fd8e6115320c2c09783d9173239242298005007301f401c8ece80132aac34b8a47003a07fc2ce800d0016255462f84f5001215142ef80e5155a184c205813d0392073c2704009948e2aac503800b12aa36945548aaf00b60024556405b948e00ae005821a803b291c00589550e8600741f78a47005607fc555800b12aa101462f8aa909ea300c632823500af20142ef402f948e07fc503800b12aa31345da86970236317c55484f5180608d4605401d948e281c00589550186023452381ff1556002c02b8b2f003a01bc04d805f148e002c4aa8c5f131a26444f089e7155e206c34b8815006e0f3c0e888051916088405e809100f21ac4340401d948e002c4aa8a071556015c62f89e113ce13d4557808d03fe00ac539869701da15140178037018a051c4bf8c8b027602ec1e7805b100a23cc0c48b5b003a26c2062ca4700162abc52a890f12aa317c4f089e7018a206c13881d1088d015e04681ff155605a45238aaf0016255434b80ed18be322c4f389e11222243409d83cf1b72015a046ca47140e002c4aa808d01873694554408d8b3a291c0ff8e2b155e37645558a070056002c4aa8e6b06c2354c279800918be25fc0468a470016255462f898d12fe26442e1869701da322c2bb814709e60d8420580ab03fe1bf440a8a35079e2cb4402819f045a08841df833d0122056a046c0c300721184615808d037e0b2415c83751359023652381ff155600ac40a80391d9e3374621800b12aa281c08d8ccb0aee390438d85cd1be2345c70383d51a5637044e58cd317ba382424384231c160a741958c570d2e3ab41e7808d100a30dc0c48e49172e36fc06a8b85113601f2004ca470aee051c27983610b3a07fc503800b12aa1a5c0758345054231fc076881508c236340048c2b01ca08b40808602818b1a7450388150c66174411240b386c22f52000c0a701660004628409b92aa281c391836312fe2db2044c59d12020a1203ec0891d7601f203ac43f06ce1ada038c07107ba01d2002c09b000a035a03ece9503b601f40628396813738ac5578b850136035e6f681f71559034e37081aa818b075c1b7839909523b3c156408d9876)) (q (ReplayFast.packedGroup 6 0x40ff8577017200141fb85e1155209b40d0814709e600fc59e81a2800b15dc0ff859d000a0334004400586c2002a001c003000a001a005c0050211002600281f2800f171c1b082f10192001a002c0cf15563a9451d87ab0f520c645568aab1d4a1ea43d58a3b0f32080400480cf000215dc5c0800b013a00ec034800518bd002e5558ea50f3208040048aa90442033c000808b155200fc004814709e6068c2bb83f703fe2e044e68b3c80132aac02b40078b8e17f4092400589ea27c437d4003819e00060028a4700062aac0088aa90d2e00040ff83690c7d001600280070006008c00d81ff04f616740538114800f00440038a47000a2abc0018a0700022aac40787270ed60024198800b01fe2aa40a081eb0062104c1b0809f002e141c18485c304be12640474007812e0002002c00101d2000c00f8023000a2aa44708a47028200242058361013e2aac000869700162abc0038955140e003400a85c316ca317c1b481a7039a073c0e28b1f111a004a00acaaf1556291c005800101fe02d2009c25f01c226f429f400d8006007c0118aa911c20504000805d039a0da45b440058006002462b8aaf000e37bc5558cdd010e00044088a0700e6310c6f88a471a2e381c147804f0e32121c6b7807b040e108c6e6802b155e08fc2fb8a070002291c00580ff18860a3c0278e2b0e3635bc4aa8d171c8234046a98005003200ca003c009000608fc0008a470016102c1b08aab03a6001c28c82c70b32004c0008003047e001c16381d30a32204434b801b148e002c1d4839f01520fa442189b900a20ca444480f3063d001e34b800101b6037c5028a470016255403680b107d2192c109888f112a041c49d838d13ba26dc64686a9035205740f6400580f6390a001ca470006281c00583e28007003455480ab000e007401485c30012104c0018015000a291c2bd8001001625540ff825d1a7e008200ac35507de042c0c240038012003400e8029000e2aa40008097002a0aa4001401d801a001c5558025004e00740c1800114fa291c0058955140e1c9c12e8dab016e06ec47f897908ed00760068aab004a104c0008a070e4e203c19884dd00070004555880f052a281c393876514fa291c005895513a6136c093800301a20e54425801c804f001c5568aab004b291c0058001155e257c0828a0514fa25544ed89d310e6183c0178060800f1674523802d001a0014004802700a6103c26e8aa9009a0d84005895503fe15dc27980250ac601dc2308211140e001c61540258aee01d41bb8024804f0024013803180022aac5038a470016255426d8084804f00b40068aab140e0004393880f06620d842078a47002e1664163802718520c6a017c725015900b62748000803337c468b8e07009e1c643e58e6b003200d461d40199c7e27445cc8453186e39245c28038801b0064017802d001a3b3c2058031005600b2018caaf0af60fbc5558175057600f2017c02d005d006600c802d86c2003476785990002291c005895500120b1c205806708f60e7c0548aab0d2e00b4408851912b6099c18f8a05086a16ec06d824101e61b8437186e507d2223c44a89250e3e27740e089b2805b000440e809709420c6a006c00101d2003200ac5c3148e02ac1f7857b001625540ff874300290036006802d155600c45548aad081600f400088110cfa1a5c0c9881b06aa291c2bd800b12aa281c2ef81ff005632340358036807b0004408867d0d2e064c40d8a7d148e002c4aa8a071932177c0688c8d109606ba01bc2bb037a256a018c00d005f0164000402d955e00ae000867d14fa291c0058955140e20746438aab0d2e02dc069819313ce27840ab8c8d0fe600c40d780bb02aa1f7c42287d502de084a00ec491035d0036008800d00120fbc2058aa9070a075200acd3f05f10036006801181d20002006cc4319962fec735800d1c562abc004871b1c8237c45238d171c0e315c147804f0e3200040058955090e2aac40886971aa61f2c64f80111c1e00146f78e3f061600ac00a89d11732114c03e8b851c92007461b402b86c239ac7208001148e002c4aa8a0718be1d0c01b81ff1bb2289461b8e491b922e64229807d170a247c55f8049098a05da00eca250e86376200ac40b0002291c00589551caa395c50f8abf124e0aec4ad810d0592281c0d64005948e0012006ca4700022abc076800b14aa03ec5554009948e2ab4002c00b00820006523800b080a291c005811f1552001400e8001001202ac1aa857b03fe0fbc0498129021201142e182a303c1002652380010af62aa40ff8d3d003a001413d800d15522aac34b80ed001100365568055001a152c2ec400d86aa0fbc065805508f6155417c80f10295001652380011a2e34ac6218ccb178e272c2e681f50fea37646f88e0707aa334c0028e2d1cc20034556871b1bde289461b80e7090e108c70581f91cd62e642298aa9003a354c54c8b79027e00e405583550af607fc1f7837f01ea02cc2aa814e801b291c0ff8aa9000215ec69e8d171a56310c6658bc7139617340fa87f51bb237c470383d519a600147168e6115561a5c24384231c160fbc735800b12aa2814006802b1036213449f8d5315320f640fc80e71732114c01c813f18be18ec40a801513ce202c5cd8c21025637b405281f2805739ac2e68e41045e0ed41858b991aa6) (ReplayFast.packedGroup 0 0xc003148e))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 7, ReplayFast.get4 done.1 0] = [0x40008800400000000008400a0000000000400200880240004a0000000000000, 0x40008800400000000008400a0000000000800200880240004a0000000000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x40008800400000000008400a0000000000400200880240004a0000000000000, 0x40008800400000000008400a0000000000800200880240004a0000000000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 6 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 7
  · exact hg 0
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008800400000000008400a0000000000400200880240004a0000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x40008800400000000008400a0000000000400200880240004a0000000000000 (by simp)
  refine peel_all [53, 55, 58, 74, 77, 87, 91, 101, 114, 157, 159, 170, 175, 218, 231, 235, 250] 0x40008800400000000008400a0000000000400200880240004a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j10.mp hpred)

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008800400000000008400a0000000000800200880240004a0000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x40008800400000000008400a0000000000800200880240004a0000000000000 (by simp)
  refine peel_all [53, 55, 58, 74, 77, 87, 91, 101, 115, 157, 159, 170, 175, 218, 231, 235, 250] 0x40008800400000000008400a0000000000800200880240004a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j10.mp hpred)

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 (by simp only [e0, iff_true, iff_false])
