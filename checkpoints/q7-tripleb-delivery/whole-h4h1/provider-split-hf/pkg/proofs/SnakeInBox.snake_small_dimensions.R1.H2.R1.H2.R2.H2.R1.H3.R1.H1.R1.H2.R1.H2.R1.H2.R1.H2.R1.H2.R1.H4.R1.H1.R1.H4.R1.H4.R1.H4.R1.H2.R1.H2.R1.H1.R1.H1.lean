import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1be3646b857)) (.fork (leaf 0xc217c2d81f) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xba16c2a853)) (.fork (leaf 0x1be2fc5089f) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1de3ac738af)) (.fork (leaf 0xee1cc33857) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x12581a)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e63ac738e3)) (.fork (leaf 0xfa1b43582d) (leaf 0x124e42274))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xbc5712e0)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x5702e)) (.fork (leaf 0x12223c46889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf25dd256)) (leaf 0x19a32c6284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1c23746689d)) (.fork (leaf 0xde1a433863) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1de39c678c7)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23d4728b5)) (.fork (leaf 0x18628c41803) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x128820)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1e61d439853) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xcb58f240)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xee15c1b817)) (.fork (leaf 0x1b22644b889) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1005f93f0)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 3 4 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 18 7 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 7 6 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021842f851) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x17e2dc4f897)) (.fork (leaf 0x14227c4e891) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x102a03) (leaf 0x144681286))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdfdb836e)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xde19c2782f) (leaf 0x12be50278))) (.fork (.fork (leaf 0xa212422809) (leaf 0xc3d802fe)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x12222408809)) (.fork (leaf 0x1aa2744a893) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xfb5ef25c)) (leaf 0x1a233c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fe37c6789f)) (.fork (leaf 0x2d03a0380690cc19024028) (leaf 0x138840))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xb355f2bc)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x14785e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xeadce252)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d632c5586b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xd2d9e33a)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x720dc1a833)) (.fork (leaf 0x17a2844e895) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x105e04406)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 21 4 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 52 [51, 50, 56, 36, 20, 116] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 0 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ae34c4b857)) (.fork (leaf 0xfe17c2b84f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x2023e440879)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ee3d479873)) (.fork (leaf 0x1021e434859) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xdcdb2362)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1da3a4728c5)) (.fork (leaf 0xe21bc3382f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xc05792f0)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x2402803004003004)) (.fork (leaf 0x1a22c448889) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x12d82a)) (leaf 0x1a23344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x10e1dd)) (.fork (leaf 0x1ce19c31847) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea3cc728e3)) (leaf 0x1ce2bc53827))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13623445883) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xb615429813) (leaf 0xe75c738c)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1e61ec39853) (leaf 0x13666527e))) (.fork (.fork (leaf 0xda13425845) (leaf 0xcf597242)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x7a0d416825)) (.fork (leaf 0x1762744d893) (leaf 0x14f86e))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x1035ff260)) (leaf 0x1e234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 4 5 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(inc h 8 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1c23646a899)) (.fork (leaf 0xd619c31843) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1822844e899) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1021fc3b86f) (leaf 0x146685508))) (.fork (.fork (leaf 0xe214427811) (leaf 0xe2dbe24e)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1021c437851) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc758730c)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ae2644b893) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x12f8ae)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1e639c728e3)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x11b806)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19e27c4780f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xee5d53a8)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ea1d439835) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd65a5348)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xde19c27847)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x152874))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x10960b414)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 14 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 17 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 25 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1be35c69857)) (.fork (leaf 0xbe16c2b81f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x20238440861)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fe3bc738cf)) (.fork (leaf 0xfe1dc33837) (leaf 0x142854))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xdbdb035e)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e639c718c3)) (.fork (leaf 0xfa1b42682d) (leaf 0x125e44486))) (.fork (.fork (leaf 0xce12423843) (leaf 0x11d80a)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x72064)) (.fork (leaf 0x14224446889) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xf45e1258)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1ce1bc33863) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ce2bc548a7))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15226444809) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xae15429813) (leaf 0xe65c5388)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1d239c728a9)) (.fork (leaf 0x1e61dc39863) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xcd593242)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xbe16c0f81b)) (.fork (leaf 0x13e2744d893) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x1025fd260)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 19 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 8 3 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1021842c851) (leaf 0x13583a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1da394568a5)) (.fork (leaf 0x1822844f899) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1021fc3d877) (leaf 0x145683504))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe0dba372)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1de3a4738c7)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x12de54278))) (.fork (.fork (leaf 0xd216424809) (leaf 0x11f88e)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xfc5f13e0)) (leaf 0x1be33c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2023846e8a1)) (.fork (leaf 0x1d61b435863) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xb5563234)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x19e27c4888f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xecdd2254)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xf21d439835) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xd4da2246)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1722dc1c837)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x10760740c)) (leaf 0x1ba354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 13 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 21 6 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 24 7 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1be17c2b81f) (leaf 0x110619268))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ee3cc59873)) (.fork (leaf 0xfa1ec3585b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xdedb624c)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xde1ac3382f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x11e88c)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x11620c05803)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xf8dea25a)) (leaf 0x1a233c658c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ce19c23827) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xb155b2b4)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x15a2744888d) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1298a2)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1da3ac5586b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xd159b244)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x620bc1682b)) (.fork (leaf 0x17627c4d88b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x131832)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [104, 101, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 0 3 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 9 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f23646a859)) (.fork (leaf 0xe61ac31843) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ee3cc5b8b3)) (leaf 0x1c22844e891))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14622c41803) (leaf 0x148689510))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe3dc024e)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x120890)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xea1541a815)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xff5f725e)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1d6394718c3)) (.fork (leaf 0x1d61ec3584b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xb956b236)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x85)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x149862))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf05d9256)) (leaf 0x10d1cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1e23bc758cf)) (.fork (leaf 0xf21dc39837) (leaf 0x141852))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xd85a9248)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xbe16c2784b)) (.fork (leaf 0x14227c4d88f) (leaf 0x153876))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x10a60d418)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 14 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 22 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 2 5 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 18 3 (by decide))⟩,(bitC h 36 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 25 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ee3646b857)) (.fork (leaf 0xbe16c2b84f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xbe16c2b853)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fe3bc758cf)) (.fork (leaf 0xee1cc2b837) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xdb5af24a)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1d639c718a3)) (.fork (leaf 0x1da1b43584d) (leaf 0x125643484))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xbd5732e4)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x6704e)) (.fork (leaf 0x16224447889) (leaf 0x14a864))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x12c8a8)) (leaf 0x1da3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ce1bc34867) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1a233c668cb)) (leaf 0x3482d0560a814a28842024))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15224444809) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xae15429843) (leaf 0xe5dc4250)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f23a4738e5)) (.fork (leaf 0xf61dc39863) (leaf 0x13466127c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x121812)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xba16c0e81b)) (.fork (leaf 0x1b22844c889) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x1308b0)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 3 6 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 82 [81, 84, 86, 90, 66, 18] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021842e859) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x14227c4e89b)) (.fork (leaf 0x1c22844f89d) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1021f43d86d) (leaf 0x144e82502))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe05b9370)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc4d82302)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x15222414809)) (.fork (leaf 0x16a2744c895) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xfbdf025c)) (leaf 0x1be33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x104169) (leaf 0x11de34270))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb4561234)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x10f18d) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x12a824)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1408d0))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x123896)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xee1cc1b833)) (.fork (leaf 0x17a2844e81d) (leaf 0x151872))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x106e06262)) (leaf 0x1111d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 21 5 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 24 6 (by decide))⟩,(bitC h 40 1 2 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1be17c2b84f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023fc4087f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xdd5b3364)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ea3b4728c5)) (.fork (leaf 0xfe1bc35867) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xc157b2f4)) (leaf 0x3603c0588ae1582a048030))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16625c49883) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xf7de825a)) (leaf 0x1da3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ce1dc37867) (leaf 0x1378be))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ee3cc738e3)) (leaf 0x10d1a7))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1962ac45883) (leaf 0x14685c))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe7dc838e)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1e61cc31853) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x122894)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762744d81b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x103e00260)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 4 7 (by decide))⟩,(low h 88 [87, 86, 84, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 20 4 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(bitC h 18 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b235464859)) (.fork (leaf 0xe619c31843) (leaf 0x114621440))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x17e2ec578ab)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe35bf24e)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xb613425843) (leaf 0xc8589310)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ae27c4c897) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xfedf625e)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ce394718a3)) (.fork (leaf 0x1d61ec35863) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xc611421803) (leaf 0xb8569236)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x12b826)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1da394668ad)) (.fork (leaf 0xfa1d42a835) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x124898)) (leaf 0x17e2f45d8ab))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xa213c2684b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x109e0c416)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 14 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 6 7 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 22 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 25 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ae34c63857)) (.fork (leaf 0xbe16c2781f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xf61cc35863)) (.fork (leaf 0x17e27c4781f) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x114a27)) (.fork (leaf 0xee19c2b837) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xdc5b1360)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e63ac718a3)) (.fork (leaf 0xe21bc3582f) (leaf 0x126e46274))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xbf57723a)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x2102202402803004)) (.fork (leaf 0x1a224446889) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xf55e3258)) (leaf 0x1ba3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ce1dc33863) (leaf 0x11862926c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1d239c728e3)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1922a444809) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe6dc638a)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1e61ec39863) (leaf 0x13f84e))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xce595242)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1422741081d)) (.fork (leaf 0x17627c4e89b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x102dfe260)) (leaf 0x1c234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 4 3 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 19 6 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 15 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 8 5 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f23646b899)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1de39c578a7)) (.fork (leaf 0x1822844f891) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1021fc3d85f) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe214427849) (leaf 0x12789e)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x10a16f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xc6d8623e)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x13a2340e80d)) (.fork (leaf 0x13e2644b893) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xfcdf23e2)) (leaf 0x1be33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1d61bc35863) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xb6565234)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x110a1f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x148860))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xeddd4254)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1da3ac728ad)) (.fork (leaf 0xfa1d439835) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd5da4246)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xba15426845)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x108e0a264)) (leaf 0x1aa34c62855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 21 7 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 1 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 25 3 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x10aa13) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x17a2d44e895)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e638c59873)) (.fork (leaf 0xfe1ec3585b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xdf5b736c)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xde1ac2782f) (leaf 0x13c848))) (.fork (.fork (leaf 0xa212423809) (leaf 0xc357f23c)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x14620c11803)) (.fork (leaf 0x1aa2644a893) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x12e8ac)) (leaf 0x1be3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be35c6785f)) (.fork (leaf 0xe21a433829) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xb255d2b8)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x15069928c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xe9dcc252)) (leaf 0x1111c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xd1d9c336)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1622b41882d)) (.fork (leaf 0x17a2744d895) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x105603262)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 0 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 16 4 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1c23746a8cd)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x115623444))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ea3946a8c5)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14624c41803) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe214426811) (leaf 0xe45c124e)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xca58d240)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xffdf825e)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13a844))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xba56d236)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x87)) (.fork (leaf 0x11018f) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf15db256)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xfe1dc39857) (leaf 0x13d673282))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xd95ab248)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2844f88f) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x10ae0e41a)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 7 4 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 2 7 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 18 5 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 11 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 25 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ee3646b897)) (.fork (leaf 0xc217c2b81f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xea1cc2a853)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1de3ac7386f)) (.fork (leaf 0xee1cc33837) (leaf 0x13e675282))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x12589a)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d639c718c3)) (.fork (leaf 0xda1ac2682d) (leaf 0x125643274))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xbcd722e2)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x5d03a)) (.fork (leaf 0x14224447889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12c828)) (leaf 0x1ba3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ce1a433863) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee39c6b8c7)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x13224444809) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1288a0)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1e61d439833) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xcbd9031e)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x4207c0e81b)) (.fork (leaf 0x1b22644a889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x130830)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 3 5 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 7 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021842f821) (leaf 0x11161b434))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822844f89d) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x104a07) (leaf 0x144e82286))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe05b924c)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12c651278))) (.fork (.fork (leaf 0xb212422809) (leaf 0xc4581300)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1322240c809)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xfb5ef3dc)) (leaf 0x19e32c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x102169) (leaf 0x1388c0))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x11a804)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x10e18d) (leaf 0x1478de))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xeb5cf252)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x140850))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x123816)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xea1cc1a833)) (.fork (leaf 0x1422744a81d) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x106605262)) (leaf 0x3a43c86d0d61a834c61052))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 21 4 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 24 5 (by decide))⟩,(low h 105 [106, 107, 109, 97, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1be35c63857)) (.fork (leaf 0xbe15c2781f) (leaf 0x134838))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x2023f44087d)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1021e42c839) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xdd5b324a)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1da3a4728a5)) (.fork (leaf 0xe21bc2782f) (leaf 0x128649276))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc0d7a2f2)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x640a813024043084)) (.fork (leaf 0x1a625449883) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xf75e725a)) (leaf 0x1ba3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1ce19c31827) (leaf 0x13783e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1de3ac738e3)) (leaf 0x34c2d8570a814e28843026))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15623c45883) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xe7dc8250)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1d239454869)) (.fork (leaf 0x1e61ec39833) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xda14426845) (leaf 0x122814)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x15a29416825)) (.fork (leaf 0x1762744d88b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1035ff3fc)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1c23646a859)) (.fork (leaf 0xd619c31823) (leaf 0x11462126a))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1c22844e899) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1021fc3785f) (leaf 0x144858))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe2dbe37a)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ee39c63867)) (.fork (leaf 0x1021c436851) (leaf 0x13065927a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc7d8830e)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xde13c1780f)) (.fork (leaf 0x16e27c4c897) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xfe5f525e)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ce394718c3)) (.fork (leaf 0x1d61bc3582b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xb7d68236)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x19e2bc4780f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xeedd63aa)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xf21d42a835) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x124818)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xee19c2b847)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1528f4))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x109e0c264)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 14 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 22 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 25 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ae34c63897)) (.fork (leaf 0xfe17c2d84f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0xee1cc33863)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1de39c678af)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1428d4))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xdc5b124a)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1da1b42682d) (leaf 0x126645274))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x11d88a)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x79072)) (.fork (leaf 0x16224446889) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xf4de2258)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fa3746689d)) (.fork (leaf 0xee19c31847) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23dc798e7)) (.fork (leaf 0x19226444809) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xe6dc6250)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1d239c72869)) (.fork (leaf 0xf61cc31833) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xa213425845) (leaf 0xcdd94242)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x13e26c0f81b)) (.fork (leaf 0x13e2744d88b) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x1025fd3f8)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 19 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(inc h 8 4 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1b235c64859)) (.fork (leaf 0x1021842c821) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1c22844f899) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1021fc3d86f) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc214427849) (leaf 0x12781e)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1de3a473867)) (.fork (leaf 0x10116f) (leaf 0x13d84a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xc658523e)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xba1340e80d)) (.fork (leaf 0x1aa2744a815) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xfcdf225c)) (leaf 0x1de37c6784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x2023846c8d1)) (.fork (leaf 0x1d61ec3686b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xb5d64234)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x10ea1b)) (.fork (leaf 0x19e27c4788b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xea15429845) (leaf 0xed5d3254)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1da3ac728cd)) (.fork (leaf 0xfa1d439855) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd55a3246)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x20230440841)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1328b4)) (leaf 0x1ba35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 17 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfe17c2781f) (leaf 0x110619430))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1be33c4f88f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e638c69873)) (.fork (leaf 0xfe1ec3985b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xdf5b724c)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xc2d7e23c)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x12620c09803)) (.fork (leaf 0x16a2644a893) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xf95eb25a)) (leaf 0x1a233c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1be35c6789f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xb1d5c2b6)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19a2744888d) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xe95cb252)) (leaf 0x38c358670c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1de3ac658ab)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xd1d9c244)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0xde1ac1782b)) (.fork (leaf 0x1422744d895) (leaf 0x150870))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1318b2)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 0 4 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 16 3 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 9 5 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b23544c859)) (.fork (leaf 0xe61ac31823) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1da394668c5)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ea3cc72875)) (.fork (leaf 0x18622c41803) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xe3dc037e)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf61d439863) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xc9d8c240)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xff5f73ec)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d6394718a3)) (.fork (leaf 0x1d61ec3582b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xb9d6c236)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x7)) (.fork (leaf 0x10d18f) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf0dda256)) (leaf 0x10f1cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1e23bc738cf)) (.fork (leaf 0xf21dc2b837) (leaf 0x1418d2))) (.fork (.fork (leaf 0xde14427847) (leaf 0xd8daa248)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xf61ac2d84b)) (.fork (leaf 0x17e2844f897) (leaf 0x1538f6))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x10ae0e264)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 7 3 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 22 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 2 6 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 18 4 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 25 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b235c4b857)) (.fork (leaf 0xfe17c2d857) (leaf 0x10d613266))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0xf61cc2d853)) (.fork (leaf 0x1be2fc4f897) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13f677282))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xdbdb024a)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d639c71863)) (.fork (leaf 0xe21b42682d) (leaf 0x125e44274))) (.fork (.fork (leaf 0xae12423843) (leaf 0xbdd742e6)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x6a054)) (.fork (leaf 0x1a224447889) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xf3de0258)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fa3746a89d)) (.fork (leaf 0xde19c31847) (leaf 0x11762744c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1b235c6a8d3)) (leaf 0x10e1a5))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x19224444809) (leaf 0x1458da))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xe65c5250)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x1d239c728c9)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x121892)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14e86c))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x101dfc260)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 3 7 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 19 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(bitC h 17 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021842e821) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x14227c4e821) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x145683286))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe0dba24c)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1de1bc2782f) (leaf 0x12d653278))) (.fork (.fork (leaf 0xd214424809) (leaf 0x11f80e)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x19222424809)) (.fork (leaf 0x1aa2744c895) (leaf 0x14c868))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xfbdf03de)) (leaf 0x19e32c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1141df)) (.fork (leaf 0x1d61bc3686b) (leaf 0x11e635270))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xb4d62234)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x112a23)) (.fork (leaf 0x15e27c4888f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x12a8a4)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x1e23b4758cd)) (.fork (leaf 0xf21d439855) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xd45a1246)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1722d41c835)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1518f2))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x107607262)) (leaf 0x1b235469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 21 5 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 24 7 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1be35c4b857)) (.fork (leaf 0xfe17c2b81f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee3cc69873)) (.fork (leaf 0xfa1ec3985b) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x12681c)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da394628a5)) (.fork (leaf 0xde1ac3384f) (leaf 0x12964b276))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x11e80c)) (leaf 0x10e1b1))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1a625c49883) (leaf 0x14b866))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xf85e925a)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c237c6789f)) (.fork (leaf 0x1ce1bc33847) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xb0d5a2b2)) (leaf 0x1131a7))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x19a2744688b) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe615429813) (leaf 0x129822)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1e61cc31833) (leaf 0x13766727e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xd0d9a244)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xde19c17827)) (.fork (leaf 0x17627c4d893) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x103e003fe)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 5 0 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 20 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(prev h 0 2 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 9 3 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f23646a899)) (.fork (leaf 0xe619c31823) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1de3ac578ab)) (leaf 0x1822844e891))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x12622c41803) (leaf 0x148689288))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe35bf37c)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xf61dc3a873) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x120810)) (leaf 0x1722d459895))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x13a2540e815)) (.fork (leaf 0x16e27c4b893) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xfedf63ea)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12263d272))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xb8d6a236)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x5)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12b8a6)) (leaf 0x394368670cc1963084504a)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1e23bc758e7)) (.fork (leaf 0xf21dc39857) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xd7da8248)) (leaf 0x17a2ec598ab))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xba16c2684b)) (.fork (leaf 0x14227c4d897) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x10a60d264)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 14 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 22 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 2 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 25 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ee35c69897)) (.fork (leaf 0xfe17c2d81f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x2023c440871)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x14167b284))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xdcdb224a)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xe21bc3384f) (leaf 0x13b846))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xbfd782ee)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x610a212422843084)) (.fork (leaf 0x1a228448889) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xf5de4258)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b83f0700dd1b43506605c)) (.fork (leaf 0xce18c23827) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1da3ac728e3)) (leaf 0x1ce2dc578a7))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f23dc738d7)) (.fork (leaf 0x11e23445883) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe75c7250)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1f23a4738c9)) (.fork (leaf 0xf61cc29833) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xced96242)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x14227c1081f)) (.fork (leaf 0x13e2744d81b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x102dfe3fa)) (leaf 0x1e234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 4 4 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 19 7 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 15 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(inc h 8 6 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b235c4c859)) (.fork (leaf 0xe61ac33863) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1c22844f891) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1021fc3d83f) (leaf 0x146685286))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe25bd24e)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ee3a473867)) (.fork (leaf 0x1021c43786d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xc758723e)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xda1341680d)) (.fork (leaf 0x16e2644b893) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x12f82e)) (leaf 0x1de33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1d639c728e3)) (.fork (leaf 0x1d61ec3786b) (leaf 0x139842))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xb6d66234)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x2023f47a8dd)) (.fork (leaf 0x15e27c4780f) (leaf 0x1488e0))) (.fork (.fork (leaf 0xb215422815) (leaf 0xee5d5254)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xea1cc2a835) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd5da4346)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xbe15c27847)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x10960b264)) (leaf 0x1ba35462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 14 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 1 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 17 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 25 4 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021842f85d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ba3544e895)) (.fork (leaf 0x14227c4e899) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e634c59873)) (.fork (leaf 0xf61cc3585b) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdfdb824c)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfe1bc3382f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb212423809) (leaf 0xc357f2fc)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x18620c21803)) (.fork (leaf 0x16a2744a893) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xfadee25c)) (leaf 0x1de3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf21a433829) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xb2d5e2ba)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x19a2744680d) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xea5cd252)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1d638c5586b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13866927e))) (.fork (.fork (leaf 0xda17426845) (leaf 0xd259d338)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1622bc1882f)) (.fork (leaf 0x13a26c4a81d) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x105e04262)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 21 3 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 0 6 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1c23746a89d)) (.fork (leaf 0x103163) (leaf 0x13683c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1be35c678c7)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f23d4728d5)) (.fork (leaf 0x18624c41803) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xe45c1380)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1e61d439863) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xcad8e240)) (leaf 0x1ea2d459895))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x13e25c0f817)) (.fork (leaf 0x1422644b889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xffdf83ee)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e6394718a3)) (.fork (leaf 0xe21b43582d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xbbd702de)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x4f01e)) (.fork (leaf 0x11218f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf1ddc256)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1de3ac738cf)) (.fork (leaf 0xfe1dc39837) (leaf 0x13de74282))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xd9dac248)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xb215c2a853)) (.fork (leaf 0x1be2844f88f) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1338b6)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 7 5 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 3 3 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(filled h 14 (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 18 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 11 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2214441812c85ab169c4c342d397922f7a168cc1304563052167c6230c4a0aa2166ca1b0c350b2e3328982858b1fec4c342c3930206a44eb81a2858322e452088bc8237376c0aa8ddc81df03bc08d42bf9a0e346a15bcd6d02a635ba157cdfd055d0ace1ad83d2856310bc26c429b8536381a157c29b1c090ab646288c3132d0aae43189848553254c4a58996854f138c4f184d8854b254c3918974854717242cc42a18c7e04c214fc1c909bd0a760e484e4853738040ab8e028533281c1ed4293852625fa14bc6b30d6204b2145c7e105150a4e3088a250c250a464bf871f0b9a1842146ca0507a90a2e3ef812c835306a44c042898f7e1f044cb4285908a261a08dc11b02610a0e4c287b3148a1ec208cc119130d0a060ab851484f713744c542798282087a0d1c1a3130109de3da8a410f7109d63e187bd026109ce217850309b109b6410826c84e30fbc1ea826f86ca0d9c090411982321fdc136c8250261099e4f386c284bb141426c425b8e8a231c44e42598faa1f64096425189b2093e1b18361024109263db89848233261c3f981190fed09167118e32835706ac63d4243835631e2120c1ab18ed08fe0d58c74847b06ac639416b82d62e3a11dc16b171908e60b58b8a846f05ac5c4423382d62e1a0b8c171170108c60b88b7e845f05c45be422d82e22dea109c17116f105d60ba8b62842305d45b0420f82ea2d7a106c17516b9082e0ba8b5a8413002c5a94207833a2bf2102c19d15f5080e0ce8af88403067457b41f382e62b6a0c4c189159507c60c48ac8831f063c55e41b7831e2aea0b7caad036e05bc54f41eb836e2a6a0f3c97d0af107764bc856083b71d244c441d98eae22d20ebc35d02410426084897e83ab323c64881bb8eb226120d5cc6f000231c20cfc19f130100964bf8105004a042a0c8c88b111a04b2014c2ed00520bd20c2cad315aa16ac4c3417596ae050c5ac417196ea2ddc0a7c651029e26020b6cb6513a62d9a0b5cb8302a22e120b4c5d5130503a65a18b41139a2c5a066cb2b01d22cb2005c00b167a2cac596815b001606640ce8b3d019a2bb457e8b0f001606740b98b3d019a2cfc5918b25162e2c2c57d81bb15d5056e58089cb160503365968b2b15c626fc572400b83aa03340ce8aff03322bc40c88ae103122b440b5816902da05c40ba815b001638c47178a608017002c537415b82b629f20bac175150d05c60b88a9482db05b4552416982d22ad20b5c185158503360ce819902e606240c78b13162a2c045818afd15da2bbc5718ae515ba2b2c55e81ab02de05ac54e8a9f15322a340668a8a83572ab45538aa901e206aa0eac19d033205cc5938b29162e06e45878afd15de06ee56d8ad3136e2b520dccb171602271c58141b7836e2a2409e8a8a836f05ac54641ab8c0625fa0cecaf3028a2bd20ccc17303222b7a0b9c199033a05cc0b7816b155e2ac45548a9d153e2a6454680cb151506760c78abe8333062456641918322063c0c28ac083230624567418f956e000c55c4189958a04fc563418582d205cc559416982da05a4551416d82e205b4549417182ea05c4542417582ea06147178e2d14bd06160058a6c82eb056c53d417382d205bc550416982da05a4548416d82e205b4541417182e205cc7168e2b14b905ce0058a6a82e3056c53c416f82d205ac547416982da05a4540416d82da05bc7158e2914b505be0058a6882db056c53b416b82d229fc0b5816d1c4e389452b416d801629920b5c15b14e505a60b4816b1c52389c52c416b8016299a0b4ca7502b725ec538400b92ee298a004c009142a002a0acc0091426002a0abc0091422002a0aac009141e002a0a9c0091412002a003c00913d6002a002c005134e001a0a8c005134a001a0a2c0051346001a001c0051342001a000c001133e000a0a1c001133a000a09fc0011336000a09ec0011332000a098c97d12f2264a097c97b12ee2642096c97912fa263a090c97712f6263208fc86b0015046e3b2800682331d8c00341178ebe001a08ac663000d043633080068207197c00341018cb6001a07cc659000d03de2e1800681df170400340ed8b7e001a075c5950005039e2c7800681cb163400340df8b16001a06dc589000d03562c1800681a3160400340cf8aa6000a066c5510005032e2a780028193001c2a68004818f001c2a580048167001c2a480048163001c2a38004815f001c2a28004815b001c2a180048157000c2a080008153000c29f8000814f000c29d8000814b000c29c80008147000c29b8000814314cc004408d8a620022044c52b0011021e2598008810b12c40044083895e002203fc429001101f6212800880e710840044071883e0022037c2a5000901b6151800480d70a840024069853e0012033c29d0009019614d800480c709dc000406184ea000202fc273000101760aa800480b7054c00240598166001202bc0b100090156057800480a702b4002404f81520012026c0a70009012e0528004808f028c00240458142001201cc067000900ae032800480530184002402780ba0012012c0570009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x2f1c1a3cbb30467082c5cf4213968e06da105c34b068e08cc1098b69168a082a1a3c34717250d2e5978349960a2c620c2ca990309091654b8184840f091410383491c31081e1038e20848b09141a583491c2d0d2e1038e1e8237046c6ec834b1b9d046e08d8de2868b0d146eb834b1b990d1608d8de0863f0c7c6ea834b1b950c7e08d8dde8487090c1a68d6a84870adc6bb424184820d346b44241856e35d211fc23f069a359211fc2b71ae108e611c823f03aa326a11fc351195108e61a78cb6846f08dc11c81d5193108e61a88ca6846f0d3c65a422f845e08dc0ea8c96846f0d44652422f869e32ca116c22d045e075464a422f86a2328a116c34f196106ae0d5822d04d6317a116c00718d90836121820d04d63172106c00718d50806120820104d6316a100c00718d107c611f81f104d631620f8c00718cd07ae0f58239017a2db411741eb868e2e5a0dbc1b7046e08b41068b6a836f0d1c5ca418584020d140c281f1036e07ac1a942ab855610644bf42519316140412841f39a6634d418f81f287f704fc2ce8598816f0d7c204819c80eb04fc03d8074812f04fc05b809700e90cb609f832c861704fc2e4832c860704fc18142f98616262a174c14105f10b9e46188c505d20b9a0a9c153106221b2004c00912e90a8e09f82a2854b0024152427384e6262a1fcc39d137a0e5a1fbc5ed143e17ca1fac17b13a205f21f9c98b09c2281c26e40b5828a02d21f5c4d913150fa6000873882ab055448743e7913a26221f2c15712d10016002876687c31ec44c2415982b2149a1e9c6ff13050f0e0a285c687831fd44c3427d800209f21dfc7f7130d0ef60a9886c84ef09dc4c243bb8f7626120a1c7b3130904ce0a18132827b04fc03a402d827a00b20d2c1a5130105760a8815c834306844c043ad913e26221d4c8a113110e9e4518988874b05644b843a3924a262a1d0c92913150e56490898a872322644c4438b9256262a1c4c92713150e1e491898a820f041c4bf4105820a25fa1c1c4db13150e0630b897e86ff04fc2cc436b8c3625fa107c61112fd080e30c897e831f18544bf415b801214d205ec20f017a2d2c0748b4116862d343138b2d16622c6c0c78b0102d22c0a05ec36b04062cb4595815b04062cac1b580bd031e2c745828201068a06140f881b706a607ac54b89ad1531056e58b8b1b02b6063a05ecb01017a2c0a1bec983146a1bfa1bdc98b12b21aac18e4379818a030c09043778e0e16a42f74375930205040d681a886e725fc131804902090dc65e186931789042e085897e86df20c441b899686a70d4c555420384062cd2188c3111bed0db61888df486d7080c59b4185830a2b5a1a2c34515cd0da601d803905dd0d9604e826304290d5e6e889031ba50d5660986e318290a9e69988271a6901ae176806b05dd09ae62a817318a508266108c231826305460389e917fd081667187c519c907ce419899683730f4c4e283dc80a301442b8897e834f069c4c0419d87b227dc1e941999046207c4cb4175844608720b9c98302e609ac390898082e71c944bf41718b7a18420b6c2a7131505ae09d825302f1043e34086830259042633e86750259038e4bf8109137a043a066c15713820e1428a400b82da0d540b5817103122dcc0ba820503e6002c0b98199033a2d4c5a08b55160206e40668b031686176c56a40cd95b62bbc0668b0316022d0c5a08ae315ca038c2fb897e819b2bf45758afb16222c8c0668b3883e707cc585820901d22c7a102c20901d208145918b3b00162d521aac347173505b65d68bab06aa05b45ce435583122dbc118823b04230d1c5cc418984220d541018b3b03120814592435596a2080c59a8b2b165a2d3c5a189cf1681080e0c48b21163e06e40c7c16f160d06260b781f3161905be101835506ae06240c7835302dd0d5e0c28ad886ab0d145744353930a0d4c4bf8aa70ae22aa21a9caa700a22aa2003cc61000e318a1a8cc9d000a327a1a7ccab057a32b21a6c34d12fe358c20c8d60869b35841558d628697371c2458dc8862326246f983111be10d2670981591c29081e70d80091c3908160f98b11040e0d140cc8aec83e708141a4818503e50d261a28aea868f2e443428982834726040d880430345092e609824b18290d16571809f15c90d0e66e8cf319ae3332198c131028a04ba197c843107a265a16ac3f105aa17ba196c7dd0b421662195c14f013e1b6410a43298b4e04fc3ee85ad05450c9e4c4889f147a2282192c7f1130d0c8e1a08337025d0c8602e8095025d0c7e6998d351072261a18ec98b1242292449441d786b2075a0fcc045009607e218dc31113110c6626f898a862f262c4ab888112410c561c9806907310c4e43c887b02590c4649d84f113150c3e4bf861501da0c363108130838f07140e38120861724dc438892a84c32654130822304350c261f783f10be10c1e09c81ad02fd0c16112813903fd0c0e0e3807485b71dc43b9812c80a30b6c0288980860310ec21c812085ff261c3fb8a3d0ff103b64bf861501da184217ec7f3130d0bee44d898885f3089410e405d842a086c02e82f7844e04ba174c6370c72265a173c8c9118a230c46381310c6218cc4cb42e59b4e232c6d442e3906a20ec09842dd83f226d40fe42db8ae6261214ec5050539016e02d812e85b337e42878dfa85af)) (q (ReplayFast.packedGroup 6 0x90e2bd8d53048517162be8d7e8b8715f46c045c18ba2174c09645bf90960e920a5c14b0265075e09081d70b5f0a541c945ab829a08722cfc2d11841167647288e9132d0c3e4bf80b10ace0c3a2ccc6f30de204c22cbc13109ba1d3445d4595908e0e922a4c7530a91164e3ed87dd02591646671833119c9163e15a82bb02410a7e4c58505053d16365a186271681162e58085cf16051626286814d042d161e43884dd075116161728db08b07020411381fe8b030a6c20f82af0af115fe15c83ef051b0a341eb442791d6238a005c245084e002c0da8bae801707ac005457d9af2221c6bd424596ca04ec5b34185848a00fc0c2457b9aae05bc6aa45799c22081a03ec371173901c603e8071073115de04f85bd072d15d64ac88811259128e251849911c5045e08b88bc806300c401645738702035410745338c42156c2998a1d0bd915c63118625132d0b1650f82c48adf25fc0988569061d04260848980808325fc30f85b3070100be01780410059158e2db82a2836f2614483856d07c105be4248986811f00d40164077811e01da08bc117116900264aa800881d305bc07481b68ac3330466b45559b4e234c6d441b5978606d45e245539a660ee469a45519b16366a2a7c97f013a04122a6c2110475152e5f58bf285c734cc1718d34825304a40974009920a002207bc2c501ee0bf22a4c73d07d1151e4c282ab081209dc2b4897e8a8b34ac69f407780ee04f22a1cc7d03b631fa2a0cd8f0a7f367c6d8453d8926106c14d841f04220abc11d453b8dc204c229ccbf3180d14de2d1837e8a6b167c1bf410d85f604341d345338ab618842f84531931223ac43784e28a5f25fc30f85b5070114b64c3874712920bf2295c3650a52053c45a45298a1a05341b245278fa21f344cb44e39312137427142d587de187c16a45258a0a0faa291c0bf018204820edc1db130d148647c88e511c51476241803d05d9146610c89d50435145605f80c10971144e03584b302f514464c5850502d9142e49b898b0636072418c450994620f4a27fc2250282133a27dc09f013a083a1efc40901760f7a27cc66d0cd204b227ac121038e13ca0a4c137029204ca181c35d017e0c0a279c13702be04ca278c227012a0862277c98912921d1c1f344eb8b4e187c2f744e7826209d43a683ba89c726241d383a90e861386320813089bf21cc43a812c89bb231c464813087f716b41fd44db82e60f4a26cc1b109a300ec1fa44cf843a270410f426584be09944ca44cb806203040b0802c898f0a5413e44c583a6074409044c38e2a1c041e944b9886e10d409044b582ee27640bc44b3835a06c40974303813601ec18144b184a604dc0bc44af931624dc43b8386895b175c1bf42c7858e0b2409044a790fa21fc09644a590fa12863a883e8845f35046938d091a2508062058431183e10440d58c3304020d3c21f8c0b045e330c209844b184208f46778419057e30dc6818d15041a08dc6628cdb19e2341468b845b1a5a11a469f846b1a9a11ec12084931b020a6c6c782311b3e081c6d882af0836107a18fcdab063d12766c48d9c892f36246cc423f9afa356411f44959a6e3522231cd0f1a5110966878d22883333a467f4415800e334a209ccbd19a508f665e8cd8845f08f4117434f847a0d3a208cc19185d103e60c8c34881b0d1c601440b97de300a202cbef18110d061a08bde8417082c5dd440397422eea200c20b17690ffe5d08bb4845b08b420c8d38845b08b420a8d24845b08b42098d10845b07c42088d0083e307542078cea83ab001c2068cd4800f07540f8822d000e32120eac1d5197d07c61a981f10816311a1a9c353080a30c21a9c34b0806306a1a5c347080230121a3c34707fe2fc21a3c34106a62f82130c9e309da13a4130434184660d1c5e54233841608cc5db420b8426082c5d1433186821f243e9833706610d264b6857c86231484231416f82de10920dbc16f166206dc1a58b48842705bc10983491665046e08d8310883b1074188442182361082249c41d0841123e6d28db68903368c6db447f9b4a36d223dcda31b6911e66c18d9488d7360c6c944699aa2090a232cd311a8911766978d4488b734c46a144559a5e350a226cd071a39112e66f8cf4888b338467b443f847233220d5cc3b035510f661e81aa886730446124431981e3092216cc11184d10ae5f38bfa88532fa45fe400b80162f5a213c00b17a91096598821282df10940b78b08884b2c1458e42079c16081a11dce09040d08c67058e0e8423382470740bd817a2efa0f5c0bd1779002e05e800b178106260f58ba4817b1094108823b046202f40c48b70884b07ac5d4442383d62e9a103ce0d040d0a6e6ff829a862337bc18844219bda0c421b6cdeb06d9107e6f4836c8237371408d441d9b86046a1a2cdc10689106e6df8344863f36f418f434d9b760c7a121cd5f048509066ae8240856f356c15b834d1acd0ade15b8d728833348420acd0d082733f4208cce7081f3344206c1d5197508e66468238846f322c11b422f991208ba1a8cc87045d0d3e641822c83ab001c1a7835119020754649435186a232821a7c34f195d06ae62781aa841b3134106420198960802135cc49040108f662281f0800f102c11e8007188609ac62b4007800e3192205cc2d080b305c201cc0108032fb41ffcbdd06a7) (ReplayFast.packedGroup 6 0x2ffc605859e8dff00ec17746cb930e0f741f886ca8df3048c08346f5881225fa2a0cd3f0a811bce3098d9e8de3262446383a68ddf10441a746ed807e17aa1cdc39b13820e7211acc13046a3052375cbeb05a22fcc30d46e984a6160a1ecc3db13f60f62373c0bb07b51b9628283648dc705bc1ee46e18daa25fc595858d04651b7617b821e8427084c36acb0102d22c0a349cbf5180e1a4a369c65b19b51b364c388450d9716a419245418c8e1502364c0bb07b11b063b6876f02591afe4c488eb074d1af634f86a10259084e10980e90b1a2cb235dc8bb148622f235cc13b05f5197e1f1865e8a7b0ecc41a853c8b9314342e446b799c60c8c67246b5841a3074619466d99c616b4672426b847a173a106c25704d506ae12b842d181a06ac610843f186e112c10682bf0cb6115466d80b919e211ec682866d06ad0d3e12b834e8d5f095c106443d84ae10f2356c2570355075612b81d4882b095c20a41f184ae07c2100c25704011a9e320830c8a7b14f409746a5850e09f234ec88111fe238a34dc0c5009200b2026c39d009a0e4a1d1c98b127a1f5c1d145799a2634b423280b908f6124c14d8579055e107c20d8db11b3e184c3238d3f045e1a5e1538d1e8a97308410483550a951a5667187d319c91a4e1688c1c82b313b40ac4691916a293445b468d926e1772345c08101c1083e2dc820e8cc3261c41086608d0f08a411189948c671a742ba439586be0e522c5c58b142e13aa2e1c09d08120e4a0a9c63302a5095e6208257187d02f62e180bd0d0a2ee205ec0bd17a11a165e18bc51762277c5d7467d99f60d7c67c467b91fe261208cc8c9130e13742d381188cef17344bf4675836606bc4ca467190ee0a5c49640b58b420dfa029c04f00a6011405a402592fe1024012466d9a2e36c46958d9f1a7e191c309466b973a100c5e68bcf036a2ebc1ff43bf87e20efa332c2b70cc734ec69e82a71a3e1092330c7450589197e1f689948be3164c316458b8b4e187c2f844339b5a0d12216c433085a304c60a8c0b13d22ffa23cc31b126e1862235c97f1656162c0744243848611e21a8c24308d509ae135835083d707ac5e845c3817a2f4a23cc5c308f108e62e18d90846f08dc2a182391995197611b8cc68cb708dc66242419a9e0902273c4e7130918a605786288c5b02a431640ab8156222c16d81db07d1161e2c38988836f02a40db430f815e0c3a2a4c7690a911496351898b0d4a1492261c4c3130512963ef84a48cb31a842d184ac8293057c0a44657931624dc438892284b7096c4c44031809200c22d6c7c906461f4c29e400990b20022284c5091305166e35085ad0b3612b2201c4230805195638d89828ca71a8c1c3465184fa0482327c9371315191e6a682408c53262426e864107cd06de05387d50eaa18b2084c981130a06dc3a88108874b251c1d244698c52262205cc46908d500c605c81610061191619d833f132918ee119834105a606d45d7462f9b0a34546968d3f1a9a18ba022c045009607ea2e2cd3b056f17146a582b68c5f09042e18d8f091e171415b862f1a9518e6010801905ee024428c411d823a189c4bf405380a601640fd404f809e01540fd46378d521a9c096458596862d0408e858d12fd123e4c48d851b1636842478493053615e4157841f0b0a106a318c943074918be69d84631a110cfe671833f19c918b6189874107d10cee672833b19c5125624a823e8c5706044d7817e8a6b1a6c2dd853483b323fc0ec46298c8623b417d406f80de04ba30dcc071839150620d85c30a8115ee6cf857a85ef089417b46199316140c0e483f28b3321c426e88bc830704dc0c141c19826166460a41bf837e07044ca4617813204f21b4c06b06d204ba30acd3f1b6235346cf82410c27170c6c746118e1223cc1d2460f820a270c083439182760e42304c6ab12b624b227cc0a7014613e44c145f78bee2622301c8bf145a22e2300c09d073117fe38385a90bd517ee24181788bf31a8c49e892c8bef0f9c51483a68bd31aac4ac892c8bcf20ec26e85e380060ecc0974179807a05e22f0c75507d1069e10e89bb043106964c081a51362069a2efc13704a607da043c07f010e26522eec87112ae24b22edc37d07a605cc0d445d5813a041a0e1c1c3004a0c5409745cf999a26146768cef040a32e420945cb807a121c17641c392fe044c049810a837b2f0c5e281bd038604ba2e4c09d07250c3630f830c8afb25fc0c78a210405014602889848af736c420d841e8a7b054409842c5930e0b141e04189848a2ec44c08b9d036a06245dc8bcc86af0d5c29e441d86ae1072234c57b08d108fe2be857b047d0c7e1ab831e869b0d5c1a642b78af60ada211c24508450d3e2a1834e800f09142a18185000e33621a8c54306a108de2a18236887f150c21f41eb848a07aa2e3c2450311082e0c28245041502f612280bc83ab09142a1818503a910560c282450a861052206c245030a10321a5c245030a0d2a0f8c185048a150c0f88cfe88030614122840086a709140c28352868309140c28340846709140c28232842709140c2821281d309140c280e8840315f42a183570af608021a3c245030a0d1c604442b801610aa214c00b0851124e1ab849282370d5c08d442186ae10821a2c3570689106e1ab841a88f315f423c446b8afa11aa120c57b0481))) (q (q (ReplayFast.packedGroup 6 0xffc1698693186608346608cdd088a0d0c39d844d0eee26144c4875f0ba202a434182e51b0a14140e482d10a2e0d6c0448d471b2e19ec6dc848b090e238c15e807f013e027405a897f16561dfc2f886bd0b1a10446f38beb069e1df400385cf0e951ec626c87ac8f5f0f2c1e283fd05e6021434341d58ba202a44c482e51b0a365c6dc809f013a02d44bf8b2b0be21af42c68de717d61df43a5800703aa33ba3d6c5190db70c5417b407f8a320e64111822900fe1a1a32fc65f05e51b664c285050eee0d6c4c1867b13121d7c2b1c5d10b421aa42b180b512fe1b6c36c85c3037622d203fc65f00fe0bca3afc6810ebe043a3d5cdb9131216cc3b48de68f53260c33c89808f4f0b4c205453d9a6634d42a9853c8b67365c4c48d8505ca1df21bdc37b1315159e2d985668f4b0d343d0c36d055d1e765ce8d331a6a154c126883b037a1dfc208834f0f2f104c33684188f2b330c66b453d907614f23c8c2b7198234ec66b878d9a4e1e2e676874b1a251e263a386be8f0f00d41fa4783813604821abc61506ad1df668f8d190ef91e066cd8d131b16349c2e2413d9866083203cc07902791dfe58b897f16561634206477d9a56119411780b90c8e11ec3bdc6131b3e36c43bcc41b0b010bd6437842684ab21bc517895f0ef1056612a815885e70bd44d782f28ef323a42ce82ad12a222f21a9c353069d1dde4378988820b030c04c81048a7f11ec309853f06ad1dd643788ff084d1dbe6d388cb1b511db605d857e8cc7345469386631a111da64378768825304940944531931225242984565839a13ca1a4c3490ac918ce49e86328ed324dc2f44767813a183a2dcc12d041f16e432c410992fe26044c281090ada216c10745f99102255c2fc4765882610623b1c7c904911d861f782ec8ca7262c49e86528e6b0b6c39a475f85b60fa23aec66f130516ee2dd8a0507ad16f64bf885b0b7a0e023adc4ff06411d66048812e8a4f338c2938ce48ab3156431083f687bf0d6c1f783de84bb0d6c12e43258e8e0c92256c6a909591cde51787368ea3036c2f7463b832a041202ec31500b916ee0b783d48a5b0b6c23944ad8b7602d2250c2750f2d0f5e0b783d688e71d0443c84a088e31d04250446d868a1602233c5a90a590ece343821c80e3262431d807106be0d6c257410982122612184c5a10b7212b2130c52705120bd418482f081ef218442b82ac80e3260c33c863b0ea2262449b886f0766260424d848d0c761d444c4875508da11c423780f708ce2564287809d053a098403886ec88cf195c3ee87db021d03de4c087510c76262407b86570fba1f6c08743b3925a1f743ed810e84af154c097824d9a660ecc69a40f792fe1d4431d846d08de245c0e4829d09da13a44c289590a1e126c2468989126e21bc233847108e611bc33d88e111b21a0c340866f07d2093409688c9115a0c2c124809f01ee088c28c40f784ae21143a380f6849b1234193813b04991d563eb868c8ea311bc23685108e6f02c406382c08adf02c42b740f781ee09d22f1cd331a6a154c2f182e28e5b16842b1463b8c76260a380c989015e02cc32085868de326243a286f087d31d043a983e88c7718ec4c489850d0617c635886b305b60a5c3a985f0894b1d04252464b92fe1c7c08a4567818e02cc186836b14360102187c30d061e159c511836a8583137445f82c10e9a192c098410985b60422099c13702651b561ad816c83b3258c0ec463b88de11b431d467d8c960b0208cc119117d18ee4c5835b0a2118be1fb803f0c5d04264c2885b021118be382872d0bdd0c2601f83088aeb1f6c2ba4579882a10621ddc737025909264c2824914360eea2a1c7c9026106160c28d0885b3107c157425784ae197c17a4257810a197c4ca807307b9093624d824d0dbd091616c8578847f1c0436a863a845b0b6431741858cfa1b543808257047e150c0c28245045a35220d5c67d05b206aa247c2d9091d0d5e16c8356883319f420c40078e021b5412b8006889b19f422642bf8cfa0afa105c6d50415075636a870103a9105636a87010829103636a870108190d2e36a8701069507c636a867d0e0207c2200c6d508010d4e36a870106a50d0636a8701068108ce36a823281d31b54074420185b219f410042d38e020b4a1a3c7010daa0d1a215c7010855002e380800b17ce2ff214dc2d905350abe16c82ae8e9719f468147498e022f9239fc70117c51cee33e8d048dbf197c4ca83fd07b9093612681af02fd157e2af86df05e9157e422855f0bd514b6422852c8e7316a4383872f01b617aa397c70706ee1cbc1fb42cd859a0e0239bc2d70c9a22d239ac98510b615ac1f0473392c621bc3ab88be8ddb0f544e483dc8dbf05bc37646498c92232435d453b8dbe14ea398c091020d1cbe01f872d82de0bb2395c16907a51ca601a869b12fd1c9e01a869a85671024159411592fe173442d852f0add04060808115117514761f7851c8e4b1c0433e86d5199a07c22c0c2d908421602390c2d91b0a118c6a086470c26199424743e7931605b40e6824e872304ec1f38a4f072105ee245817a82f3122c47681788e33103c106437b91020dea38bc98b1272194a037c057005601ba385c14d099d10a63808be50851082660682088e13262c44083a08e0b17bc50c85f28cff19fc0b289808e032f640e58bda8b3f) (ReplayFast.packedGroup 6 0xc444eb81b5093e14a4666897f16561b84614858d05a630dc34986af1866196c1068cdb198211141a18cd70e76113403f809f0cb20dfc5f586b30816379c2088d09069e345c2e78d2b0e96119468980b90e4207c433c8bb0875f1ddc471439387b6066c1fe83b284970d6c4c4848b0cf619e44c083df0cf226041ad8771057a043c1c984c7075e073412543df91c6221c43c810f027e0f7c0e6858f098e092a1efc35b0292163c26383af821e09f41c9c437086a092a1b1c40907b501fe03f821907fa1a1a199ccb91a3e379c2478d09056e344c3318d270f3a34ea188c679130109f6087867913020524125c13f0c721ca409042478a02048412785ae83ab2f3439f41ab8bc617120cac3630131052e09b814a800f001c4c2898303aa2622050c2bd0ec1021e676874a800f261400383bf1311001e4c28983000e1ddc0d5867f197226140038087057a0fbc1468c29173a171c05e84290e920f7c235866b0e7e2fe421686ad087e00f4176898905ca0d6c0dc82ab1b0a25fc4c18169091633341798d470ee61dc43bb82531b2e19ec6dc8679021e26045d881b5076a30dc357865b19b611140508181027604e419388c90b220cc4678873b089a091c19389890be224dc1fd892d0b0e22b40ca42479bce34241ab41ab8cf6238c245803d0cfe169a0cac569028502860438007057a26141ef846b0cd61cfc4c081b5173a2ec41ff82d317ea0fbc2e5867b06b606e405084a909560c442e380bd0e922fe401e82ed13120b941fe8c291b0a122466682f31a8e32e44c18d971a3e10a46dc81b10316061c0d681af0cea095c27b824b09d2091c14e8d090356379c26b87690765021e33f8777000e00f44c289830cf61cb40448777000e00f465c89851306094c6cb8d1f173a171c05e8749085236e43b88773057a0fbc6a382ed0b96145c2458c291312361466686790ebe0b944c08bb1031204fc0da873f17f210b4356843f010e0d6c2658031018201440cd819512fe0f6c2eb82ab07fa072428286870442133c32a84fa810f0ed461b86af0cb6336c222827d197226146148b9d0b8e02f42148749130619ec3bb82bd000e00f41f782ed0cf2062439f8bf9085a1ab421f87710ee626243af8bb1130206d41da8c370d5e196c1798ccd19b611142e58089095212ac188851706b6351c0d8818b030e06b40d78393096e13a433a808707fa0ccc1cc809509650e4e12b898905ca361428b8d971a3e36e46848505057e091c22a8cf101721cec23d8d171a5634fc32386131b3e36c420d85811bce134c3b4832108c2087213ec181027604e409b8327024223242c885e319e21cec2268455017211ec0e4827d097a0e4a13ec5cb0a0a32e46148b9d0b8e02f4214874917f210b4356843f036a0ed461b86af0cb6336c2228cf10e7611344c4851706b6351c6dc827d0b8e02f4214874917f210b4356843f076a30dc357865b19b61114678873b089a262431b87690f560ebc13d874b07fe018c67682d319ae2fd4660820d18660b442e18c1d12fe10142db865917d509f613e8bff18520d6c26680631bce170c2d9846b0e960ffc67682d319ae1a4c3ba427d87e609f42f887a907fa0e342bd47a987b601fc0b4809f06591cb6471848b0b4f12c44c4875f027e163c3b0457b8d0e1462230c3330d0d0ed62e380bd0e922fe42cf82090c6e2fd41d7833787fe0b4a123c98919ca16443228323066e232412383b508c20a021dbc1cd039e04821d7c0e90e5a2cb203bc0bf00ed0e4e6848de71a2e124c695829b1a7e08c432382070c2615ec15741bf9a6634d412b83b7075e06fa003c5a7000d026604c83928eeb30cc1068cc08c731aa439645a7931226141dfc76b0ee9001e4c18007077d158e4f082168a9b0714285c14706c90efe4c481d513090db620483790339001e003850506b6262428581c91b0a26143bb87a91306351c33d85631a120db420482630dca02742e1863905d2053c0a387ad073206ec00188bb0bce13742d3819d06f20efc15a86ec86db32e45ce85c7017a10a43a48b17042619ac39f8bf9085a167c21e843f17fe0b4466682e5036a365c68f8db90dc20b4c3498c390d5e196c66d8445057e0db46148c3286db0834660834319ae1cec68b8d2b08ca02e423d8c290cf22ec43bf8ccd1972347c208834f0b9e1d2c689822f1a4e191c3098d9f1b62106c08d829b0a9a0abc1b6834d1b5a366c6c582b71a761e7433145638a0a26241ad867b0ac61d7a3bec3790c2d0d5e68f85910bc633c422a873b0172345c23d8d2b06ad1b661698bf48caf061c10a40079306001c4c2898903ab262c44086570d661d7a003c67b000e26143b582f51311001e4c48cb918522e742e380bd0e922c5c109866b0e7e2fe436c859f186e1abc32d8bff130a14140e482d1085210b4356843f0eee145c04487a9036a260c6a386790d061d7c5d883ff05a61a4c619820d19820d0c66e873b088a11340ea85190f5e2e7458b8d4713061ea40da8c2919720b444c286d917fe1a0c3bb89890ebe19e45d882130cd61cfc1ff82d30d2630cc1068cc10b8e02f43a48bf90b3e30dc357865b06861cec214842d0d5a10fc66e8445089a075433f850503920d6c3d88b9d0b8e02f42148749162e084c335873f17f210b461486ad197210fc36c859f186e1abc32d8bff0f5206d44c186791762)) (q (ReplayFast.packedGroup 6 0x211c3184161854e36e40c38d131a11040642d895d129e06644cb8571107e09841de40db8d7622fc4b2832a811b258c1dd40299306001c4c2855f0cf6036c014808d0d421b12046c53503921d5c38385a911c6252436284db027e14dc2c7809f028e0582014c67b000e260c4c2875701b6238c0db848b02021c1c2d4855f00520bc404686a10d89023629a87070cf6238c24586c509b614dc33f809f0119061e6f3860e82c3087c10a82670a0e224c45f410192921c1c2d483f113ee17fc17f82fd0e7209b444b8891020222fc36187ff0d7a032c1f040db930a1dcc4c187710d7a0af433d80070a6a1c1c3ab855f09b6043c29b867f013e036c1798161013e19fc3b887730d7a1c1c26d808282c300a4046411982c2057c090408d810a05640e4811903be078c230862b011a195a041c9af0912020c0e4811903be078c0c081b1030e118404682148233141410d40db929216a41f885ff06ee0bfc06d8803023114d629a875e8d8f30a420846c5836e043a360c1610e4d1a4e387870305590e9642383a48cd725fc08e8730877712b41dd45cf85ca173c6d88de70ef1195633c898287af17c43aa429987e20a641eb455f930619e44c043b386b60eca178c55f05e118e660e871886ab0d54349460f9a5a183a230c46105ed183e69f8647048614fa002c26d09ba001409845cf852e1d52084c98112fe1c7c084430f92fe02c418745bf931223ac3a382fa8b6726143ab87348b5f14143ad453f9b2e26246c282e50a7d169e16984048b2f10341688410883f365c172847b1b0a1dea157cde71b2e2624172847b09260a6c1188207055e107c20d8db11b3e3614309458790de2622002c74f0e8a00120bfc17f135205f22bec1890e7d15ee677874a83c323ac34086830d8207822b2c5cd0e360a020ebc3230491074e280835b12fe170c14a8409013a1b940e881d306f20dcc0eb419193160644329435586aa30722a1c981176206d439244fb91de1c442df43f9851e0fe2270cb4302462d020f8c1f108322d0c5a0858519c6339431a85ac89a71c541e944cb80a2132a08bc53b0d8e1b1408b44d1816a04b21aac35517fd0e161c2834e8957060409d82fa89531d9c4bf44418e9a1d8a213c86f0ebd1056270832687e7102437343ed813a098c30743df819202c406385968767102436443af8472367a1c9c1690b9a1bd40ce41e780a2079a1c5cce30f9a33921c2c7a708210dfe6718ce50d2a150a135ccb904d50cde2b4857c86671d442f5431189ee09ea183cb9d13022ec40da8336832b1d2c2e74007800e19ec4c2876b0329064e4438192851b1dac4c2427d85a23072125c4d3097a07da0f0c31311c502662048098837f262c28086d4832b0bd44c44193884e26220bac25f02e906361bc82b283170fbc28a828c80ff30dc357402d837e134412b4007931201fc016898b1306001c257893710ee1acc1c58683021e22cc31640cd9b4e232c6d4407f9312260c016898b095e1acc35882db130900b601681591306001c4c4807f031a2614066824b10f20fa2066c983000e00b44c4807f0d0619fc0c689d70a02062c1ad8ccd130a26246a380cd10f20fa2066c5cd0b1a2e742e380bd08521d2433c81890e7e2fe4216867f09b22ec434181b50a0232e468f8db9021e0ed431c843d17fe10fc16881c90a5213c43d68b2b08d6027c1ff8d85016a1964169829717d61bac6148de7081630e461984110d5e08341a7865b1982104c66d834319ae111439d8cef089a1d2c68c8d2b08ca08bc05c86470c26123c15b8663083207c46718ce5162e0334191418b92fe064c000862d037606540c5872704fa1594090419383261a0433f89d7021e170409f818b03c10a0634c870707a5092e204897f0b9a0ff4341849f09221404087863903921a1c28c870b013e0e1413280b509d20a0414b844107e5064e0e485288317275c15d858f04fa1592066c253060d01fe003818d130a127c4eb84910a0200b44c182bd0ee20d6c125840907fa25fc18881c902b201fc343809b0e16062c13284e9019a110426384f503261e1a0acc51707da0562188c639021d0a8e25c861884fb140422381950971092e65c8b9d0b8e02f42148749005a0af4003818d130a052c58b82130cd61cfc5fc842d130630a4356843f06b6351c3b98771199a06d44eb85011a3e36e433c867f0d02043c5d884d90b8216841da83ff186e0b4c357865b19b611140f08bff05a2072437286930f5a25fc5958c33013e163432c82a3041a36145f58297198210541a18cd719de1cec3a5844d1a3234ac232822f0172191c309833283c304fc28086390d5225fc05a8727013e12e42b281d6831b260c33c8980829700f43b0402d930619ec2458989029619fc016414b931612bc43b86b30d62238c16d8984805b001c2808989135e1224041848b130619ec4c2835b04fa094c1f7824b0606072418889d7031a127c4eb81c906060d6c28082bd0296127c4eb81c906060d6c280851509720e4c016414b8296131c27a85230726132a0c6c8e3110e21dc0a586190b1e131c27a84cb0336063410e81e103010c4633c898084fb122c33d83af0392260c4c28771021e16842e88d47057a2e742e380bd08521d2458b82130cd61cfc5fc842d06b6001c2808d850912020c65c8d1f1b721124263827d17fe167c168843d087e) (q (ReplayFast.packedGroup 6 0x704377400988de00220d3c4630cc902265f58bf3080a09f2042cd2d1a7d00264c48009077e2612022cbeb06960b443774009839200244c18007005201144c2821d0cf226044eb898503f2140c1e883c905e6021428b80890336069a10ec97f041e055c4c441f9869e055c4c44045801230a44c181691972001c15380291b7202245ce85c7017a002c5f5898917ee10b414986830cf226045d889d7036a12445dc8985199a07540ab851707a20f246a380a9069e0ed41798bff00fe140c0e482d103361bac32d81750a32069c10e813d19b6027c4bf8b2b02e6330422280b510b603a41a18cd7052e14bc18382810816361437784130af609b422d80b9045a339432285ad09d201144e881f8845b1064116419b8d0e0ce423041578d0214b4087400980520cac2818a070a2e260c0038089131207244c280090cf2260a004c98113ae12440ba86810d0619fc1b9836303361a1c4ca88770a32069c10e8157013e25fc0b9885b0b9a00241c086230c4a1674251877105b60a5c05a4373857a0aec15a8473021e04fc1b6c4b909e9066e28189d7039205d424883630d0e265428c821d09d2066c30c808f013612e21b1c3e307b601cc179432b9306001c1a78989130a0cac3b8810e869f1744256432b8d0211cc08785c1095908b66f3822c861309bc0ce42f98146043a178c56712fd08de21e8236855f1ab411b429b887a10fa149c6ad087d08c614d823084230a6c10842818e761132136c73b1a3109ae39d8d1683d707ac3a440bd817a1d22130cc390d5d087e5e7873e841b0d6c1c942018502260a0f8c44113090416082897e81431dac05041e38502260a0ecc6a31305075e43983e8836f1f542384199816618a20c4c0a70c5902ae05480aa82c31c441d241598aca260a0a9c48902b10456233898682030e444c440ff907e054a07cc663130d03d6309848e81d7165c1a74029805226141df898881b704ec2df40298eee001c014898b12ae0be44c4408d85761b02041c97f081202740468373098900a601489830ba2001c04186c51311025e1ad836c8107001c4c289830052174416d80830abe05a42e681c9011b25fc20480f8810719340ec407b86b60d8a014c029000e260c4c28ccd007a1d5c5ce85c7017a1d2432a81890e7e2fe42af8cb90cf6262403d855f005226244c18985007a19ec04182bd11c6122c07d858f027e109a041c983130a19ec01480070296122c47187730ee21af4383855f131214d41e9817307de0bcc213867f0a6e027c041407b97d62fcc104808d17fe1bac6148c3918661abc106865b00f60af40508773012e122c24483d701d60224503842701ea0fbc4bf80bb08120f6a04bcbeb13121dcc1eb8de71a8e023461481890e7e2fcc5ff8c0703920b441728d850eae2e742e380bd0e922fe465c8d97054e10a46dc8427016a0c242d8897f165a098c07480db060e23241bf82011a1101ee0e4825307de00f4471848b0ec20bac07d82bb056a163c137852300f601d40708097060a011c0eb897e81d7351c65c8b9d0b8e02f4214874903121cfc5fc842d17e6082421e843f19b6111466083430e76113416883ef01d60d3c208840b060e0ecc23540eb854e09ac3a58d1901d5023607f87570ee61dc404640ff931200f4471848b0ec203ec2c7813f084d03ee0af84b081f325fc131809d0c761b92014c0291311022e0618079811601e2075c45b02c100a66668cb9173a171c05e84290e9219540c4873f17f210b458b8213060e2fd4104843d087e260c00389851a8e2ec42af81b51b2e0a9c33d8db905ca00a45f5840504fa30e4357865b19b611140758cb9173a171c05e84290e9219540c4873f17f210b458b8213060e2fd4104843d087e00a45f5840504fa30e4357865b199a336c2228983000e26146a387570abe0a9c33d87730ee20f5c0468bff05a2102c20786c7041a0d3c660826b08260d0c3a5873b1a32113422d8161011203e40878d470ee60f5c3ab8771011a05846148a070a2e2c5c5d88db90332235407a40f99306261433d80070abe00a43b983d70eae1dc404681c91972333432a8b1717fe0b44109830717d6102c363834f0826062439f8bf5080a09f4207820d198209ac3a58b9d0b8e02f43a48bf9041230e4357865b06861cec68c82a7085210b421e843f19b61114226845b0ebe351c3ab82a71b7202d418485b112fe098c06d88c906fe106468a8d2d1a7e191c12182ae81d7238c0db848b11ca23a436280f9027e028c25680eb0df61bdc0e585f117fe30a4168840b0d8e30cc1a7820d198609ac20983430e961cec68c844d08b603ec2c781471b0a02e423d85cf1b3e184c3238d3f1a5a34543728b2b03e103ee2d084ad162e1d5c0cc862f022a188c08088be81f32fac6a381b519720a9c5ce8db90d8a1a3425683091bce2ffc59682d10816103c3638c29041a0d3c660826b082636141a1874b03e21cec68c8d15089a116c69680b91a7e191c20f40f581d61d5c3b98771011a19fc37d86f7030e072415e8757022a1aec45f814f12ca25744a780f904c6069c10a822901f603d407f81a907b60f8c33a40f990b614bc1c082930ae615c43cd815501f200120ccc2d117fe06d41538b2d03e234546968d3f0c8e090c157411590b616840e488c9118e0c3408a861d0ad2137413683c30a0a08ac04e8518830f) (ReplayFast.packedGroup 6 0xf424183ef057201aa1b8c981175e0dc42d0459588e201fa299c3bf130912d629984b4888b11142ca45b1812a012c10d4575926e15d2222c7030e1e265a1ddc989108a1d1c27583bb021b04340984149886e05221ffc445199a336a036c51f05560d6c036423b84260ffa071c7070b52252411d40dd81ba038a2d7c1cb07a516b628b851b13290c2604683088b570d6c2e145a593121d0c46383ac80db0b1c0dc406580ca01b41ce45a1977207522ccc58f0b2f0fbc21343ad875a262212ec51f04b9161e1ad83808ae7262c28f84c504b901666058c208097012c02c839886a72fac16883528a6b02b429a43a9875204c22b7c5a90be914d6057856e81132ec44c08b9d01110c3618685568893112429a44f58b3a13d2020c0410ae313741a442b18562262a1d0c50f0a0a0e8213ac9850ed609d229dc25d131512d6253861f0aad039e2b4853a816326144bf80b10ad2039c0a143a785561b8a080c1010bee0e9c24584b48aaf1c1c2ab41878e1e061a279c14709e5159e3498187055915960fd81ff0636036a2b1c48b11da13622afc48b007a0bb22aec80b0c050eb61d38a2b07590c3e38f830e881b1034168871889eb26244a486f10d4e0c9a13cc4f5131508961128278811306d404445578b4a1c122a5c97f00861be22a4c66f1305039e076818f01ce04c21e1c1470dc9070666b808703823392183c3c3060d05c64bf885b02e10ac628082b08a832624437846885bb072416e44f590ee13d2226c98b0fb6113227ac93909e900c616480308a771f0c13b439586b60e5229bcb4302462d02053c5630429028e05380a3021d14d6229819e8383021c0e087c919c5119623280b908f634244c382450926021c103869505b20b8c2a041b78ee206da10ec98b043a0c62239c97f0a0a02741318315020e11cc097452f839216ba296c6a30e0e136a152c909054914764c5842f0a3e06fa152c8610549142e0dd87570735141e01f85f2862f262c2c986528517262c1458316868f157438685f4850722b4453828283d707ac5e180bd0b8e2e744ee8bc483bb00fc0ee41f9829a07e2091c62702450ce619c898886830d041a3413d868204f21c1c383130508ee064823a84a309444c542f9814e0be21dac0a307690f664ab83d886230c444c5417182e225fa1ebc48307ad0dce1b98988801300244c544fb8fae17e227ac98b0742292c1c344e79256262a1f1c7db07c5138e49a84fa869f1f641a7420f8fb2083a270c023003e06f2258c97f04c612c2110c6db044112c64bf809d004912b643b8716894f2624438893909c50a5e14b898a894b23b415043898712262a251c27f0d4911b66d68de508d9080e0638202892308940d6815c881f053c2cc420392fe0c3409885b504050ed64c288ff0b650cf61da898283fb072434381fc834327640d0433583761d5c1cb431f892e0c7a09ec3470279089e69e82b680b7089420740398072016a0cdc225044e066c19a833d025d12260a68263044111e612982f700a604e416e447380ae011c1cc447197e6167c606854a88df1e244c443558b0a138409743478426108c5dc81d517ea0d1c1aa808888d70a542e442d386be02ec1f782d288cf106c2c042198a3e0c7210bc141044a086410b81cb09b511864578d96806f06c401b84aa86cb05041b243d98a1e027418a434b930a1d5c42d83e085a710241ec40898426108c5dc81d507fe0b4c0448beb06960b4438c444d931624dc2538386852f0a5c1c343a9931223b443783a888830afc22a443f8392146221ec2f7081d10a61808510884f148c1ea43a9931218fc464832685fb21cc17e42d585aa0aac1ee42a1931213741d486f10541107e4c586a3127a0e22029c2f700a604ba091c97f0cd6048a095c127025604ba20cc52307b5104612c85b8881f050411043eb84c60faa0a4c1cd02910fc60da81d480eb073c03a40538102014a07acd151b0a03e469382b71a82191c1a880f487d7140c0a6821487d3140c2d543e78c3604f20b8c71b02e10f8e444854887130e2452a838687bf22b412441c392fe02ec4bf8263013a10240e1408392fe0de40414261983a09821ebc48b0b0e238a1e1c0e902b22cb2188c4e906210d2645f8a2f1175079e1a481e6847702bc320823a877b23ac3b588e284fb21bc13e43bb8ab618842f6422d8ba608b2091c123025d0ed62e681e2874b291c366439199e20a02014c071005108161028cb8870717040f14231815a0b8a103c231040d0d0e1ad8342800f01c4003438183761d5c2e1434388120d0a187c0af061d09d64c2827509ce15a413b437391e2230c1d3436d8cba336a120cd3d0481093e1278616868714143004339825a137c31e82fa865714140e8850a85fb1d042f042bb8572147211dc6990a761b0a108c211047509f639b83de80bb098c04e840900b9094628083e704a108b642285570bfd0876505838283f30ad415d836c836f21e40db41e181d20ffa0c9ccf104d505d6137865080130d6c0fc40078052001c0c98982800f00a40038009130605d44c241938cf621143a381e10b4226143b5819308f20bf20bac21d126e21dc304850302a6072434086830cf2043c2e0829713020cb4248849f13ae05d41b9809f0a3208a40cd865e843b1dc42524009805211240148009037d07e628083ea8383021c2bd86950826))))) (q (q (q (ReplayFast.packedGroup 6 0x2742a785d50a0a0dd41e483d1130a0efc06485f3024609fc143806f05e5052e340834f04b2055a06ec19f058614041d5839c818b25fc204817309f62114254854f045a1bf43408165079e0ddc062845681af052c397409b8136261a062c97f013a0dd42a58472816f25fc204832b06f2153a04dc0b7144e17f404d89890e8e21bc47585a9108a0d1c4a486b90e0e1c1406b409b816e18144c480dd016e1c6c4c48949082e21bc3478bb10016183459585ed177217c42af842d0bc232e414d86050bfa289c38a87230b5205cc383835b018a379c0c8829f0a2207240f281ed1a1213fc340821b1b0a133c04d8095029e051c35b816f0b1e365c1ad82e510de351c1f7859903722614666843900c20e3c61488ff089636e4256807f057e238c36987a306ae232445d416f8bde0fdc283883f108e032c15681010e821fa432c812c81bb262c1b5830b0fb6043a06bc53302c6116406b85fa818b02dc4c4860506161a044c282db0c12043a05bc0b7108a0314068897f081205cc02884a90baa0374298416d8b9218ca062c97f081205cc02881690a9d02de4bf80b7018a04744c5898902da261447f81e682db26244a4886f00a205cc4bf80b7023a262c21f835b081204142d4868f0e0e0cac2ea858f0dda05bc06885ef0bfe18d425280c8823b25fc204868f02e61c1c028893d11021874254854f0baa087c3ae83d9019205941fb8375024503164bf805102e61024082811d13160d6c280819d018a12e40b6411d92fe05cc49e88810c3a25641ac410792fe024c08e81068193032c06441919316072414f81e50e1502de0b485d30ba2083405b819084d7161c13544f3908a15ba233cc290c3111664c382b90afe16ec1bb44579316164c20f443f92fe03641d942b38a3e0aca190c47b08cd0ba63ee841e85471b5c368869083cf1b5c36884f30d21077604e8505087d034606a80d10add037631a85568193034406440d981b20372064c1e703b900be060802e802f032400b419f88ae11640cf40b5821e1bec05a410b8546262a048c97f01220d0c02b810a8303143c1748320803b00ec00c801d030212cc4c086791305060633f818087f321c41fc461d8b9224b230acb170b1a082a1c2cbff05a20e12233c61508cd186e603861985a21ad2254c97f081212a230bc2a71a3e349a2b7c7070add14ae11d87a70dde33344c287650b0a1c921a0ccb917fe2e740da80eb0a560d04308ccc30479180e15c83ef0c05183e4c28987131217243b881d682870aac0a146098b92075a301c51f084d18063ac86dc8b17058c24184d888fb120c23e437f86fe26122c4c39f0501134e2e6870309a5153625e84c103710dc6109837117390e965d783a484d709ac1cfcccd19ad0e562e6858a804f12cc097802707e901be053839f028201ba1acc09d0a5227842c4421f86b6262c440898706b20de44c1837b072a143c2a642138426075410f86850475067e0cf89808bf30c0c2c745f792fe03842e68627059917d6181858e880325fc595858d080117c60da81d48bd306d43d345d592fe098c2ea43f9926e17242f443b189660fe41d5c4b307560ec433a43eb898a0faa2f0c4230b3d165611d87a687cf2ffc1688c0704c108d665c819304d6164466b84e1046a330436c83e681d303a40ea821f0d0a07821d2c5ed1772087c1b88b9d03c104564c3874712920e9408a442b885616522e7c405084610b42cf85f4841717b4105426b99e609aa136ccf304d90a0667982808b6b33c413643ff8cba0ffa2c3c65d19b915d632d83fe83d707ac5fb455f83d62fe2005c1eb001502f605e8bf6884702f45fc4405817a002a11fc23f0809102e11f840a880708fc5fa42138426100a206c213084503a6074840286830d042064477802a15d223ac47508ed13ce2828586816302bc05844178a0a173a0adc41702b50c9619289868267059c09944ad91d6157a226c8810bd10ed64a28610815302a4226436b895a262a1aec66f13050b36166897e860f0d742da40fd82e6027c07e836a838b071427940a5814a0ed217ec7d505f90abe2fb85f904132ec40f5857d0bc230a4157807f0be20c1c10445f98cde260a1f6c40907d917de33c89828b2b10b42ca45f580fe0aba2cac595055d17c65fc859e88632ffc16884308bdb03a4211420997f22fd4104405997fe0b4402c45e180162fe4216433d8e360cf22efc8710741173e28787088b931f743ed810f130516e633989808aeb12e4263452b810e104c2c884e101d513f647f82f4864707342ef4271899a13541ea4269857209c20c4c1890b9a25fa0adc26909fa146c0ad418983121aac4c383230aea2622191c5d1021d062633c8981130a23fc44085050312161c0e4852a831326144ab85cd12fe143c2d581bb0ba2245c4c381890ee2043a0c4c10f03122622175c32305d50c7e18f87a08af70d6c0e145738a3e107a253c887110214ea192c94906490aee0ed87470575005e4c4893910e2129c0988a3b0331003e00b800f0026262c1808572882715ec666841282ab230c0aa4373931224dc1b9447d8572147c23e45b5802a004c3be4133887604ca277c9890c7a13ba2aec80f0ab916165a18b410b0a18d4336410b92fe102408541a1857a0f6a0cfc1a1033d09764c5851f04ba10e423bc43b08ee063216ec13905b9044e089868a8b67) (ReplayFast.packedGroup 6 0x362c6d08db10836046c10387a1069a36b46cd8d97029a029a051c8810d46261c49e861d1296254c1d089850b521c1c013869d0d02028c083848b0b2606241ad83d3131200f430483f5016a06b40e184c30c0e167413b883f023e0bfa050c0bb00f502564c283ef057a22043518989127200f42ef80a105de076c0cc83f5035a0da419880950d0226143b9898711fe0b6c22b85930b460d6c1e083b9066a050c1cc417f838e08820bdc09d0a1a0fac14a85aa82df0aac0c7415982f612aa032ccc319ae0652028c2050af1009e351802700ca1c1c2e683d2804f25fc20480510d460194383872b004d055660a822b182504d601180210d6d048e05680af06fd047600c801b0d6d045e3ed87dd021d04460c98205011d03be4c586a304f1036601e898511fe238406c400981de002207dc8f711ca055206cc3d702ca0bb4177806b03b60362071c13502fd03660cc81f10262051425983f481ab126421780ce81a323fc39940cf82c611f2065c5f9084d03260d982648063032402880308193261c00780cb0192033c1ad870701c6129c06886a304e6044410e40d18e0e0f4a064c35b001e261c65c80d103961a64351869f0a4a14a4158821d17fe379c443845312fe2cac4c48d851b720c6c4c2858d0ad615a42b680c90bda03645d88d471a3e06d43a081990a8230a407d82e3173a173c211859f03c2035403185751982161c2c48455017203bc58b834101d608f41368d2b1a7e191c309848f056e34ec6938d131a1104464c4831b05ea22ac23740ef886e17e40c540d181961c1c1e940cf8ed62612007c00f00a200c2034c98b12ae0e8a018c5cd02d2033a007c0cb0e0e044403480cb0e0e003c4c586a307a5003e0888985001e261c42280d10b52032c383805101c614141ad84a70062045c2b583d30d461af418c873d131214c418d825d0d7e0c94059861f01de0b32018c707108a16a401884eb0a6100c60b1835b0e0e25fc067803101860c0429283d2822f0fb44bf4111801e26141df8988820f262c440868101460c5a034c51f00d20f4a082c681062d03fe2d38618819f25fc2048026818f06ec2b8403f8826344a018c2c900621a6c01f82850bd5005e0578016816f2ee42f8406f818e0c32034c6a31315003e4c3806901961c1c00786a10ba20f4a034c98b0d46220449e82e9070e1f6c087400f81960144007820102b205a44bf8409004f25fc131854e801f1a04028800f0b9a17044bf800100dd003e38380cb001e1a044c282db11fe2ffc614851f1b72281c4c38d091a8e32e46cb805107a616bc35180cf0d1219bc0878de705ae2ec45ce857d041200040da816507ae171c2f0807f0aea0afc66686d3004e06dc4c440279a3e26246c282e512921d040cc80690786009a034cb2b03c2018c11a806880df098c05b4069998234ac66b8464804f14141a185ab081202741b2826306f201a408885b1004d018e5ff806e801f032c007820d03c5003e1068bff1a12261c6a38cb91b2e032c38380e3001e26144c38989036e043a007cd1f06b61414253806312fe2cac2c685ed080a26142b5856d0ad22ec45dc85f108461784216829b001e1c1c35183d2801f379c18c89891b0a0c6c1728c2907a601fc35e857500021d0415f81b5033211a41718b9d08aa078405c86d908f6301c30c808f1a5634fc32386130a7e367c6dc8db1001e16043018345162e36b41a0878080c714141ad80e30b560f0c1e9809700c6149207dc5ed01d217c45ce8bb905962ec2071c1cb07a5037613381dc81b3072c34c86bd0ad61b944bf40d58db20f9a065c6fb00c90316340828a8137021c136408f998209aa037c6d90c35019e36c85a680cb261c0378a2700ca17f427980cb1312026c033851f077e2612033c86f0d020c5a032c06f1312289c0328605130e262c1b5832d0fb6043a032c987130a01440b9868f131201bc38d835b0136145c28d8707019e1a043378165011e031451385fd0b52038c1ba85050c161c54391856911fe037406c83ab0966142c03382bd078e0f5c064824900ca0baa033c8ff0e0e16a407180d5079201ac1eb877108220e6c032806705e503561ed829907de0dda062c2c301aa2612047c70700de289c2fe809b0cde16a4071898919721a3c5d8860d16562e740f0871b17fe06d42f68bb90be21b6460384671982002c2af842d0bc20a6c614807f0aea161c2c482e502e601440b283750d02147c6dc851b0a2e0d6c302860b0e2a1c8c6a383cd07fa0f2c1e2808f130a33342b488ff19ae03ec22482c3036606c406284b309461314343870a81f7365c06c86b7010e16d406e836907ae361416d830b1bce091468440dd80a206a41fa814f11fe21bc24583d702c21e6c3d188bb01ba1372071c03d0a0d037607f82ac81b30064010852e81ab06c428280c5075612cc147839d019306dc20840c5804214ba037c09b0d1e0144037898b019203144c340c980de262c37e811d130d01be4c3898513121c1c04d86fd0cde05942d4894900a205cc34785170a36033c03780e30e3a1c4c437851f06b625fc20488ff077e052c06480d511fe25fc204810501b202ec01e83db057a163c437866f11c6122c07d40d58bfe17cc41f884701aa041c17380dd069209f408b87a302621484471836f132e09541f2406f8a3e0d6c4bf84090d1e05cc02880b70952)) (q (ReplayFast.packedGroup 6 0x3ae6968d4081d334ac22e40e79a563502072c4050859038e6f2849281bb379421040d99bca0b6206bcde7092502d66f384208153379c16c40a3801a093a04ac0e7130902461b08476810710e423a406f89a6260a02dc029047d01260e681328053084c201401d931200240778987130a0074014805b12fd010e10581d480630afc22d4029841e06dc0874027965a0554295401d869e06dc0874017804e261a004c35d130e005c00483ef057200a401880090a3e0072018c3dd003a002424189850572058c024898910e224e400b82bb033200f404183ef05de01bc01880d90086151c04a4083809226244388939001201bc35180170e8e020c0b485d70bb206242bf82190152115c19c84ef0f1e1e1445383de81070024024806f131221c43a3837312721a8c261861d1296254c19783b5132e2614144885701060072005c00b0861020e3a3804910e2002428f8031050609dc46b83ac80df005c004897f130e1db41698572809301244c58017001215fc1ad80c1017e0c0428840499316147c0044043807a0cc40d683f4804b098c1ac401d91be1a0c0824017930e005c00e86a30e0e00942e684c307a61a8c49e898910e218744a5872300120ae424189890b9a2364021816101ae0ddc0ed883f055a0eb2012c01d127a16a4351870712fe262443883f9004a19a427c864301ba0c5a012c01d13120fe4041897f081200a4351893d10e218741ec802505d2107c3ed810e804b0024241816301c9005e00e86a3004a17342618009130a262449c887100de005c2e684e311fe236413a84b501ee1e4c35f4025930e00742d48707022e26141f180a2803b002428e89890012024415c898b001e147c1ad886f003a23b40768986803b261c6148b17081a02444bf8b2b0c2a0fc405a85e100fe173c5ce86e1036a018c1ff898910de0b946c280090572003c6cb858d0b9a262c28f835b1bce351c38385a9009232e466085870b12009405c847b130a33340718cc1036a2ffc68f81730e3e2ec40758065003a191c3098d9f1b6216041a28dad1b36362c15b80f90eca047409a852e81c7236407480e306660e9c29a40ed9312190c4bf85cd0e0e25242ac832705420e54074883f0e461c542b340e992fe0b5407640e39312252437884dd082901264c4894910de23ac02440b581220cf44bf40918012262c0e4825c810f1614075406f8b9a02cc03740498b4a0eea00ecd1f045e007469540259a3e11746958d09011d00761cf826c801319bc4c3898513120efc65c82e5173a171c0da8c29004a262c6668de71b72007433c833d0b1a2ec42be82090bc2351c03f85750da601244c28989077e32e46668c29173a171c00e86790afa0cf42f0807f0da608242ba8d4717620b940da80251bce262c6dc8087130a26241df801d067a1734012814d007a0fbc47f870713160d6c28281c902a60c0c12984f1001207e40b285130a36121c1eb87710ee61af426d83e903ca1a1c08583fd01820682043cd9700b62cac0f08063198216240438d0880932c5c11d8063198216240248d97010e3422024ccd7162e2ffc5d881b50a0a347c0a6804916561dfc07581c104da34ac22e80f50eca0cec19f811d026a07240a984f10a5e0bdc35b84b304ca04e422f815c80b70d6c19585f501bd00764c489490b5226141df8cb905ca1c1c012898b06b62e742e38405185214146668de71b7225fc59680e3003a0274204808d01d22c5c6cb8315084610b414980b5004a262c282835b12fe102404e8315130a0e0413188ff0e0e1a64151868107061cac00084b10122131402d812e816b178403f810707fe0db46a38cc10b12021c684401d829a0d6c282897f03a6098c04e8409011a1a6423584c50912099c09d81df003a05fa043cd85199a347c66080a119ae34ac122845d010e02e405a40e3930a23fc012898b06b614144bf857b035a037c15e85f507ae057c07140b59b0a262408e81230ede02d208bc97f0812027413184b10a9605a438240498a0a098c2d5804902f5041e5ce80e9013a098c0da8c290a0a018c0e48107046608541b281970a6d041e5ce8bb104c606d461481c9027a016c1aa40e589b214ba024c049033d037e1f783f2816b14f419040a1999a26141b681108107098c33b852c804f0d6c1af84ae804b1d740b28985131202d401285cd054a1dc449c80270e0e220435189870c3a252c02183f706ee20fc42384d30b3a0aa4380810f0de20ca409880e501be03ea021c9890c3e1884312862309ba13d2014c35b06be107a012c773130e24e435185df014205b44bf809d04c61c1c35181b1004a010c0b4821f0bb6170c1be8681029a051c0d184570b2600a402f80828143028408b841e816b26144c48027020e02d44c34107930a262434e8987020e158c05040b58b9a1a7447488810a4224e438386a30b52187416785ef107e134c15440a381420ba408740a192fe102404e826311021a8c49e83a102da0d6c18a852e804f1c1c5ce85c7036a26144408ccd004e1a8c6dc8d1f130e34240b6893d17fe0e8405182bd0ed61dc41f78d4719720abc4c48d85012a0b942458701021e19e42e882e90fba0cb45d8857d0a5a028404f84230b3e30a44bf8b2b00fe166c0f085750da60dfc11a8063057e34ac660845d19ae02e40438d13045e349c323861308fe085c2f18d3b056e) (q (ReplayFast.packedGroup 6 0x349c07386470486080201fc003130632e46a38d09001626244c381ad1a3e2c5c2068beb017a0164072829b05a22ffc595897f0b1a010c29c82610aea30a435a808f034a19bc0af8b9d176201142a1820b08c610940738241048600fa003cd0902c1000e65c89830006001c0618d09162e10340058beb017a0164072829b17fe0b4405680ff0aea261c1538c29131219bc5ce82130a721ad404780310392351c17285291b2e045410580850c8e090c23d80d7040e02a40f38d850de5051e58b821302622e743338bb0822b30a41688bff17d62c5c3778679038103fe614807e8187001c0018983197230a46848b17081a002c5f580bd00b2039414d82d117fe25fc2c68b2b008614e41308575130e0a9c061808f0062351c4c482e50cde2e740e186ef04160214323824301ea171423186790a85030e5f58b1712fe163459580430a720b4461486b480bb0cec19f8135023a09942974007930e000c4c489830b9226143aa86b302ad000e4c1800b03922c5c2068beb017a01640728cb9053634244c380ad05a22ffc4c4886f05ca347c282835b033a030c131805d0686009437283650b56000c08e8c29029e06ec03f8575130a23fc07f8989130e24dc2e4886f11fe19bc45d85e7058a076c00386790cfe068a07fc8bb11920b8c220866f173a084c29c86b5199a03de6a386d30326151432382430f2203d607b80d7040e36140f840c38186260c65c8d091a3e2c5c206800b17d602f402c80e505360b445ff8b2b12fe1634021853904c215d40c78639011e06945d88d47130e02b43378b9d036a0d4c1058d2701ce191c1218c290a86109411380f502861252061c679130502b64c08679130500fe68f800b05a22ffc5f58611007e349c073864701fe051a04fc0ad0405002e4c1800b1316081435180c4810f004c06183088017260c3418983040a002c4c48987069e1a0410682db1309018e6c2803102f5002e4c186831306085c5d8800b162e103409885e1185201fc082820f042a098c4c28ccd17fe08144c384fb054e34246a389891b0a0b9408a81b70cde32e435e8b9d02b61a040da823b165a0734031809f011e158401880870172021432380ef01ae081c05481e70de6365c281814d014d085e33c8982842b260c33c8980841f260c1028987130a25fc052820f131206dc340812c821316e4084420d8d020bf409642059306002433c898083ab1e2c2a2820c823f090c08f409b999a26143ca809a820f365c083417b8172081209ec9891b0a0b9409e40f581ea26246c282e502f60752106c6471a4e090c10641479312361417280ef01da051a106c5c5023f047c4c441d583ce078c0ea420b8c2200fa0f8c0ed03e106860d0869703a508162a28647020d08064c48d8505ca1bcc077814681ff17141138553049a03fc2124087930a2c5c03280870f1505860ca80b302c101966668064828f038c0f38146832b34244c385c50462058666681611309041e4c48d8505ca041a09ec5511b5a120409e82008137026c10281948413361437941dd85ee066c37f41d583aa36b40ee8206840307740ea820683f336b40f6410788f6041a022c9811762011208fc3af0902035c10380a905ca079a022c1b50089033669380eb0c8e033437980ef016a079c08f41ab8de6120406b82070152079c09e8555035615420f8c1e7015106f60de898a82bf19e44c14131881a04c40af40b7874a17b405b40dd9b66037209ecdb3027907b66d98344816b36c405a411b9b62046a0f3cdb1027907966c68d9a83c7362c24e41df9986161a0eecdb90f49035e6dc80d681c736e407141d59b721072074c39101d1074e14080e8834b0afc07441a18502116a0cac41304d9056e0d0898281970fbc0654091832a25fa008c0110121041611b8104829701fc215810481471a0c0a5407982b602340a981490a020de409083b700f2028c04c83b103a609ec22784470349074e0f781e90c55025e0a481bf086a025a0e6c2590b8213420dec1bf086e06f2021c04302bd07064c08bb10381071e4c48d8505ca0c7a0e1cb1712fe2cac2c6840a831f2ec40c78980838306d42ca41bd837e10d40c641b393161a043418871126e0f8c2c982968273050409c41ad9316255c43889370fae139a0cbc19712fd06a63b584fc8343083c087419f93060d3c08741398272124203ec8c90cf900a65ce802917d601f4044419d8032008427889d50eb506663378982831f063c2f4415b893e056a0cac5cd0329065e3108336832b1c6c17840c58d0603120c8cd27023a1e2a072c0bd01c903fe0de8b1712fe2cac07f418f962e10020c2c9830cf226020aacccd130a01fc369811102aa1ad20bfc2d104c101960328d12828734cc69a883b1a3e33344c28495028606120aecdb102b903fe2c6872481eb363407a407d8c3203fc03e805a80a333344c280510e4905ee17280ee82db101c36f41618b8a089c2a987970849057e206837082bb03bc236414781b2081a083c6f31b72041a08bc6470b8a1bcc08b41438aa619b209ecdb9083504ce6d88344822f362c6d88d9b086602d408b4131836a168208fc0a9040d045e05482108217349c091878a808706d4021410781ae36c4108841b015103b66c580ec820b33344c2844b040a15d207cc4971b5d03de11c847e81eb08e46d040ef8c2611fa076c6131b41) (ReplayFast.packedGroup 6 0x6140048beb01ca02f45ce821308e206d40018989001610e415c851f08760634370806702fe04144bf858d1656361406a8d970b162614172835b0726351c68f8bff0a0a0724168840b1852261c68486b50dde004422080a100ca02e42a28d2708f6045a00dc983030a00244c4800b0992135c0018b17081a2fac07280bd173a084c23881b508720ae428f843b031a1b84033817f020a25fc2c68b2b1b0a03546cb858b130a0b941ad83931a8e347c4c38d0907f22ffc168840b18521ad437780a100ca069469380b901d611ec32386f3002217142a88dad03da046c10881c7092a1094028867917610046126853d0eb60bdc2b4862101fa1462005c0030a3e0d6c28880030a3e0ae42c5848302c6033c24d848d00160fe44c3400b82a60d6c28281c503920a7427486df035e097c11183f50a5e146401a84a30f05000e4c28983000600ec4c340038006002c4c3837b1305002e01181850036002c4c480030046260c4c383f91a122fac58b840d017a0044437898511fe0af447188ed173a084c61484710296054c0c281b505ea32e4245835b0812347c66682b51a8e00a428d86790cfe2ec403c802d0476365c220806700f605542b085450132029c28785c501161e32014c9890006008c4c1898707f2342458b886f0022261447f82bd11c623b45ce8213030a351c04b812c8047347c0058beb162e103405e801112fe1634595804308e230a40a58d0900fe26140448b9d0dc206140da807b014206944c482bd11fe260c17a8cb90046351c33c80450299008e4c3800313120fe44c140118022000c4c3837b1305006e011801b0392098c282809d087900464c28983030a004402d801b00520d6c20481c904c6141404e81410441016e0448983130e00445ce811f02a2000c4c2809106fe3424666800b13120efc65c8beb162e25fc2c68b2b0086138461486e100f615843c5840d017a11c402d817f0142347c69380eb130e039414d844b06da06846a3864704860fe41728679008a065407a407b80ce1862008c0c3002100ee00180a3131100460088985130600a64c480030146261a008cccd014a262c0148983001626244c283bf19722fac0c281b501f6000c33c8b9d162e2ec411d821300ce119c2b0851b011a23fc20680bd185211c40a5835b0812347c0a98d4710de261c6848155034a00ec47187710cfe043c09f80f1000602944c58029130603ec005898910de261401d868111fe238c3b885c10ee618dc0a3810f027e19fc4c381871a3e2fac58b840d017a30a45ce821308e2052c6848185036a19e45d8823b00ce0efc65c8155034a333423385610a3602341ad840902a6351c287895112be149c3c58d2701d6191c12180cd1b2e11840a48079048e031c1938011012601ec09d82e105be0ec40be40f1813214040a48079048e031c008809300f60b8416f83b107e9033668f8d850199031e0a48247012603cc07883b1058500ee68f800b17d62c5c20680bd014a262c6148b9d042611c40a58d09030a06d400189831312261433c8bb10476019c1df8cb902aa06944c38ccd08ce15846a3886f0916031c00589890916347c5f58b17081a02f4052898b005230a45ce821308e2052c6848185036a000c4c189850cf22ec411d8067077e32e40aa81a5130e3334233856111fe0d6c2048d4710de143c01d8d9701161e2c08a40c78132140401d40999a3e365c03e85e30b220752045c1230d6e0514063804c80770614052898b06b600a407f8099039e0c1c045828f08a209ec0f481ef025e12cc01d817681ff02944c58029030a02340a48409013a091a07dcb17081a002c5f580bd173a084c23880a5131600a4614807f199a260c4c48985077e32e436988ff02960d6c68f8d47000621bc1c981bd130e34246cb812d11c61dcc3b88637028e061c07d807d0bc616440c9806281f725444af8d9711fe347c437852701fe064c4618063064e0d242f181030f3203ea0a3c9830e261c0c1e9412d9b2e260c4c5835b07262c5c206800b17d602f42388c2900fe33344c48985077e32e4369814b1a3e000c437812d0016262447288e9162e10345f580bd08e230a403f8ccd130626141df8cb90da6052c001895112be03fc38987030d9e0f4a096c07d0bc616440c9806281ff347c0f9852701fd02964c38989126e000c2e4844d1305026e4c280a5036e04b2014c029023e261a014c0290cde260a044c66f130500a66a38147162e25fc2c68b2b00162fac5ce805b1a3e103405e804308e2262443780e5130a333447f8983077a05fc65c81050da619e46148089008a00a404d81d3029b002c5f58b1712fe1634595805b081a02f4021847102fe3334369809b1a3e26241728d0900ca349c00380eb0c8e090c07a4147828e17244c341479312051c49b8986828f000c2268982823f000c4c48985036e067a014cb17173a1b840058b2b12fe163401487950cf2011208acd2701d6191c1218d85035503fe0c98062818719bc4c140ad84c604d408e81230d6e06043008145081d000e0018989077e2612053c647023d00fe0a08225014e072c2ef4003800632e401f8d09001626244c38983035a347c58b840d17d602f402c80e505360b445ff81470a7209842ba80ad1a8e30a435a808f034a00946cb80c3001619bc5ce8c2905a22ffc5f58b170dde19e40e040c38416)))) (q (q (ReplayFast.packedGroup 6 0x2ffc29c86b507fe071468f8153007a34246c28d47130a3334050866f035206945ce8cb90172078401283850c8e001c076813d1b2e118408081db095a172c263803b0196148c09d84bd0a360d8c0fe4017801a00e44c488770056000c00b83ef01a609c2015c003057a17e44c2813711fe00d200bc00d0006005c2fc8069097e0c8a00bc153002e00ac4c38049001a262443b81c90072000c1f7803302a6005c0158987001a262443b81c90072000c1f784cd097e06e40fb81fb027608a411185bf0b9605b2019c033097a146c12581fb033604ec2df82f28067003400183ef13120f540dc80c1017e01ac4c081c5007e054c0068877125a25640e4850f00060fbc1c68407130a14640cd81a905e5005e00b89888057261c006898910ee072401c800307de076c01b836109aa13041b381f702760bec2df848b007a0c8c03482ef0a4600cc070802b00a500de4c1866f009200344c48877125a143c4c3805b097a000c25f806900d626040e280cb04fe072401c830503b601b4006898910ee00e4001803d03b612f425f806900d6260400c81b100c2003424581db0072000c0e280cb04fe04bc33f803680c305dc06d806080db04bc17b85830aca1ae4245806080d719e44c140699306000c2fc81c50cf22602030c00d000600f427484ed130624b44ac81c900720fbc2a6806b05de01cc03080190cf219fc4c0815901920602030c3690cfe056202dc1db039200344c488770072000c1f781f703f604ec17d85bf091600f40a983230bf201ac0ee851b09ca01842cb40498b92261a01cc00d04a6000a01ac00311c619fc0bc400d857200340b381d1000a00d401485b307de00f424182ef04a6012409b81830dd200e2006c98300de0014034803504a600f41f7848305de147c006805b12fe26244c382bb126e17244388983130a183c03681011192232c09c833100e226244388005007a094c4c389370576040433d805b12fe22b4470824880e319c42b5877304ed01be33c8980806b016c4bf8989130e001415d89370b9221c44c181890a3e0d6c30781b9055601bc48c80350cf2260a01ac98102c619bc14688eb021e02541fd8035021901be3078989130e24dc2e489830d0619c2034c00506060b1a02dc0050a3e0fbc1d9400d800a003400980bf04d1014e17b825305ba014a028c51f060610a2026c62701c1001628f8004808b163c06f403387de04842c7803300d5010e2c78512807f17e40ba403b88c221bc1934035807a1bc412d848502d500b6238814a8013002400540278176044a00ec2950099003e4ca8675090e0fd2004c01d130500160c2800501aa000a002c1851306261c0028989126e172400489570c1e0be43384005800a072412e8002800b00244c38983131225fc00287550d621acc04d4005930a002c4c4886f18522c5c2068beb017a25fc2c68b2b008611c403f842b0012261c1538d9713060b940028bff1a8e0b4429c86b507fe34240508031001e19bc4c1400f973a06d4370838500ca006c3238243041211ec013835b1a12002c168898312fe17342c68b2b1b2e30a44c48beb162e36142a885c508c6014414f8bb1063615b40164005801225fc42d85cd1312258c1a7819702e202442b584df00fa0b043cf80048017261c005800f02d2000c15c82b3001e25fc2e68982801f260c007898b00121a8c062400f8012003c0848009130e13ec001851f01060d6c288400f800603540078988805b242c004864912fe00b401a864b10b61374330855d0521003e0018009130e261447f8949001e147c15c8757007625fc04688e107c20aac0438301019e01c40ed82ab10020d6c365403b930a23fc004803b069500b6004897f10b600b201dc8e1000500d6004897f0b9a0c3a016c0090166027a013c0b503f2009a014c983003a19e44c040278152081a012c5611a3e00940578d1f1a12261c2a280e7032214f2012cd09011e158468489870a8a039c08582e28047078403d401b810a185c075400b9316002444081d900d100264c289870012260c005837a801300a40168185130600244c48263013a002c4c58987126e00fc68f8b17081a2fac05e805901ca30a403f823705a22ffc0118bb1026214e435a83ff1a1202840d28ccd004a365c4388d4700062e742c581b50382095c377854500ca191c69382430b8a0ebc47f81b3003632e424a84250eca009c6718ce5071602b415287d103960c74037894b055216742224029805200b633789828053351c68f8c2905a22ffc4c1818500122fac58b8023176204c429c86b5031e1bbc68480651a4e25fc2c681b516562e740288425044e103405e805900fe077c08880eb01ca08dc1ff81a50c8e090c4c3898905ca002c6c280ed02ba078c0d984951972050a011c6791305006e0f2848101ba006c10340079a1201946938006803703640f68dad01f20b946c3401191fe09f41d4400b930619bc68480030572260c0c280091312147c06a801100362c5c2068beb01ca02f45ce821308e206d4005843908760634370806702fe04146c28d970b160b946a38d1f05a230a435a80a1034a02e423d8c291a12261c4c2809112fe16345958d9713120b9468f8b170cf201140328d2701d6191c37980b5042202a40998dad0aa21714003853d197202bc2ad88eb0ed61d1c42284a08023006c58b840d1306) (ReplayFast.packedGroup 5 0xe4c480170022003400783cd0016000c01e825307de009c4bf85cd003a072c4c2835b0d5200d402585230002043a008c06f003d003e006806d1302351c008400d80060d6c0058081007a094c1f7802712fe173400e81cb00ee038402a8079026e163c1ea800306b601cc0058081007a094c1f7802712fe173400e81cb00ee038402a8079026e163c02784e9024e015c092898502a6008400c851b096e16b400685cb0bee00a4001803d005606642bb8981001e017c08c402980de007e33c8980803b000c01e800b04a60fbc013897f130a054c1ad80810042007c01c800300e6002c684803d04a60fbc013897f199a2614614835b17d62cac2f680bd1972154c33c8981176206d403780b70e3611c4016850900fe2e746c281e100ce119c0aa8071006a00941a880290a0201840a480370a460f3400e40299b0a365c17280290de6351c323403981c2013402a804700ae01e402c81370b1e0f5428d86790a922604037871b02ca17dc34180630b6e0c4c01c8003007a094c1f7802712fe01bc38d835b00b2163c4c280810a0200d41cb829500ea132c03440398b7a13dc1cc88ff066a0aac0588040802301cc00580030182342401e825307de009c4c28c2916562fac65c81b500de00e400880351a3d004666685ed017a01b45d880b708e201fc369802d1b2e26142a98145130e01240aa819300ce048c0f08011173900e603081490071012e1298081026e0c8c0ff84b7009501e60fa89e303fd01d61378059024100d64c381b7130e0d3c0874017930a00d44c38989002e1a0416d4035930a261c4c48017021e00d40eb4073931206a44c240178c9e005a038c08f006101be0e48505033901b633c898280d704d408e847880d3148c20c804d02dd018e0958129001d016600280bf00e900460088988805719e44c14007800e01640714015857200aa006c71b0019004e009801506ce032a019c0330009018628a8005800a000a014c47b00b2079c003c007040d00265d8898100122fac0f5400b8052002a003c0d9000e02a2019c0070065016e003810680b3001c06b4053800e03d2028c00701ed01260038062807f001c29d403b800e0c4201cc00704a100de00381be806b1f6c4c540339316147c1ad857f0182014200bc98b0d661f741c4400d82e61c7c3ad8980800f262400689830072001c48e89850056000c35886b305b6247c1f7810f001a000c34e8753015612b2003c00d000e00a400140079312001c49b8986800f005c4c48877009224b44c385dd00d626045d88c2912b22fac006800306b6260c01c898910ee00ac1f783f3165617b405e805900fe06d42d0842b05a2)) (q (ReplayFast.packedGroup 4 0x445ce806d13022ec40e281b503c223fc0068983006626144bf80050e36000435485d70b6e0f4c2f282cc8003260c4c2868304a6000c009831300021dc41de88e30232122c01e83ef0085004e0878982801b01741c2800d00ca02e400d8013034e1d940d48cb8802700cc6a3864705ca014a008c66f1305003e0058c2917d6003c5ce802b13022ec40da8022801f19bc4c14009965602dc0368bb0800f260c03680070cde15f2003cccd0066260c0398cb91852002c5f5806d001211c403f86d3005a004425d8a07000a0fbc5d88981130a23fc44381c91a12351c0018987000e19bc4c14007973a06d4129803d00d626246c2801503260b9400680b9002615843c5801b0c8e014c07781a7000e0c0c06f876503ce2cac37981e11b2e0e1421a8443001e046409c82570a2601441eb8d1f0ee20d3c087401380162fac03d81e101be2caa008c9830cde00cc0398005002632e4036800917622604684800b17d633346a3898718522e742be81b51b0a00b4238807f0da6004400283ef0765004659581e100f602842b081a10172004421b858f031500466668033130601cc65c8561130a3424050898900da26040da800b17d6351c00189871852016c323801b004a01943c583850d6e03444658138801f10d425c8119005d0036018869701d1) (q (ReplayFast.packedGroup 1 0x7140224001800a002c003835b1b0a26240e4803f0a2e00ec18189851a122fac66680331a8e261c6148b2b0bda02f4004802d08e201fc00780a106da) (ReplayFast.packedGroup 0 0x983002e0d6c00380050606260c00086791302))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000880040000000000080020000000000000100890600004a0200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000880040000000000080020000000000000100890600004a0200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000880040000000000080020000000000000100890600004a0200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 55, 58, 77, 78, 84, 87, 91, 100, 157, 171, 218, 231, 235, 250] 0x4000880040000000000080020000000000000100890600004a0200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j15.mp hpred)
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ false
    have hv : Q7.OrbitH7.ext p d 85 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
