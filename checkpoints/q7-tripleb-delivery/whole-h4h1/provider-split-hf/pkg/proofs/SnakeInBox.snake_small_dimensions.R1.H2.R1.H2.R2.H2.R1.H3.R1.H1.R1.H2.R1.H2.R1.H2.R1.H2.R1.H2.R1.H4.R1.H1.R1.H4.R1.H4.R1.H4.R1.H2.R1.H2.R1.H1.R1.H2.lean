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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe464bf856d07210ede35986b104590dde3f08376875f18445128612872325fc38f85cd0c210e3e35786ad04590e2e50283d486ef1f7c11641a9835226021bac7bf0f82265a1b9c9850f6629143d8436b86860f6a1b2c6ab13150d5612c851486630aac4c5432f89ba262a196c981029a12640cf432b8282087a193c3270e510ca61d383a30461068e0d18980864f1bb43758322864b1ed452087b886471f0c3de8232864326143ba88ff0f610c7e4ab898a8637208418d431d86ca0d9c108431b904a08ca18cc503012e085218bc113022a08c218ac9e70d850c4e28284d886231f543ec822c861f1edc4c2430d86a20d3410842a785720a9a185c35706aa0842184ce231c650a7614e8c7a860f0a7463c4305853a31da181c29d18e90c0614e8c7284d309a45c742ff84d22e3217ec26917150bee1348b8885f309a45c3427384e62e02174c27316fd0b9e1398b7c85cb09cc5bd42e384e62de213bc27716c50b8613b8b6085bf09dc5af42dd84ee2d7216dc27716b50b660058b5285af0a4457e42d585222bea169c29115f10b161488af6858709d456d427b84f62b2a160c27b15910a261448abc852f0a2455d426f955a0a5c1378a9e857f0a5c54d42b392fa15e2158c97d0aed0abe4bc8560855b24f42d486c28557255c154c75711690a9e1f383d4854b0d7410842a38c5a18bc4cb4109821225fa150cc8f19220a7e3ac8984853b31bc0008c70833f067c4c0429b92fe0414014810a852723fc4c2428b91162234116404785da011c17a427995a62b54044427796ae08fc5ac427396ea2ddc0a7c651029e2602136cb6513a62d9a134cb83048a2e12130c5d5130509765a18b41139a2c5a078cb2b01d22cb2005c00b167a2cac596816900160a341488b3d01e22bb457e8b0f00160a4413a8b3d01e22cfc5918b25162e2c2c57d829b15d505a658089cb160503c65968b2b15c626fc572400b853a03c41488aff051a2bc41458ae104f62b440b4826104d209b4139825d001638c47178a608017002c537425d84ba29f2139c277150d09b61398a9484d309b4552426184c22ad20b4c279158503c6148828d04ea09ec1448b13162a2c045818afd15da2bbc5718ae515ba2b2c55e80f104de09a454e8a9f15322a340b48a8a81e32ab45538aa901e20a4a14ec291051a09d45938b29162e0a645878afd15de0a6e56d8ad3136e2b5214ccb171602271c5814297852e2a2411b8a8a852f09a454642938c0625fa148caf304822bd2146c27505162b7a13ac28d052209d41378269155e2ac45548a9d153e2a64546815b15150a461448abe851b09ec566428b85160a2413c8ac0851709ec5674289956e000c55c427b958a08ec563427984c209d4559426184da0984551426d84e609b4549427384ee09cc542427784ee09e47178e2d14bd09e60058a6c84ef097453d427584c209bc550426184da0984548426d84e609b4541427384e609d47168e2b14b909d60058a6a84e7097453c426f84c209a4547426184da0984540426d84da09bc7158e2914b509be0058a6884db097453b426984c229fc134826d1c4e389452b426d80162992134c25d14e5098613082691c52389c52c42698016299a130ca7504bb25ec538400b92ee298a004c009142a002a12dc0091426002a12cc0091422002a125c009141e002a124c0091412002a003c00913d6002a002c005134e001a122c005134a001a120c0051346001a001c0051342001a000c001133e000a11fc001133a000a11dc0011336000a11bc0011332000a119c97d12f2264a118c97b12ee2642116c97912fa263a108c97712f62632107c973001508364b7800a841721a400542098ec2001a103c75f000d081639b800284071ccc00141ef8e5e000a0f6c72d000507a6395800283cf198c00341e18cc2001a0eec65d000d070632d8006837f196400341bb8b7e001a0dcc597000506de2ca800283571644003419d8b1e001a0ccc58d000d06462c38006831f160c003418d8b02001a0c1c555000505be2a9800282d31544001415b8a9e000a0acc0070a9a00120abc0070a9600120aac0070a9200120a9c0070a8e00120a8c0070a8a001209fc0070a860012098c0030a820002097c0030a7e0002096c0030a7a0002090c0030a76000208dc0030a720002088c0030a6e000207ec533001103ce298800881df14b400440e78a56002206fc51300110356259800881a312c400440cf895e0022066c42b0011032e21480088167108c00440b188420022057c2a7000902b6152800481570a8c00240a985420012053c29f0009029614e800481470a6c00240a184ee0002046c2750001022e137800880f3056c002407782b20012039c157000901c60aa800480df054c002406d82a20012035c1310001019e097800080cb02cc002406381620012030c0af0009017e056800480bb02ac002405b8152001202cc0a70009015e052800480ab028c002405381420012027c06d00010136033800480970194002404780c20012022c05f000900ae02c80048053015c0024027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x15222e4c23b0b921522291c2250272148c27f45298476134225dc529131512d60a084ba8967230c46284b509651976124883110d9129e42e885b094e0f6a004c00912e9117622e897e880b08ec2024411882225fa206c0090819196e1cc89f3073519661ce89bd072d19562f68a1f0be513860bd89d102f913764c584e1140e137205ac2410169136626c898a89c7138c4c54653800e1ca2328c0010e71092e125890e8c8f22744c4464584b225a231fc0050ecd18e63d889848a4f096c29346378dfe260a2e3c2410b8d18c60a7897d0ca509f6000827c8c5f09244364325864a2612316c7bb1309186e3dc89848c331ecc4c246178f6a261230ac23f0265184e11d8074805b08dc01641a5834a26020aec24502b906860d0898080d3000c0344271800e09c2308c89f1311182645089888c07228c4c445ff84b625c22fdc929131517de00489748bcf24844c545e5913226222f1c92b13151786493898a8bbf248c4c54107820e25fa082c10512fd136e26d898a8bbb185c4bf45db847616622c9c61b12fd14d6308897e85bf18644bf42d38c2625fa144c61512fd05a60048534817b0b7c05e8b4b04ba2d045a18b4d0c4e2cb45988b1b05122c041308b02817b164c1698b2d165605a41698b2b0b2602f41448b1d160a0b142b0827905820a5c2c382bf152e26b454c4169962e2c6c0b48288817b2c0405e8b02892f34cc24b8d348bab260c51a86fe8b97262c4ac86ab06b1171606280c30421170e38385a90bdd17064c08141035a06a22dfc97f04c6012408245ab97861a4c5e245a786860ca41c1410b821625fa2cbc831106e265a2c3c58715550b4e1698b348aeb15d46fb45958aea37d22c9c2d3166d09e613c8ad68ac31584573459180760134177458f813a098c10a458d9ba2240c6e9455784760d442ab458b98261b8c60a45899a66209c69a40a985da02a41774571800a08c228acc5504d6314a20acc211846304c60a8c0713d22ffa1e9cce30f8a339216cc3d3138a0f72028c0510ae225fa16ac32906860f9c1c041a7834e2602161c9351262265a14cc34307b10a461ec89f707a50a36411881f132d09de111821c84d7260c13b826b0e42260213bc72512fd09d62de861084e710544c5426d8d021a0c11642698cfa19d4116410f92fe04244de810e81e30e941d0899481c709644e083850a29002e136858904d209cc13d8b7304ee0b54161800b04ea0a341488b5316822d54580829901c62c0c5a185db15a9038e56d8aef01e22c0c5808b4316822b8c57280e30bee25fa078cafd15d62bec5888b2301e22ce2161c2c316160b6412e8b1e85ab0b6412e82d516462cec0058b548b1315bc5cd426d975a2eac2c4826d1739162613d8b6f05d20bfc170c56f173109ee170858905a62cec13d82d5164916265a882d3166a2cac5968b4f1686273c5a042d384f62c8458f8299051309bc583427b84de0b0c586426f85a616242c5827b0512161c137458b84f22b622c4c56115d1161e4c2858712fe2a9c2b88aa88b0f2a9c0288aa88b0b31840038c628b0732740028c9e8b0332ac15e8cac8af315e44bf8d63083235822bccd610836358a2bbcdc7091637222bac9891be613c46f845739c26096c70a42d79c36002470e42d585862c4416b8561051a2bb2161c2d50ae609e416145738ac22baa2b7cb910d0a260a2b3c143035a069a2b1c9810362010c0d1456195c6027c572455d96822d0c31d86350465156666e8cf319ae33322abc07f00e915561a282810701154e119824104611546421883d132d15363e3854c8a9f1694361454d8f9608ca2a5c3ef0a8915263ee85a10b31151e0a7809f0db208522a2c77507a9150e2d3823b0fba16b420245419312227c51e88a08a7f0d0419b82308a7b00ec1a082ee80e301c404a823086b3262c4908a4912510a961ac82a48a77014c02b81f88a7313c44c444df89be262a29bc98b12ae220449045338726029c1cc453190f221ec11644f1927613c44c5452f92fe18540dd852d8c4208ca295c1c5038e0842294c93710e224aa292c3ef07e217c2291c9b903f9144e0b18511827206b40bf44ff844a04e40ff44fd89e608a40fd44d1838e01d2267c7710ee608b2253c0bb12fd014625380511301131e21d8439042111fe23f8481132906ee4bf861503761842262c89b131112ee112821c80e3085410d80710973089c11844b58c6e18e44cb44b39192231446188c7046618c431989968963369c4658da8895f07e44da81fc894f15cc4c243f38a0a0fca252c417117d12866fc850f1bf512764c1871b0d561bfa24bc82f105608ca249c6651305123e4ea81a4890b173437f447386ee2482238c885110608b2234cbc917bd119e609822b182911963118625082d11762f085dd0822116e50d861a821b04344bf444f930206a44eb81a2889722e452088bc887f376c1258ddc887b34cc1d48d34885b0d1c26e442b87ae28041e944299a0e346a213cd6d049235ba210cdfd084110961ad83d28847280c27043e187c2381a210c3e11c09107e46288c3132d106e4318984882f254c4a58996882b138c4f184d8882726042298449034910462ee85e10c2d10364a9872312e9102e45b8a55117510162e4859887ff18fc11943fb89de0fd60e484de87e7072427243e19c02096470143cf940e0f6a1d7c3af12fd)) (q (ReplayFast.packedGroup 6 0xa5a413c0830eb120966608cd690472f0c0da8bc4877334cc1dc8d349043362c6cd481f92fe206604e810490270b8417f481197d62fca407c129046100264828008901b262443b874711d6078239ec73d0ca1185e4c28617147e0c3a405c985064e1024192856912fd201e3a988ba900b34ac69f480398fa0a1463f480187d60f523ffcd9f1b610f061e082308ffb1c142bc83e10cfa0b8421082fe8dc31b8411947fb97e6301a3fcc5a30bb51fde2cf85da83c313140f086028be3156c31085f08feb2624475886f0f411fce4bf861f0b6a17723f8c5b90bb51fa62c787d10fcf053c45a47d18a1a05342c747cd8fa21f344cb47a193121e743d0478b8a0a13623c4c78b0f12180a3f2c0bf018208423e5c8f911ca238a3e3c483007a0bb23e2c21913aa086a3e0c0bf01821d6a3dec9050bed1eee0d685528f7302a43ac817a8f6f262c28282728f6b262c28283fa8f6728c431b47b184ae18da3d7c22502821dfa33bc6770ce608b23d6c09f013a14d21efc40901760f7a336c66d0cd208b2294c2110a561eaa0a4c137029218521aec35d017e14a23d5c13702be18523d4c227012a08623d3c98912921d1c32347a584660c8c3a6862c8f43262430186090e861904119479f90e621d4116479d918e232411947998b5a1662278c4bf09e11e5e13586368f2306c401d84e08f0326e41bf477f843a270410f448f9302123c0d1477d89de13c627885de8ef3097c13289948eeb0a0413e4767806203040b0802c8ecb0a5413e43fb87f6262a3b1c1d303a208423b0c7150e0218da3afc1ad03620ca23aec1470c291d6e21b843504211d660d681b1046114a604d807b0a5113c627889888e97095c24e4749807606c40be473b84a604dc0bc4739931624dc43b85de8e6f175c2ed42c7858e0b24108473590fa21fc11647338ea21942398cd3f08791cbe33289828e5b36246ce43039afa3564181472b9a6e3522394c3011a511c966878d288e43343c691471799d233fa385c2a119a51a4e65e8cd28b0332f466c45158a2a1602338cc19185d19ae60c8c348cc715bc601466197de300a32bcbef181115862b08bde85b70b6c5dd459d97422eea2c3c2db176916165d08bb48b070c043388d2486030c043358d1086030b943318d0085cb0b042c28cea85830a842c18cd485430a8416082e506023212150c2a1197d0b062be82c10cc2311a2bec5770b3a30c22bbc5730b0e306a2b9c56f0aee30122b7c56f0ae62fc22b7c5610ade2f822b0c2f90ac22f2a17cc2db05f22eda16dc2e305b62e8a2bac32710c9154e1a087c90fa60cdc2a94521921a195a268c9670fc912164b6857c883b25ac42840c9883a0322231c52108c509be1378692852f09bc598829709a22d22171c26f05c61214599443f887e15d233ac6750ae91a1621f86848e0b19d434246ff9b4a36da37acda31b6d1bb66d28db48dd3368c6da46e79b063652372cd831b251b8e6a883068dab34c46a246d39a5e3512367cd311a851b366978d428d97341c68e46c999be33d235fcce119ed1af617e8cc8853b30ec14e46bb987a0a7235ccc1118491ade6078c248d6b304461346ad97ce2fea34bcbe917f9002e0058bd68d2b002c5ea469396620b8a137c69304de2c22349cb0516390b5e70582d685ff382416b42e99c16383a170ce091c1d02f605e8bbe857f02f45de400b817a002c5e0427b857e2e9205ec69305c20bfc17480bd04f62dc2349c2bf17511a4615f8ba685af383416b43e19bfe0f822bacdef0ae91a166f685748b2b37ac2ca467d9bd2165221fcdc5087d19d66e1843e8837370420d45799b7e106a20ccdbb08310c1e6af8306860b357418244279ab6109c2bc8d66884f109c6b946719a1a19ae67e866399ce16166688583854232ea17ecc8d05f90bee64582fa85cf321c173458199060b92150c3010b02160c64082a11925160e2c18ca08b031604657429d989e0a7216ecc4d05b90b1662482c48a2b311416043018cc20c042c28c430a2a315a2c2c58518c91986616859d982e161e600857797da15ce5ee856f978e15865d982f985b62e7a171cb47052d0b6e268856105f20b8c5b48b4505b515862b78b9289a32cbc242cb05163109e654c827886132a5c13c42d786120b5c2b98e1885af0b5c7104309861212142b98e16890b0b5c70f443f887e37642bb8dce887f10fc6f1441b8836375c2bb8dcc883710fc6f04419883237542bb8dca883310fc6ef4307860e15e46b54307884e35da182c3050af235a2182c4271ae90c0e18185791ac90c0e2138d7085fb0bf418182a119350c0e2c18ca885fb160465b42fb85f60bf41508c9885fb160c65342fb8b0232d2173c2e705f60a8464b42fb8b063292173c58119650b9617282e705423252173c58319450b962c08cb0853b0a74172851518bd0b962c28c6c85bb0c1c16e851518b90b762c28c6a858b0c14162851518b50b162c28c6885830c0c160851518b10b062c28c66857f0afc17e80bd16da0b9a15fc56f172d0a5e14b82fb05ca0b745b542978ade2e5213cc2c50ac209e41608297057e161a193c41b083225fa003c007064d05ae1358484812f08ec04b84d0826708fc0b581470265166611d859d0b31197e1af84090521096e12d897080eb08ec03d8074816f08ec05b809700e909261248d0b0fce20fc43645498476) (q (ReplayFast.packedGroup 6 0xfb44ca49b987ce0f724cdc89b124525066d6841a905325fc42d88288d730dfc4dc83808d6b1ae435a8c13182a302c4f48bfe9007262449c84c48b9f25fc59585cf04b91eee0ce819105bd1b96321813b0c821eec0be46919312107c4cb89410c8d14263488508860f0c1c28442e7860e1b92162c2c505cd0afe15f8bd08dcf02f45e945098a121b9a17ec5091b210bee17d880305fa332a4c8c2fb198d25a617d8cc4860b353c18247a58f4a2612416c1511059248e097899a825b04b44c8488b8262222c26782850ca121d643a89888ea304bc3a8478b8a7225a239ec7690e791a96351898b0d4a1e2a3b0c7611305168e35085a30e6d05260af81488d37262c49b8871124500c60248030856f0adc21888548b5f1f2429f87d30611166e34d859b0b5e176a004c85900111ece3d989828b3b14542ce49bb8e36260a4dbc9570bc526d635185de936709f410849b1926e262a4d6cd4d060926ae2678984905b20b44c449a78912149a416c79d0c82191a3a8c1210faa1d544cd426993022614134882c8557220447f82aa84d31d441344947928e17fa086c97f021626c408640b98d221b92018c0b902c200c24d2c72b133a26524d1c2f90ac211a44118bae9343014c02b81fa914b34ec213c8a51a96109a08ec11d0c4e25fa4cfc05f00ca07ea02dc05b00c207ea353c6a90d4e08b2436cb4316820474441897e8dff26246c28d8b1b421bfc38283e110a2108433e886d0af1250e4a185fe933b338c19f8ce4933714c43a086508e57339419d8ce286071cac18149998962366c6c38d8a864326143ab8320932706044d7817e8fef1a6c2dd87f6855323fc154499186221fe24c7c0ad046126360fb805d03f9261e6038c1c8acf159c4c044b9844a12e24bec34f09de13924bdc98b0a06072426e497992ae12ea378cc130de230524bbc2f113da0bba2c8c0a90b2208c24bacd3f12e736c46a68d9f060a25c62848d8e91e7059c4a647098e1223cc2ff496f93da0df24b6c1051386041a4b5c13b0bc9256e355895b125925a61fb808706f919b609081110cda260a4b3c09d0731255638385a90bd52536241893a927f1aac4ac892c927700f40bc49318eaa1942494c9391259249e10e89bb043124964c081a51362069a490c13704a607da01cc03904612456142874106f100e619e83f700720bba06ac0cb01aa2652487c87112ae24b247ac87111e9243609d817c920f0274083490585020842481c08506f904260848055020923e628f82a68387070c14d8533046123d64ab83771259239e666898519da33bc1e98cb90d25236e33c898091a700f424382ec838725fc0898093021506f65e18bc5037a070c1184781813a0e4a2aac34505021e042aa452d8c3e14b2468c939131101ce0bc807302f5233e4bf828914420b7a466c1f700ee07ea460c28305e922ae2b6828890bb045c08c899490ab0d1414a877480a301444c247fd861a2002371c4ef06f10c26122823285330dac4fd829884f70c245d88981173a208c13d8bb9179916362c687fc8ceb163433a469190aa1b8a181c85d10aa0c0a20cc58d0831109e42a84268a2b0c2434842a19006145213cc309100609e41508cd885cf200c17342fb90060bea35ec8030d790afe18482be91530c2413d42db84f20c2416d40bd861202f2180c27910060c241808d2285830c24401827905811c2e13c830910061c2a331c30904f2198a2b9c30904f215ca2c1c27910060c242c142e584f20c2440182e519fd161e13c83090b0d15f618482790af915de13c83090aee30ba2b0c30904f2158217cc30904f20be2171c30904f20b8a12ec30904f209722b7c30904f215bc60446ad80161ab234bc00b0d2d1ca6184880304f21ca2382c58d0e0910fe2c6843e8d0b1634342441b8b1a106a2bcc58d0af11b9e42e86e68dcb2174372430590aa0c12183c8551aa60c1a452c85d1afd142642e8d80892b17442e9822c881f212c2ff42678a12125420782670a3a05a20a5c14b0c29228e10882a5052a0e4a022c179008a05fa450c14d0439227e2338c208de7239447489968de31bcc3788232913b08cc3ce874d11751cf63a9873c91371f6c3ee822c913325fc05d810a912f338c2a98ce4876b26142b6890b0c710eb61d683b51329223615a82bb042122164c586ab12b6179a14cc3eb05310fd64c5850507e9220e5a186271681173e58085cf16050a5e685843d052d21fe286814d042d21ee4c18a31093921d6438879d0c1121b62588db090d7020411381fe90d305340d3436b87d60daa432c3e10cfa1084428486385720fbc1c5c38b07ad1a5647588e280170c2434a800b10462eba005c2bf001521766bc88871af50c265b2813b16cd09e6184803f04f121566ab83f91aa9214670882d6909b16ac5ce48499236245c45a484392b2220449644a3894612644714841851e17c61d18658840f081c45e4031806200b22f6c5dd031e14d22adc6210ab617c450e85ec907b188c3128996907325fc11985690a5d09a61348980906f25fc30f85b30bb900be0178041005920ce24c847c906316dc202482f8eae230230dc985105a26040a6861b0c5a0144251819e84b723bc12d482d930a241c2b68638905700d4016482992fe16f41d74207840e22d2315c62b0c52265a004c95500110a5e689826f9a4e34ea12ec26f04ba) (ReplayFast.packedGroup 6 0x26244a487f495a707343d54565890a159234ec93d0d392b4649b893e959f02744b64acd845a14d62dc85a284d325fc4c0898504d215b442d853495971a4c3734ac98f9229a2563c3ef05d926d64c5893d13692a1e2678a86958b133c5504ac38cde260a1c7c38f10612b064bf885b0b7a177255fc7af00e12af6048823087bf0d6c1f783de95771d343e4861886270d6c18945bb8d5216ea557ca2f155d2ae60ca81048c9f1d5c3274ab7899e1cca2ddc5bb13a50f5e1fc83d68e671d0443c8732956b1d04399441b88362192134c26913091f362d085b90e6d14963e6837505ea14941784ab390c2215c20f4813887e16544094ab180c608c230ac1cd0c29217e3eb890e8bef217c2fb4aaf82a6055c54e4839906e20e2556c15310712aae111821e928336c46cd894110c92aa60a8815515392a9e2d08830954b26240a881550c8221d2551c9890e8a2982550c7410ea619424cdc6b10d66133c1db8753133527c609b89f083fb095c38681fc8fa71f4c4054a9f82ae05542968593143620da511ca230b252a763ce88bf08961d34325823284d3133c1344615826e185254dc96305512a66325844a9033102440c4145828a0572153c343054d2a5e32a803f150109a64c2885b04d12a0650c8a810bdd149601f85248e171c2c3734a89951208b2534c985061e286c3164a478f9208ca4fcc3030879204e1f084211025268e33e842090a303441d9899501620f72250c4a110a11c5e5348a4713451bfe25086fe8b1b12842c646e793f21c5a13cca69148e1b9c13c46cb93f21b2a214c9f908510b6e52382da860327e45238a690dce0c02160ca4714d20b02385ca4714d21c2a331ca4714d2198a2b9ca4714d215ca2c1c9f914d2291c373858285cb291c4fc8a6905c9161e52385868afb291c534857c8aef291c53485768ac3291c534856085f3291c17c425d948e0972234ca6908d115be5348a470add1ab653486ac801729a40058be717f91ca64fc8a69148e1b9c39443e189420f82210c4a108412a564fc8d02952729a45f24a9194d22f8a547c9f91a092a361d9899507fa0f72545c24d035e05fa370c6b304d9157e2af86e105e9157e422855f0bd52a0e38385c315061952300c5fd0c0218e222dc45b0bb92a26238864d11692a1e4c2885b0ad618e252ec96310de27963ab88be89c7262c27189e509b527261ea89c907b91b861fc8a5c8dbf1b7c3704a858122041a541c03f15030fe4176464f92c6193a53fc2610c6d285601a8a1512fd29f601a8a14884b10242124a7b92fe173442d87f3107107060e081e711751f1e1f787c694f329a44fc8a47199a0b92432c4a10d0a2192527ca69148e2fac2b984670cd507f609c899300f207f24b5c13b0c8e293c4b54a77891605ea49dc48b11da24ea53ac66b0589172e44085ca94e7262c49c89b494e3018c025898e94df05343bf469794d22f9434b4415981a1052536c26b0c6d29ae4c588810bf528662f78a190be517fe4c585fb0bfe105a33fc67f02ca2602534cbd903962f6a44fcbff1816227a533c03b05dd2996204897e94c725c46cf4a619312231c3014a5f8ce20a8252ec03f0bd52706390830287370e6c4e0839c94b70ca41a3838294b3304c11a8c1493f72fac2338bf3130d0f661ed89fb07b126ae05d83da8c2f26ac30b4a578a0a163a529c35f07ce0f6a526ca4712fe2cac44182f8949312e410f42e385c6291e58082611605282e5fa8c07141529164b48cda948702ec1ec476f8eda1dbc1164a0d8a0a0d1c277832f141a0fea520c98911d6180a34fc69f0d4208b2171c2e304ba220c5964a3f8b7a20724dec8bb148622f241ac13b09890ece1f189bc86130ecc41a83088f0314343c04a3d93061c1c2ea4a3993061a8c2ea4a3799c614fc6724a35858a30746194a3399c616bc6724a31868e21024ffc06704290e561c989ff0729210619488410732024c1184a2d8b02239a02fc37900be0e02162c6e705890a8637382a085bb1b9c16e46bb8dce1aea14ec6e705390b0637382c08e171b9c38542e58dce0b92514c92f10792896118832905060dfa510c6410a59287e2868095072d0c261848230943b0a1c13e4a17910223fc471406f87320e5c193829f0c5901b6037806d02fd15161a783e70a89285606280490059209e1c0837d0506209a509c4e709d6279a02cc39d00b20e4a428cd131a5a1b5405c86e90e0a0f8442884210cfa15e46d88d9f12e226b43984a118b12347a408cc21082a162c4084a0f99c61f4c6724a0b88ce3072504c4ed0a4d22de45a8a4d116d28162228d96921f24dc4874a038102038229ac5b90a69210e1148223132916662d885988d3b1a744214a0186be179a4fec77f044a01c232ec09d08120e4a319c6330cb91b9e6208257187d02f637380bd13be2ee205ec0bd17a1277e5e18bc51762277c5d749f999f60d7c67c49f591fe2612400c34f100117962f28a4d098927ce2e6897e93e30714219814a93df19e44c149ed810e094c0fb89e103e927ae4c48647147618224f4c5d70bb208b24f3c1b3035e26524edc877076e24b24e9c5a10bb5273e19383dc939b08c425c80851397016c4cf89a10169271e51988e2853725fc204829a938b2e742ce8bcd179e208c5d785849387257c2fb49019a7634f42c48d1f0e41193e3278901116926fe04381f6937b)))) (q (q (ReplayFast.packedGroup 6 0x260c34d898881ab0af456340c799da2a52018c9850062076c4c44031930a260c06387ff04fa19fc4c280c700620af41f7838b07be00f4176898906b60b64193897f1306098424582f50ee61dc43ff825313ea19e413680d5030204ec09c85411192154c0e48505054615044c4899b126e1e644968875115a03f2151c4df09dd09f64fa88e3091600f433f8850832b0a8c3ce40fd8ad2186206ac031018e0af44c083ef06b60b6407e803d05da0ff424481b1035a279c27484aa806319fc3ff80c7007a26144c189f5134e039c3ff80c7007a26144c182530ee21dcc15e83ef05da234c28b848b1312333433c8ac513022ec413d823b152203541ad876700620304028819b032a25fc1ed85d7064e0ff40e48505108608843bf89bb0f59035613e8983057a031c01e83ef05da19e44c082f501ce145c1ad81b1035a06bc25584b709d2279c06a83fd06660e6404a875884fb060409d8139026e150410888c9112e072427788d30a0a32e46148b9d115202f434b8a9317f21ad414e86bd104615f461b82dd12d2336c35f8cf1151e1b2c4c4851706b6351c6dc827d115202f434b8a9317f21ad414e86bd0afa30dc16e896919b61afc6788a8f0d9626243538ad115fa0b3c1978a950b0a0284676846919ae2fd466082c51866119c32e8c1d12fe195c2db85a317d509f613e8bff18520d6c26680a11bce197457b85cf152a1614676846919ae282c231427d89ba09f44cd8a4f07fa0e344094a4f87b6032c130809f0a91269e471848b10a31cec4c48ac504762234563481390861f1236cc333108515f645480bd15262fe444f84150d4e2fd416784ad8b0a11a2255c0870b4d12a60e681cf04210b3e12e8aa71659031e16780c6872702641c9446398660b1466044618d522a9a167c989130a076e3b58ada818f260c06381da84f3278410b424d828e163a0edc9890d362612064c4090b8a0a42063c67f13062bec13c87ff130a0b3c0e4835b07ce031c2048a5713920a440a382b50b89031e4c1835b04f21ed42778afb0ffe26141678505039226244bf85cd018e1a0c562899b04761724446809f026e051c10a826b03161ec44c940c799722e7445480bd0d2e2a4c58b82e3138a2a445fc86b5113e1aec35e8bff104629342348a0b18720b744b48ccd19b61afc4bf888316560f9c21e8467131212c46c28d471b2e347c4fa8db907ba0bd419380fd07fa034425484ad0956032423180c713a204e44d388430f8a027c04a8385072214fc1c18bb119ca07c46788beb149e2a3c2be82c50d960a8466086cd0b021a4c05c8ced0dce1ba454a8d1515aa346469384271a56350436c40c787ce0f7407e83fd01a2076c1c5897f0b9a1ed44c4899304ae093412a885101e2210c1aa8383119602bc03f8461018e1ebc11b899b0f2d1b666c589ad1b3625c46d68d9f083236c42bc881283b70f9c0d8818b030e06b42d3877f03b6269c42142cf8a0a26241ad89f50db22b12166cce3112e0b3416781ad02f907e60fc89d103f52b7e2348bf48db7061c10a4279930609e44c289890d37262c440869b0d662b1213cc9f504f226143b5869513110b063ac81a8823f047c4ca4279931232e46148b9d115202f45498b1705c627145488bf90db6227c61b82dd12d22ffc4c285050392119c34b86b5053a1af43ff851701ce2bec41189831a8e19e43418ac5176216142348a0b18660b14660855919ba2a3c35f86cb05821f145808b9d162e351c4c18afb104630a465c8467130a1b6c5ff86830ffe2624562867917620b8c4e28a910b0a11a45058c33058a330445480bd15262fe444f8c3705ba25a42ac8a8f0d2e1ad414e86bd19ba1afc36582c10cfe14140e4835b16062e7445480bd0d2e2a4c58b82e3138a2a445fc86b518520a7465c86bd0db6227c61b82dd12d22ffc57d8823130619e45d8858508d2282c61982c51982337435f8559151e1b2c3ff898513122b142e8812f0d0612c46c285050392119c28b835b01ce351c6cb89f51b72122c24388e3057a032c04f809d13a625fc5958ae113361a7c44186711bce2fac1508adf04f2239c54a4b038f222bfa580c3cb078a0ff417a80d110850b062e8812f131212c46c28d971b72027c04e89d312fe2cac4cd869f1106379c5f58adf152a09e41608cee95ff1f14418c5330971032e3e28399044608a406588428db7261428287ff06b6260c4fa8989158a1b662e885a10d5220c44e9897f0db61b6432e829f11690ece4bf8b2b110615ba065c3b301960bd2562c681158a09b257ecdb913122bdc5688de695f7260c33c898095f311a433043099a6634d41dc830895ef365c4c48d8509622b7a2e5c5cb13152a7e2d98a9e95eb10642cac595084120ee6618cd6861320ec1844af399da2a546894045808a08c2578c54304652bbe01a84e095db12244ca4aeb81360842574c67913052b9e415821095bf347c68c8ade95cb349c4524ae398660b12570cb1712fe2cac441866295bf34ac36a8731017226b43748a0992e2367c6d8895f8af2219234ac86f0d2922f64378a2f12be22f24a8c25514110bd617a89af05e522f647486f3083e254445e4add8afa0a823ffc86f1311041606180990209163637489710ffe163256dc86f11fe1a5256ccda7119636a256bc0bb10c52b5668a8d27087a34ea568c86f15a1203e092880e8feb) (q (ReplayFast.packedGroup 6 0x16245ce8db915a2243c2dd87cd1bce2ffc59684670cc219ac3388c29058a0a8466084ad0d2636142ac8a9505ca2a3c68c8d150d961b3c69680b91a7e26b433e40fb836e1d5c3b9877101e619fc37d86f70a0e072415e87570a4a26f445f814f12ca25744a781bf04c6249c10a822901f603d407f81a907b60f8c4f341bf90b61fcc2ee83af0bda20f43cd824b037e09ba2a3c46717fe208c2c48b2d05ca34546968d3f135a0c1c210452590b616840e488c9118e14b453d861d0ad21e7418d85c70a0a08ac04e87c48a0f211c4a142f1869e14141fd428d90b625744a7828d132e20f441f85250c5d087e4de88bf12ca151a079c9631511011e4c18031130a2b244fa86db008e03cc3508ad081e72b4c0e487570e0e16a4471894915a21e5c11d87f9111a027c0a3821e808f27d40188983130a1b6c471848b07ce1c1c2d48ac9008e0bc407986a115a103ce569870713ea238c2458ad10f2e1fe433f809f01e5087e10f8215062a141c44988be8db726143b989830ee21a7c15e803115a61c1c564879704da1fe433f809f07ce0bd436d809f0cfe1dc43b9869f0e0e1e5c0c346db808e03ca0f1c16102be0842079c0d107da072456d81df03c61b644c980f30db515de2bb82a0830f26bc24480cf03922b6c0ef81e3030206c40c386d901e6085256dc50504352b4e3fb8ac48ce330a43384ad18ea209b253ec16114f92a9e04280b4928f211c4a34a8592fe04745424a898b762a224afc4b1154e36c46f3895e959f19e44c143f19336217a1ebc21500ae08721e7c3f1079e0f5a564c9830cf226022afc35b0d350bc62af82f09417307453a48e791ce282a36cc6d9097109be18d879d04de08ca553c3b710bd2a1e0cc85f284d326044bf871f04d1293e09d81f6948f262447587470989288e3ce88be939b26143ab8a868a47148c27789cc9413141455f49a992fe14b4511852e8b1b365c4c48d85096216323a7c4690cad1d1633184670ce119f66cb84b10dd2361450444219bce365c4c484b10dd21c141f082e905ae108433e85791b62367c6c289708c7f21bc4c4426f8e9e1d1431f417f84de0c120bec17f135205f2521c27b152127164e28a908edf33bc54a442d91d61a04341876f085928b62e6871b0709285629f8a68937714041ad897f0cba0a54204809d14ae07440e985c50b7e228a145c98b051626d2473c8e7183926ae1f782f6934f26045d8882314f10d8e1b1839c931f0d0c1f383da91df23bc388840e92db223441549519686048c5a042e585ca1b9c5a18b4110da338c67286350b5d248e09d86088d8f1c5431b46c580a21d9a103c6df0d8e1b1410348e78b162ffa2d1c5a3054122760c0813b098921d6353897e90a32b3c4bf48138e9a2b223b2c8c70e9a22fa39cc86f15891cc620489aa8d5310244b346a7813a098c4b6423982b2054c0ab889c846b304c60a86f1047208d42b8469b8812290a2edc2fd1b3d173e13085cd14ca0a42159c0510565168e57c867089bb338c6728a0f148d12b665c8a2c88c72e744c08bb1104612b21c9ca9511cd00c601889f5130a1dac1c944618ed62612223c4671839110626984bd03ed10b629888e2880b091411843938d2a262213bc25f04ed0e2e2e2842486ab0fbc3e0838a832730dc16e40cb810a169a018c9890326032c4c5898300621ce449b88770d66178c341826d1166248a151cda7119636a20c9c9891306032c4c587390d661ac4267898481970e4c1f6898300622624065842d130a064c1aa88791541064e4c180310726262406586830cfe10b44eb850103260d6c66689851312351c151887915410a8e2e68883173a22a405e8697152619e413d8a9117f21ad433f879117621a0c41185011972347c6dc826d0afa118435d8bff0d7a119c0e487d10f522bfc59585cf013e16146c289d30b4611a41db8beb13f630a46f38661187230cc33882dd058a0a844b48cc10d26336c2ac8cd70d7e2a3c67786cb152a346469586d50e6202e44d689710dfe109c56a86e705ca338c6728b17031614fa0c9c97f080a0004491829f0546064c53e844715a60842202c4050d0219fc4eb826d092a08ec0c98462870b1a64383863686ab10244bf85cd07fa1a0c24f84910a0209b423081c910861f14537809f070a1de44e984e906aa0edc22084dc880b07243e8419393ae0aec446844715a5062e1298510819700c42168985093e275c24885010726260c15e877106b6101420483fd12fe176c0e483ed0196210c04d8a6f03161de427480e308821d94294819315dd0fb628b83ed12a1176e230826c896f1d6c4bd44478a02111c151875a880b0e4c15e8031085a26144c1835b0ee61dc44eb85010cfe1a041368791092a168423181c914ae2bfc4bf809f080a0edc22480fc88c708ec28084610d5225fc4e98a7d013e1d6c56988a2885b260c33c898087bf00f45634393930627d4245898907be19fc1c943df93161ce443b86b30d62238c26789848727122c4fa842d0392260c4c2877104da16842e882bd06b600c42808489019e11243b2839307be275c24f80cb013e176c35980fc885b1ffc47140cb819608641fe884287bf19e44c0439384da19e44c081490476118450a821086c70164026c04d131d0cce5e68a90859f22343b242a386c60e4a13ecd3b12e2109c37f40fd89de10b2018c031130a) (ReplayFast.packedGroup 6 0x7244be482d890600f44d547f9853e1d5c32e47a588121fe2191c98506461e942b48324905334ec182482791e2230c30148139322336a314c629046502de0e980b682cf059c4f847ff89de0d1c1f947f98a0a259a3e6c22d0f3e18f4262424d8a0a074412647c78e8224c23dec2b90f8d1dde34c86df0d851d463838a388e8b256439d871b155220e217fc95713c90b8617082fe8e772abc11c4529856a0aec29444f190f213c239cc25d0b091cce678861c8e230c744d946e7869e1b6e1f389c88d970d6c36546d989de021c0fd46cb8a0213622bec0c70ede283c34986f114bd15664bf856d0e4e20a2018c46f006114ee4b18757116d111e5f58bf30cae111a0f9c25303e62532251cd2d1a7d0436204809d021900c64c4803103b626121f1cbeb0ae6119c52f427d81fe08440cdc1d304b103464b087bc808f13bc4bd40318392066c4c18031008e09f44c284a30cf226044eb898507c6140c1e883c905ea034428b80e70672249a251c97f0a6a0c644c443e38b760c644c4427d833630a44c18261197200c42c480471b72039c5ce88a9017a002c5f5898917ee1ad41f086830cf226045d889d7104612445dc8985199a0ccc18c851707a20f246a3812f0b7615f417a8bff0326140c0e48467067227ec4b482770f8a249c10e8ae319b6027c4bf8b2b04d6330435f89d310b6220c12e855919ae0edc3f984630c6619846c28a5f0d261dbc31786cf017209f467289a50b5e13a44d089d10a7509f66c28de70dce34543658d2d0f8234fc58b89ad0e5209f219cc84306721b6218cc681156e09b212cc2630631066e02386db0a06281c28b89830062039c4c481c9130a066c33c8982833726044eb849104ee1a04341867f0e220f8c0cd8843132a21dc3e28927043a096404f897f04d6216c2e680090bba188c31286f309461dc426783b713a51c4615e82bb056a1ccc136823b0a531d6c294419b8a06275c0e4827709220f8c42189950f8a0874274819b12f620ac04d875a87c70f8c1ed80b105e91b6e4c180310b7626244c286db0ee209b22ddc5d10b751b6e340873304da12542dd46cb868e13bc19746bd863a0a4235dc11104d91a5e1fb88268ce32a7c4bf438f825e04441c742fb8d760bea14ec29d05f519ae35d86bc87c30a7435e42e987c20ba2170c3e105c118ce54786ca8c5f2a3c68c461d951e345a15fc2bf152502f605e8a9285bb30e416e45c7979e2a42255c3eb095516fe1ad85ce870b0e144c145b190262612082c10512fd03563b580d481fb03f44c54547870a260a292c873154113c63ea8ab4897728344c544ad82aa20b2096c11102591086097888a87e3221c27843ed857a1dda1d7c711128d0bc6516898285cb12241f642c592d62622158c26114d90a8641f8632851b0144158427b92e21bfa137c7450541011e023898503b62622125c97f10ba226210fc4ef13d901ee0e7807b03ed06fe09d8a46808f1ffc01880471316255c25d898881ff0aec53e40fb92fe102404e80ff0b7e1d8a023c0471306174401880fb15a2262204bc07f012d061e1ad80c881f700c44c28983008e174426780fb159209842e681c901ff25fc20480fe81f7193454d40f383a2074c4464047808e00c44c18985007a1d5c5678ac913ea26240798ac9008e26244c18985007a27d407d82bd11c6122c0db888d04761ce207dc983130a27d4023803107be122c47187730ee21a7c3838ac913122b4c31b826b07de0bd439c867f0ff2027c0c340f3837e0af406a877301e6122c24483f105e2039c503873901f60fbc4bf80bb08120f6a079c989007a035424483ef057a0bd446980f303921d5c39c89d30f9a027c2d8897f0176098c10f8adb0f3a000c36c851b0a8906fe0e4825307de00f4471848b158e0bac0db82bb056a223418e87e500f601d407080b709fe015450a897e81e706fc3ab87730ee203ca0dfc989007a238c2458ac7036e223411d8738836f057c39d40ff92fe098c04e8ab914ad011e4c48ccd19722e7445480bd0d2e2a4c567827b15222fe435a8b1705c6118c5fa84150d761af44c18031130a351c5d88ac91046365c2c489f51b7212c40238beb0cae111c61c82dd12d2336c35f80ff19722e7445480bd0d2e2a4c567827b15222fe435a8b1705c6118c5fa84150d761af40238beb0cae111c61c82dd12d2333466d86bf130600c44c28757159216244fa87730ee20fc40798bff08ce19843358671058a0a8466084ad0d26156454a8a8f1a321b2c36782f101ce06dc1368d470ee60fc43ab877101e60bc46148a070a2e2c5c5d88db90a8e235407d41b7930626144fa80311592011c3b983f10eae1dc407981c9197233345678b1717fe119c171846317d6198433882a10d2609ec5488bf50cae111c33582c5198212b454a8b9d115202f45498bf9082a30e416e89690ab22a3c68c85890d2e1ad435d86bd19b61afc36586cf158a351c3ab85891b72274c3e685b112fe098c10f88c909ba1b9c68a8d2d1a7e26b4183842081ff238c3a8848b11ca23a456880ff047604442dd81b70df61bdc0e5899b17fe30a423386610ce230cc15082c5198612b43498559152a2a3c68c86cb0d9e06fc44681471b0a02e4374895f1b3e25c44d68d3f1a5a345452b8b2b05c906fe2d085bb162e1d5c2a38a970a4a188c14688be81ff2fac6a388231972))) (q (ReplayFast.packedGroup 6 0x10244c74b21851e0e8c1cb48f182c623c24adc37712b52c7e1a385de8e6b262c3ed8734963b24e44954b1b8086043a215c261085610244f94b199686048c5a044e3869e147c2714b1591fe0bfa56dc34315b509e613c821482230484088826c88a7114c0cf457d818e15f43e48ce295c7109c553c43d1a7527f604a8aa680db01c403689fc89e31dc42784a658a1e140445b4a0983922822484c6a30e0e1e5a206c909081905a628e8168881b218420648699302126443449dd853e1d5c1cd49b584c2173453283d8807f00fc2f9484f8b9a29945714169880e05a2012c4e1004a123a29bc98b113626d2152c98b06ee14da064c2a5019101ce01a80728fc722b445383728ea317343a842bf857e2f0c05e88a9173a27745e2436f87ce213a1a5c34b0fc50abe01f82ae86db0dbc1b64529829a14a2091c62702450b3e15282ce8f9b1f344c445618cf2260a219c561086507f638381fc9253158449446778cee260a564c26d1305226644c89828eef05643bb42e985d2260a35dc1210d75273608889cc957704441364a9392ae2a4a506ca0d13012a560e78a9493f72b244c0484b90e627ea12dc84b04b509d613a897e8c7f120c31f4827904e2622416c2b910591b2e365898a94972aec4c249358cf2260a023c0471315136621b81d10295108e4c5842309b124ae4c585fb1496177a1abc92b131501f61ab807c85a70b4c4bf473d8fb61cf2477c93511dd16ee3ec85ba8a6b1f6429a43b9877234ca589c08506f526de4db898a88e7147c15c86e682630484098898b12ae11ca0dec01d003206f2588c023003e06f2587c26b0e360852586c28307461ae214dc97f04c60a6a418c5391272021c490422190620882585c50b09f6279a544c32907350a6e4bf809d053527fe43b8a728f43262443889390f4101ae03589fe945324cc5144a4f9512262a1ffc8ed07fd26ae4d5898a86db0a141b68a4f0989287613f8a1c883736b46f2841a9613021c1bc8b07931221dc5694941931236144a0405380ba014c10b4b05850a0de21e0c225035a05721dccd3507720f024a0cd8b128116d64bf852d046616d416f4b038d4624e42fd4b01815a1ae24a0cd970962250257fc28106f12bf613689828a4f1464293490389e60f0c48149cd930a23fc4e64afb890625da57bc4ef069e0de24b2c965130509de0e48276938f23fc43789c68057069c015819e848f091c4ecc9d903412b8e13083da95b7021405bc3a706f9013602f804d070101f603e80b695ab02140fc46d59a5a1b5405c86e90e0a0b5c4d185791b62367c4b889ad087a34fa1a2c34505020dfa569c53909de17ea271c5391272138a33dc67b13051d263a4823093f71cfc49848c1853e1d5c1cb4403814a230208cc97f0232100c085492988662b8a03cc141034e01e43bf433d8d4624a219cc22513f50cd6112822706720cd419e823091cf021447381f8937f094c4df4ad193021d64118814312492b3e0a6826304412b3602e88e6959306b40a081a6958f05041944ac582c619ec4c04ab984a612e44e58139095d296e1418a5a95232a444c5496f80c601541cc437b92de0dea473c06512de239a55bc51513022ec45dc89f090232fcc44f8c0d10212ad600f801901260ca41cc48e780ca01741bd4145846212e40a2408f811e08422b7c86d12a208c2219c2e30a2a2ee41998bf50ade239c2234431886610c43f24781852a1e02557cdb110cb15e44324aab8a3e0d62550c141044a086410b81cb0f2d2a7e4578d96952f06c401b889c832b25fc3ce81950ad20a223ccc79904651a6e1a1869a8aef2ffc2bb4a95801a0c2c309c07f0c25163e0a0858e9527143c04e8532940f1f941f5834307a91c3e1cc83270c71096e387893304b528064c2875710b618e2234c34f14010b0e1618a06888f0b8c28a8bb906661614234844717d615cc2338a749523140c1974735931624dc39a85de951f0efc1c1424784d6091a544c3b70bbd275e04d89d6950b10a43664a7d83921f12536c4b913f513e626387b68437072427c82290435295e3f283d48f8f21cc3e34a5589262ec251ec75713090ffe4c4879d0c122a8c1ff4a3993161a8c49e89aa939712e44e58230824725fc542812285a70b7c51382d2945f097c5554a2d824e04ac1184a158fca0f6a4bcc98b0fae25e2127c9951086093c0fd4a0d84c60cb2503c645132d1a2e1888acc848f053c345819e8487091c121823093f7050411049f984c6275a0a4c1cd029127c6411833280eb073c03a49cb8102272a4f6c0ab09712796095806884f734546c28ad51a4e109c6a089ad05ce09ea0cac8c3118a06524ebc503029a0852450c503114127465f98987930e2b8a13ac71b04e926ce43b895a8f871f0c405473d91121cf24d5c5e114aa177a102c8ad14d1070e4bf80bb12fe098c04e84090385080e102820311c50b7660e82dc8c7f122c31f88e2859f0b3c108499b84ba0bc4596497d917e28bc45d497b8aca0aca3bbc1510c821dda4b5c8eb0ed6238a4b3c86f0e75048e091823092cb17342a3496192fe1c6c41c43e587ca0ff41ec495f86ea29a24a3c98b0d562564535494399e218ca493ca5f0b160f8a180c30113f10f4e1e98cb8921f06b44c947958f2a238a478c2531299226624a85469117102414c42e9892a28f216bc2e905ad1e961ad87a490bb) (q (ReplayFast.packedGroup 6 0x2dd45dc85c7169a2e7439c45ab8a2a2b7c5ce85ab15fd2aee5ba88a316591cbe356872e9097198438b86b5113e212a3a8c7511305038e43880e285b72dd416d461d99e61872317ccf30c5d18ce6798632932333c431746bf93221afa55bc99119b925a64b486be944325a466e42bf857e2fda4ffc2bf17f1002e15f800a817b02f45fb4717817a2fe2330c0bd0015195e38b86568b3b1c5c33045158e2e2fd2171c2e30b3910ce171851484bb09742ce42cf802a0b3a10ec43304391c363868a20939b141459c415382a2054a4e2c50516d50b7e16f897e91fb23ac47e49459606262a497c937125d1cd6440893e8e132514384412f825e1cd23ecc9ff131516663ec8598812f030c04b495d8cde260a22dc45b12fd0406028826b02020a223eac1c512b9046e08d89cc8243048455d47c78faa1f1a393c9c516e6118e5d882bf14862dc4614829d03261c9c2318ab696e719bc4c146a788121a9a3fbc7e10fed271633c89828e5f1ad4397484b83260a72397c84b05391c9e5fc889e8ccb19945ce88a9017a1cbc3938c2907c11cbe5b98c2907c11c9e3328b9d115202f45b889c504ba2cb4521872700161ad45fb896517d5199639782bf176219944c14b7797fe119c35b472f80161cbc5fb86b518520f825bac25d0a292ade5fc8bf508291cbe5f5898318520f845b88b730e5e0974596871b12c91cbe3978ab6966f2ffc2338b3696e72ffc00584670d6d2dc60058bf90d692dbe4c188a38e3625920b3c16711452db6438893296d7143c5354b6993ce05ea510c25702be28824b7c97f012625bc0834b678fba1f6c136898296cb135c4eb875a96c7057c0a381a896c319cc4c0457791fe1a522b9c5730aed025e1a8809696bf0d0c2e74a9580262a52123c98104d6053c1234927810e13bc4364921810e20c4293821090db07344904577924e15da30ac4cd09aa0f5201bc9bf04a604e41188317006d03ee07d85cd12fd03ee07d89848ae321b44a885710ab903ee3408495068e09842048291099a23fc5af82b50cfe03ec3a98679130203fc30a821101322a5230ac8810c292d7e1308b22924b0af4591461582921f9c30a49018e4a240234dc3eb0d3503ee4ac89570b9a25fc3d285d104c22d7c1368679000226043af867f028203ec4924b5f92ae17344bf87a504c20ca414d867913012d7629f82ea96b70d6c0e14b5986862c325abc2850e8e1ef25aacd1f052d2a9e6858725154d28ee4c4893910e21e841198a3b095906460c8863896a7262c4c185cd10f52bfe411898093fb089c1d389fc8edf26044f3816312491bbe00b800f0026262c26386ee8d271dbc6668692947f280c254452787ee2bfa1dfc963147d0eee1df83bb13cd0fa627a825507d2149a5a8c989126e209a23ec2b90a3e11f23d3c9890c7a1e9a557cb43168221b431a8a32821725fc204810a93b30af41ed419f93b2067a189c98b0a3e0c4c21c843b08ee0e2a4a0c971155d01966cb86e912810176032805d06fd12be09c84ae94070fdc3314037806e0382089c11314052d3e01e848307de0ae40544a5b803a296a5a6c981175e16ac59f484b9022064a3b6c76d10952d2e0ed898485bf189442b82de969314e427789468ab7156c41c4b1386522c4c118407980f22602252c41f09490cf6438833c829310dc0a44b4787d6295a35fc6bf199a336a518c501146122ae455897e8b0b0b8c2c247778e0e16a44a4877681bb03740874b45839618da35ec5170a3626520ecc0ff0d7907561ad865c82f307540ec8178858f0b1c16c40a3814602ac1ce440590da2544202855c967f2ee41994b3d911a2cee1f78a568c2318444c443138a3e0c4a59cc35b0ff11eb61ce8397064e1eb22f2c5e513111bbe4c5851f0ec60c4a375c9830e3618da0f3c9890c82079c37786eb0de6182259bcc0b18412cd626387fe95130d0c5444aad827e2ab209ec13d03512cce2d485f4955b05445564b31976226045ce8b30961f14b450c4acd8d5617ea497c539010e0de2229c44908a5038e20b8997125e24b2057c0af01c529d644389f5089222fa24bc6f3092d20de41b8a2b8f3a25f2324c97f05120b7c04f8b0e88172324324840a8e872624437879d04661d0c5204a21826e264a499c50f0a0a17ea191c9850ed60c8a167c281059d103e463840e90731e8430f8a18881f232441c41bb86ea24cc2074153930a25fc0a985690376186250cc707143106460c8862c8ecb21c43b244239316140c211499f85020bd24aec1470f55144624588ed0a2102d60fd81ff0a7206fa042c99f010a2b3405a4629891623b43c845ed92fe2624551860303c2107c38a85ed0c52177247ec48b007a0bb2331c08709de2bfa308c6031456184210ec66308ce29d202bc215043a015c3ac45f785060bd22a0c95d0e4623f42fb4497931225245518a210a810cae24b898a844b08941954b319046111a1bdc32906f528662d28a18965f1f843f84a81807e2a02594c2850c052c9e3378982816f020c05b41bb83760a240ce823293371e7443886468afb335c063857d19c9118e4cd8462964b120c0d684e0955f367c3768aae9283367c4a048a38a1a228a039c03500e616440bd43d9864e0f6213ac97f10b609d258ec34706520e7a539c98b10e229ca257c1c9095d085e02a8061042d125e43b8b1c8773125c00183b89647) (ReplayFast.packedGroup 6 0xd0c135814d033e127c24881650b82113c0d7805309d6139c2618a8d13ae296444642919b2e361414881630b8221dc49c83430b9e1c1c022848311b209b42cf88f9050a0a0c59485e50f3a04ec1208748852312c449c871b087a342c1358db90d0230a44e981930d7e3304214817919ae1b3c05c86e911ea347c6958d3f135a25c46cf8db10af210fc1708595083236b46cd8d8b084e2d540638ce319ca0d0419b8a08847f262c6f2832b047e09ac48881650b82113c3af81b1143e2c34118423f847e05942e0423f8962347c49c8cb9087a342c6a382911a3e33344c28cb9087a342c6a38d851852274c0c988d90d7e3304552842902f2335c44b86cd1a56031c05c823e852336e461489d303261afc660842902f21b346958d3f135a0c1c2c6423f9a7e2d544d6842712e20192029c1b10ebe0e041bd828300a61d620f4c11d130a0f9c1a185cf0d1e09ac028897f08121b6c08282bd05720ad444688ff131221bc47181e3027a0fe4437823f12fe10241a1826b12720444160826b027a23fc4bf8409049a07a41488918858329ac4db850f152625bc0a382c087f3262c1268b0d169218a45894291889e06c451841e992721fdc4d987df1591047608e860513120a444c48949138a0d6c0f483fa8523262c3ec85c90fb609b2139cb4b02c60a9c06b894c83d304744c486050b921a044c284cf154e09b208ec11d108a09cc0f4897f081209ac028853d120e0abc3fa428b96ce1a72139c97f081209ac0288261103d04764bf828b023a09cc4c589890522261447f8918852326244a4886f00a209ac4bf828b04e6262c2af835b081204142d4868f0e0e0934483888d13920fe40f485ef12aa18d41ff80dc84e725fc204868f04d61c1c028893d110221cc29e890706862b0c54980dd02ca19542e08122823b25fc028826b0812041408e898b06b6140414880c50eb609ca08ec97f04d624f4440887312b2171a083c97f0126047408340dd82b60372145c2610ba617442df865f051505e655b87d080db094c5a7803d110a05e403645f58b3e17d24e9cc290ea127464c5889b1471157e4bf80d90abd04f60d6813c8db70d0c36d49b98b8a2c8a428c6e910a126363ee8a3892f71b5c36888b692331b5c36889cd116d159604e850514f907a60c7818d03d10abe31a8a1881bb063448c40d981b20372146c28d0aca0aba4bac18d0be51e564c588711289014e28280528f0f1e1c3ca491992f60aba48ac5c1065112ee060802e83e3072425d41eb83d607c44c9415982b228ea488c45708b2067a485cde701f63792480c26d0df6274a25bc4b7131502464bf80910f4a018c08540718a1e12d403841818076006400e81810eb2260433c8982830319fc0c048f989060ae43de8a8091570d6c28f83dc8ce71c7c45542e98ce60ba21d8c871076121ce5b3892c8b472ffc23385a290bb119c4e8485192ea21923b4cc070ea3119c51a46e39a5610f43678d3f0b0302e44d689408adb2fac5bc45579202109a29ec97f08122142182c30505ce2502297c5891a3e349a1dac0870dc507f66608a2083d31c1c5994099931221cc3234045808a2622027c0990aad0116022847312fd011644489850ea6013c4c181fd076a07a432880451226247c30188c504b7261420688ff0d8e096c4af43b5930a1dc455341fd930a1dc44758045809e26143a988890ca20d7c553851f008a0ae44dc41e9930a1da415e804f0a3e0d3c1f3804507b9013e142873f05720d3c1f388f909060bb401381e9097e131c027891483d300041a7873f11f20ae41f3828509060bb401387630a3e13bc28284e4808b26140fe856d008a01440f488890ea60ed43b88984876b194448b816307ce0ae44c288ff14d2120c29e88ff0a0a0f9c297842f08da22fc247879d035a09041da452f8a3e2172205ccc30b010ed65ac823083fb2614193875303fa23fc4c241fd8ee218e20f4c98511fe26143b889850ea6147c0c8832705720d3c4dc4045808a10bc0f44045808a07a628f87fe830f0c9c30c4045930212fc26b84d5030e0ae44c2897f0ea6147c1da897f0926120c4c1871f01f615b43a989891216102c444851f03d214bc0028765118e246448886470ea22b142ea813b04ae07f44c680448a5f14bc19383dd07cd0ed61da832707ba0f9a553cb670a49061e21d8001099a061a480c901154d292655e8a488cf71f94431416d82da19ec4c0488582c6120c3c8447d890611f226ec4dd13091c0e4c587df1109184e30986328d8f173438186c68ffb02fc3fe46158f82185256ac4bd09820b624f0c2e3169a2e72113c22715a9277e5d78afe8fa31874309cccd19ad0d2604d83490c2504564bf811516350e7e13c839f028229c22e3c09d0fa2278443f42e385c60ccc2e389df0b092e0633c898293cb1d644f28230833f067c4c04b7f86ba22325bec97f01c21734313845a96f70d7444644df8a7224e426f4b798e9e119c51a4b7392fe2cac5b949b786ee26da5b9c8830b0d2dc6411833295f3208c57c4ac7958e09e2483c97f04c6241a1d8c93716ce24fa1d5c75907560ec44f349f98ec627e25b5c98b0a0203f259cc717113d069e565827a828726040d381a30286010c1944b0397fe119c60382dc94b304dc26c498799721ccc30e889719ae2c4452c8cc115be261a12ec25d0666171c4ef873895ff))))) (q (q (q (ReplayFast.packedGroup 6 0x2c0a0bccc070ea1051e37d805280af08440f1814700ae06a209ec6810549048e2a78232822b031c317410f8c2214e45824109856a1dd2036cd970dd221946d88d9f12e226b469f8d2b0c5e031c44b864100d9041e4b1841f0eaa22fc149410585060baa06cccc102f1024e290863081132b7c3b4406f95be1d3a036c1c10d85019e0c7897480a71a3c02880531312019c2fe806d02ca01bc4c4805300da147c0ed898480df262c19587950a1e252c4778343144e1c54391826b00de21bc4fa846f011101be0cf81a3028e1d7c4c288ff03b61dac1ba847908ea091c037829f13ba026c3ba83cd15cd02263838695085a1e1c3c185f480db05944c2868f04d6019c38d805100a62624513808913161f641af8605012625742588bff104618345958bb116ea2ee45b88b9d0e722b7c603843d1a1621dc49c89330656347c6f2800b13fe1ad459c8cb90cd6351c2b480d90362333411a82dd12d210a43668c2913a633040bc8d2b1a7e26b4183806d0ebe0f9c4888a1f161a1d62036cd970dd22e744118cb917fe36144b880651b3e109c6d88b5510ca15f46dc8ae108d601b206cc8ff04d612c421e8d0b10ee113c0d181a91b2e11bc0a78db904721bc416e896908521b344e98cc102f234ac69f89ad060e1ba44328db11b3e36144b840a3820e1382049c98b0fb215243ed826c8113019c38d826b0112028c1f3835b01262c343ac40a38d1e2ec400580670c1a2cac5ba8bb916e227fc35a871b167232e433580531852064c4b4866f173a1ce45ff882315be301c4e98cc1156e184c0448d0b02f22624135805102ca170428f8db90c0a17f45138d47089e06a40a7898513ea21bc33781650d0215a406c80a319ae333206dc93911e903662d2859f0f3a201c13640a39b2e23fc2588707020e36140498a37018e344c36a8de709c218fc3d184cf10921cda049c01900422822044c98500a209ac347898900ce1c6c1ad80530a2e146c383816f0d0219bc0b2808901b2289c2fe85a9020e1704282860b0e2a1c8c2b488ff020a036c1d5875913ba042415e83c70c7e024c53480a316b9042647f87070b52041c08483c9015218fc3b8868b0736028c05282f482130f6c1e783ef0b85036622780d9130902263838067144e17f4029866f0b52041c4c4894919721a3c5d8860d16562e7439c871b17fe208c5ba8bb916e22b7c60389d31982002c4ff86b5167219ac614819312d22adc30984b110de09ac02881650b821a0428f8db90a36145c1ad86050c161c543918d47079a0ff41e583c510562614666856911fe335c0848453089e06cc0d880890eb228743b1884314dd04266cb80db146e031c4c881050b22122c31f83af1b0a1e6c3b884cf120217246f384a104921fb42f6410580a206a4270814f11fe21bc245863f075e1e6c3d188bb020a1e72083c03d007d0416150841e81b700640108a0881b306c4282808907561d64147839d012713c4345408980422822033c9890d1e09ac028897f0812019c4c587d906560d7c044853d0dfa0594157408992fe102402880531312019c195826b0fb20d7c4c58877127217ec287896f020a1a3c549809d103e241c1cc80c507920f443ac8165035217040a38a71133e0842033c98900a6147c03381db1309019e06c868f02ca0d6c028826b12fe1024082898901fe0f9c0918067011216942cf826d0002084409e80db1222140422781b1163a024c51240db930a21bc47f87531456000c277837a80cf0144135868f06b619bc0b280d901b6048c1f3897f01fe03744c4886f0d0205bc37e80530a3e102408287070be617ac0c7810704160acc2bd857f090a1074268877b06de08344748b0d0eb2113c0d4814f00ce21bc47f88e30f461dc42678a2b0b3614ec424834a80cf27d447183ed000207bc10184ef042212a4532893f00ce0cba06dc3e712fe102408280bb022a0dac0878109111a036c09e8a24824719bc0b286fd1312014c135870700a208fc000826d0b3e048a06cc98513121c1c02986fd0cde05942d4894900a209ac34785170a3605bc09187770e3a1c4c437851f06b625fc20488ff03b609cc06e81e911fe25fc204810501b202ec01e83db057a2234437866f11c6122c0db41e992aa17cc41f8847031e041c25981e912fa259c10387a304661f2c4718597132e22f432241238a3e0d6c4bf84090d1e09ac028823f0a7a027440f89070a0a17041e483d1130a076c06e85f3024609fc143839f05e909ce34085bb06220c62123c8ff0ed62204135832d08de091c45a894b12bd07a6488844f0a020eac1ce411d87be2a0a029c3430f6a26144c488771272014c47581e90d1e1814513811d068609ac028876b0ad2059433785c10f4220e41f582730b4a076c43b893911d601141368737122e2c24129808709de0a141be8a97065109ce4a2894b04b622b4304813b04e50abe4758939154a25fc04e89070b822db41cc82af0652000c3a142918da2273445a423f92fe102412685c5103d07a6029897f0db60ae44c281db1311014e08e83430d1e2ec4005826b00a232e41f3898503d218342fe871b0ad215ac5958bff16ea2ee45b889ff16721ad4335898912ba2e74411873915be301c11f871b17fe208c5d88b7517722dc45ce873915be301c00589ff0d6a32e459c866b06861ed46668cb91a8e09ac148871b07ce) (q (ReplayFast.packedGroup 6 0xd141938285165218642f2879d02761eec0dc8a7307e2130c25e875d1675061e0298985051e1dcc3b580d5078a25fc4c48771091609b41458d0b173a22a4595825d0e2e208c33c8bb10e722b7c20a85cd121224e455284b10e4e361465c8d47087a220466686a31a3e061c00d8023035a27ec0cf80230036173448482f11411067e4a38a6b17fe067c4b48a4508521b3405c8144830f014c4c2828f0ee61dac06a83c512fe26243b8826d0516342c5ce88a91656097438b88230cf22ec439c8adf082a24e43938d851972351c21e8ccd1a3e28dc36484290d9a02e40c38985051e36146a3843d1a3e014c3b9876b01aa0f144bf89890ee209b41458d0b199a1c9c51b86c908521b3405c8b9d11522cac12e8717104619e45d8873915be105411d85cd121212c465c83ef057a36e461482f1032602245228cc106aa335c69580c71a7e0a5c4d6842712e2362c3768da11b6215e421f82d70b2a10646d68d9b1b2e007430a8a590eb208c442a83c3089d061e4a38bff033e301c5228186828b342c6c28d1f1852261c6958d3f135a25c4376836f1b2e2a7c502860902760512145c5cd130a23fc34089891272122c552840d0d462db41a187070516226c1d785490a860dec04f87610c6e000c3038aa10652230430c87cf0a9a038a147c98511fe220402986a3131224e45b683530746014c4c486a312722db44c2888106a60a3c1e385cd130a1034351888112720d4c50b803d16da122c08888ff0d021c1c439889b09c2252c553875f0ec218dc379890110ae027c4608638878f285c01e848b07d62d643ac84e0878b02ec49241879bca342c4c2898903b610f465c8d85199a36e468f8a370e6634ac69f89ad12e21bfc2138297018e335c4e98cc081ab0af43518881131224e41a9803d16da261447f80d512ee0a1425683c5003e02541d38553030d0f1601e80d5050a0fdc15e80a90eb2243446a8802874702541d381e6851f261447f863f007a070c0d684e083cf230438741879182061c1cc401d8a1a0074011828f0746079c156c3271511079e4c488771272173438383e706861a8c002828f16421eb404f872305be0b4c296864103ce0ab458643c3808208421ddc61f0b5a0b4a1d5c52b04410ace15984e0873f027428689f9052a07520a1c75f0c6e09ac0b281428737365c4a0435386a62c7a078c49101e10a261938288872729dc44e43859986335c1c9418d87a61c2a029c6a3031a014c38385cd0c6d0e061a1840910810dee47f893d11021a8c245863f154a2a8c3cc84ce86df36e46f288651a8e25ca0c6c97f0812014435180530e0e29fc0c6422b982a08ac60941518046008451b413f827e054426e436b8032006c51b43558e660f4c06c434b89060ae4431843110650cae4c586a306550d264c589590f290cde1dd8696839b07341858a3e865f342c21e89c0865b279c509875901060f0c1be42ed8de61842150c03d130a23fc47082a08583139c3bc42b381521d62157c855042108be11786ca85530a0447e42a18c7e059417682ef01520a1415042a5826a05f2150c4ad0b6208cc120875909c10a4e24c842f04910a3647f8a5c850f027c22d42718e021c4c36e86528493058c23e42478c56177211fc96d0eb508e65bf8a56846b06cc3bc422f886e2dfc1aa41ef845e014411a82610b9a07ba11ac1470e0e18da117c0c50a061a8c1a783fa841b1a9c4bf420b8d0214da101c22f04e1031602880c50b9a09840f741a585721b6a062c0c513161a8c0a387070c6d031602880c504c217340f740dd80a2053c34681a4818b26141a380dd0a0a080c4c4851f018a15ac50d820b03961a8c35086a50d3e137c377879f08721cfc25688ff064611dc50381568417051c3838636818b080c28f8707068e051c028897f03de030c06284c70d4a18da103c74f0ea1080e06e898503b626220f7c97f081206320f4c29f145506d63498d1282b305440ac419197722dc20abc157161d063e0288687036a123a0c6c97f04c6207a044cbff0111062e3ab88ff117e0774154416f90462b7a0adc15b0319037606e85d10d42051c383863681bb062c0f7818b0d32351c65c81470e0e01440f4851f126a36e4614838505e22aec340816f0cde09b45d8890b12fe2cb42388b9d1486118c06e88230e721c5c4c28ccd15be23fc2678753082a238c4be819312d2291421e840913121cec4488893111e23243288d850246063c50781911286202468f86cd017219f44d68d3f1a561ccc68585a90fd621d42f441ef931623444a341238dbe048a0f4cb5f0316051c2a3418b80a2062c13085cd12fe098c40c418b828e1c1c1018bff1a8e32e46cb81470e0e261447f843d03de081c28f8db9185218dc0b786890cde1a0413686a308e22ec42318b9d1486133c00087531bce238c411863f02ca22a438b889f032625a44c484b10f9623a46c2818b049a03fc2e283490421062e4bf8b2b14361ce456f8c0713a6330455b8613031625fc47f85410fe6065445f894f103607a20c5cd1f0d9a333405c8cd70dd221946d88d9f12e226b469f8d2b0fa218bc68580c70afa25243a08ae1095a062c44b42078e0e051c1a786370d461ed2101c98b0d4618da0f7c1cb0c6d0326373824d056a0aec06441e9907a116a0c6c18d0519070618a8564836f098c53d41a3833e162c16e419f95be) (ReplayFast.packedGroup 6 0xd7412987a9045e14a40b287b90a36121c31f87710ee61a7c3cb88a103ca210c25b83fd0182276205bcd9701222cac39c80891982184c21e80950d9a160201fcb170b0a022466086130092365c21e86cd007e09bc59581d501fe09340e4809701fa0284108404999ae2c5c5ff8bb11046141468f814d00922cac570826f0afa18bc69586d304f62b2c395899d06d605440e482e50f52282425c8a370eb21de409c845f02b9025621e8ccd104602246608cd713160d6c2828d1f03920b9412983fb09de021c69f851b1a5618bc0638ce3066a1f141008095027228da048c35b049a2dec0204083931225242d4898503b632e425887070006262c1ad8d85173a22a43308c290a0a33346f38db91a3e25fc5968083016e098c04e840901fe097458b8d970a661c5c35a83e101ce000c4c5850506b625fc204809d0a6626143fc826311fe1c1c34c897b0d02226453f8001053602443b183390461039e59c819300da1afc4098d471982184c66b80e30c5e1b8a071cccd19ae031c1b58a08816f05341ad850512fe26ec131809d081203fc34c87810ec62b3c18a813b03be06041d540a5807a0fbc2e6814d13160d6c28281c906ba021c12980fd029214a421a87c1142a038419386270c920594028823e814703fc1cf409b930a076c01e88ff06b614144bf820d16b6098c04e83c50ff210243d2869b00a206b431f830f074a146c28b816502fa092c09a833f16f625da041c98511fe000c4c5835b0a0a25fc5ad81ad00820af45bd863f02be0a9201fcd850172330466b8d1f070a18bc69581a71b0a26241b5813f15b200fa024c50504c60754024839e80db2e7412e809d04c6208c61485050112072403482f9042a163c0cb8b1880d32e745d88263104630a40e48929067215ba02ec7911411014e69f8304809f030c027404980922442020c3ef0e6100fe1848850805733344c2881306a9001613189f31211000e5618165130a028c3b880030b3e09b2001cd85130a028c6a3843d1a3e014c04182bd1312076c05b85cd07ce000c0158d0b173a2c5c171882311521c5c33c8bb10b0a2b7c20a89390d462db4484888106a601041d981a3197233345228b2b11060bc45ff821d06aa34ac69f89ad12e2330466b86610d6a19ac4b484290d9a02e425887071b72017404f809b012a00143768d851a3e00d401f861f1466031c14b84270dfe362c6f28da11b6215e421f82d70b2a10646d68d9b1b2e29645b282ae800b0acc2458aa5000a008c0d689fb00d2008c5044069828a251202ec053130a262405182bd0ee2076c05b86a3110224e41a985cd07ce2db433c89090006010417880830e0e23fc550832907322304193861900d22614051877104da000c3518707131224e45b6898503b6028c05b85cd1212014c15e888106a60f9c33c804105e22a841948397080608c446088ff199a32e45d88083162e2e744118b2b11062ffc10e8cc119ae36146a3843d1a3e00ac68588a90cc20b8c38b86b50b0a2b7c20a866b0766068c4b484290d9a02e452286c7081a12c46dc8a091bca29cc4a2806d0372252c457887f05be1bcc594805c800b08c400282830a5a0bd416980a5055901a624589af154a09b42a983bb05e60a145948a610f3a14b45434041813a1024492839901ee2452015c6a31102262449c85cd081a21cc4a580cf0b8620fc3f788470d8e107c17640039b0a26140518d47087a347c4c481db0ee202dc0018d0b199a2e74454866101062c5c17187170d6a32e441186791762161456f84150cd60dac36484290d9a02e425886a300a61c1c49c8b6d11020d4c0d8803b0056261447f80430ff224940748a7f00d2183c1a0861880570ecc0d18a450e6634ac69f89ad12e21bb459585cd1212220c15e8db904da08ec1788bff043a330466b80c7052e109c37f8d8b1bca36846d88579087e0b5c2ca84191b5a366c6cb814d089e00ac0208a5908920aba067c9890c3e188431286230f3a125a064c35b06be28e2001c989127222043518003036200ec270848b154a09b45518af0816f0af449c86a316da1c1c440897f04c60274204835307ce249436d8395156a0e64299884f14fe0e841d2875f0baa02dc4bf82630076010c2b184e1120e033c0738489023d02de118819f08ae27ea051c985131224e43518b6d01061c1c47f888100a619e450b87cb0c7e23a405b85cd1212079c1a983e70146261447f863f036200ec27040a3851609140d689fb030e18e419380a30d46183c31b40a38146261442b840d11fe220422b86c70949028e1ca839d013e0ea4051898511fe180431b40a390ae173420689890e0e220435180a30b26167c38a826d01c62acc20b81ed05861b0434840b7930a2624440867911fe24e43518b6d00a625fc131809d06a602dc06488ff0c7e1e42064c329028227ec32e8457019203ec1a482788193027449c86a316da1c1c064834915410a2e19480b7012a2d6411841e78b9a285c47488810f9624e438386a30b5221cc23285ef107e1b1c20b40c98c6e24642c784d30191067e204809d068623fc499839906522a8436b8291128d061e2e687070e9a1d4c296826d0b3e028a05bc1e71309020e4c288ff1102014c351828f057a1dac3b883ef0ee60f144c480d512fe0d0c49c8b6d09161734136828b030e090404a83a7010602dc460839906fe))) (q (ReplayFast.packedGroup 6 0xb0402f408382e6041203bc53509e209b202ec14d056a03cc13e815f086e052a029c123035609c200ec5bb09e209b2003c98b012e13bc25b400584ca05a2001cac3000a000c0b180070696000c029898910e224e400380050a3e1e54457805d000e262400180530a3e1e5445888b3115e254c4a5801d10e224e43518a4113d61cfc31e89e90ec226143b58a690f121c241ba405d8f7a2364594401d8686000c0b18989000e1434002897f003a098c04e82670176102434d81ad0232042c32d8083022e0e9443f847f00ee05f200ec3430385001e4ae800700a61a8c4c4893910e200741a9800500062d3c01e816303e62214049400780a61a8c04a8989127221c41a9800507ee000c15c805d04c203ec21583d90bae289c4c2816308de23ac3b588ff04da1be439f8753104e18e431685f9031e1e343df80070bfd017600182b900a61a8c4c4893910e20d4c00283f700ba00144c2800300a61a8c04a89890a3e1e544a58761127221c41a9840d16da00f42418163170211bc475876b0e0e03140b5825b037627ec14f88ad064a2ca44f58327105a0d8c486405d90c60f744c28005003a0fdc0298989127200f4001848302c6118447587c3154a1d0c12084e1035a06c40698a24803b001400183ef0572032400e80030a3e017200ec3dd00ba000c24189850572058c029898910e224e40028b57095a00f405183ef05de02540f782a1003a202c06a40a380a6262443889390006025435180050e8e028c13085d70bb203ec4318aab025e27443e687a70f1e1e1445382048147000c0298095131221c43a38b5112721a8c3b088731296254c2a88709132e26141ba885701460172005c00b16ed028e3a3805310e2000c28f81ef0fc60c9446b8610812b0014001897f0176102414c4093964a2c4a041c51f0691014e029898b000a000c431835b018202fc26387b680a7262c28f8002803b00f42a981ad09c1001602985cd0006001424c80830d461c1c0b185d50c6e127413581470ace21a4286814d036226141c08093003a1d62049c21713f9019613185c680a7014c001834307ce26d202ec8df0d06082a029c97f0686102400280030106126435187070baa050c04e865a800b000c15c80830d461c1c6148053197200141a183e7109e175431b826b012612744ae8d47087a347c6858b17086619845d88bb913e21c5c35a83e11672064c4b484290d9a361405c898912721a8c5b684b110e22ffc00182b906860f9c4278163018a1c1c5ce88230b0a02244c28ccd198203646958d3f135a25c4032800306860ae420486db013a147428c839907420172032cae10afa0a5c21380651bca011445588dd11c2236413683270c720c94552859f07761d342968a870465024e04186a30e0e000c15c834307ce213c2ea863704d6058c4bf840908e61b6c28e8519131221c43ca850f013a0e641d08ac300bb261400188ff08de221404a400580a6020c3518707000a17343b086370d4624f44c4887110e6252c39180030572120c4c485cd11b2033c1d7811d0b860a1441f841f0c210016041893d0b521a8c383897f131221c41d880050cd219b432181c10a6d00160418989076200144bf840901921a8c49e887110e62a4c02e898d14721f6c136405d8006120c0b1805c80a7020c35180930b9a1d840018985131224e4438805302b2173447788ff11b20c8c2ad8ab30f26290204dc433177227c42c3816f02f1024e00182b9018a020c351870712fe10241a183e708e6263c36d884f0562058c4c48349130a22040494095813a27ec19489dd0732143c27d88b5029e1dba049c76b11fe11bc1a1897f013a102431b85d50ac627ec340832913ba0e6418783730a1e1efc1078575116a22fc43381dd0125020e001898b0a3e0d6c3da406d955e09ba034c211098e04d409940538b9a05540ab4049968618ec5a040038cde000a01fc97b0a8d000e6c28989173a22a44118c29199a26140018de7131636e468f81db096232e401f8d0b087a01a4029867911062ec452184631672064c4b48a4508521b34024803f087a347c68580530cf2118c4c2898903b632e46148b9d115201a45218b39032625a421486cd199a29145d884b11b0a000c6f3898b1b72351c04880b916561ce404a89ad12e21bb44328db11b3e02946cb4049962e16140448cc1005634ac69f82e71a8e01244d6839a80a701a401f843d1a1626144c481db197212c4001898b06b636145ce88a9185214146668de71b72347c4bf8b2d0136098c04e84090146097458b853300da365c4258b391982064c66b80e312d229140158633052e34ac367805280d300fc21e8d0b130a26240ed8cb90962000c4c5835b1b0a2e744548823185214146668de71b72347c4518ae912fe2cb404d8bb11486118c04e840903aa1ce458b87170a662b7c03484151982064c66b8969148a00ac3198d2b0d9e34fc1738d47135a25c437688651b62367c6cb8451039203f201fc9851312076c65c8b9d1152208c6148003131614146668de71b72347c04186791146220c5d88a4308c62ffc59c8d47032625a4522803f130a26240ed8cb9199a30a45ce88a9010619e452188a31672064c522846312d2351c5d884b11b0a208c0018de7131636e468f80b7130a26240ed808311461734001814d007a0fbc47f870713160d6c28281c905ca) (q (ReplayFast.packedGroup 6 0xb066d881328567362c39642b199862ada157cdb915e9039e6dc80e681fb36e407e42ad9b7219d2084c94302110a963198108854310a4084429b92861b3214bc6330d990a464a186ce851f18cc367428b8d2618ba139c6931a29031e0638d14826b04d44bf406b8e3201aa11cc3ef047108561398214821b04344bf41d18cde260a052c1d11315003e00780a4810b004404241c3838625fa13ac681130509ce06d85aa801325fc2e682750ad6002438d86ab0b7a216c43b849d0d0210440f38b2f099e1f2a0d3c0db1762161c2d582731301041658b8433165625fc44180db0e2e2ec42c385ab082a260408281a704fb0bec08f427b83261cbc08f41a79046069a139c8230e9d09c607f808504cf03fc027821084c3223437342038146080a12dc68304e5096607f82590996013c3ad425996d60214254425189e20602125cb59162507b603f81c703d9091e4c587df10fa0d5a06dc0db02b1090e442823081a32164068423f8c96258c46488ff10de20ba11bc45708aa1962117c9390d0223d2115cd1f087a201210ecb1712fe2cac441859c833b2ec40ce8980842b208c2b6420f9a3e0cba0eac98b03aa179a08ccd85023108364c586810d0621c449b873d1136293a0f7c14103dd082e4c5895710e224dc3eb835683ab29442f041bd82a207520bdcb2d12fe06f40bd40f1893e03c2104c7df0ed9062e440818a82ff347c21e817e840f1dac2bb42058d021252101c75b084507c60f8898284031c9457141f3887a128a0f8c5bb04d907be09c83c083db07e41be89ed06f1079e4bf871b0b9a256c5148ac082e3232454c4057973a015c5f581711661079600c80210f52275455f41df8b9a1baa0eec66f130506760ce8af8800b126c00241d586d6090c4d241d18d661f842f341c38b9a1c6c338409191fe218404841c18a1a1ea20ddc87b0e9605944c941b9962e10cc171812f14aa2e720c0c5cd0d0609b41db818083571aac09ec6830279069e5f5874f032d068e2b08980833f02f408241199b161cb408c814a833b2c5c5b940a1833a260a035c50504d61c7c4bf81d5013a1094050806b0b89067633c8980833733344c28193148a0d541158a34832f119c16e4195866a0bca0c7c3851a250636287850506b1061e0a78a4883031684597417d866a0bd20bdc9510ae5052e6d8814a82f3363408c4173833a17ca0b8c751040e213402f416f999a26140c68a7882d712c408b4169880e2a320acc43313c1055e6d88d8b1b36052a0aac5b708b5052e08b841a828f08dc44d414581d20b5a091ca631b72048a0a1c729114904d646288c3032a16cc12341339b7215e2068c71d01a104be4118b3e824b035c16b40db9046036a091c0e71b620b842bc80d6821f362c087411f999a261436483d312d1047617e86ec82330bf46d0411792e21bb2087c9711b41042e6968d40821334ac36941078cc21ada082c6610d69040e35686b481fb379438240e99bca268a073cde70e09038e6f3868481af379c4d140d590f2041a069c539126e2482052c00d12d902664db898a812b004c3fe4085802e0b3a02dc9a100b60212002c50b0009024638e89c2810719cc4bf407d869a042203bc1f1131501a633c898280bf015c32b405d89020fa202bc2e30a29007600e8988807f06bc128825f024a080a00ec003065600fc4c2801d00ee02444bf403f80060cac1a783eb0e0e21bc4c288ff0eae00fc05d826101a625fc08d885b00ae1dc434f863711aa09b40a385b9077618643dd879d0c22025410486410b69015e01f80bb12fe035c4c280690cde076c01e80030eae23fc195834f07d618fc5008a6902ca07bc0bd85170a360f44052833b05dd00fe4c2806910de076c001875711fe0cac1a783eb0e0e00fc15e87710ee6151425383db0d3e145c28d82e900ae173431b868111aa09b4135814701aa16e430c805d02ca0d3c1f580ff020610042e080a5000e06a45b1814f00fa26f417a88c90aa501761dd87bb0f3a184414283b480af00fc492897e807f2614034886f03b600f4001875711fe0cac1a783eb0e0e238c31f86790d0223a40b2868301aa00fc2a085cd140229a442d8051018a07bc0a385170a362d144b286370d3e0004071814d0a06261442d803d0eae0d3c1f58b7b00be03cc15d82b5057a0f9c281814d04c6096402e83d70b8206a430d80570a7e05c4041405f886e13643f98195152204ec29c8099050a017c17540e391fa0bbc07183e70a06053413180ff04b20f5c2e0861b00ae14fc2fb40e3850a0cec37287f3032a191c052853908262a4201fc06900060cac4bf86810d06035404880030d3200fc4bf80ff000d00fe06289850eae23fc43787070d02258c146873b155200fc2e88617099e18e4471885910a623a4449888f083e12cc02940db85b60cca06ac6a301b5033e43788e511ee238a064c04b16fe0bba05bc4290d9d02961968a13066d01a603480030a3e0caa034c0690656000a034c069087210ec3f2886280d301a456b897f000626143ab88ff014a07bc19540a5930a216c1b9406985720fbc56b897f00061ef401e80a5050a0a0457d80c5130a0cac43789f50eae216c1a784e3095a200430c8a57017e03042a981d100d1029600182930655028e0a6819a80fb01f44824095821e1822004c71d0011024e1f385f680bf0cec2d7833f07ae) (ReplayFast.packedGroup 6 0x8745058cb9086602f459b82dd00a6342c06c800b009a30a452f82fd03e6067c17d896905be351c4d68307165625fc44189830b9a02544d382011762216c277834f10460f9c21e8b0d00ce04cc18185831999019e1b5829b141209ac3f9404d800e2fac5ff8b17173a0b8c3fd8467043a282c65c8433017a2cdc16e80531a160364115819f05f625a468f82a11a8e26b4183843d12fe220c595800b1046260c33c8bb115ba0bf46148d27134e2294390804c80a7260c06880670146001c0e484ef044e32e40038467162e10cc5f580bd166e2ffc5ce82e30ff60b7410e8a0b03fa30a452f840b0516067c17d8969051e1624005898312fe17344418b2b1046351c4c484b1130a333408d84f110b619e4340826d1762269c18885a104e61fc40f986fb135a1fcc18380531466050a068c985018f262c4c4893710de1a04341889b0bbe1acc0634067930625fc05180671312217c49b85410b9a21bc33c81810df61bdc3e3874111aa298430181e10a0e12cc4d4815b0ca9028e21e8d1f1972001c2338b1708662fac05e8b3717fe2e7417187fb05ba087450581fd0016260c4bf88831656067c17d89691046351c4c28ccd052e19e45d88add055a08ac4d683070145031e179826c8147001c5f58b9d162e002c411897f11062cac5ff846717622b7465c82e30ff608745058825087a141468f81c909de089c17289831a8e028c0038beb162e002c411897f11062cac5ff846717622b7465c82e30ff608745058825087a141468f81c909de089c2e6826b04be09944ea8c29002609cc69388a502660c0451981bd0c3e0a1c10c40a3896a28dc56580c71a4e22940998c290601026e0a0822504f2072c5b64089962e0b8c0978b9d0cce2ec2042cd27060e2294029406d90be1acc18c406784a22622029c11d01ce0b5c6c281aa809b0c0c09940139972269c3378b9c8017260433c8982800f260c003898b060a1a8c09e400780162dbc4bf8983002626140d180ff11fe174c2e8847101f60c144c48681040a133c471804d000e0312026c9850d02133c07f875711fe185c31c8853000e23a411f80d111fe1a64383828d12ce035444984b3111e014a009c00b0a8e260c182898900da002c38c898116de25fc07f86d110de0c144c280071535002e4c181d9060a002c2e685d30ba225fc07f868104da00041268085042203140e9400b83b2208c4c18707060a2624036886f0962361458b8433020e30a46a38985199a23fc4b5866f19722e741718b39032609f4522801301fe05cc5d88585011220940058989130a260c0ec801301fe0c1442d8199013a013415a832113f20312026c1d9049a260c4c4886f11fe19fc131866f12d60d3c1f38b2301ee17142e08281009a0bd2005cb2d0d021a0c126843d010a365c06281d304220004140826d0d3e019c685800b059e09141b584ef05a9019e2cf89850eae166409688171036019c5114085813a028c3ad808513f1004e666898910de261447f898312d632e46148b170866004c3378b9d05c62ce40c9810704fa0764411830500da12c46c28bff069e0f9c6a3897f165629344418679033202245d88d0b104a09bc01581b505be07cc05c89ad022e039c16b80d70582298c0878d97040205342818acb0e562674023827708861af40f78903146d01b6341822e8027262403686e701e60aec15e8305130a1d5c47f81d91306004c4ab827502220ddc19e4013840618e41938013049a0982036c98903b233346148b1708662cac4bf888301b62ce40c98983060a19e45d8806d1026041c13e811b130a23fc1a78d4710de25ac65c88250332342c30e82df0cde026c0c781f3135a142411781231b2e140c1fd422f8d4608ba0ccc985023614d40cc41d9930619e44c041738cf2260a061c97f0b9a05ca009c01301860762083cbff08ce041a04dcbff173a208c137406d97fe026a005cb17086604bc59c8193199a32e4522800b04fa26145ff85850112261c41280b700da02e416141d38a0a26143ab88ff0476074c23884cf0fd2205431c419989e21a04116417396c209a2033c0670c3206640b9420384060312182c983000619e44c042e196862d0431a804911fe21bc4b38a2b153a101414f850f0be10a6e0a8836b09ba09145894297999a261414b829b07a62092156cccd130a20ec1764179841e04ca0b5c9891b0a12c4170413382f226246c284b102d604ca065c36b019628da0a2c9891b0a12c408b810f028904ce16082b3055903f645283070bb61bd407e82d701d20b044cc813285fb102c0da41ab821e06aa147c28f14220a9217cc9891b0a12c45318117028901b64c28b17031e01b4579418f999a063a0a2c0fd05820512179c4cf0a49048e4c48d850962048a178c9ad0402298c170c8211b5a1bd409982e085db04541e9828a85d3031c1e98272859f045457982df03e60b3a161c6e909460b0a0f5c43d051d01362778af7009a07aa173c45f03dd0abe25c833514cd0ab61568dad055e0b5a170c2af055a0b5a16fc43d016d048e3748122859f02e44d682ce85b726045d882da8587039c4d682c305ad0b6e41183e28547349c08589ad05460b3e53180e3822e038c16081248587298c0d5c2c101ad05664c181ab1315025633c8982801b003404a412f886604bc0ac419193be2dd40c841339b6604ca071cdb101c5)))) (q (q (ReplayFast.packedGroup 6 0x8c3ac85170a36351c25882591b2e0344036853b051a342c0a788cb02ba08f40de8d85059d03460048059014210241a7801b01a102160038beb162e10cc05e898300b21b9c0448c29102209ec66689851312076c65c8009162223fc3378b9d001619e45d88585006220940c98a450762342c01581eb014204e407d801f00461d640dd8b2d099a134c1a783e71a8e09140428d9712ce157416d81b503e626b418380d50a76053c3d589b90eea0e242aa40d59a1620940da843d1a8e347c69388a50bb605aa068c1c904c6141404e81410441016604c8007001602844c1897f0b9a002400f80230eb204e40dd8245130a070c26e8ccd1312076c65c8b1708662fac0cf80bd11062cac06d88110cd61b245888b9d149a017c0cb8c290062204c412811503d6351c258843d0cf2004c16d806d1596342c1748725040236140f98829021e02e4071404383c6264a009c115000e26240ed8cb9162e10cc5f5819f017a036c408866b0d9230a4258867905b62b2c1748012806301bc3a8400980622c5c219800717d602f45ce82e310220024021898b1852064c4c186e700b2351c00589890962261466680a104f608fc33c820700da208c44b8bb11972342c2c28a451b0a01bc4e98825059e09646cb406d8016096c4c440598086262c282800b130a010c4c5835b000e262400480a100da09646cb8983162e10cc5f580bd173a0b8c4088c29032633340ed8cb9148a09ec41186791762161403789d300a6209447f84091a8e21bc2588059022a08ac4d683070dd2039c16b80d70582361453140c79a3e36141514059827e28dc12081e900b101b600486da80870744005804313061aac09e8983008601b43f087df04d901b658b8433000e2fac05e8b9d05c620446148193199a260c4c48985040e32e4522886f00162564004804300da1aac2348b4907ce272426988e7146e09ec11f83b91a1601a44c0882317621614037819b052215c407d84cd1a8e12c45ac824b0eb2361405c80c70eae002c034898113060f9c24e885b077e1c341d485551371031e596817b042a0bf456581f305e2365c042c14904e101b600589890fae24dc4d9898280872c5c219800717d602f45ce82e31022351c004800b033e2624204806d1a162c8c1f3834318522d644c1806903260a745a4898117622c4c411836b12a23614042800b00d226040d8804301f2031c33f821303510216596817b088e0ac435f80530e6602e41158084818f002c03489810362010c4ac898910de03e407a83950cfe0a7c4888985035223fc3f3406d931224dc0058b670e6a260a004c1dd0011015e4c2811b09e208b2004c0570012351c0038beb162e25fc4418b2b173a017c21980bd01b620440cb8ccd001626142ac8b31102604144c4823f112e0ee447f886f096225ac65c8825022a0a440368d0b15e630a46c281f305b602e44d68acb022e0804073810f05820492051c24b0cfe18a2004c0091309015e02b866f13050266337898280cf25fc2e6896080af351c0338b1712fe220c595800717d62e7402f8a4d086602f406d88110016067c4c48985199a065c13e8983185201a44a385cb0686070c02b82db0a72342c409805300560a6c6c2822b017202164d6809880cf351c0428b1712fe220c595800717d62e7402f8d1f086602f406d8811131221bc258819f130a333447f898312d6065c65c827d148a19e46148b3105b6019c15682a509de10f411589ad060e361408b80e705ae035c160810f114a349c1748acb146e0724113408592fe02142e68982810b351c005895906b625fc4c4886f010a0d6c58b8b9d149a347c219800717d602f4595897f1106036c408800b033e262425e84d3130630a403483b103260a7402b82db1a16239c35f82b1087a361451b80530e66201405c89ad01310216042891316ce247c56983e716b20f741258adb130a02843ac832713061c6c0b2840f037618a44914085810a002c4bf85b70d5e0e3c4c2898303be1c6c22e408586b626244c280a111fe021429c893707ce092c0b28afd0f221dc431f4099887a342c68f8985199a063c1038d27197222945658178810b002c39a89828013002c4c48009130501b60058989130a13c40f84067962e2e745268007165625fc4418057107619e416d40539a3e10f414b400b964e002a018c66f1305002e4c4800b03b62612009cd4703e626b468f843d02120212005c985130600c44c5898910de002c4ab80a5009a1dc4136400b800e002c00980651b2e10f468f803108ce2c5c2198beb017a2cdc5ff8b9d05c61fec16e819f05f632e44b48d47199a29146148a35052e014c063898280a7342c06c822b135a0c1c17c404d931621bc4ab80a511fe1a04471811104da0ddc04c8895126100c6009800b00620b941a784ef0392025c1f3824d0aca0fd4133888d0a360a040be4031930a002c009804d0016260c0e4809704c626245b3806d0f4a09343d783710652098433c867f0062158a026c2e5069e072404b826307ce14141268565161a2afc1338261111a00ec140851b0329004e0038beb17fe2c5c5ce82e30ff6119c10e8a0b197210cc05e8b3705ba014c68580d90016208c4bf8883165601344c1867917622b7417e81f3033e0bec4b482df1a8e26b41838145040230a4009404d930a001c5f58bff162e2e7417187fb08ce) (q (ReplayFast.packedGroup 6 0x273c3ab80c511fe18e44708006804f260c00e86791301009668f843d15c90026251852f0215000e4c2801b0142009407f8007110a0274204800313062624004898b0d560d0c4ac887105720ec42fd853907ce025c125884f02ce07bc01388cb0da2112a012c9830cde0094001898312fe1c6c004898b0b9a02844c486ab068625644388027800e120c44283e715a61ec4289824a804b000c4c180090b95000e00d80a1000e221400181a5013a098c1f382b9004a260c05080070906221400182b900ca00244c5809d0812098c1f38343131221c449b809b06522a2435489dd0a1e06340e588ff041a22dc2018186804b11d43ea89b900fa15541c38ac6800709d400d8b170866260c050800317d602f459b819f1852064c17d846717fe00244bf81b90ff628d435f8ccd1026014c4418b2b087a26242588d471a3e2e744118a4d0b460ab411589ad060e00946a38c2908ce2ffc4c180a100062fac0dc87fb146a2c5c21980bd166e064c666881310462e7452685a3055a08ac4d6819f05f61afc0298307004d0096685818f1a4e22946c2810f02960acc107816f004a2ec2013c9830142000c4c48009131624dc614846717fe2fac4bf81b90ff628d44118b17173a29342d1883b000e01744428883165610f42588d471a3e083465c80271306000c4c48009041a32e46148beb162e2e744bf88831656119c5ff8679134d009e1748d27114a01646cb82b7004a2ec4013804f0602046202cc0090025013e0a681c10a1a1cac4ce8151157e28dc1738778804f262c0e5852b028e26aa012c6791305006e33789828027176c4c48d850962055a005c00702c6120c442834709de2c340f6875915de2cd2004c9830cde0d6c003851f0f6a001c4c180a11312002421c82b90a3e10ec1c5897f130a23fc437829306b6173c1f383dd064e1d141f380070a3e0a9c4c180a10006262400484bf02c622141ad800b000e0ae428f835b07ce0f741fe8407054e260c05089890012135c25f82e502c6120c442846d002609ac0358a0900f20a0c2d3807f098e009401381b313ce0bdc42180af0435004e4c180a1131224dc003800908720ae428f843b0716261426b84c903ca0d6c1f383dd064e01144bf8163090621bc2e78aad11b209b455186e10476150c3d884c704662034039400b83da092c263802716490026003851f0016001c28f835b0f6e001c28f82b9110a120c0b1824909361234004871b130a0a4c47f896710de0d6c2e7804512b205c4136852d034a0552005c97f03490026172835b0a0a1f540e483f309d22a340d7825f0446138450487c5006a2874575400780120af44c489850026001c0268982800f0024666800713120af44c288ff0142006c15a82bb09521a5465c886f11c623b46148b1708662fac05e8b9d05c620440c98a4504f6208c02c800b002608fc6a384b1009e099c0f18149026e365c32782cd176236142c28031104a019c4c2898300da004a033cd0b059d016600482b5057612a400d8013130a23fc05082bd00162624437898311c61a04355811104ce052447a888f0519006e00489850026262415e8067003613bc00482b5057612a44c2897f057a23fc0098a010ad21d5c0058963014227dc4c4886f16b22b6c02c898303862a743ce8b6b105e29d43ac867f01b9019e026898280b30024009897f0236261415e800b131221bc4c18541019e1a040f3401b801226144bf82bd11fe004c500856910b6046c00585bd0eae262411f896310de0c6c40e83110c9a20bc46380671305004e004898511fe001c0508ccd1a8e0af4005898910de2c5c2198beb017a067c68f80130036004c05080850131006e4c58089138e081c47188111972122c33581650146342c21e834300b2091409c8511059a260c61480691516095436480d10326006c5968d9705c22cc406a40598142059402c89828147172c4c14099801202844c4886f130a23fc15e801311c60ad415d84a9009e078c31483290f49004e050897f0026262c4c180d10cfe01661a18009130a23fc05089f7057a002c4c4886f0b962d2402c4013962e10cc0038beb017a25fc4418b2b01b62044004898511fe02846668d47057a002c4c4886f0146260c614809911c61a540e1819304f62e7465c805f148a1d44029882501b20f2c33c867f05b618a4156822b135a0c1c063824509ba004a063c4ef06b6002415a82bb095233344c289f71a8e262419480c70a022dac228839c818f365c06382e91596338c16580ca81b3028c1ad87b4814713bc1ad897f0012261447f80a113ee0af4005898910de260c1d880d10146238a02cc8e30c52092a004c00b00b2262c00489830d5604f2004cd1f1306002c02c898b000e26241d88d0b087a30a458b843317d602f4044872f1022064c0048b1100d22ec40e88b9d0b0a00c435f8a8501b203445968d47130a333401581db045632e44d68307104a038c4c28b17031e2bcc55783e281c7349c452814481b301a44c040d5805620941508af31a4e042c41480fc80372604011801f00362b440788236810b008c00d81c9010903462e68023003e002c09c8759037502161318505013a29b202cc085199a261400389891306076c65c8beb00b21b9c0448009162230a447f866f173a2c5c0058679176216140188825086602f44088193148a09ec0508139003e) (ReplayFast.packedGroup 6 0x342c0c78d85017200940a24001804e2fac00b8007131219bc5ce88a9017a351c00780711b0a333465c86651a1600540008011056a01b406980fb17fe2cdc33c8b2b032626045d88a430d0609b44b48a4510461ce43fd8a4f01521d442d1819b00a6063c11580b9004a05fc0a2400f800e19fc129808707ee260c337800f0502149c1bf81d70cf2264c3af8980801f001c4c183f7038a071c44680930cde00bc33f8087007a14ac3f28b3d142a022c00780b301de203c014809504622604031890306fa13d402b408b800e094c01e80c101c101b60038017131201c40698065130501a62438aec805f001c4c1866f01ea236a00bc007004e005c09c821e802f0d1c0138069000e07340e780fd1302249c00b84ef0cfe094c04383f7007a0df403687e5111a03840178ab080d3260c1a3802709de022c0348887000e094c02d808707ee01b4118898901fa26044938017130a23fc3f2854b01ed022e0038027010e094c00b8927007a0fdc277834700da016c11880fd13021d6403989bf0db219fc0458007007a122433784e081171f9428d80e10256022c02b8175018d03f633c898281f702ec591409385062c0404940f982be001c1fb81e3111a0aa207bc8e30cfe18a207ac253027206b433f899281e7094c09b88f280eb002c05f8074808b0114005407984a6058c01e848316d1008e0118a5a802f004400b807881e313bc07840e396fe002a057c0af0261002e005800680671ba407182c100660b5a074cbb1130200745f582be804f009c02740d7809e2fac58b8433017900ce074803301ad01160198044818b03144c540998132262a078cb071315039e4ac898a81c700cc07340df8556262a06ec18b1315036e104898a80ef00cc03b40d381a6262a06cc92f131503563b2898a81a32c544c540cf881a262a066ca291315032e418898a81871cf44c540b585fe262a023c033008d02c601983f4815f22244c540a98fc2262a050c6b3131502263ed898a80f721c44c5407190ee262a034c03309b5012e358898a808b262c1ad898b0a3e0ae41f783d5018202244c5404393161acc3ee89aa8073000c1058988806726240618983019600cc48e89850072001c35886b3099e247c1f7826d0186001c50b8753084223f2019c0c30066009c00340339306012c0618007131200cc49b834f0f160fbc04389830cde00f406580af0a7221b43f280e100c62bdc1418759008a04e403d8042808b030c00383ef131200cc49b8087069e1e2c01e80cb015e14e443687e501c2018c5388b7f0186001c1f7803d019602bc43687e501c22bdc1418231025200a41a78b3b09a601cc022404b8cf22602022c9830cde0b94436867f13ca2cec28d80568067030c0038033010d00e600382bd16fe261409b88ff019100ce061800700662dfc05484bf10d900ce17283430066011401c80c3131221dc0e480cb000e0fbc02582e5068600cc02280c3131221dc0e480cb000e0fbc26684bf05b207dc0fd813b0452088c52388d302d1012e02584bd0a3611040fd83350276291c17a404b8186001c1f7898907aa0b6406080bf016226043ea806905ca030c43b892d12b20724287800707de0e3420389850f8a0cd410382f480670114061898910ee0724065800707de0a14038836109aa13041b381f702761314523848b007a21b405482ef0fca00cc070804b014101c64c1866f0072030c4c48877125a143c02280cd097a001c25f80a9016226043ea823904fe072406584ff050a02d4061898910ee032c003803d050a12f425f80a90162260400c81b100e2030c24582850196001c3ea823904fe08c433f8a9680e305dc0df8070816b08c425c886b016a20d42458070816319e44c140a99306001c5bf87d50cf22602038c0c3000e00f427484ed130624b44ac81c901960fbc56a80a905de02c406780190cf219fc4c08393046a01c2067c5910cfe0e4a066c2850392030c4c488770196001c1f781f703f604ec2628a47091600f4172886d16fe02a4157851b09ca023459d40458072030c4c488770392032c00383ef0efa0d3c043837d008a0db424588eb018d00e60618007124e2dfc061800716ce021c1b483ef09de0df406589131236011401e80af124e1f940708063019a0a0c4c483d509a607e4039836d119a022c35e848b11d600e2065c0c304a6001a064c00711c619fc49d40c7810e13bc12988cd10da01b429388e7007a08c43f280c901c1031649b887710e501b6036837c8187002c1a7851f06ba1ffc59a843908760b245a340af86c2198a055c97f01760c5c08640a3876e262a050c4b904a612bc4e540998276266a044c51f06ba13e2042c62701c101fe129816300fe04e44a6407f969e090a005c51f001501e61858a0280e713cc0fd80df06f901b605583b480670fbc108888d006602a2035c98b0bc6177c0e5850f12b20792034cb7f0e210196032898a80cf204413d406592b22b3200ec01d009d016605d811280af26544f3848709c101161f583b4803b00744c1400b8142260c0058057131224dc5b3800312ae001c02286bb13b5015e02b81c90626001a02bc0030016260c4c4897f00b2217c35886b300ad016603b800680170f9c02784ef03922c9c113800a809f260c027898b00061a8c09e404f800e000c23980c3000e0a4c0018985000e0ae41a7851f07ce))) (q (ReplayFast.packedGroup 6 0x1c4c2851d066a00344f789811312005400181ef1196005c4fa84450041005e00389ef1302058c0d68245130600c4001885b0b9a26244fd848f00ce01440808a4b0f920c9447d81830052004a006c017000627bc4c0800d13120054030800713ea126401980190042053c46480670efd005e47f853f000e2624001802307ce216c3ab89ef1302058c30c8051091e2d643ac40139312005400180610092007c012400b9306261401b804f1312019400a800300b6232c030804717d6035c081800d166e002c23382dd05f6047c6668d970046342c6148a350056005c027800d08ce002c51a8cb9104a351c4c480030046342c4f7898117fe2fac00381ef112e2bcc0f989ad0a12004c2ab8acb14be06940ce4037931200540018061006e0114136406793de2604001826b036d01964c48003004627bc4c0800d00c2001c15c83e700ca260c3378885090620cc226844303de2d641a1824b046203c40e581e480cb27bc4c08163000d018e004807280870024021406180120c7a01cc0090071017e00480c280b7002406840598012031202bc00900d50156004806480a7002404c404d8012039a009c0090025012e004809b131501260048246808f002406e40458012036a020c00903a900de00480a48067002406a40318012033a014c0090199009e00480ae804b00244954023801225e2010c0090169007e00480a2803b0024054401b80120d9200cc00906610056004807a80230024038400f801226c2006c00902b2000a005c00b009e2fac58b8433001a2e740078009165a2d4c5ff400f801e1fea006c04f17d62c5c17187fb001a26045d88823003d003e0dc8b4c8017002c0278beb001a1fec12e801b17390036004898900f6000c18f8bff1306029438186768017002c4bf804f17d62c5c5d881a7025e1fec5ff80091302001c4c18365009226245a18b410c6a1e740018a3d00f60c7c0ea800d0012001c4c1898900f6000c38183650c9619343688571092a18dc3d9816304ae00ba006c8b9001a001c15c80e501da294a006c16d1419002e0278beb162e220c0d3805f09262e72004c9850016021c277898300ee00641a783eb00da23fc01380090176003415e82b5057612a44c4886f11c600f4245803705060e0c05682ea801b0d3c00580410013016c4c0898300120034023843701c50026595897f00ee016c4c0898311fe002c04384ef00320fac6cb8011143615a4004871b004617343ac898910de003c3d18836801f21bc4bf85cd007a024438d805b130223fc31f88e311da23a4270813501f225f411d875304d9002603b898300da26242588d85197230a40138beb00b603a45d881911022064c00781fd0cca25a400487390cde2e72008c011002a01dc4c1806d197230a40138beb00b603a45d88b2b032220440c98011173a1ce44c08823006207f40058989096236144bf80870b9a0b9401e8253124e365c332896909de0d3c1f582bd00121c6c02682810706234c1d083a500160724058851b049d005603b88ff0016260c02d89810c7e021c01e84ef00320fac011875902ca1382004c07700b62604411806d0016094c0138beb197213bc6a380011852168c0e4805308160bb401280b90066298c4d6800905d22b2c66640118cde260a006c045003a002c04384ef069e0fbc00c866f124e094c01e82e5001a004406080ff02c21d9c5a38a15009625fc017806900a2146c19380b30c4e173411888cf05a60a0c547809f00ae07240a68a2e801b0074005808709de0d3c1f78253007a0b940108015039e02fc54a800d142a07ec025809f0a360c9c05980eb16fa0e444bf826b010a0b4c0a684fd108601444f3849103410086108875b10a9007e2c2806e803326240398007007a094c1f7805912fe1734003803d004e094c1f7805912fe2614172835b0102008400f8029000e009c060801880530384042806100aa018c0498075026e22341ea851b0cf22c9c4c080670e3605945be8683005216dc298808f000e00f412983ef00b225fc033871b06b601d44468985010214040448397052a022c362804c811f2b0427b839911fe23041938153106d006600f8019124e13bc2558281011e022a049c1f513c607fa045c31d00ea0842044c00109e200042dd826c80e7261403980011312010c34084ce80e726140008989008609b4044852480db26241038984808726c40214025804a0a3a034c2bb0975019e0e4850503c9016e33c898280a705441b58ab8809b1f9450a80850511012e04383f701c100be09c890e804b072408a815106d6148a00bcd0b087a02da007cbff10b90006000898903b62612000c343130600bc6148679104600040138beb002e001c4c4866f173a22a405e8d470cfe003c2338071199a094c65c8d0b1762290c40880670326291402582bd057600944c483f70a72036406981ed05a21e42012c06517fe1fec0cd8a35104a07ac01287391656025c108813713ea0322025ccb9199a009c5f58017000e26243378b9d115202f45218811032629140338bb1104600046a3825307ee021c00780730cfe00f468580fb16561ce40378751033620940f580250a72032c0fc805b0fca28545a382230f72038405980ef00d100be33c8980805328b44078056804b262403889851a1601942d1818f03e626b4012892b00960284267804c804b) (q (ReplayFast.packedGroup 4 0x19bc001800f05720fbc1ae8001000a01fc079825302c61ef401e84830102023427087e5042219ec070802d0a32049c0c481851616085a000c98913060004026801b00b100160008983001626240018985002201541298b5702c61f5433788ff001e2d3c03f835d000a0fbc15c88f1005e00f4241800d0482001c02b8835058a1384177805306be235c46481b30aa61f4c53482c713ba14641d6400f800226244c189850086017c136400d80062624005897f0156098c04e804a801726240078001930a260c0018001001a1464005888b12fe0fac1a183d907ca0a6420380870026094c5ac803d0b9a0214041898102c600bc03c888509e62c4a009c66f1305003600082a70017000c1f5800100122604005866f1305002e07988f1110a1f9409c8014801319e44c14007807e000e0068981001625fc07f8007002611ec23a846f0a3a146401c83e70006025c13187d513f6158c108830d050201f435c80a70462240c1de876f029e11644c2800901bd005619485548027001c005897f0349003633c89828017262400180610016072c013804113060074136400b9306002c29c81210025002e001800713060ae424189890016008c4f78981009e00341f38475006e1f5417a8977050200ec01a821106a207b2006c00700ba002c02782271306) (ReplayFast.packedGroup 0 0x2018c4c14001800200244c040019306))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008800400000000000800200000000000001008a0600004a0200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008800400000000000800200000000000001008a0600004a0200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008800400000000000800200000000000001008a0600004a0200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 55, 58, 77, 78, 85, 87, 91, 100, 157, 171, 218, 231, 235, 250] 0x40008800400000000000800200000000000001008a0600004a0200000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
