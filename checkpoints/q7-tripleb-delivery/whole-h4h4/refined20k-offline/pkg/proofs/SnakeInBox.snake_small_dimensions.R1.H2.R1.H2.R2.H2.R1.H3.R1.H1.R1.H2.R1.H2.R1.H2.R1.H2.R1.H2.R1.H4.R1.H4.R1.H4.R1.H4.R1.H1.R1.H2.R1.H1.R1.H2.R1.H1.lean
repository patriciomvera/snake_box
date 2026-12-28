import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xbe16c2b81f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x640a813024043084)) (.fork (leaf 0x1422744d895) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ea39452865)) (.fork (leaf 0x1021e43a859) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xbfd782ee)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1f23646a899)) (.fork (leaf 0x1d21a432829) (leaf 0x1348b8))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ba3344e88d)) (.fork (leaf 0x16e2a4538a3) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x2023c4778b1)) (.fork (leaf 0x1a224447889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xdcdb224a)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1e6354698c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xea1941a825)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x19224444809) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xced96242)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ba3546689d)) (.fork (leaf 0xde1ac3384f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1de3ac678cb)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xe75c7250)) (leaf 0x38c358670c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 8 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 15 6 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1c2344678cd)) (.fork (leaf 0xd619431823) (leaf 0x12f82e))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x7a0d40e815)) (.fork (leaf 0x14227c4d897) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d239c72869)) (.fork (leaf 0x1021fc3b86f) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xc214427849) (leaf 0xc758723e)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1d61ac2582b) (leaf 0x114621440))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1622bc568ab)) (.fork (leaf 0x15e2b45588b) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1aa2644a893) (leaf 0x148689288))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xe25bd24e)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ce19c31827) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xbe15c27847)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19a2b44888d) (leaf 0x141852))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd5da4346)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1be35c6789f)) (.fork (leaf 0xf21d432835) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xda14426845) (leaf 0xb6d66234)) (leaf 0x1de2c45788f))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023c470881)) (.fork (leaf 0x1762744d893) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xee5d53a8)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 14 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 17 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1be33c4784f)) (.fork (leaf 0x1021842e851) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1322240c809)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xc357f2fc)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1be36c6585b)) (.fork (leaf 0x1d61bc3584b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1ce2bc53827) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x12e25449883) (leaf 0x145683504))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xdfdb824c)) (leaf 0x17e2bc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e636c69893)) (.fork (leaf 0x1ce1a433847) (leaf 0x106e06262))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1822844e899) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1962ac45883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xd259d338)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c237c6789f)) (.fork (leaf 0xfe1bc2782f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xb2d5e2ba)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1b22644a889) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xea5cd252)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 9 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 0 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1a233464851)) (.fork (leaf 0xd219422825) (leaf 0x130830))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x4207c0e81b)) (.fork (leaf 0x1be2844f81f) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1d239c54869)) (.fork (leaf 0x14622c41803) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xc214426849) (leaf 0xcad8e240)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfa1b43284d) (leaf 0x11762726c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ba354668c5)) (.fork (leaf 0x1762bc558a3) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x10e195) (leaf 0x14585a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe45c1380)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d21a433865) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xbe16c2b853)) (.fork (leaf 0x15a2a4528a3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe3bc758af)) (.fork (leaf 0x15e27c4788b) (leaf 0x142854))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xd9dac248)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x2023846f8dd)) (.fork (leaf 0xf21dc2b837) (leaf 0x126645274))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xbbd702de)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x5d03a)) (.fork (leaf 0x1b627c4d893) (leaf 0x1498e2))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xf25dd256)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 3 3 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xbe15c2781f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x12620c09803)) (.fork (leaf 0x17a2844e895) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee39c53867)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x11e80c)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1be3746d85b)) (.fork (leaf 0x1d61b43582b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1de33c5788f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x16228448889) (leaf 0x144681286))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12681c)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b635c69893)) (.fork (leaf 0xee1bc34867) (leaf 0x105603262))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x14227c4e891) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x11e23445883) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xb615429843) (leaf 0xd0d9a244)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba3344e85d)) (.fork (leaf 0xde1ac2782f) (leaf 0x138840))) (.fork (.fork (leaf 0xd613425843) (leaf 0xb0d5a2b2)) (leaf 0x1da2f4568a5))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x117197) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x129822)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 0 2 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1a233c64851)) (.fork (leaf 0xea19431845) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2844f88f) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x2022043c871) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x120810)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfa1b435865) (leaf 0x115623444))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1d62b4558a3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1aa2744c895) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xe35bf37c)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1be35c4b857)) (.fork (leaf 0xe21a433865) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0xbe16c2784b)) (.fork (leaf 0x16629451883) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x19e2444788b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xd7da8248)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xfa1d42a835) (leaf 0x124e42274))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xb8d6a236)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf05d9256)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 14 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 2 4 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xd619c32863) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x13a2340e80d)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021f43d875) (leaf 0x13065927a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x11f80e)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1d61ac3184b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1da394568a5)) (.fork (leaf 0x1d22a452889) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1a62cc49883) (leaf 0x146685508))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xe0dba24c)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ea35462895)) (.fork (leaf 0x1ce1bc33863) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x20230440841)) (.fork (leaf 0x1c22844e891) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1da3ac6686d)) (.fork (leaf 0x15a2744688b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xd45a1246)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1021c437831) (leaf 0x1398c2))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb4d62234)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13e2744d88b) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x12a8a4)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 13 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ca19422825) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1de3ac5586b)) (.fork (leaf 0x18628c41803) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x121892)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba36c6685d)) (.fork (leaf 0xe21bc3582f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1a233c668cb)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x10e1f5)) (.fork (leaf 0x16e27c4c897) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xe65c5250)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b235c4c859)) (.fork (leaf 0xf21a432849) (leaf 0x10de14426))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023e440879)) (.fork (leaf 0x16a2b4548a5) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x15e27c4780f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xdbdb024a)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x128649276))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xbdd742e6)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x79072)) (.fork (leaf 0x17627c4d81b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xf45e1258)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 3 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xbe16c2781f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ba2744d895) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021e434839) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xc0d7a2f2)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b23544c859)) (.fork (leaf 0x1d61bc3686b) (leaf 0x110619268))) (.fork (.fork (leaf 0xca15422843) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x2023c4748b1)) (.fork (leaf 0x16224446889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xdd5b324a)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1b635c698c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x131832))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xee19c1b827)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19226444809) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xae15429813) (leaf 0x122814)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ba3544e85d)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ea3cc6a8d3)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x14685c))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xe7dc8250)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1a233c66891)) (.fork (leaf 0xd219431845) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2844f897) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x2022043f879) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc7d8830e)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xe21b435865) (leaf 0x114e22442))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1da3ac568ab)) (.fork (leaf 0x15e2b45582b) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1aa2744a893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xe2dbe37a)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ce1bc33827) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xa213c2684b)) (.fork (leaf 0x1101a1) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e23bc758af)) (.fork (leaf 0x15a2744680d) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x124818)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1fe37c6789f)) (.fork (leaf 0xfa1d432855) (leaf 0x13a844))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xb7d68236)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x5)) (.fork (leaf 0x1762744d88b) (leaf 0x1488e0))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x12b826)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021842c821) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x19222424809)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xf61ac2d83b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc4581300)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1b634c4d85b)) (.fork (leaf 0xf61ac3184b) (leaf 0x13583a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1622a453889) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1a625449883) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xe05b924c)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ea3646a855)) (.fork (leaf 0xee1bc33863) (leaf 0x10760740c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1422744c821) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x13a2444688b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x123816)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021c437869) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11a804)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x10ea1b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14785e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xeb5cf252)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 13 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ca1b432825) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1be27c4d897) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x14624c41803) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xcbd9031e)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xe21bc35867) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1de39c678c7)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x13e2644b893) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1288a0)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b235c64859)) (.fork (leaf 0xe21a432829) (leaf 0x10d613424))) (.fork (.fork (leaf 0xa611421803) (leaf 0xda1ac32863)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de3ac5786f)) (.fork (leaf 0x19e2bc4788b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x12589a)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x2023846e8d1)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13b846))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xbcd722e2)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x6704e)) (.fork (leaf 0x1b627c4d88b) (leaf 0x159eac292))) (.fork (.fork (leaf 0x10815d) (leaf 0x12c8a8)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 3 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1be33c6584f)) (.fork (leaf 0xfe17c2b81f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x18620c21803)) (.fork (leaf 0x1ba2844e81d) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc2d7e23c)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1d61bc35863) (leaf 0x11161b268))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1a22c448889) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdf5b724c)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1e635c69893)) (.fork (leaf 0x1ce1bc34867) (leaf 0x105e04406))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x720dc1a833)) (.fork (leaf 0x1c22844f89d) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19623c45883) (leaf 0x1408d0))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xd1d9c244)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xb1d5c2b6)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1422644b889) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xe95cb252)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 9 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 0 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e234467851)) (.fork (leaf 0xea1b434865) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x13e25c0f817)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f23a473869)) (.fork (leaf 0x2022043c841) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xc9d8c240)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfa1b43584d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xa212423809) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1d62ec568ab) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2744a815) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xe3dc037e)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xd219c32849) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1662ac51883) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1de3ac738af)) (.fork (leaf 0x19e27c4888f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xd8daa248)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1101df)) (.fork (leaf 0x1ea1d432855) (leaf 0x125643484))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xb9d6c236)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x4f01e)) (.fork (leaf 0x1b62744d81b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf15db256)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 2 6 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xce19431823) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d239c728c9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc658523e)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1d61ec3584b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1de39c578a7)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f23d4798e5)) (.fork (leaf 0x13a2644a893) (leaf 0x1448d8))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x12781e)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ce1dc33863) (leaf 0x10960b414))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xda19426845)) (.fork (leaf 0x1822844e821) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19a2b44688b) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd55a3246)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb5d64234)) (leaf 0x17e2c45788f))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xed5d3254)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 17 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b635469893)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1422741081d)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13224444809) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xcdd94242)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c23746a89d)) (.fork (leaf 0xe21bc2782f) (leaf 0x1378be))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1da3ac668cb)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16e27c4b893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xe6dc6250)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c23646a859)) (.fork (leaf 0x1d21e434865) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023fc4087f)) (.fork (leaf 0x15a2a452825) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1de39c6786f)) (.fork (leaf 0x14224447889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xdc5b124a)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ea3b472865)) (.fork (leaf 0x1021e43b859) (leaf 0x12964b276))) (.fork (.fork (leaf 0xde14427847) (leaf 0x11d88a)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x610a212422843084)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xf55e3258)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 19 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfe17c2d84f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17a2744d895) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ca31452865)) (.fork (leaf 0x1021e434859) (leaf 0x13c848))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xc05792f0)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1f23646a859)) (.fork (leaf 0xf61bc3686b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1da3345688d)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x2023c4768d1)) (.fork (leaf 0x14224446889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xdcdb2362)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1e635469893)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x7e0dc17827)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15226444809) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xae15429843) (leaf 0xcf597242)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fa3746a89d)) (.fork (leaf 0xde1ac3382f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ba36c6a8d3)) (leaf 0x1da2c4568a5))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x14d693524))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xe75c738c)) (leaf 0x10d1c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 8 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 15 6 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e2344678cd)) (.fork (leaf 0xd619c31843) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xba1540e815)) (.fork (leaf 0x14227c4b88f) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xe214427849) (leaf 0xc758730c)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1d62bc568ab) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16a2744a893) (leaf 0x148689510))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xe2dbe24e)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ce1dc37867) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xde19c27847)) (.fork (leaf 0x10e1a1) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd65a5348)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf21d42a835) (leaf 0x12363f272))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x11b806)) (leaf 0x17e2bc558a7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x20238460881)) (.fork (leaf 0x1b62744d893) (leaf 0x148860))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xeedd63aa)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021842e821) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x15222414809)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xc3d802fe)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1b634c6585b)) (.fork (leaf 0x1d61bc3582b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x15229c52889) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16625449883) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdfdb836e)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ea3646a895)) (.fork (leaf 0x1ce1a433827) (leaf 0x107607262))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1722d41c835)) (.fork (leaf 0x1c22844e899) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xd2d9e33a)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x108a0f) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xb355f2bc)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1b22844c889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xeadce252)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 13 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 9 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 0 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1a233448851)) (.fork (leaf 0x1ca1d436865) (leaf 0x1308b0))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1de3b47586b)) (.fork (leaf 0x18622c41803) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe214426849) (leaf 0xcb58f240)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1da1b43284d) (leaf 0x11762744c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1d62bc558a3) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x10f195) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x128820)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c23646b859)) (.fork (leaf 0xe21a432849) (leaf 0x10d613266))) (.fork (.fork (leaf 0x9611421803) (leaf 0x20238440861)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1de3ac678af)) (.fork (leaf 0x19e27c4788b) (leaf 0x1428d4))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x12581a)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x2023846f8a1)) (.fork (leaf 0xfe1dc33837) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xbc5712e0)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x6604c)) (.fork (leaf 0x17627c4d88b) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x12c828)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 7 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 3 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a233c6588f)) (.fork (leaf 0x1be17c2b84f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x14620c11803)) (.fork (leaf 0x1ba2844e895) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x11e88c)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ba36c698cb)) (.fork (leaf 0xde1ac3182b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xca15424845) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1a228448889) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xdedb624c)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e635c698c3)) (.fork (leaf 0xde1a433847) (leaf 0x105e04262))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822844f89d) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e23b4758cd)) (.fork (leaf 0x13623445883) (leaf 0x140850))) (.fork (.fork (leaf 0xb615429813) (leaf 0xd159b244)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1388c0))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb155b2b4)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x13225c4a889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1298a2)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 9 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 0 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1c234467851)) (.fork (leaf 0xca18c22825) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xbe15c0f817)) (.fork (leaf 0x1be2844f88f) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f23a4738a9)) (.fork (leaf 0x2022043c861) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe214427811) (leaf 0x120890)) (leaf 0x1722dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c23746d89d)) (.fork (leaf 0xda1ac3284d) (leaf 0x13683c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1762b45588b) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14968b514))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xe3dc024e)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf21a433865) (leaf 0x1338b6))) (.fork (.fork (leaf 0x10ca17) (leaf 0xde1ac2784b)) (.fork (leaf 0x16629c51883) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1de3ac738cf)) (.fork (leaf 0x15e27c4888f) (leaf 0x13e675282))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xd85a9248)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x10d1df)) (.fork (leaf 0xea1942a835) (leaf 0x125643274))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xb956b236)) (leaf 0x17e2bc5388f))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x87)) (.fork (leaf 0x1762744d81b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xf0dda256)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 2 5 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xce19431843) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021f42e83d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x11f88e)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1d61ac3182b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1d22c454889) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x144858))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xe0dba372)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ea3544a855)) (.fork (leaf 0xee19c31847) (leaf 0x10960b264))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xba15426845)) (.fork (leaf 0x14227448821) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1da3ac5686d)) (.fork (leaf 0x19a2744688b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd4da2246)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1be36c6789f)) (.fork (leaf 0x1021c434851) (leaf 0x12163b272))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb5563234)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x17627c4e89b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xecdd2254)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 13 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xf616c1d81b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1d632c5586b)) (.fork (leaf 0x10ea1b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe214426811) (leaf 0xcd593242)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa3746d89d)) (.fork (leaf 0xe21bc3384f) (leaf 0x13783e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ba36c668cb)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xe65c5388)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1c23646a899)) (.fork (leaf 0xf21a432829) (leaf 0x10e615266))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023f44087d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1de39c678af)) (.fork (leaf 0x19e2bc4780f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xdbdb035e)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ea3a472865)) (.fork (leaf 0x1021e43b869) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x11d80a)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2102202402803004)) (.fork (leaf 0x1b627c4d81b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xf4de2258)) (leaf 0x1d636c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(conC h 6 (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 15 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe17c2b84f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x11620c05803)) (.fork (leaf 0x17a2744d81d) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ee39c638a7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12be50278))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xc157b2f4)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1d61ec3686b) (leaf 0x110619430))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x2023c4688b1)) (.fork (leaf 0x1a224446889) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xdd5b3364)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1318b2))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x14227c4e899) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1922a444809) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x122894)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1fa3746689d)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1be36c6b8d3)) (leaf 0x1da2c45688d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x10d197) (leaf 0x1468dc))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xe7dc838e)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 15 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1a233c66851)) (.fork (leaf 0xd219431825) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xea1541a815)) (.fork (leaf 0x1be2844f897) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e23a473869)) (.fork (leaf 0x2022043e879) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc8589310)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1c23746d8d5)) (.fork (leaf 0xe21b43584d) (leaf 0x11562326a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1762b4558a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16a2744c895) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xe35bf24e)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1be35c63857)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xda1ac2684b)) (.fork (leaf 0x14e29451883) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e23bc678af)) (.fork (leaf 0x19a2744680d) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x124898)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1be33c4f85f)) (.fork (leaf 0xfa1d432835) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xb8569236)) (leaf 0x17e2bc5588f))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x85)) (.fork (leaf 0x1b62744d88b) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12b8a6)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 6 7 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x10218428821) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xba1340e80d)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x102a03) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc4d82302)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1d61ec35863) (leaf 0x1358ba))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1622a452889) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16626c49883) (leaf 0x146685286))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xe05b9370)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ea3746a855)) (.fork (leaf 0xde19c31827) (leaf 0x1328b4))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1822844e891) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1da3ac668ad)) (.fork (leaf 0x15a2444688b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x123896)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1021c437851) (leaf 0x139842))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xb4561234)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x110a1f)) (.fork (leaf 0x13e2744d893) (leaf 0x1478de))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12a824)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 13 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 1 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ca1d432845) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1be27c4781f) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1de3ac6586b)) (.fork (leaf 0x18624c41803) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xc214426811) (leaf 0x121812)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba36c6689d)) (.fork (leaf 0xe21bc3584f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee39c6b8c7)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x16e2644b893) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xe5dc4250)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1f23646b859)) (.fork (leaf 0x1d21c434865) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023c440871)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xdb5af24a)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xee19c2b837) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xbd5732e4)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x6a054)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x159eac556))) (.fork (.fork (leaf 0x10c15d) (leaf 0xf3de0258)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 3 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be33c6388f)) (.fork (leaf 0x1be17c2b81f) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x12222408809)) (.fork (leaf 0x17a2744681d) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc357f23c)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1d61ec3786b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x340580a012223846010) (leaf 0x145683286))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdf5b736c)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e636c698c3)) (.fork (leaf 0x1ce1dc34867) (leaf 0x106605262))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x7a0ec1a833)) (.fork (leaf 0x14227c4e821) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1da3ac728cd)) (.fork (leaf 0x15626c45883) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xd1d9c336)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c237c6d89f)) (.fork (leaf 0xde19c2782f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xb255d2b8)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1422644a889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xe9dcc252)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 9 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 0 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1a233c48851)) (.fork (leaf 0xda1a432825) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xee15c1b817)) (.fork (leaf 0x17e2844f81f) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1d239c64869)) (.fork (leaf 0x12622c41803) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xca58d240)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xe21b43284d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1d62b45588b) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xe45c124e)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b235c6a899)) (.fork (leaf 0xd219c32829) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xb215c2a853)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1de3ac7386f)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13f677282))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xd95ab248)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1181df)) (.fork (leaf 0x1ea1d432835) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xba56d236)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x5602c)) (.fork (leaf 0x17627c4d893) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xf1ddc256)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 2 7 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a233c668c9)) (.fork (leaf 0xd619431843) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xde13c1780f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc6d8623e)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1d61ec3582b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1762bc568ab) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16a2644a893) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x12789e)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xce18c23827) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xea1942a845)) (.fork (leaf 0x1c22844e821) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x15a2744888d) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd5da4246)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1be36c4f85f)) (.fork (leaf 0xf21d432855) (leaf 0x12263d272))) (.fork (.fork (leaf 0xba14426845) (leaf 0xb6565234)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023fc70881)) (.fork (leaf 0x13e2744d81b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xeddd4254)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b635469853)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x14227c1081f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x15224444809) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xce595242)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1bc35867) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1be36c678cb)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xe6dc638a)) (leaf 0x1ce33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b235464859)) (.fork (leaf 0x1d21a432849) (leaf 0x134838))) (.fork (.fork (leaf 0xca12422843) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1de39c5786f)) (.fork (leaf 0x16224447889) (leaf 0x14267d284))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xdc5b1360)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1da39462865)) (.fork (leaf 0x1021e43a869) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xbf57723a)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2402803004003004)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xf5de4258)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 15 5 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 4 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 19 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x159e4d689908aa305440f3454f86e619cc354866e8a9b066411b454b873a0e641b445498d3a14ca2a3c9a712c227622a2c00912ee26fc4ee454393f226844dd853e8a83205c55a881a8a7f265c4fc453d93f22aac4cc453b904a207c1b54539919623545024537915e229c502453585920d52299c68b0cdd14c637e8a9d0ded14be090812306d114b652987288a57079c52281e28a5320644fa42b793ee217c15b88608a4f0c5c18e83688a4b3a8c7594417882e338a290c41719c1147e20b8cde8a37105c66e4519882e336a1c2c38517fd145e1c28bfc8a0f0e145fd4505870a2fe2281c38517ed0eb61d68bf08a030eb45f744ff875a2fb227ec3ad17d513ee1d68be8876f0edc5ea44db876e2f4a26cc3b717a1135e1db8bce89ab0edc5e644d380162f12266c3f516dd130e1fa8b6c89770fd45b544ad87ea2da2253c1a916990f961f28b3c88cb0f9459d43ed87da2cba208c3ed16590ec658f841107622c42231c4111619117e4f385ae80bf27a402f404393ca010a22dc9c10f7a242a22cc0a708af10240894439908e234c44c44378dfa2a2437d44358bee1d52219c34f06a910c634286fa885f27d4260842d854e0c22212ccf519ee0aa63df82a913e9105e66b800119b101060898041023110564f982f100c60be21f7c9ef0da629fc36843e392d624521eacb45168e02462d6809113ed0ede5e4837317950eb65f2869117cd0e9e6008c03071b1a944f7438597e60ddc5fa40e18bd603844f8410b976a2ecc51e8b88821304245cf400b80162ebc5cf81cf00160f041fa8baf02162d7c5b78b8100160fd40d48baf02162ec45ca8b9717122df45b6841516b9073e5b98a3916e9042e5cf8b55145a2d5a005c41702160fd45b883c116c60fbc5a983e51686073c1c683a7075a0edc1c2800b1d623abc569400b80162b821c2c38515dd0ede1ea8af8875b0edc58343a7875a2c5a1c6c38d164d073e1f18b3482170fd41e081a907ca0fb45c28b8716e62dd45b78b5f16c22d545a78b3d165e042c1d883a7161e2c445858aff039e2bf2085cb1f1632042a20bc3f5078206a45cc8b9b1712104c5c08b6f16c210565a68b45144a2d1a209cb8916e628d45ba441188222bec1b78afc88230e9c57f43f596ca0dd45b343c183520fbc5a841a987ea10441e083b1074e2c845918b1b161e2c445858aff03522bf2208c3ed16610fd61f28b3e87df0fbc1f683e316650fbe1f28b4087db2ca40018b2a87cb2cdc1b88b3887c70e341e08b24871b0eb41c68b14875b0edc1d68b04876f0f541db8af687ab0f541f18eaf1d5a2b421f1c00b15bd0f561c28aec87830e341d88b12871b0eb41c68b02875b0edc1d68af4876f0edc1e08ead1d562b3a1e0c00b15b90ede1c28aea87630e341d38b00871b0eb41c68af2875b0eb41d88eab1d522b321d8c00b15b50eb61c28ae8874f0e3457883a7075a3a9c7528ac8875b002c56b43a7870a2b921c6c38d074e3aa47538aca874f002c56c438d95ce0e164f48ae28017279456a4009801229f40054383801229ec0054381801229e4005437d801229dc005437b801229cc0054007801229640054005800a28540034377800a284c0034375800a28440034003800a283c00340018002283400143738002282c001437180022824001436f8002281c001436b93d6279c500436993d227944ff435793ce27ac4fe435593ca27a44fd433b93b6002a195c98700150c0e4c2800a8603260c00542ff9302002a17dc8f500150b96479800a85c323c400542dd8fae001a15dc7d5000d0ae63e88006856f1f3c00342b58f9a001a159c7cb000d0ac63e48006855f1f1c00342ad8f8a001a155c79d00050a563cc8002851f1e54005427b8d36001a13cc697000d09de34a800684eb199c00142738ba6001a138c5cf000d09be2e6800684db163400342518b16001a11ec589000d08662c380068427161400342098b06001a0edc581000d075e2bf800683a315f400341cf8a96000a0d4c5490005061600385450009060e003854100090606003853f000905de003853d000905ae0018539000105a600185370001059e00185350001059600185330001058e001853100010586001852f0001057e0048529001505062908008827f1464004413d8a06002209dc501001104e626d80088253105c0044127882a0022092c4130011044615d8004821f0ae4002410d856e0012081c2b3000903d6158800481e70abc00240f1855a0012076c2ab000903ae13d800081d309dc00040c184e6000205ec271000102ee0b58004817305a400240b782ce001205ac165000902ce0b180048163058400240af82be0012056c141000102ae09f8000812b04f400040938276000203ec139000101ee05e800480f302ec00240778172001203ac0b7000901ce05a800480e302cc002406f81620012036c0af000901ae056800480d302ac002406780ea0012031c073000901860378004808b01b4002404180d20012019c067000900c60198000805f00c4000402d805e0002015c02d000100a60158000804f00a40004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xeb641e883906ad0e1608b8a2b023906a61cd8397140504266a5832f1a99041e44e8ac31131002e3e687cf070a0eb41f28be3076e130c253800b03520f041fa8bc517662f1c5b98413020e2dd45da8601168d041e5a68b6102122dcc5d98b55020d04265b78b5d16da2e0c5ca81091755129e2538b7d09a6042c5c844c389a6042c2618b95175a002c5e347cf874e30323e6cc0f183d136e1d38c0a87cb136c3e684bb175a0f942618b968f9b2f0c25d8ba7173e2f045da8a3f176512ee1f28b931722104c1f6c3b116f10f961d884a716fd0ec625d87cd0f9e0f941f687cb07611f3e1ea8b4a8f9b02a45ad47cb9632017458d47c99992001c66547c79a06001468247c59bae103c6ea47c39c9212cc72545c98b9227e23e0ce9307063a52266ce9b00123a72261c4a71706133405483c116bd129e26187c107aa129a3e0c0a916b91efe04688b113ed1ebe01c88988f5310642bc479f93f216ec3cec039131d02a65aa80a916ad1e6e5d98bb50cb619541b54799810e01fa3cbc5590c291e564fc89971332213c2dd479386d61e461ba83688f1f0a7c169827c8f1727e441d86dc8ef7157c36a473f80020b1c141827c8e7b24bc48a473b9c4e11dc71445d98bb215642a9433d867a209c4f9473785620ab439b47398dee09dc136836a8e6f27dc39b8ac510c51cde42e89f684ef1bcc13b86f68e670cfc19a83688e5f13dc38687298d2a027c1b4470d82aa1a5a37fcd9b1b3a0e7c44189f68dfb27e44c78ac5132d10ce1a684328de324fc55489468ddb27d4293836900a21612375c9f91382263a079c38901e60e3a367c6cf13dd1b9e4fa84090dcb015c18446e38c920daa370c19b033a0d5236dc9f305f21054222843d021e1b6a36ec9a913311b6e05b8368820b14bc1b4803f0209138e27181f103891b460ad81dc8d97067403f46c388da11bc1b440cf8196033c1aa46c193ea0c3c1898a1c8d4b20c4419836a8d3b27dc4308ab310c51a6e29382f28d33217c4fb469783da079234ac1dd03c602c433bc1ef06d1197e32b86591409170e48f891b123224741b586510ca628122c5ce27124238a22c3c87f110a0daa2bdc1c31442071a259c4b312b227ca06cc0a301b20462134c8cd11b2281202ec05d0af627d2031c65d0cbe281201cc8510b0d00de4f886a70e461d32014c9ef007227cc0318029004609a42c589ef0cee0efc0118269006e00e44f980630052170c4fa848f0619162e2c589f5061a255c351897512891a4e427889a8cfb39e427c8e7a85570aac44d43bf93e21d841df467b8bba229233bc02500460184134811b1452045a33ac5e310a2226a2e4ce711ce617244d789f68cdb1cec39b8a048c871304321466b93e21dfc38e87508cd31d843a6440b8f0218221dfc9f10d3e176c3c0874e84d309a401c89f3081609a401b803913e60efc318440b881627d231dc4eb06b918964918929140909a64f7802500460184053811d0c4a09a44f887610d3e17a43a745f5861a27d201bc03913e627bc4ab8023005217d401b89f500c60c344f7897f0b61167646e863a83e730dc625403b98fe07cc6404037806e00ec012802300c2029c2fa811b007227cc45b802713de18cc4ab859d0d4609e2333c64b0c9a17ea321c2a7062917d62fa89f88c8321944fb459d93e6177440086170c8e14ea155c9f305561ffa2c8c59d0b2108be11789f08c7f11f4501463d8c961c343cb4635921e2ad4489440b8bba102c1fe88b7113917d6053803913e6018401180250c6a27d42fa89f10c4a102c1fe88b70bba227231dc78f13b917d631a89f5004a009c4f7863300c2008c053803913e60dbc34f863b08160ff42fa463b8c4a047413485e90e9d18de72e837d1cbd18d6012802713de18cc053803900c2008c31a89f30c62100231ac9ef0c4a047413489f10d3e17a43a746338ec21dc42cc862713e118c645b85ac8beb22dc2fa462794a208ba312c25702390e7e6cd839f1b39188e7138e29125e24c41b546219452045a30fcd6f1b0518466f1837b1bc9183e4b989488c0b39f4302460d84ba045a305c7b9122118263b085db0d5a17043aa460793ea1324186438187023a1a302c3811d09102e473840b13e9180e2ee86168adb1a74345856c8bf726fc4dd8a048bf327bc36d86e50da917d63b0869f0f02174421a884f0b8108c64f88231149e08b22f5c7610bb6185a2efc9bf0f0e277213cc9ef0d9e09e436645d78d5a25122e9c5d70b3517462f4889e8b9f1c0c3838a048b9b389c2388e288b9727bc36e86e70d9d172673884ed1ce50e0674083811d05171e347890a8b8b22dc2ee88df1139162e4ab86a30b15170e28a88b70b591706392872306ad16be42685ae8b7f27cc411895d100116ee390871f06ad16d63b085db0c2916c635189488b5f212c1ab45ad8bba236c44e45a18de62a8437a459f8c2a2a3c309459993e21dc42a6459793de1b3455086ca8b2b110452f84428aff1d842bf4593846227c2116c22d13e1164642887210bc6166a2c6c84711a6228a2c5c973128116263c0874e8b0f213c1ab458593ea0c44531830c86230c444fa423793e2097411b4583846e27c22bec9ef0ec21ab42be45818f4e1ffa2bfc8b70bd218522bec9ef0ac6255c36642c5858a0afc1aa4579887a111405b846d06d114d616785348adb0dcc38c86730cdd)) (q (ReplayFast.packedGroup 6 0x365c6d649359ade3612494cd471ab9248e6a48d5c923735246af49198a0a34c220bcca7082d24266548416920f31f4648490598fa324a481cc5318cd002e0058c428a2f2e8c26a43b18a2e0ec45bd451796ee2e3a266ce8b0999140674484cc89b73a2c74744119d123a3a064c0c91859002e064800b185d0f962088c188193240c26d85170a0203241f28be09207104460e49018822306a266ce8d09990e0673f83808b9339bc2e448ff9cda1722405ce6b101523f6734880a8c6f391c31b48fb9c8a18da3e5ce430f9523e672087ca8a4338fc29048f79c021f1647a8df28a3f374c28f451b9ba2146a308cdcf0c221f146ee46118c2237aa47ac8f311ea37243e28dd891eb18446f348f39b6623c66cf88ef9b12239e6ba88e39aca23866a788df9a721f962128d228a0b33cc28244ff99e213fa27eccef09f91f1e67584d6884b14643f287c719d2109467c47c78f8e341a3f2cd131a29105e65c8416895b32dc2564465996a11923e4ccb108c5146645785190f9232bc3f28cbe8f931f2466648af99322286641889798da224e62c87df98921f5661a8503984613ee1d38c1289ab2ee41ea43a78f860e9c28184fb17b62edc26a43a7874e30123e1cba10f832ddc5c540a9961602a2292cb090151133629284cd0f823a62266c4cd1d41149629287c30f823a5a3e1c4cd1d3d18de31b8e5b0f86394231bc6371cc91f2e3e58e590f86393a3e5c6371cc514862908e570f863932290c6371cc1147e28f87c51bc1147e3088dee8a37146c3e28dde8a3718446f645078a0e1f146ed45078c2237a2282c5050a0e109468045078f8e343a282cd131a3913fe27f8505084a33fa282c7c71a1913fe6898d1a89fb13f427f842519f913fe3e38d0a89fb344c68c44d789ae13f42128cfa89fb1f1c68444d79a26345a20bc41709ae1f9466344d78f923352256c521095a1f9466244ad8f92334a232c51f08ca1f9466144658f923342231c51b08c61f9466044638f92333a208c4110a0e03245ef84fe88230e9c60443d587aa141427e84d717b90f561d38c06815312b405483d508ca104423187ca8d970dc405086ca82870dcc0b8815702851bfe6cd8d9d0dfe1f7a39ec7b50e791e8600087b90f411f361c189d88f3326ac4d889ad0faa11123c7c0010f1d1dee4f787050ef51b764d587cc8bb30dbc2ec469786e2029403f465f86e21b2a2efc6dd13f1170e0a886968b3b246448d865f0b8505661b9816f02b2050a004c0090b39174e1b885d28b331d842cc43e38012177a152c2a3053e0a941f189f48a9b27c411f854c8a670dcc299454986e61522291c0d506e2028c1a281a30f31100e26280090806143c29148918c2e2a3430e488f91362a5c45146218c42046a3a7c74f13e102fe1ba80be91171b544f7435d86ba27da441c0010f41204e40989f48a3b0e0c28e47518ea227c23a6c74d13e117561ba85d490c7218c4fb454591b2151213ec00104f9218643089f68b1f000c2c7437b86f623da403c80713e5201640289f28a8315044fa481d903a27d240ac81513e9205e40b89f491030dcc0a1435b86b627da1afc35f13ed0d861b089f686cb0d944fb436386c627da43ec37100fd0bc617889f290f30dbc01a42ef85de27ca15ec005057905b61bb816c89bb0df426e466f86e619ba185c30b13e90be617c89f285ef0bdc4f942f385e627ca369c6d313dd1ff63fe89f28d9b1b344f747ff8ffe27ca43ac38313b1200e40189f286270c4c4fa4309861227d2438c99313f121b64cb89f890d700244ee4869931e27e23a9c75313e1219e4cc89f8901326544fc459b932227e2119c23313e108d611a89f089b30dc42cd44bb8e9e27c21f6c74b13e1073e0048522819313640648bbd02162ecc5da8bbf0c9e2e7c5d18b8d07da2dcc0708b748193202425d8b9f039e202406483ed171e2ddc25680a907aa119420887cb08c62c2450c8b0a839f2e245c681cf07d903265b980c916e921960cc885f84ae08e242ec9f10e9a2a9c3a8485b93e21d8401b4857916217a444d485585a60b641aa484d93f2270c38e86fc9097037406b8354907b158c2f5483384c60154089483198621c246194825895612cc4b685d686cf0d042a58366903f10841aa481b80121444291455386de15d42a944318e0210c240cc53104ee1c141b5430d93ea0c24186829900ce0da2406c96d12791f2e3e58b1c897712ec5d345c98b9239da405c5c91ce9202625d8ba887ab0f545a440a981522d62400c96312891fee053826303b91fe640089f28fe3038c0d187f08393071452081c88fef394c4b78e548feb052c05d81c68fe7352c18f8d4c8fe30dc41a587988e6b31fc39a8c808fdf366c4388d9c8fdb096c20786398c7204523f5c8b711351fa602083688fcf00141b447e5997a096c65d47e3991a323c63f8c8118e6295463547e19a96209c6a647df90fa281217ac2f513e51f763c0874a8997132c4be89f48fb727cc17c87d9942e0bd23ebc28d06b91f5614689f68fa727dc2a587d193ee0d041eb83648f9f269c4d08a048f9b26b44d889f7051a10f23c2c9f50582101437646b992e624f2300c28d09d610f2236c28908da1102269c1eb03c9130e2ae87fe894f1aa4357835684b71e1412d89f088271a3c379430f861e27d21fac6bd0d7e0d5a1e0c36f0aa50ede35c86b306ad) (q (ReplayFast.packedGroup 6 0x1fdc47c49599be225624a7cdf1129d146e53c851a8a3f29e46e1851e958b37c46fc48c79be237ea2f0c5e10bca0d5a149c8c710e90a46148829313ed2b0e0ad88808a9b27c412b854c8be317c4428889895831d7c559416f82de05cc1aa4abf93ee0a341eb834106b91f763ee89f0957b27c411a8a3b0b052aee0bd817d06a92ae601d8c8c953327bc3bd855f0e0a2a6255ac36b12ea1ed44884ab38f021adc3aa4ab18f722852554c84110860d5a553c9a910e12a6654c86ce866b352c19a8d4c8ba722c42e94aa393e600f44c94aa193ea15dc4bd881287570e8c1d58a02859b27cc18e803f05ed0b1e16382cd06a92a5e4fb808f09d60d6a4f2c9f90e3a2714434418393ea25cc0c189e4951f2ed43278bb2876327dc6b9839f07611d2e27b815d03bd19ae4f8871d13e219ac3bf8aa30e952a364f8817504aa08d2545c9f104ae03141194a899162179c44d4a8586320c6c5014a8391a6229253ec9f503de07b4376852705360c4a1acc29106b2024434c4a7b915a226a53bc7f31a7e347c6944a739aaa355c3f98d1f0fa927ee1c088fd0c0a29da181c95713f50bfe17f83031225283620788db0611002e2928c0f14e6002a292cbd7029a2f62054c9ef015215942924a0b941628344fb4a799b8e09446e24a779d221332539c3e50191298e26084a2809b0134014887894bf270c4cd47a38f4629663d9888285670acc4894a5787b20f422a7c3570d1a153a529c64b0c9a2812527c9f70522174e2d58698809700a402588788b7b16f42e94a458ed2158c2cf48c992ae16c2462c9f102ea1c0612e823087d70a141f542b58ff20ad43ff43eb854209f2128c25111920fac4f94251918a27da10cc2510432184a37ac7010d0a1bd2159c2b31215281e503880694870c941b449ff93e209544ff4a3f8e020daa51ec7030ded28e67198e350b9a384c70d44e58f4a220a1eac4b109ca14721d8cd7b1b1e3692085c3b102160f5251acd55146734a469f43af9b360ebc6ce49eb93d61112516c685122609ec37d4a2b9c0e386a513c0a70225075e209868f03ad1c2e618870b1865289662b8c5e9433129c33845879b36161c6ce4a1792ae24fa50ac7a71105093e127826113d5284e16b82d106a928460d281a706a9283e0d081a306a92836672829319cd282e672829119cd27ae23589ea8ce319c43374a098d1e25b420981d783ae1bea503ca8310091ce612e811283b7364c6d44183830605dc0ed8738940327c412e89ff82ea08b2109c6cd04261b4a4fec94d12aa28124fdc4a7127d27b64b6841293d711a450149e984be280a4f3cc5f18e527964fa856f12e614a22b0c9570ff22ac440144d98b461362136c5610ff209b436749e3896e128a4f0c5ab0ed218524efc76113a52776348890a905b13dc0ae87fa9057037c12b811281a320b44158a04819b0334068835493b71d744d1875493b3078452181e2937b0d5c4de83c093af252c4a349d58eba274e34f875493a327dc145839906c9273e39289a3132e17023a8c17b02fa10ca322c3ed15461d422dcc5b90c8e19124e5c55b0781271e0f6815111e526f635a86b106ad26e62ce89750abe22424dbc401018e0f424d8c255047126be4098817055e1ce24d1c6ab0d4e0d5a4cec5310e0e1c0c2fd49978aba0f024cac41d08360d52470c34f019a23824c9c2f314ba0bda471c84b11c5261e2d486470c3126162fb88b10b52191c3b0861893071d744c0c6ad0ea9065627c8868832306440ca854a92ff08fc0698199047125f61aa86e1028525d648e891f06d525c60ba89ef071a19a247bc25b04aa1d4247ac9f7051a10f422280b70fa523ce0f28a2f03cd13b6276859a91e31ab44a8894891730b2c06888b8903f107c40f48ef8eea1d643a74281850209f2476c28504f923a6047835c91cf037c471c40107a1238605280830cbd237e4fc89a90b3522e601e817910f11ec63d888b307d627da3d8c8b913e50a4614887b113e522d66d48dab073e363c6b88d7a8ed727c435a85ff07d9151e18f89f2870722d41c1876b0a8d22be7018e1c9143380c70b45079bea372c28348979b4236d2449cd771b211f966bb8d8a8fbf35446b347d59a4a34ea3e4cd251a811f1e3e487c68f8b321464d47c3990a328219fc33f18dd1f0662d8c6e8f27316c63a4665982a30aa065c0cb1849198e60a8c248c7b16dc71688f71c2916de28c88f71c3114662db851911ea37da2dbc7c51c09146628c850711e6373228cc50311e236da281c4d711de368a26bc4d711ce363226bc4d711c635e226bc46311c235a2231c42511be354a212c4250fca34f2212c42508c6135c28c8cec884b1094693446389f6118c4578cb289f70e9c4508c9c874f0dc444b8c8686e30cfc4498c70867f0cfc3ef8c5c867f0cfc3ea8c4c867f0cfc2818c38867f032c27d8c26819713541d38c16806b003c006836f00ae0b1401a40078ece001c31e4085881e23a203fc371019602140d3807e866b0cfc414882f066a1e4a2c8c3710b6e164231bc9d711d9145e4eb866484d72754331406584d60192023c26b008d0ec61d8851687ab0ec45d183d50f862eea26ac3b109aa1f045d245c98c6e172247fc63711fd23ee47d88fe92df388c71c49679c4a38da4adce231c6d25666fe8e10929f37f470749439b82147a49dcd971b5d24e66cc8dac926f) (ReplayFast.packedGroup 6 0x27c411f80d3045d2ebe3c48412975b2e945b3461b8b52191c30d49079076241a0cbc9f101be23120c9c193032e152a5d5c84711ae22622ecc4a70bb12cae2078b2a94ab25b42d84a3793e208bc51b8234920f26a453e4905920e241463f8c8118ee29546354ba9868e0d0444c4ba7915a20ec4524ba58c2e09c430a4a7d93f2166c557886682b305240ac494f8866100407987e8918f234c53e451f8a3e231a27ec51f129d119623284fc92b3032462048c7918e25625d1c8c71c1914163088da11b7513fe27f8a0b0a0a34ca5d0c4ff1a5d2b1627f8d2c8c231844562451b9b7e146a5b5c0e316d51b562b286d48ee31dc44f744cb8b0a132a5cec96d11912e6e42a8355103e2ca2560c5db15812bb628a823f01a605d44d8460b8f72182c54f891487d70b441a483ea91d327dc27588e8812b02545764aa7954e27e25ccc4ab096627bc356893e91df23bc4f8499193f226a44c8465f868a0294043865e972f106c15188ec8987130c4f9454f82d6153a211c2c908462b62589c571162515764148733105e2b2a2a9c55d0aa52bfe2408afe8f1f107c1a182850f1d0f9e0d380e3069e1a5a1eac3e707a92e5620d834d05461cfa322c64513e11c5638a86730d4e19ba4c9c99313e5117e048845e8ccb24043324b939162177444f4b91813604625c7c6910d1e095c0f34b8d9382219a08dc11b146e045259fc25d167d2e2e25884af140520264d68808970f1c5c2cd4b85896e13145b74b838ab2185a5c0c05906112dfe2f48b7d8efa1c744ef4b7b9b7a146a5bcc96d04ed2dde0b98b7180b221e25b7c2410476280a5b6c9f312ae158c3ff4b6b81ca0d525b4c5630aca0bc25b3c2b506d52d9612a815703cd2d8e159836a96c32a1417c4b5f8e0a1be25aec2570a5528263db8a0906d515562aa83c08e23095c06f84050231153e0b381630e22153a5adc0d501b60d5250dc1191436046a4a1c943129d0cb6194832d14050716458889e823b046450e811c80db01a403681c496b325ac4784b579b4a2d565628db90c212ab64f8801f002e12ec3a6825b155a026c34a43398ec20ce25a9c01f002e19dc04d89d896a301d403d81c4969f01c403b81c4969b007c00b82570d292d2e30c8a7f0c3528fe3828a3e96931dfc3aa4b478f6222c445b89f706b60a344f9427b84f60daa5a2cbb5176604ba5a1c8db11312cf60388b3c936726cc43a433989762ab43a6432d9a960cb46a643299a9a352c194833914db27d43f089f2867b352c5368d4c865b0cf419689f4912f225c2834b4193e212ec3a6825b155a078a59fc05b02292cf603b81c29677236c59cc8b111492a464f883ed15221d4a59bc25702312cd64f785630ee21b3257cc10d06d101ce0e08073038d2a4e134889c8bdb17b457c458d88722a4c2c64b3391462a4c44c45d3935a174a424c5d313ed19de0f68676908b21144248356819f05f400682cf007a033a598c9f309560a241678b2f807a0bc2596c4eb05161ea2595c9f5058610ba53dc83b14f529864fa830f14c217d2594c29f068623b2593c76916312c9612b81f109e2029c0f14b2381b621e2590c83b14f5033e1aa80cf10f12c7e2ba86a18d422c762ac83c09637103c46d80408aa71a842a94b19916e158c30b4b1790762c56458889a85ef1ec445b82f696271a842ec46d189ee1b4252dc0d516210926124823f0b1316244f8463f9c4e38a439d863e85e727cc17a8a5b05e51a6e4f984ab0d351f5e3d888b7116227cc3eb89f69623028c43e4aff88fe0da44978afe961f1ec444f4b0d918e382a143c28706d117fe52d83608bfb17fc2fe83569463044c51881148fb327cc25582c30a4e1f6436d4b0b85320da2511c9f706ca288c1af4b0985160da2583c05b0c0d29f62078a7c960b0aa41538a9d922a2a744874b0380a21882265c5f50622132c154890a9603000c1d483688d3727cc161869a95ff000c1b54afd93e60a3436d4a2983ca28a40f04afb8bd22be645b889a95ef0fa456f4af592da2322579c95712912bbe12d877d15dd2bc64bd845a95df029c0ee4aed80fa050a2bfc5630afd045e053811480d7045c035811295d717fc01c4ae595ca0104079836895d334d44fa8d551aae1f8469087d495cf270c4344ae58242027408c44a5894a278a52bc34101a60ff452b4ae388122b8605383888dc7191c3714adf93e60a3425582f08f2b27e44e1879495bb22dc44e40b5838202d40e24adb93e60a1c17c4ad986860a8c1404ad793de19fc4a886cc95ab1e044ea4ad3895618024c7c9f91386263a4cbc5f30d5615cc4cb4ad184b61df40f242f793e60bbc53382f6959f27dc567835a952f27dc0478a9709d62b3e537835c959b236c2fb88988b1317dc2c44acb86ee0daa527c9f7135a293a564c9f10bd221722dbca791be202a450585250b6d250e53c89428a0f37c453c85068a3314946f88a790152282c28c8e1c8c2329e430849018a4a24023e3ca0b0f8d13f650584fc89ff282c27f4919941624621f2c52507c9032629280c8884b149450580a908490cfe29280a9067d0dc629280a906e1135e0548a0b0a4a135a231c0a90a4a282c2318d66819702a429280ca89f7149405484fa874f02a429283a71935135629280a909a9042e29280a90215240e005890291f71fdc47d45c98fee172247fc7f711fd1f2e3fb87ca91f3)))) (q (q (ReplayFast.packedGroup 6 0xebc58085868b4b16942de410d821a0e2a55cc881039a071a543c4f90bbd07f663f81fd190129e646b88a48aab0fd42aa8356941727cc5658c7092b3100451349279122316c024c20119221862014c0290091212631586e30c5a2de21d2cd9b074a367240ec927125a2812294c9f50a522a1c40e47ab8f56212249ac92f06d523f61cf8d708fef2ecc5a28c3906d10a961548911153e0a9231ece131c362fd2308c8fd0c0914962628a848a0f13bc4d4843c80bf017402f450397962ae45b9861081532f2c5b98ab912b2141c50580a90a4a140c6da45b795722dcc5e589590b6d14865e58ab916e625643fb85251be229e450580a90c7a148228ccbcb15722dcc4ac85188fbf2f2c3ef4903979624d230fcbcb0c3d0cfe5b98ab9067d0dc65b98ab906e1135e5e58ab916e6256426b40cb96e6032a27dcb73157213ea1d3cb7315720e9a0f9cab903e519f655c890280172ae40058c5318d10e0633e83808c0b19f43024ca9979635aa628cab918a1313e55c8c4e994f2f2c6b64ca189de166a64fc9910879327617c8415021e19da64dc9f3097e1b0c56584148d1b1a344854c998f7a2452024c04910f12d865658b609927026c08a4c9184a20bc2647c25302562e420a7c14f1101323645885e91505118e2f48754884b2ae45e58b73084a1f7c622846293f719f447f89fa91bf27e441d88de8f87236c44e44658f861192645c6910de531de0a48bf8988f044405d836895f301e40338af8880f101c0e7480993f220ec4044c459a6a0cf469b47e398f21f8a583c53b0d4a27d426082d5054e0ff418945d7960e27d20c9c9570bad06460c881930351080630c8a810c3907f610081fd06d12ae6622819f188d29066358c77157111062228a410881321e34888f2990b04cc3304c838266045263ec677039131ee141884a8dbf1b6436f82b28aa7154c2e04c75961a387a638cc5b05e12cbe1f48b2e98df152c1af4c6d94a61d9c58c4c6793e2095c5ad823298bb1f143e3469b93e60da401f869a98b715944f7407f814a0d1403f4c5985862a1450184b70625315605980bb11e5312e14682f8945f179c58f43938fca225a15dc391145e0e4a157c2af05762a724e5c2c3139627ca16ec2b105ba2a725d8c3e91761220e2f48c4a908b0d5c4228882989b27d426482c306112f8e06d881e828705240a14b7593ea132416a830883cf19dc0f3410b82162dce5b98b7501c10ae615682b915392a3e0538be290d72b146a144d58f0625e4435438986aa02941c441f98a4e07e4542410b89aa042c5478b9e98971d8425d4c4996d60ff46034c4382ea2602620c25b0e8608c255bc911156e244a61fc291051a174a61cc06100ce0bd261bc04500660bd25d8c9f7051a2a5a236c28908da29042224acb87a62ec243fc3a910fe2b2a584c369051615e2570c4f715c10af6584854b057a0da2571c2a709ee2b8a15ec6c305791cce6a587331a9930d60538c24986717b406f4c3188ca322464f455d9a9615746a64c2f81c21ec41dd889a985b0d0c1aa4c2b92e6251c4f74c2781560772612c38914de0e2a60acc1510d1308e1d88b54983f13941b54c1d8f72305a48bc68f122d306e4f8825703322af260cc0670235174e2e989f680eb0d7403a83648c2325643088525141602a42818dba88cb256423247c792b21f1a256c959095924264ac8908882f256420b442592b21092231c95908c5305e4e18bb88d3327dc04889ad0d31305655588669677177459d4c138bba22dc45246d1834a1b42565cacb06d10a5e14b827c981b1ec42d64c0b903e12ac2514c0981ba015443c483f814e2cda1a3c347107e27da233c15d08cd301e1eb834107a1301601c83731735300e46085630c2930061a083471135159e4fc883b0acd1ce602d873897ff27e4423886897fb052c2378442944b32343f1873514492fee02d838497f313ac0e04b5f8f620f741f4889b0da720ec4fb456f8ae2179213dc56f16bd084e109827b0da52fde45688a297eb38bc718858b1bfe22825e4ce271c5224c45e44bf39a9635340848a4297e315bc38286f68e071c0c383853895ab1c5c56a4bef84ae078c05881dc97db07b40e34beb838e070c3b88be98122185205bc0b708892f9e12d86fb056628fa5f2c571175d2f8e12b81dc97c301dc0f14bdf81362d325eec1f103d6280a5edc09b02392f66456888e943b07b40aa8a2892cb27d41898a1d061d252e4a5896512911c6638c871b06ad2f5e3ab87730ea92f564fa84cf00b60c225e9c68d0cdd2f463898a5e979f25b42428944979b27e45db886894ff13bc436461b8c3629fc4c34907814e10041c44657920e27e2328c6510cae188a4acccad0ee232aa064c9590192292c61440c9819230fa525cc311866292c6104bcb9ac635841a3883f13ed2f267138aff1c5117962f289ca8be708f41b545ef8bde17cc1ab4bc793ea016c202830896a30da433b808d154b2d3c5a8806d017d251e4a38aa512792f1628a817504712f0e20080408c4f27cc1eb828d0829164e4f886270b252c561d68b149393272443547a78f4e0eb444149b181c200e444c4981833226c23bfc77f0bb626025e0c5db0ea92efe6d28da70fde361c3f24bbd92e616c2538cbb7081e29c45994bbb92da16825dcc68f12da242a5dbc347107627da2ecc1650bb12ec61ed8a02845f) (q (ReplayFast.packedGroup 6 0x14a629489f4960720ec59d4a0b92d6282a576cb2f13e515be35a856e8bb305842ec4a1591b62caa4f1c01f00362cb24e6c19915d9030e06189e28dab12cc5e743eb829a1b52055c41b07d50256055809491fb210450a47c786862e5a1d8c8fd076101ee03d8c46867f0cfc3e3481d82462c0a3e2c9cd0f89155640e8e2883a317840e885549367028408946cb810e1b2a04bc09717cd230e46189b2874f0e9c3e340bf811a02fa649ccad1c4d04be0978c9288cb32242324ca9986e30e43104331866219da516c0df10c90eee1e683ba90df178c2f383568fb3234c59947c5945a1f623c9c86f10c507ce0f98792867f0cfc01d87c494f32694433467b91ae19ea4a9c8b10bba29e23b6c9cd0f762ee209fcd57195104ee09f813b14050a4e4a9876d05252c565da81331765229e0b38b149147229c46688a299b3097411c4b87826a2e1a666cccd0f8d1e467138e290c46120423f87908a531ed42944cd784c6044a66ac2e5067618b40424cd388fe1112668cba31c3d333e62d8614999b32343e24ccb84ae1162664cd2113e627d469b87f30c812bfe3dc8aa08413082430a4ae992622bfa19ecca9067a2ba2663cd3f197933160968a029947328c2564cc3811a0d9a61dcc3b189d0e26219838888ab0c5c56d444988aa11242204cc18b7a225a65fc09f03d132f66aa8ca89977098c22c4cb98112149a65bc0e1164132d64fc89c30b761bf2198c33117b932ce33181f2962b178c58a4cb19af6363a2a6c9f1018a15320efca4d03bd32be0cd81570ff532b65778e28993f1c745484c9b90962c42630c1f318c1324604f89d8991b07cc3e04c8b8cce224243fc0b303c1202e6cd8d9d075e21fa343c687126218d2302c80b0c091fc605287f0910b34ac69f487f910a21fa620cc8b03c1307e6aa8ca91af50c966a583251a9929ce5398ca8983b27d414c831706212f9e040887c97a302041b44bbf814e2fba5c3c13714052df605388328133020404c887c96c727e43338a53133e219a5b0c29f04f92d364f982c116c10eee1dd82f0946b28d465444fb89f61f1a59bca2d16c52bce06b80a302252bbe23f848106d11c064f880df0e012abe12d877d15de293405381de91fb35f46c78bbf11fa3692518c5ef06ae15cc1e04a0b8d5a2bca504c9ad17a1278e01e8034930f029c5184881818a08fc4324829915a22923efc7f31a3d0f7e1ef851c8c831f543ef42b18e061bea156c2b1055a1902294c8290a511f664e68a0917711c464f983dd05e118264fc89ad170d14de29b8b00897f094c0894183830612fc2f489f0897f06640c185e9091e124c0c180e104ae08b20c1c8b1030512d64f886ad0e2e1d32054c0a909ae361c3f788968923271c394448581360da21d5c9bb10cd060e0c183ab13de1d840cc89f0875727bc0c187610ee2124c2478a368747052444041d784ae037c11641838306067c0cc885c8317027409683a3017d060e4f789f91922060c247885d01be20ec24684850926062c5be82570461062e42e80df014e095c432819503c632840d68c9e831302740ca8b4c830727e4248848f19221c4406f84850926060c4c385a901be10040538257166e25fc32a89268307123c249871113f2182464889ef163e060c557871d031628dc11783aa830727e43048c91091e1c4406f883b03ae124c62089ef163e1a8c4b682570462170457981890f7210c40c18c1e8757090411d84bf096a27e4248883b13de1a8c246848512da2bcc2d88951088211ac4338a0b1936141c448809d025e0eac0d681b5017d1c464f7860913f22c7c351896d13e2216c3a78aa90ee616c44a68955160226ec4cf88668c1318240cf819910b918264fa89f90c1227e441d89f513f2075c58b4609962e27e442e89ef090a1244249848f01be18244c3871116fa095c118460981be27e4249848f091a12442428a63099227bc351896d0c122df44e1868f17ce08c2304c9f90922123c06f883b0926121426489ef12da1c4412b86090f0208c20ebc493091e124424289f913de1f6406f81d7130e1c4438e82570461075e2648493091e1234248848514c627bc4b686a30fb2037c620843113f218243888aaf0d1e075c5b14987930e08fc432471181be2c94053825710ca1c444bf8b85026e04945b488908c131a8c634860904ae08c23ecc9f90926123c2468491090a298c26289e313de1a8c4b689f10e9e2df4478825b0ee61e0c46485b10882029c6408c55191a2d0434884f90566244c4338931125a13bc28389fd029a1dec1b583750b52194c3ec89268dbf1b7c51f4a018b9e1be20c5cc1d0b7506262468485092212e4263818b0312280464684409957170455947b38abe192444846098f022c4c30484e58f661392648c83b113532060f881eb190227ca3bfc71d0efd323647981f1191928064f7848f12da28044784c8d93e623cc0f58c8195963272344c559174919be38f86890cdd31fe4f7856312ae09e2634c43106d615ac40c48158f6a20a440a4a0193e2037c5004c538dc6224255bc68512622ada5fac9ef0e0a157c367420984121862086c0f102192f2e0798694946b34dc4fa89f31a421fcc51a4b79916218524fdc7cb13f5283e0728a0e951b27c40cc8a8c87530ebc1b48d9b07523672539cd3713ea34ac69f8a7296e720d46464b0184d222922decd9b1b3a) (ReplayFast.packedGroup 6 0x12ac3568cf111de338425d89c70f0e079427c89bb08060c9c448864d104e1f720f2c0bd197206843b0862913e612ac42684c919e227e435684bb09e6067c67088ef1076177c22081e5109a27cc3c389f90d5a33841fe876114f2219c4cf8507029a0c7c0fe8ce90cee23cc34888b1114a233c4fe8a0505fe0fba429c6911221209e4fe896b12911f764e381fd19d50c9e4f9856516d20bd41ed8527064e324218fc9f9133e27cc4b58949129a27f45b188bd11a2185c493856510a60c7c17a462993f213cc0d08cb90ec2158c46088910f9a13cc05e8cb90342050c3b08c030ac6224431486448f9b26243b086ad12ae1f344a489630ccd19164fc86ad12ae29e44338949133e258c4b48a528c530b4404889f90e4a1c8c3b088411552268c1b7835507ce12ec31489ce89e71d8426484f313f2132465c81a10ec21bf460185631182255c448826d0cce20ec2cd88590d5a33cc25586cf06561ff2279c9f309561ab467941e593e612ac279815d08d2113c64081e483431f7420f8421104e1f744fc88c307fa238440f836f00b219144c685c1132e06845ba4645997227343c08644904f209c4f948c38fba10844fc86fd11c2207c1b788c28fbb02f40a187dd13e60b4441347dd939a050c65c89f9017a1ab416883fd11c20d541b7805914162dd415488fd0b821f720d0c2a903413396341812e89531e044ef43df8952142412383de99bb052c1fb843a997303842fb805b1975230e2e080010e462aa44cb88fd05520ff447088c316e9290e1978a42816f02dc21e43f7817202cc0c74047808e0fda63dc5f501e20c2254fc761153d314e2f4897093d327cc3ed81f90af607240a58cb892bf258c4a448c380b20d5245fc6e316950b461a682d083fb0c5c0fe47638c3e24da1bdc8d311490cc64af88c283f30c5c18e81f8864f0c6c19843258cee0c9c5ee426d8ec622fa0fdc24d13d107e60fd81f883fb0a64189413f84da27ca084ccbd027e0c9408481fd18b90c7e18f837a95e702442da40e9856a17ca066c5db0ec209e43b08c52817b27e405e82d5058627cc41d8afa817b27e405e883b10ad02f606680bd01d22a9602d8421109632ea4bec9f90e2e159a066c9f9019a20ec42b407384aa06644e384c919d225f4394836906360c6427a84f116de01ca066c84d017a03a44fc829109921084214842b019a20ec0ec8aa505120efc0ba82550a2a06645b58239138e08ec1208b3b12fa33a439484f509e22a12552c5db0ec227cc58c89f30ac622c44fc883b18261ffc46e896112ba2d8a4bec4c919d2298433b836900b2070c040881e880f19dc0e140ed87fa016c05382631096047a066c0bd085610a421083fd01d227e426489cd11c2033440f817900b201340768677107607642bd819f0bee1e0432241ff89ea101a05ec9f9017a20ec42b41d993f21c5c0a2c9ad0b3504be33b8aa506d102f61fe81d912fa016c65d826315e6029c08a876101c202f40a18c7a81bb04bc66e40bd81ba132402d80ed04c60a444f988c10ac6185c0ff812f026602f41b481451095076626481d914ba33c41df446789ee119a0ecc29119c907560ea81d9038d050e0cd814288cf0a9c23348b986aa1b840a1482791c222e41aa474d8ec21d320ffc9f3104e07fa5e0c761178133d62bd81c30122300a678c17519e133ce2ed875312e233c628a84a28e9b17843a64ce184b609546704cef83da07bc34d48bf917e33ba2e8c40f080a17424cbc99715621702677c9a510e933964f988c119c513ce2798265080533863b085db0e9d2f6e4a68948940f16ac2bf417982f233920ffca0713e507ee0ff81fb06d107a60a881e892fb016c1318cec828b05144be49b9937216742d48b4a954b022455240f582960da2076c0ed01ea0c52090c12117b51a0e0f68ce08ce31a0c3384ced8812261a675c72919d3014c673c31d14c126ce0bc817106aa212c4d94ce582e20d52671c9f30ac6255c3ff4ce1829615ea45cc05911712e461fe83d0904f016c2028bc7104e0c5254ac12117211d4e3a68a950ea532263af8a9f8bd21d32256cc89095924561fa893c83ef245454f891082db07dc0b64cdf80e60da266ec13306d1336e6ac89028e6b317439a83368fc31f846904cd9907627e2663c2a912210b461688b60995b27d469b87f3198d329e04b835487bf139c1ef44db89b61332231c75f08c5019603283f68bcb15d42f2490785521ef4483451b9b4a146a652c3b10a3532665d08d4298b30e5c5ee47938b521e4a031cbb500c62eca09fcd3713ea34ac09f8d3f1a3e1fcc65e4c518d1e0aca280c9c1193110462088500989f27c438b875f15913126342890c988f2d6c66c4c3d80ba1be2094c12914052f9e6ac8b2e979f028443e44d38496134a50dcd1f027d21fe50d867710fe0da250dc11105320e2a484cd951b51229e0538a1a8fab212c419413f8f9232f409f87e11a6e1f5219bcc5706e200ec62e433197ba0cdc19841f983f207dc54247a7803e1dfe04d8694834305ac3d341618ec21dfa0acc161114d033e20e81a102b1003e008800f019d13fe48484fe882f105c27f49199212246226dc38109b510461c084109207329c4814b97994e3602597cca71afd03260648c50895b32942564b2d987a313a595cc5913e90a961608c4885470a8c15249cb8bce272a53cca7913f1))) (q (ReplayFast.packedGroup 6 0x13044b24597829a165a67ac4ef09d627dc41d859a99e715ac3828530989324c46244ceb8d5a24fa5a4c71d169114764238aaa82731a8c4b68944825304e40944243848614724c3c257130d31be05a8c6e99d3029c6124cd781462f0a667c04f0709206e1658cf081e7103440d406f89f2270c079806f151532e605381e6996727d420482a717a915a625984ab127d155e2ab8569078114064b58500994301cc4f74b0f87ae2c3a64fc96b1279077e0ef81dc955727045c68aab10d102fe04f80be8a9b066434142d193e20b44524854c992325ac4fa4c898ca215525d3c9ef13461b322f9c891174a17ca4bbc4f707110446081811108750f8e4bb83e291cb236c5d3480793e60b2c31343e391ca0f8a401c9f31006201a3dec2a90f7a0aea640c9f30596184a63ccc5b0c3931c60ca803913f10ffe1ff81ce8cf713bc33d4c4b80960d52397c01f002e06643974877821621da540c4eb15012a761538a9c817b2ff452e80bc937b25b426089468ae30d5c2b889bc97af27cc1618c70946301742bb8257022522ce2008c068acb032460783e487e727dc45983f287e327dc45983f0808727bc2b280428fbb1f744fa420594a20812066c0cd13dd037632780dc92a720d44a943f587ea28c2340c1670d012d8e5b189f0827f04fc4f74109821227d23a6c74d13e12b0638b8ac095631d845eb436186c227da079c9c101e5119e267846683fb07f44fa44a98bb612a254fca9f13e1266664489f08bcb1ad42f2496199d227d23c9c79313ed205640a89f48edf26644fc45338d6214ca136c96104d9050e210814286631dbc19847538ea627c2420c84115610a4e4d38292984f02342ff4b8d971a27e254ec4f70715136642884d8943b23744b483e293af12cc49f48c992c6275a378c6f105aa27d416589f312e623244f746f18de227cc1608c2b13e91bc6378895713dd1ede189804506111e7e0538bc28f0b27e44e1879e8eff1edc54e41e5943a07943bf87848bbf177c4fc4a1b943627ca55cc4ab0829177e2dd898e815b02b461342158bbe27e2102c205042a2ae2601c14b038d287e29389f50622287c18948758ede21d25ffc7710ec208ca461c405118527ee7178e6713f52f5e3b88a8c978f27bc3b08b690d9923a64fb828d11d128664fa82d514312e4e508885e95af27bc3b48ad696eb327c4f84a1989922f1a35fc4eb0d7d1a063408a18950302340e148039502200a5b1c257142208b21b0c08d073a0d8247bc9f5099e016c47b8bd495ef103c1fe889895cf176c57385590f5d2b9e566884f1461063e1aa816f00b2063a56dc9f30956312a50bc6ad142d151e4b58946830305dc0c086a50a8d2a96207840111392a2e5f7836890ef30844f78c0f106232ca439c87310ee2812535c7b1116e0be2532c9f90e26270c29f4a3792da2322299c7230a6515e61b482890af128964ab8bbc94470244047857e932f369c5aa498d80b22e6a0f4c1ed03d125c63d8889a8067018401981148fd727c42f487ea8d8314d457e46bf850a10f21ccc83b13ee0a2c1cc436590762e4a143c7b113ee152c2ff83650f7e0a1a083c9f3062e0a6408388db0d81041e083889d13ee1ec456d432186422f7235ecacd0d7a1afc01c495f86ae00e43d0494b9076215a2e9c9f71076174a493c35d05e2024466748fd80ea1b6a47bca65061523be1aa82c502de2dc22ffc9f70bfe0d7a1c7cc5f148231e4512411b8d221a3c0ee406f803a005c04e854b071d01a6034811b00f201c41af406980d201bc1af48e393ea234c3de881291a301742bb842e91870d54425805700d522e64fa82a707fa2f540518a1290fb27e441d859a8e73101406f8738874f31ac1d345558aaa389a413c0a119ad1f3640f88b8834316a40d0478793ea0c2c53583108cf727e401c859a8c8b021c43e41d3906227ba0e6c1d3039a044a314c9f90e3a2b9a309c9f307ae2b7a079c4f9014e03ca2efc71d10d10ed61af834706be0d6c5a383b5113515f61a38341111d14360a6857c8a0f27e442386ea89e70d04471446f916e211c33d440380b618821f7c9f913822ffa1cccbb70732288a193c6b712962f5c502431f95ee27ca17fc50d0a26280a0d5c1b7035628da168c9f1047e066454541e5802e006400d878483b32aec440407380e60b0c4f982d50bd22c844fc407393f201cc41d81d8834323042b1861280e727e4039883b10ad02f60a5846f087d01ce039805b017a06841688cbb0286212a0d0c41f154901ce35683fd13f20c7c0cf81e5109a068417f89f3017a32e43b08a75099233844e3807309f226fc4dd84030fba0c9c448864b0c9a209a039c3ef1676079424d849707de219c277884d19c20ff418f819f05fe27cc210841f099207f43ee84f109ea13cc5b580731302090411d81b5150a0f9c2838a6089e727e41f78867133e26943b08cb90e9e23bc3c388b1114a233c279450780b2207a279ca0513fa257a1f7c83b13f10c7e17f8cb90d5a27e437e83fd109a13e43b088f713e613243a981990fba20ec59d42ff85fe06843b08cb90ac622444fc88c10f9a20ec32242ff8d5a06844fc81e50dfa1d8465c85631122108420f8c031076166c4d2866712ba32844b880910ea606641f38b6b0afa033440f814d000a013433b8cf483cb068465c876113f202f4264884d07fa13cc0cf862913e6) (q (ReplayFast.packedGroup 6 0x5c00f8b508ecb152c6138368857721dc3e040eb853e03ac15d475b8eb61d9450248eb89f2242a20ac4f908290c5660c83148d671acc4a448458f762112135c26b1b35227e35689ee90e7211c5db8ae2906b246c4918c451a8520be02d84c90611198e08586628b7327d42bb878911b616e44d74825906a2ce23f6caff13e91d5e6148c3a882716842098c868e0b0b2413e46d589d61a0a366c6f1136d19863be89d28a7727cc1678aec8a670dac29d882f15b50d0e4d58342804327d400f80210a6518d64ec8c408c071b8c30146318496096450145ed92d625222e9c401107d172e55c89f288db11b433b413f93de27cc4ab813e81630b0c05845bf91760a122c0c7050b1d04fe4f988b70ac631fc09f8bac879b27d4188896d0799156e1fe83cb057515461fe81fc8a670ff410d45178e8e327a286cc57007613ea271c3e913ee1ec441d889e89870e7c4fb44638d5600e20e2c83b0389111e4b68916882b270c54743f59156227a1e6c2c312790ed6589840a86c3247c3428910829f1d5c0a7434389f221b219dcaab13f10c9e36a85f4854327d41508bd4859b25b4478406d80da2d3c59f42ab93f21c8c1f7429393f21c942834285913a2b1c44d4271916e2272136c1ed0aa109ae4398d9c847b052c5f64227807230ca111c5630ec209b4645421b93ea0b0450f420f92da064c4f9402f805e036c06a881f00d107563568bc083a30a4414682890ba6337a0e0c9f70a9617fa034c6b712da24f2017c0df01aa00bc4f98069044e088c07081c113ee0a3427589f903aa27bc0e889f50a8e299c29a8373074605243488601088e2484070897b163e26c42078cc7041d074616182c502920742107c4390c6a13e467441d58446089c034802f13e603540ea820f13ea14d4615420f8446089c56141d595860b120e8cceb12a212cc30041c1962e27e2017c069079a00ba060c8c10b0100be2f689f9005e27d4428884f01821c8c67f40c1838227e44278851068e00bc4fa806901c2030445b81d08183031456e8631119a27dc275822301c2083c4f7857f0ec22c644d18563144609c422f875517f231dc2d9828f029a2d6c28b888b018208f46428c6e83a300bc4fa85e5005e27d4070806913f203144b580d5113a233446c884f10a200e448a83730a6a150c4f7875f109e214458c89db0706158c2df828f1409071e0278c828383038459089f8805f1adc0e08069005e088c070820f018a03540e38afb03a227e4406871708c60cec149875f116e30142a1855b0c2e0b9419341d18a1a288c4f741c793ee2c844fc41c181c222dc44e413392ae33aa05ac03915f501a668089f709d6035406d8d0113ee086c4fa806916520d52058c4ab14c501a61558d0113ee02d406f89f913de0a14062821b044e088c070820f00d2226c05a80df0f62083c0708223044e340406289f9043627bc4fb8285055601a44f989f5159e02c418b8a6b15b612cc09c40b1816227e438b89f30c52166c43484f9151e01f40e086dc816302340a483a3038e02c41b481c1082901a61b989f30d5a27d44fb8bb7007215641e0840900ba01a409987b103a21d8435687171306075425985ca83a305241d181c70162149c100413386e6214401c8559108e213c3b089f70c2a185c5d2889d01220b940e88c77076a1c5c4c1828f19aa23ac13586610266051c2a542ab93de2e72142c0df05220a3414289f316b622dc2f6895706e6130c01c421b93de086c4f989f9173234044fb828d01aa036c0708b59087a053415589f713e60a345cc8b59029210f2155c355068623f46178b1f0a6600e2115c5590782185c02e80dd0fd9086e50589ee840327cc14682f915b6275a0f5c4b3095625120eacad715f9070641289f2816b02d44fc40ef874605240ea40b5816a27d40778a0b13dd03be68089f713e60a3405a89f5044e088c07783d71732189c1788c5b03d6070439183f509d600045b581470fa5070607081c083d7038439281c198062aca077c9f5159a27cc4fb828d181a2e645db86bd12d6252427583610db625444f740b58d6e2b041558d0113ee088c10789ef016a288c28640b593de1d84275822b0446086c070820f13e60a341ea80b513e60a342758223041e0fa407782cd0a9a264c18b8b50816b080404881c9038202d427181ef03d605342938ba7096612bc3668c5b13260f8450186d503fd08063b08b4b04a20802286c4eb0a1a0702601c76113dd0806275820118f2264c18b831d0cee300c5a844df8956132425143b393ee137c1d9835a974f0be412885b4809331e402445b585ea316c3ed8616855727bc155820f01c2088c68089f70966255c4a884a913e60a3435687170e4613ac3008441029616d40e481ef193a149c12883d705ea316c44d889d007218ac1e045b593e60244047808d0db6149c12882f518b616d233cc28d0fa10aae4f786ad12da2522074c9f3116e27bc2b1875d163215fc5d285a3055627cc45b89ef0ac61d745d389a30cf21b3c0744d038956060c251427f84fe0a5a680c0e113f2037c58b414f8eea10d20a3c147029d2b0e0a48ac299ff0d5c2f24c5382ea314c4f84c1785520a9c60b4cd38516334a334c9f10d5a19a267ec9f709de0a345674cfb858627d41658acc97632ec44fb4cf98f02096c22c4cf785062d8214dc01f004227d416185270536) (ReplayFast.packedGroup 6 0xd341d0878f0a2a0ff416a8c07054a0f5c14680e501c605ec0d28147181628dc2e58adb0a3a152c17e855a8743255c4f9434d92da16c2004c6850cce244c004892b14a50c561fe80a700ae20aa188c34107fa02940d383e70122167c30a817f112a01bc57342af85aa1324678422393de12ac51b89f284371e0434f8c68819b27dc2d489ef13e6158c2ed869f0862033436787ad0e0e1ff41118b07055d083e12d87810459072e0cc8677047e15ec34c81ca83bf102402880a7062906260be804c82ff102412b8b5b008105a64fa831907f20c4a0b3c16702d21c943a6417983de1b0c236415784b6095c3a741238246333a0a8c9f1157a283c118410388321102076c9f7075a1a72049c0a7105a29343a5402984c600a40cf8093069a0d3c4f8816f07922912061cc93025a18fa049c9ef01260d044fb82630052067c42689c7069a016c20486ad00e603e464f80c3068227dc131884d138e32bc0ab837f12da23cc0c981ef043627ca061c433109603b4604810308b2102462d80c3183a03742ed85991121040e50b89f281270d044fb82630052067c42689c7069e0d3402d840902f227bc3568c9f01f2024c4e386ad193e040c1bf8309062225b40bf80670326247c65c41038ff62d4c0bf830c812703b40498caf11e60dfc0f7821b041d03e6160873480531c041a7834d00b600a40b789f108b227bc35687610ea500a638089f906a2102449a80f910ee0f0c5e6859b0dd6270c27780a7195e077c21981510052040c38080f9078627e45e689c306a221dc1a089f7195e10cc60480a700b6102408f84590312030c4f789f30d5a01cc38741898bb6193c62d88910b3227ba081c9f11836066428989ef047606240f18b250e5221fc51b81ad0532040c4f9843b07160e845c54701868227dc1a680df109627c44268bcd09f232ba07cc34113ee0d3c02d84090e0221345e684f9014e1164657811f142610cc604864f116203e462d85eb13dd24d61a089f706a22642486c90d189224d2085c10b18762cb45258662948b27c406f825d045927a60b7823f1301153601f89928487022411f89f3048615344f485270512264c01f8ce49153255c09c436393860d8a436c1f3007630c21ecc3d904a229123e7c8cf115222923cbc7cf0bf621b2191c9f505320c8a08bc263022d15464fa82c10aa11b964fa8855196517862f087610f2d0c9615384090dc90c8619083248dcb27d442a86e506a910363318c8c84cf1034133445780b6115a52ec9f30ac622dc3fc443f8886297421f4ac38e3a0fb248bcc6b007631cc256467d8cfa245a20bc6651586241452084168457096c115406f938201ba597cd5b165d2ca66ad8b969207356c4814aff9ab22e5a41acba110692bc65d08d44958b2b1441a45658aca318a576c56518c9002e2b2800a819303246314ac381923192332c0c90015042e08586649203042c48049d398de27da491c84b13a516e62ee85b88ecb14543a88b908bdf1d944fb42e785be0b9a2aec6a70ab90036006892289bf0b0c26f45718bde15c2417c69f0ee61d643aa47c18d6e20ba1a3c847068d0d7616a835c8d9b029c5ae401d803a1f02340c3410d99030606089f289c726b467e419b83362b0a22ac45513e50afe15f8cf684c30f7427140f384c203ca28ec51d13f105ae0b586808d971c7c5e94109821228d225ac4b513e1035e06b86ca95cf30544fc484381b60b3c0be8028802b0d3c00a45a59086169243ac955117621d248bc905122d105e6518416922f245c20b49e58d461c3e4ab893e8bb312a434f88db0aba1c9457345738ae61762330c75d0e1e17a433047db85121f6a2d7c5af13c92b96277876e87e301cc4f7406580ca0fc2022c04506d10e9e62a8cc086e30dc41d34ad7916e17a414244b58eba12d2365c34b0d952b1e28a8a9090031014400410d93e60a2408682f48d171a2c578482f8efa2dd2173c52705ce02da413c82f13e91cd650b89f2874f1cd41d3480180b6209a3f3c94d100116de5a28b150fce1e6a28cc5190b6e38c2238c4710889073e26381ce957316844f74aab93de303c41880a88d9b0f643664a9d80b632ea081c29902060e2a54dc0a704ae2efc5724a8f84ae029c0f14089803e005c11f8677011206640e44121818a095c0904a6b818a2072533c02f01c21d3a50fc749113528664f885db0cd5275e2b18ba4867b32b419e8cbc817f07bc1ce80be864727d4191831293a710cc6534045808a019c31049b7814e102408e8079153926c65db89f8935f03842f4822c91d327dc1f488e89307067c12d872d0e511c864f886ad0671169639085a487eb232c1fa463b93ee021c31d4945858605d426f4015802a004c64d433993e217a419c455d8e461e045e043638b7621a21aec51514ad09ee5f88a9b04f504ee5da8bb3168a19542ae40838122020c30c412786ba0d8c093813a924728445e7492184a20f5c3e1446188c207723efcd3713ea20d449487df158910b6144836884cf099c0e7439193ea0ff4216419793e214540cb40f193ea286416a840500b603c43034347868e20ec1c8839d13ed0b4e4fa829f05a5247e60e89f285a70b4c1844757984220c43ab491b8ed21d8462b8c97122f0e3c65148578a2a336442b49158bd22de243bc4f910d117c646d85f08f3b22dc33a454f93861c4c2a7879c8f83))))) (q (q (q (ReplayFast.packedGroup 6 0x22628a84f504b213141ff407185aa1d443b2800913ee27e40cc803d0446003c0388751001e0a7c39f8a3713e501c655d80a507ce01c4101823b035e06d40dc83fd146e27cc56584f103c6195c60b8443027a0e52038c515033205ec633403d8446003c00489f713f2145416a802f107600f43b28b910946129451b8199098a27cc304807102a20f7c4bf8243011210cc12584e1028e2d34144869a80e327e428a82d5044600bc01e8765001e00244fb883b109a06641578a37094a128c4b687610bd202bc2e989f3098a0b543b2851510be2c94120823b0a4a2e1c0388992815f261410d84e5076901c662d8890807b00244fb82d50a2a00bc0078223007a174c09280ff015e1d841fe803d014e20ac02e8257005e2f0c2e9825113f200244fb82d51076088c0078751043e17a45bf8071043e082c3a8857f140e024463e83e7019901c64f982bf15760f9c0488071122a186462d865501ee0da41bb8bbf040a13dc073819481ff128c0cc8a2d109a2c945c240f793e60c5c14482f4819b09fc55d40af87ba28dc4f9403d807a0f7451b89f2807b088c00782af0f0209444fc800913ee0b5434f83fd03961d8401e8751042e087c21a855d0e4a02bc000829f0e7e0d5c2b789f2815f2aec05283e701ee13dc468896d0236168201ec0af0bb600244fb82510396088c00782af0f0227e416a8515005e20ec34f836f02fa06244b684a314c6086c56a840b03aa060c00287a5033e039c33b8ce3012207241758207007a21e2057c5db001227dc12881cb0446003c157878113f20b5428a883b12da128c53184a504362b540ea84c50306067c073829119c602441e983db05060f9c5ee8355039205245c284e1038500f602e8412801f107c2108b6b01fe0f9c00489f7015e2aec007803d022225b4128817f001227dc20f842116d602bc07f83e71576207c007803d05aa27e420c883b031225b408887810d3e33cc0d08199000a061463e86770ee2081c11f841300ba15dc43c8c5b03a2094462d859f13ee00f43c082ed12ae03320e8c9f307a60ba45308b8509e213840e1814d029617e439489c3166d05fe10d81cb07ba27cc0bf41cb8bb6186a0d0c60913ed044612b841f08422dac07f83e715761454118403d8a2a09540398230801f107c07f83e7157610845b5800913ee1454007825500e60664116400f946e1a8c4f9841f01fe0f9c55d851505aa10845b5881f015e27e400489f7107600f402e8879001e316c45886330bba185c31588a4807b06644fc800913ee107c2108b6b015e03fc1f38abb103e145416a88b112da2ebc4f981891076088c107811113e6207c598803d05e20a442158429039504462ee861b18d200140888b6905f2278418d831918fa19dc12084130c62029c278863482a327cc5518305001d04462158429149e101a07fc00913ee22c4210851505aa107c5b580ff172210cc1a78765012202bc4fc800913ee20ec20c8223033205443b8823f0b3e17742b18c5b16d22d2c4f988ef10f20d64326805d134a25b410786f50d46267408841518a2a107c2108b6b05aa03fc3b2819910bd04460a886e281ff0664048825101fe02bc20f842116d617745a5800913ee186c08889f9107610644b681d1015e024412880ff05aa107c2108b6b0bba2d2c326864b0c9200244fb861b0222095412d89f9107610643b88203035e167c4b68c5b034227dc43c805d0dea0dac15b8151134a1a8c4ce41a1903e02940d086a318d10746326864b04aa0964125825b04a227dc28a81d10d762aec63480a5056e05440d089a503e2199c4ce837d0c562b2c60989f283a3164c25480e7043506864fb82b70e6e05444d284f9138626fc312885303c105fe34f896d12ae2522088c0ff083e10845b580af04a227e400489f70a2a10642ee861b01ee126c11640f7812227dc41d80730952039c4b6821a81cf0adc4c48150815f107c2108b6b001227dc28a831504ae284440f83e7015e25f40dd8232815f095c28a841f08422dac18a8a1107fa0b5421983d10ba6207c1f380f717fe04941288091014e20ac02e817f153a27e400489f71076106411182190d76122c0ff81d104ae07fc1f380710122029c4fb89f907fa06d4120823b037206bc5c7823912f225cc08884f909e22dbc191836906ee11d40a882050caa068407389f311e62a1405784dc8223029c4fb83fd03c6270c073865b0caa054451f836b0a620ddc3968369154e044211cc3e7035e01c44fc84130df208e438484f909e2244c1598b6f15de28fc26e8655063606844f9423983c6270c39686fc83a308cc5bf857f0bd2245459289f30106316c1ed8135150a0bd42158429047a074210cca1104ae029c4fc8b63047225b434f8b7f035e104c0f18743032908161b58a3f0abe086432d858e82a30b7415c886282230a64088839481cf270c5a585e70dfa29f465a872d0e561cc44d2899f09ca14c42e78a3f10f61752004c0090f1e145421082a5146e27ca004c51505aa1e3c00487f1157613ac1ae83fd12da0a540178b6b029208140a8877101ce1a8c09f85b112a22b4a14acc0715ea27ca004c35d06821e3c4fc851507fa0b543b482fd083210845b582a507a227cc12885630622207c1b783150bba0f6458c85a313e6158c1c1856d12da00e41ab87a30dc61a14004895d124a1ffc14a891085fb) (q (ReplayFast.packedGroup 6 0xde62f486ad027d0db62f4871710a2213c01c89db0dde0cf63558b1c827732f409d833c86bb028c22b434f8956206a074c4ab096603a21a6c9f90e2e1adc4cc409384c6024a0e7c4f5039d0d0e2778abf12e2138a192cd8706490cd63618466864b22d40388d928647361c49d89371b260e7c6b8824a80e32bfc0388b2886432ed432d8bb2862b029c20087d486232ed45d98b150cb6202a11ec54b009e08f209dcb9f02750bae69a89f519320baa010c29900410c3e32385a700910c165098c4a85fb1f1c1aa413b827613ea178c01506a90bb66958d3f0679053e38b814e81ff005c00c80fe85d72f9c3f0824a822304445aa42dd93ee35cc1cf839285b300e444d42b984c6289a08ecc6b023902964f982c1063a0292157c6ef0ebe17a44fc87170dd21d52152c40f11b6289a14ac291051a200a10dc2cb043509663568bda83e332640f8424b9a5201da08ecc61023903e616a80f880ef2bc403b41f78f7207da012c02515bd090e2078401166508fe16583d711cd08f61b68379022508e64e1868d007108b632089310669088e29a84a2843f27d4153840911ed086e1608c911279086664b802f1929085e27c85c30e51083e00b87a68343211c0d0420b895612cc44f893e820303f408081c8840f1b0c081416382c605942f042059076266a022c06b0089080e635803b199907d632886230cb215520f8cbe714ee2cba08ecc73007630c2018c09b023900ae0be838d00562a7c4f7402d867a286a015c17d13de27e44f881f1071a16241b785c1109e00b40158027006207d410185e91162220c452825b081e289a101c9f9109e27dc3098adf0f6217a444d41f5946e27ba0f8c17d13e21d844f741e1881e10045fb41df97fa2c220e8c96b11c5072e4fa84c1064904765f0811c834f09745fd400f8a4e003c54241a58cc6323462e8d3513ea190409d8424834322dc541418983f608c20c2c9c30b8d05fe1eb84f282bf0d14616415192d2272204bc0d50346025a0a3c9f10b06292411940f389ea03ca09ec48503cd04466c383b081ff2fcc3998a6c81ef336c038890281df1dc463e40cd82161d5c60840a587ba1532044c2a709ee102461a408186aa26540a4860080ef2f9c5978071988a34fa02bc30f14d20c2a009c0a700810026040800913ee215a004c081044a0874017800901ce01c40408a49042208940048409014e0874017845900a2004c02b811d00ba17a403b89ee80e300f45cd40578842051c27580ef16a20a641f78c2480270024040821d005e116402e8a9d01ce1e3c1128a490e861d1c32f8355103e0e8c348896d0de500264fc800910a2213c00987230b8227bc2ac8570802717dc4f787611565002602b8081044a00bc052807113e627e402b800913de004c14682c30f1e13ac3e6896d0111029601e8b9a80e3015c004808113f208940178afb007a15bc6024057801217dc04089f9044a084401782d903120334275823d16a20a6414580f7014a28341b280571752274c51189ee80af02044fc805700120b6411280cd005e062410884eb047a2d4414c80f7014a28341b28a4910f2316c2fb89f3095627bc22a80710f623002052c0570102292401782d9019a13ac1128189042208f45a880f710f2316c00285f712da120c26480ff001227e445b80a5143e12a44f740ff88aa27bc3d88761174a086a07bc2d906de008c07b80090bee27e445b86930b8212a44f740f793e612ac07b405781020894066802f05b2062410884eb047a2d4414c80090bee27e41cc808f0392015c16c850b0a222bdc44c88db141a1e1c25b8320819b27e438b85f70ebe1e0435b8754810300bc04080cd034a29440d389f912fa27dc5cd8ac101cf015c22c407793f21c5c28380a7081219842b686a118e22a3c5f78c2500ee2c2a066c08101fe00bc04080cd01ce10840bd83a300fa27e44f78717005e198443281b1151e28dc1a18ad313e503fe4be89f681cf25f44fb803d173503364f7808113f21c5c01785e913aa33e402b40af93e60c5c3ed4081810227dc00489f90bd22c5a040c0090bd227e40cc802f007a0204161885513e60dcc45b86930f3a1adc1ab856f139601746654081815e27e404089ef0aba00e4589408180120334040800913f225b4275828d011227ba066c9f3116e287c25489ee815f1e3c0178199007a2aec27589f90812029c12b88650226010408e805713de2e6c40f8b7f028e0e8c03e8a37164a2cf44f983690956302c22a83e117090296427856f0b8212a44f740898d6e12ac2f48a370ec223c444c8b171292223c1da8bb1129a255412885cb17ae2b3c04887bf0c3a1ea4424866705722962040c78f005e066401e8abb09d600242f489f9099209543e6805916e227a44c0836f0312316c4f787710d5a32ac0b0813f00e6176442789c7113201c45388a0d06fe1f72038c1c1050e2bca01ec0a5068a1912004c00913dd003e04f84f103ea078a004c515007a00240cc81d68013037c00484b7011201c2004c2570a2a00f44fc82d5001e088c1fe8751001227dc0cc8233055e28dc4f982bf15760f9c052876507b60f4c458883b02fa05ec35d808900e2020411d81af036a06e40af80af09f22a1c21e843f051211dc23a8b0506d22cac59d81de815f25b44fb83fd03c6270c32b8c1710d210f421f83890e5a0a4423487930f89) (ReplayFast.packedGroup 6 0x27d44f88a2f12e6255c3598226821b27e44f7810d13ea1a8c64f410d93de10c4167838b0d3e2a7c1f7810c87170b3c4f88431071604360cc89f50a2a28bc25589f7051a13ac24b849d0d46289430080b7029a15243078c71007225544a68b3310d2103c46d88d9119a270c4dd8ca90b9e17ec5ef80a70ece0da41f5810c8653066419480ff16de2d421c5c515088627d2167c9f5059e151c4f7434b93ee0d2c31d42cf886235cc4fb89f513de303c16787610d3e0e2c4fb82cb11650e2e2f48b7f15921d5412d84431b0e0e7c01e80a708aa1b4429a838a859f35cc5c4890118ae0324066838f062a3084607866318be27bc41881f3007612b427f83ad0c3e10c44fb8dff13ea27c464b886d05d6112470982cf086227c44fb8266859f36c4167844313e90b3e6c3839f007a0cf40ed894316f631d44b7822d0406112c16782c915762d8a22acdb118422e243318c57019a317c41881f3120203241c7803b095a2dfc6358c8d08ca0bac0ed8b7b1bfe0c5427f83ad0c3e0cf44a189f50bb22e7c69a8e1318ea25bc116850d168a2c546498e33069a282c70d8d211c0e34a45ab8d3f027632c2226c09b0a5508b66d88e131bfe34d44fa82ed1af6363c5ab8e071472386c180841105ee1f2c31e8e2f144a225c7138e291a421f94240822c889700f44bd89f104ae08c40be817b1576057c40f88ed05520612224c9f1095627dc1468419020618040a4803d084614d455d844d09450e2e4fb8423051a12ac08189e3083213ac05e85231576020425188430892112c3d485ef0a960274538838a8887211c3ec443593e6282c4f7443193de28dc4f9442b92862dec21540cd9202033214ec29d06d110ae63a8b57085338cc20ece070817386c1a643b7876e20321a6c34d13f50e866c3839f074108164d6871313860812203c45d08c10a2e1458a9687ff1074267899514262e0215ec515128d0a7614e82bc87f3178c41243e58bce209219dc9f9108e0cea1d0c93707410e4e18783928017146400541518f1a23740a843e3981e042a1efc5dd15b90f663bc878d14090f463bb89fc878725444ab84b311f90e864a183a087330c3c1cc43938726136a1dac53511f90e860ed83a087632d5c47c8e0714710d0e7038342875b34d44fa89290fc22b121d0c95b16f60c3c63a839989b638cc1c9439592862dec4ad8c75061e38cc208839391f20bda1c4c4d71b4e140a1c1cda50a050e066d2850486fb2284718436d9746259a1b1cba31c410d36586896686872c34710433d9b2624ea195cd931b550c563328904861f399c47d43019cce23fa17bce670c210b8644c82e111350bbe207825b0c71002e290856507ca30a43318b2d18be1f8c651886b17ce364c6d48b7b161a387c6398c311a5234fc65e8d7b1b1e36945aa8e071c3638d43e586050016241448c8ac50c3e24dc4a1896f0b9213341c08e908457103c11542af908a0d5a13ac5af13f1099e1a0823e84cb0d8c4fc42618a9e27e2008c011062907d633c89f6839f09940e741f18bc613620ebc88313e107460eb89f082cf059c4f840b1883202c2010c02113e9066e27a8266807b067401e418d8f8227c20a7c41d0335048e0f882ea81fb07444fa40e98a722292068cc890ca607d2006c00d12fa27da006c06901d229d4006834d00fe207c037834d00d200244fa8a0b13dd01be4f9828d0a7500361a68069001227d44fc85e9001a01bc5db8341168501be4f789f9001a03a403482af069a002403789f313ea0f8c38b897d0bd229d43ae80fd10a2213c1b689a30e2a09d40a78671124227cc14689f511b603444f9828d13ea1bc4446896b024503462a189f5113a150445588bb01a21e5c17783010656316c36b40fd93e60a344fa88db0bd229d42768cfb161e01d44e88acf12d62b6c2e58369012220541bb80fc82472da456d85290c0503f6371804880df27d446d85e901fa1502006c9f901d201a41a68421005e00345db815f16fa090a006c9ef13f200342b6836c801b01a4091834d01d227bc4fc800d13e608fc2f48717001227d420f802f1136029c12a824316662df4508806e801b17a420f802f0afe22dc0488aa5180200345be881e824701a424b80e880df103c4438b1b00de21a2074c34d00d203a400489f516b227ba074c5e905ee01a41a689f9001227d407488db024606344f9828d12fa098454b42f792fa27da0c6c34d00d200244fa8a0b13dd048e1a68069001227d407489f9024627dc1a68069001227d4074857713de236c2a089f907c61d7c38b80fd13e60a344b588130f7206341a68069001227d407488db0aee27e42a089ef067a03f44f984ab12d6204c3da828d0e2e25f43af86f1100e0f5c47a830f0d5a19ec3388532831b16b456685f1115622ec1b689db1346150c3398775140a0344195830105ee316c36b412390762cea07ec3e30e2e0e0c59388211046192c3cb40e981d225f44fb40e9869a01a407483430d0227e44a58255005e048c38b80fd031a27ba1a1c34d00d2215c28a80e904aa00bc09189f90e2e27bc07e856d06d903f62cd889b09da22dc4f984ab051a0d0c3cc80b701f903a64f789f901d215b41b6418d93f215b41b640e9869a00bc12182b913de06344fc8717069a01a42cd897d0ebe0df40748afb13e60d0c0df86dc86fb0d3c1bc40fd811603f41b4810f05ed))) (q (ReplayFast.packedGroup 6 0x22c441d81191ae2226c07089af028e08ec1208e131bfe36c469a8b8912020324066838f194632646958d3f005a27d4221832516f631d4175867d075a187c6c3833d09fa25bc41d80a71162226c070824314620cac1d2822c865b01944fa405f823235c46108b89181e198c64b89ef1062315c1a98203019a317c4368329007a27d405389f104ae066401d8c6b1c26037c0e881470476090402f82cb164a10043a888e714620f4c195cd2b1a6a34fc0168d7b173e2e2448080c9019a0e3c6518c99106237fc33e83ad0c3e308451b849301fa34840798d87064a0c8c0d2832d0c7e363c65284fd0fca31d4719834d1c36381c1c483210655017e0be80df04ae1bc418889590ba61d4402f88e686db28bc225868f138625ec41d88a314be1a8c5998bb9133e269446c880f14010d4e4fa832913de00f4517844b13861bf2195cb9f06a50ca601e89f516060ca2188c25701be1e7a176cb9f1712076c1958d8f1af60c44176424f81be040c103824f19ad0d962558b45162a10b4103431186220dc21a9c38107122c544054329883200f441d89f113ea0194255832916662c5c070835313ea00f403284ab13de28bc20c820086a7066412b80a70d9a2c6c0bc432993ea0194255841913e2037c19489f5007a019425589ef145e106410043298332095c366879f02f1080641d89c3196a1e543d087b909de0a44238844680cb27bc51289f280bf0494032805e8317038451d8b168233046461589f4823327bc4fa81c906ca062c4f8803d13de06641b68515149233644588257113603842c189f50652066466c8515145e22c444d8427164a08ec0708257014e1444285828d095613ac24e8497144a1a8c599824315a6111405b8b1b02320e642a581290f7a0d4c10044278856177a1c5ce271792109c0f78a8086db27c44fa803d03160d940cc828d047e148c0538257107622c41c5817d02f62aec1b6881f02be1c1456982a90732051c070889a873327d44bd81ad03c62e3c475438b935e226a1b6c28d02fa05ec55d815f103e1c14154838a86cb27cc51b89ee8653145446d836483170ca44fa89ef039227c412b81990846148c55d84eb09561064146814f010211145ad884308d611a43618231028e05e4046851103162dba194c9f513e628944f742e189d612ac4f542cf9c660d3211fc3410a2a08fa0d2cc2103a6069201ec03d13ea07244f7426796b608c20e4c973027725442d8410d86c60db41cc403d93f227d4086803d0e4617a44fb81c9051a35cc5c4890118ae0324066838f062a317c38e891709fe0eb430f8c6b18e600ec2758dff1a6a30844f78c0f10621d8434f821b145e198c64685c100721194175813b13ea27bc5178039095617a44fb828d09d61064569814904ce27bc34f89f708322b4c0a684ab051a13ac1eb82cb178e255c40388f484cf226c57d8251159e021c04686c08277384c1678db10b1a2ccc44d82e115f62b346c3840f11b2094445d8d21073e2b3c19e81db1a52023427e8b7b1a7e04ec0ab8c751af6363c5ab8e071472386c1a68c930aaa099c00940b58bca02d2167c00109561a7c3b085e913ee0a3427583d70596035c1678c81100e0d0420088f5124e108440f88891096008c3f68157144d0b3e4fb84eb14462afa133c77314cd086e34f86b8839300f421a89f4807b27d401e854713dd00f64f8821b0a2a36c4288850b086212ac4fb828d1ae62e244808c570192033464b867d071e328c1d6861f021a067c2758dff18be30844f78c0f1062198c43682eb04ce361c1cf833d03b6250c5bd8449020611a4167803d010e0d1410685ff18b20722167c9f1043614546d88d731712240462b80c9019a0e3c64b8ca318be27bc4188c21181e198c43682eb13ee19f41d6861f086227d4133839f1b0e076c5bd8dff067a250c524851109560a342758d350832173405e89e3020611ac234814f065214d44b986a3144a1fdc6908d291a7e32f46bd8d8f16ae381c1b18a39069a22bc44b87e50c82080c1678370889327d428a8a2f106236c428884ab13ee0a342758dff1ae634d462b8e13089631d4101896f05da35ec6c78b571c0e28e470d8301069a289424b84db1c4e38a439d8d21016e334c17b847d065219043e587e507df225c1be42cf8b722e7a133c515088627d210dcd731712240462b80c9019a0e3c64b8ca318be3084607866313de20c443682eb1a6a3264218867d075a187c4f88dff13ee086c06f8db104ce27d44f7843113e2086c517810d13ee16ec225800108322b4c0a48b5a84cf080c69582ed1af6099c06f844313e9099e6c38325073e0cf46c784fd16f62d5c7038363059e384c1f7421b9ae62e244808c57019203341c78c971946317c6108c0f0cc627bc418886d1a6a326421889f70cfa0eb430f89f1021a37fc4fa84491c2628bc22582031a560bb46bd821b146e27ba10dcd2104ce086c4fb42679b0e0c94191839f1b1e13f428d8c7512de08b4133421b93ea1a8c221821b1165112e2dd842b8f720e2e4bd8184844f24e44848893085504364fc89ef021a089c01780e10ec22172113c9ef13ea089c4b986a31279089e08689f1044e0e2a1f7c96f04590e2e4fa8a2f0d4625cc4a489f7051a13ac06a80db103e2b4c0a681490a9214d40af8039185e0f0a167c9f70832108c569814916b5089e08689ef13e6) (q (ReplayFast.packedGroup 6 0xf9c0d741418f760612054c9f713de00b4054868f138220dc283876d0d4625b453c8cb506421cb415883e481532e244808c57019203341c7831518be245c27f8c6b18e6074c12b8199007607fc25580050fe62e7c01689c113ee20dc3f78e1313de20c46b88dff184228dc4338d2109de2b1430f8293192e30c4607832b1a52092c62e89390f9232f46bd890909fa079c69b8cc91126146c0548db101be051c11d82410282074470383810936124c2028d3704ae066401d8c6b0fe62e7c26b8b15014e066c2a88677070e078a0a0c0df080a37fc63a82571c3628e41a680130282174a054cdff18ea25bc6b889f717122d5c7038e1b14720c041a684111c4e38a417b892f12621f2c3cd80a906f9079e4b682570332110c345845b0a02234c51780a7080a037c0e8869107f20abc02081e709360a4423f84408527270441b8867064229e43518507116200bc3b085e90ba20aac1498743114a03a4381853100ba188432e8b4b112221642ac82ae83a700b44e089f7106e27bc4f8869f0ec222c42f4874f0ee61dbc19089a501d325b412c80e8821334dc69f8108835f00ac3a88abb103e0afa016c02d0d1e270c4fb8b891202315c06480cd071e00140ff89ef03a6002464b8ca30cfa361c4188d711bfe317c61086a312da28dc628891313e634841c48ac5173e187c607866310da34a41258323035e27bc4fb800503a625b401686a3138631441c4837b0e5a1bf20d7cdb106da250c69b8cad05da2dec7098dff18ea25bc6c38d711af6363c4fb8b8904ee0dc466487e50222381c70d8a3906020d342088e2705ee120449887cb0b7a0fba0cdc2c3092600ac0bd87510626239c15f892305cd00b600281ff13ee27bc0e98009116220ec4188a3713e63484016888f000a07fc4fb89ef03a6002451b8d21106220ec4f9802d160622c42ee8409058625b43518199164a095c0e880df0926126c3a8814717fe066c15f823b04822aec54286970bea06bc041805d0c5e104a016cc9718ae2e240668c5f18d631cc01d8c31120203241c78ca31a522bc46b8867d106a187c19181ff000a10240cc8dff18422e7c12b8c0f065631743e4802d064a13f41c180a704ae066459282c312da074418880df01ca124c0bd849b0ea2051c0cd88e717960afc11d84f906aa2b2c433869709de06d40d7843f171e11dc48943839b62384c6ff8b7b18ea25bc6c38d711af6363c63589f717120eac13b8e271c5210944988d871ae227dc6ff87e50222381c70d8a390602104417b87cb1c5e0df41d38e2683a727bc4f88c95077e1a7c3b08b9f0bd21d3c02fcd711712240462b80c9019a0e3c651867d18be2dfc6358c73007630c441a861f0ee61e0c2f489f7116220ec3b0869f1b0e384c4188dff000a30844b68a37114a25244f98d2104b225543f98d2904960c8c1d6832103a632b40ed89fd00c634dc6bd84fd05ca363c448851b0abe31d4607805f1c660e0c20e43cb976e20dc57143b1919623542f485390eb61dcc3a743ad8f061dcc37f43ab9c2637fc5c48b7b04ee31d42128e3302221072190c99f075509de1908b1504ed0e961208a84873325b44a340e796b6039a013c02701010cae610832a821b24e45ab894302190e563518957127d042662b8b89057604221c4c8b10bba1e2430d8c6885330ebc29383a908120a9c02889bd061507fe4f786a312da24f20adcc2505321a520aac3fd09ee0a9c12d8781014e2b8455783cb02b6055407389b7129d01966ff8e1316f631d428f896f061e104417b88f91472381c03284c316ad050664980c3006205040ff437b81be095c22c805d13d9001600289f886a700ec256432d8d3e075a195c9ef181e20c420643298bd222c41bd40d18bd2277a02fc62301a215542d488bd0c3100f627c86fc800b001402f884d00790bae0cc84d283a717a441d8b00800b00144f740ff9c2637fc62b8b7b18ea09dc4b781d301fe080c32087e5132e381c51c8e1b06020d3426d8e271c520bdc49887cb0b0e0fba13bce131bfe31d4405879116ae09da0bcc4ab083205e429542779c66381c116cdff1c261e44205400580be001435b81d700be1dcc3c1800513ea25cc01e82770e461d0458f8259177a2aa44aa89f5045a281445e8b0084ef017c3b08ac8845b267c4dd876e800b27d401e805f1296037c0538401146222c44f7876104ae066435b89730bd22c0c1888005107627bc4b987430ee621f412c899f0459001637986f704ee1a444a48cb90d8e00142f9422d934a2c02072c9f10a2a05f40728230834b05ec0a7405f93ea017c0e489ee80bf27bc4fa805f0d46327a086ce070219046612b81990d9a029c188840702f101964a18b7b18ea25bc1ca830f1c4e38a4208848112620bdc2de83b080bf27d401e8b03023235c45c4890118ae0324066838f192e328c62f89ef10623084607866310da0bac69a8c990652384c01e89f106a631ac101803b0332095c695805f0a2a292428585110316160c11d8db11ae234d469f802d1af620ec4fa80a704ae2e7c60789ef1bfe2e2448080c9019a19f41c78ca3075a187c0328443146e2ccc1218d87064a348458d883f067a363c5bd81a509fa31d43f289971c0e28e470d80c30699017e19689f106a60664592805f04ae00ec6108b89181e198c64b89ef1062315c1018c6b019a317c4368329007a) (ReplayFast.packedGroup 6 0x125c00280f70812009c4f8818519b22e244808c57019203341c7831502ce348448c8c9719462b1428a8db10a1614444f98b9f0fe637fc62f8c210076066412b80e71ae2187c00589f102ce27cc00282c312da1024013818519b2145445889c30d1e04242478c170dfa0c24396805d1571002e6358c73186234a41918af112860c84005818b107e004c0a38b3313de303c195823b11b220c45de8c5d018625544a687c900c632f421283251af6224c1d5400b9bfe059c6908b891202315c06480cd071e328c18a8919158a187c01d8c5f18d631cc6188323128634a45788e13000a361c5cf89f30fe6308469b8a35064a35ec5bd8d8f18ea09dc06582bb01fe3174001870b199204447038e1b059e324c60783af0015042644d85e7084d03de01389f1030a336428a816713e6001407b8179138a29e453e899f166627bc46588d50e06055207bc027092e27c401d89c11c2600140c287ef004e33645c4890118ae0324066838f062a059c6908919192e328c56285151b6227cc2558b9f0fe637fc62f8c2112da03dc0a08a8881ef31ac6398c311a522bc407b80e71ae22f9c49c894308862e3469b810909de35ec0cd890905762dec62e8c75199225bc4498b571c0e28e470d830109b60bdc3e58aab06f9039e569814901cd02c65698149016105060a085de830b009c24b816713e627c44fb800515a60524073417f872a27ba0bec71d0efa2b1a0bbc96f14720e4a0b3ca3713dd03d64ab86a312da2502073c2570f1e039c05840e98e3e263a05ac3d7069502c62918b9a80ef27cc1468e271c520e2c240892f126205dc03b4085863a2f243238ba680ef27cc1b586e306ea149c5d3402d86ea164457e83570f62179c3444027804e095c00281ff005a27bc3c780090a462aec11880db16b6207c0a48ad3146e27ca038caef09d6165466980f4804f27e400281ff00e200b4042800513e207fc03884190d6e00b42f489ef0ec2035c013856312ae2fd413c859715a601da042c08513e61fac439408593e2106435b84c10bd213ac16184ab017a06344f789e3153e075c0cf825b0812022443988990872231c22686ec80ef158c4f88761116e275c5b34027815627cc64080b10956009a038c9f900e20efc4f740719712240462b80c9019a0e3c64a8ca30cfa00144f885e91bfe317c4f7869f0ec21d3c3be87830ee631ac01d8c73186220d4074816710b602144f98d210fe634a457880f7065631743e48cbd00e201dc21c8cc91afa211c6d88e1312da2c5c12c83f50b7e35cc1358555044d01de00289f103fe00b42f489ef0d3e1d843a7878301d2059c42d808513e61fcc6908c9518ae2e240668c5f0efa31ac639803b186234a41958c5d0f9232f448080c9071e328c33e883515e203dc25582c302fa2b240cf8db104b601dc58b8d7280ef37fc7098d87073e3484694807703b62dec63a8323128610246bd80331b1e05dc5ab838b085102163b0827114f615fc58c88b713ae2b5c172845f016a021431b85b282fb2e244808c57019203341c78c95194619f462f89f103fe00b400285e913de1a7c3b0874f0efa31ac639803b186220d4074832b18ba34ac57880f713e634843f98ad30f92053465e877b015327cc25582c313e21d84564819f0d3e36c43a7825b12da2c5c2048d731af600cc142825101522b7a019cd2113e62bc47098dff1b0e0c8c192839f014e363c4a18b7b16ae31d47038a39045a0c7401982f281d300140ff802d13de27c42f4869f0ec21d3c16a896d10ba2e740cf89f319020f5c054841f084205fa054c9f3095627c434f84eb15a62bf41f58375155a1b6451f84f9056502664f8871d0efa18a43b583ed0d6200e2016c9f913ee00b404c88b11076223a016c9ef005a28dc4f9402d93de03a404c8b7f192e27dc41d8005005a07fc20c8a7d181e13bc4cf89a5017a04640548b3311aa232c38181558d4625b434785b107a21bea054cd7118ae2e240668c5f10623084331886d173e0d9419b8a731af634dc48080c9071e328c69580770cfa20d430f89f71b6217346ff80051b0e0cf44a182ed16f6363c51b80a882331a8c4b9860f1666253408c40a99b6235c414c8cc90151046613488110eee28f204cc9ef013228dc4f94099800a07fc074802d13ee063408c8b03095602c416a84c1054e0ff40d7875106261edc0d180e317220b7c04c8206823300b400289f703fe03a40c6883b05aa22c4058817d02f612ac0d78b950ea204640d180151246239c27784e707a60d641274119883202f4202817d02f612ac16a81af172a068c491852702aa15e2074c9ef146e00144fb802d01d204640ff89f302f30b0c12b8199081213dc0538bbf0e5e05e4293815580a2190a08cc9f10bd22c5a074c02d13de27dc07483bf0232061441d83bf03fe106400280b116062e3427780bd02a9061601689ef077e046423789f282ab0b5426082a707fa06bc0c285510f6e2f4208cc00503fe069408c8a3713e504661fe82a701622e540be897681d327bc51b8005005a07fc4fb89ef079603a44f984ab023103a645889f10d3e1d842f4874f06421dcc0aa8b8d134a03a2054cb570fca381c44b88af06c60b3a016c0a913ee00b44a9419b976a2ecc5a28b150caa066c220843f051203d20cdcb45156e2ba43bf879a815302a44f98a3713dd04266948108830b)))) (q (q (ReplayFast.packedGroup 6 0x2b6c04387bf06360c6457e8527103e052c02c843b19ba11ec0fd40b393f2009c2ee8b1713ee27d43c78005099203c414680330afa02cc4fa84c9020d02ce2f7814b016e10ec21087f5017202ec059847b08ea1dc40e18927010e0f8408441159c760e847138e29192611fc240808d073a17bc5a3857c822327d44f782c312da251a086c24107a904260fd818e820727bc25584b3027103fe2ee89f91386328c48d8c971692085435586a7109e1e1203dc9f7051a00144fa82c309922584255843b17d601ec0fc85ff14c2021c4c640f793f2009c2ee8baa81e327cc57a89ee81cf2d6c11b40d78bb61a4c1ef883d0c5a18ac4e781d48187169418140b18bba2c82050c9f102862dac4ff409b829a2cd203ac9f709d602341ce834106bd009e01389f880db01844c9405f93ea0b0418e83270c4d01160cf81990cd1009e01389ef12da251a013c005028627d4264805f09560b0c131805b13de009c202819701e2181c039831d13ee0a3427583d701ae01b41b4814b01623372013c9ef13ea0014264805f09560b0c013826300b601141c6849b02ea127c62989f1156232840cf89f708120a342758ad3189a181c63d80b708820534154831d0a4e085c09e83750d22242c4878933125e084a022c9ef13ea001402f8045081227d402d82630956132403989f709d60a3466e85e90586181c293809b011a045457c8b470bfe2edc44d4045804e27d4002805f13e21024022406d93ee230c1a48074808b12ac4fa84c905860664131805b0c0e31ec18e821700da06642558263051a13ac66e8b51008a083406a80db181501b64fb883b10ce13bc036814b07ee3374136843f05c6028424b8b2300c501b60cc826300b6149c022806d01aa036c106806281631014131805b093612241f889b30d7e27da02fc9ef146e27ca013c9ef16fe27d4204800513ea2a74002805f006627d44f889ef00b6035406d80b1041a0884036839913ea0b0c303881f004e149a058c9f101b60354002805f13ea27bc031896d128d02a645b86930f3a0c0a031c175103e137a02fc9ef146e27ca019c4ef09d61b4c53e402782961fd421f400b84ba03541ae400593f2002c00283bf13dd00160138033000a14542a389ee800b059c0028027001600cc2ee88db038a27dc27589f3051a27bc2a382c3095630345a18497136223f2026cacb132500ce019800b077e27ba019c9ef0066009c28a896d128d00ce00585dd162e002c03189ef006627dc013800b0bba059c4f980051712017c0548c9704320874112822916fe13dc32f872f0e1a149c0a7829d058a0132054cdff1b6227dc1cf8d211202315c01180c9019a0e3c48c89f30fe634dc4948d730c3e361c2e688311842303c3318c5f03e60d4c4358be703b62dec351886d146a35ec6c780a9054e0a3420c84c1058612ac288850b15a611044b68169029a113c22982e105d62ebc5f2866f00ba00e450a8898815338ec086405f80be25b44a34063877e27ba026c04d05f9017e002805f0012325a02fc02702ce27cc00282c31c2620c46ff8db113ee00cc1cf8d211712240462b8023019203341c789190fe634dc4948d730c3e361c49b894318be3084651886b17ce076c5bd8c7512de123c24b8c0f0cc621b451a8d7b1b1e2d5c7038a391c360c0426d82f70f960df444b87e51992080c60b86e7016100ce00585dd11ae211c44c400b93de002c4b689468047032418a400b804e0014011800b00660f24571400b800a008c019800b011227dc4a5403393de009c00580c302ce27cc00280230d6e1d8402f817d006620dc1dc85e9153e032c0ab819f065213dc0f2405f8016018c019c16713e60014161800b0956008c20c86b70186009c4fb84eb051a2b4c081814908d211ac019850f0a1202ac31380d7169a1ea412988c2806727cc4f7876109561064146810309820b0c2f48a9f0872067c27589f3089e1144556896505ce2bf2011c027006602a4061800b02ce00145cf83b9079e017c4f984ab0586320406b8099103e27bc011869f19f2075a02fc9ef0d6e32540eb805e819727cc25582c305120c5c17c409993e613ac146862715fa02dc6614033801600cc2f48b168067029c002840902ce27cc25582c3004e27dc275878f0066143c284862719020f5c0fa88f501ae2b6c1cd842106aa2a144258023097d00ce013849702ce34840618c9513e6002c4fb80990076315c5c480cd18be31ac6398c311a5217a46d8890101920e3c18a891919462b146b9861f000a02a420484ab05861fcc56989ef0656053434f876118ba1dec0ab87c9197a35ec01940998bd20262054c0c3001602a441b89c1064229e44b686b70bd222c44a488a5076225344f740a982ce27cc25580050586009c4fb84eb051a02a42878509080a0f5c17c849715fa23f404683b3078e323c54240a982ce34840618c95004e27cc00589f7019600ec62b8b89019a317c6358c73186234a448080c9071e0c5448c8ca3158a35cc30f80050bd2039c51a84970d6e2b4c4f7814d0ec21dec05440e78bd210e2065c71d0efa2a4435a86b104e9030e00580090009018e2f48b168017059c4f984ab000a0b0c01389f10a2a061466c80f70812002c20c82a7098205e453e84ef133e26945fe8063053610bc3db805d15c613dc4f789c30d1e2f344c18bba80c704644f7400b804e) (q (ReplayFast.packedGroup 6 0x1cbc4bb841b066900ce019846f13e500ce002800b000e033c013c9f511721ce2010c005004200744f989f513de01cc50b40218042001400589f3003a001c4f7802700661454454403384aa08c2013c0cf00b210cc4fa83fd054e27cc2b188c1099e03840718b6b0c36284c1ff8b6106260a4440286a506ee01345214021800a27d40058007019e22e439c400b803a20ec4f98005000e2f6401380cf13ea016c267840900160b4c0e5401d800e0074002821e803b27e44f7805f000e27dc4fa801d015627cc00280210066018403283bf13ea014c202884b0806019c07c858480cb05c40bf4061829e0efc4258801060900ce4f98563019e255c019405f93de00140038021003a27c406789f30ac6255c019c9f713ea02ac02984cf054e0d0402c805706aa0cbc3fc829504a218ea00ec01d13e600144fa802100a6001c2678033054e1714185832f13de27cc4ab8a5c806727d44f984090f3a008400289f1000e033c45b8053099e0a9c005830b0dca019c30680e10d260eda014c9f1021a0622010c0050042001c10f4021803a27e401489ef000a001c02c89f313e2255c2b188b716da0ad414889f7068227d400380210156001406784eb06aa021c019835f0ee2152c1bb860280b327d4267805905ae0e42014c02913e1013627b819904aa05740f78cbe805300844f985dd15ba27dc45b800513ea15f43ce8693000e0a9c06784eb099e27bc5b684a7052204fc3b88033009a01645cd8028809b283442a89e4806727dc0d1808713a500a62ee80a8804712ac10340218042001c002821e80430074002800713ee008401189ee804f27944f7402381ea27ca010c9f104ba033c4fa805b09d610642048021118a01ac24381de804327d406a8b5b10aa0a8200ec9ef0ec20de2003c02713de0efc4fc800513ea009c4f7801d006603c400382c100ca017c0118c970d5a1f9c10c819904aa00841fe883b116204cc03b8a1d0642294c2f58c5b16ee016c59280a7023e00a418e804d12c100a60538029033209544e383fd0cee0da45b28079124603ac15f402393ea03c43f98b891202315c0648c0f02160e3c0118c5f000e245c27f87df1a6e31ac639803b1862326466d8005004e007401989f913de019402f8e3b033209544e3802107fa361c7098dff0bba20ec45883210c3601dc03d8d21146a34a41928061000e009c4f78033000a27d44fc801d01e2017c160883b064201dc03d88b10bba066412a89c707fa0a3427583d700b6037c053811f0c9e2d2c0488367063a01b2030c32309fa35c46bd8d8f00b6037c59280a7023e193c5a58091013627d402d83fd0582366c1d783a915f20c34030804c8137146c63a896f061e136c17b88f91c66188c00180ef0f65013609884d1097a013203dc5dd105223243e788dd017101de4d2887480cb009c019895280bf0664264834f0a2a01cc20f80a0806727d4078801d0582001c4f78027000a27dc14684eb006627c42ed83fd00ea01143568ce1138e1f4c293805312da017c303819280c7258c12c4033800a27d400e80f113de00cc4b68946806709544fb828d07ae0d2c28a800901ca018a00ec9f9004e177458b800513ea03c44fc80270bba36c45c4890118ae0324607810b071e008c62f8007122e13fc3ef8c6b18e600ec4f78e131a6e37fc4fb8d7309d6187c0328b891202315c0648c0f02160e3c0118c5f000e245c27f87df1ae6187c4fb80f1000a27d46d88c6b18e600ec3f98e131a6e37fc019801d13f2009c2ee8baa803b361c1cf89371286007451b89ee803b34844358be703b62dec63a80771bfe31d40cc89f709d60a344fa8db100760b0c25584c90012144424b8961192e11046188a351846381c70d82cf1c521cec649847d011a00745b783e1159d01de71d81771c0e308c51a8c31192e01a2032c9f1192a1d846188123008a1ab4670820b1756361c1cf89c7067a076c4a18b7b18ea019451a81111846381c70d8177059e38ec7138e2900ee132423f8ad312c22d442a585ef036a2d1c2be4065916e035a019c9f50066325c0048068806737fc7098db113ee00cc1cf8d8713ea03c43f98d731a6e315c5c48c0f0216317c48080c9071e001c48b807b1a4221ac5f381db16f631d401184ff0fbe187c49b89430332001401385dd18d631cc01d89ef1862044451a8d7b1846363c70380651c3638ec16784ab128a2ac403b407b81e227dc08689f9033213ac00280270bba27bc2b188b712ae171405486930cea15f406b8143151a073c253809b00f500ce4fc80270bba2eaa003c0b313f200cc01389ef1432270c2ee8151107622c4452832114f2186c46780bb057a258c5028a5307b21d9c3d986170ab232d4272836b0cda001a05dc02713de001401989f9143202cc4e186fd033e058407880bb13ea13241a7841f014102ee4b68946817317746368a04816700cc07889f5004e27e44f78a19058227dc06f88b312da0af2019c9f913de03c401385dd0cd604440cc89f501e227bc002803312c225b42648946806727d407887f31a6e27bc60789f9004e177433580f7146e34845c4890118ae0324085838f01fe21ac58b8d7317ce008c48c89290c3e27dc0198db11c2637fc081811513f2009c2ee8b1713ee03c4059850b021902ce002817513ea132407889f9004e177458b89f7051a00cc0598251159e) (ReplayFast.packedGroup 6 0x52c00a4027804e27da012c9f7051a13ac3e983bf004309540cc89c6802b11d421d40138026004458180068027001c0168007002600840198015001627dc14684eb0022177400289ef181a12643e18b430d7a01142e58bb719c20092016c54713dd00964e38286804300544f88199000a0954009800b13ee0a3427580110bba00cc00389c7181a12643e18b430b962edc1434015800e00442ee8013001612ac4fb828d09d627bc2b9896b181a12645a1879504722b3c2f8884f0072262c3da8091094e01640b586e300921b242f640138022001c58180110bba00cc005800713ee13ac14689ef0a8e12ac5698149181a2d0c5678bb7010e0ed2008c0050022024c00a872113dd00464f780070a8e00b4010801313de1d84019800b000a12ac165841f0842212c0128013000e004441b8328802300b421080210016001402b8011103d0096200803d109a098c00888a70f3e029c40f84330dc2248c5e58b11138e0da427a84f1012200942f48b790092316c5b48137026a0bd41ed8333140500f621080570022207a016c9ef000e151c01080050026002c00a89ef0066001c25582cb004e27dc3908143002210cc05386ad04c625ac20087610bd222c441d807703ae0114452832104b2271c46688d9140a009414788910092316c2ac80910776017c1784027859612ac1eb8098804b100414182891096248c3f44021802a004c4f787610016001c002894b0bd2151c4fb8263006e13ac1468027084200b40128535004206744e34025802a001c009894b006627bc0138547005a029c00587610bd200dc002826313ee1ab402281d7138e00f41b7805500721ebc1528c2f004900f621089f7051a13ac255881f02be021c0e087d7009e30e4177889c805b1d842f480370672118c31440278016001c009894b13ee0a3427589ef0a8e12ac00a87610bd200dc01980050c0202dc0a480210d5a25ac0eb8949004e300453782510085009e05386ad0bd21d841e18251113a0b642ac822b00360102010c5e904c627dc3b08535010e2b3c051834504a2070416c8aa5038e2e0a00ac005000e004c4f78027005a21340cc894b04ba00bc5b980a7004200bc4a5840116fa174c4b581990ec220ec40f88b1064200542f480770106096432e8b008043145c01e80ad17be0082016c0070026009c00289ef0016252c12e802f1076151c0ba851505960d3c68184b9098e06641448bc50c52271c592879f0ba60da40968b6e804f004c4f7800b000e009c4fb823f0d5a327a013c00513de001c2a389f70a46009c40f805502ea002c42184ab002617a414684eb04ba00bc2468cdd057229c4016404395fa02341ad404193ee152c1af828717d100b61438aa4804f27dc291800b0956001400380130bd20a34275825d005e1d8401980b715a611040a48535004e010402a8385005a089410885110a162d3c1b486db08f2043c2398251170e16d2016c9f70a4612ac14684eb016e2b4c0a4853504ba009c020805502ea088c25c84c7005a066462182b9164a0fec5b7404193ee13ac1aa815f04fe17ba013c04f18720e12009c0050026065c003854713dd004e026800710762a2401389ef000a002c2a384ab092e004c10080928027009c002804d13e2062c41d824316fa0014003804d02b220ec544896b13de151c4f8819902ea009c24b8013012a0e8a009c18b04ba051c11d849d0a16144400584ab04862c5c019806102be0104000828304ca11045928013008620fa020c355014603640208047000e013441d8243000a27c412e80270316028c020811302b20664544800b05220a244af80e9030e32e2023c441008e01940fb85de80cb2c94021406184ba017c1aa80a3012e296c02081b9036a10f4148828912be0da407489c6808f2bbc23e84771989010e09482f905ea04941f980470085017e0008283052e09f413282a9002632e410b89dc804f01344f78005000e009c0cb8546804f151c0138b16809b0014003800b006627bc2a389f7051a13ac4f8825d0956065c0ba8523009a27c424b841f0842099a026cad3016e00b40a48535014e06640268bb711fa094402f80e116b62a9414b85ef187230dc08b405f846e06d40d6835f047a2762026c9f10332029c0a489f709d60a3405b8243009a27dc06d8c2f02be23f2026c237106632a40da815f038100b602689c312d627dc29184ab051a13ac5698441029a0524343873d0a6a016402f816506de1abc2f3855706aa057c4a4836b050223f44aa894d005a0a8c1288767125a2a4a02fc03915a6052429184ab04ba090c13280010c162d6c1aa884300aa01ac03840598d521b2a02bc9f7051a02d2029c9f709d604340d481f4809b27dc29184eb019e097420c84ab084602f44f1808116b6210c02a85790bde29c4035403393de2894003402781c22312010c263014e00440f4894e801727cc0038a2513dd001e0058005000e087a00ec23b0749002e005801d000a27c44f789f313ea01cc0bf400b93f200144fa800b00a6007400384cf00420a9c02b832f13de27cc2b18560804300844f980b1003900860028007019e009c00289f50016014c00389f3003a133c15384090616019c65b81a6801727e4003800513ea002c0108173148e00cc0268005000e033c0058027004227cc4f78563003a255c0608175018501361fe82a7019e))) (q (ReplayFast.packedGroup 6 0xd404680bf00d60b8c174812b024d002e02f800113ea000c26480230586258420481fd0cee029c413829f0bae019c006817501e606645928b65003a039a001c00b00ce001400189ef0599002e001800113ea002402f40038006001402089ee8007000c4f780130046002c146805f095627e4389868f138600044fa840905861a8c1308c1715ce29fc2f3855900a60f0402e84cb0612149c24680b68007008c02f801313e208fc6d8800113ea325c5c48065019a0e7c3f98d371b0e24046358a41082e022465189291c26000c6b98763005a27bc51b8013000227d40448e13002237fc011805f13e208fc6d88d37000635cc64b8b89019a30840328a41194627bc4188c0f0cc60474091802916f631d41cf8d870fe6240420b89290ec6250c14684ab0ed231ac1618d211466307c6c78b57005628ac01382cf1992389c7148481125e24c42db833f173e17743718061174e005c00a8790805b315c01d89e71862048c0148b7b0a3e27bc1958c5d110a307c51b8d8f19922d5c0138cd1009d004601e89ee800727c4016800513de27e40cc805f000227d4204801300460b0c41d88b10112095c05383310f162a1c4df8415184a046c0f18011009a0aa4183800312da24441b0891d0b3a25d42d48057169603840e6402d93f2017c009802313e220ec11f8c3f0061004e4fb802d109a27dc009802d001a001413188df033e0122016c9f7006e004c4f8825d13ee27bc01689f713f220ec4588013000227d400380a704ba017c0ba840900b613241698023058607f44d685ab0ed2278443082b71696082462d827306d62c8c1bb80dd023e03543e6402d800a06640244013805a27dc00986570009004e4fc89f713861c4c009403793f2270c01b89f913861c4c40440378f160012016c9f7000227d4204802300be0b0c4fc80a713de22c441d802d00121d8434f85e9189e2b2401b81d7000a067c12d8783135201b41988a871372046c0f1820f009a07b44b684c10a4e244415482ad079a28fc61e402d805a00144b689ef027500b64fb89f9135a27c412b883b1162029c02f859b0a7a13e401680e101be226a018c9f9135a20ec4588257014e00044fa84090046017c161819900b2060c433888f01c201c40fe84f900622a2a026c0a713ea102403a404980be00044fa84c900460b0c4b0878b081207f410b404192a2295201ec95114a900ae0158dff12a22952015c343009a013a000c9f90002313c00289f116b227ba008c0a70812056a000c001000a07244f74001807a25ec4fc805f004612ac14684eb00aa05d435d802b02f6057c4f787690ada28bc2918abb103e14d40008ad911da21bc38c8357055201042d180a7009209bc00889c300161a3c13d807880ab27bc03b802300be00f44f7823f13f215b451780390ed213ac14684ab00aa07244f7405580aa1c5c01785e901a21a7c4a5859b11361e0c4d389a10e4e22ac3d885cf159e222c0dd81bf16d2219424a8ad280f32434222401193de1da44bd80230332095c03c89ef0ed225ec4d58a9900220d845c78ab480f31804222814d03661dec5c781e309f2243203bc9f90ada28bc01c89f90e26263a02ac257014e0664291802300be13ac14684ab00f601dc03c8acf185e0154016407980be008c0dd81bf0b062f8c569407793f2017c4d6818b0b3600b427c853c80ab13e4573403d810227dc4fc805f135a20ec01e88570316166c102853d014e095c27c802c807b27dc02a89f9007a01dc03c894b010627e441d88b101c2226a041c05f004612ac4fc883b187e066412b807b046606dc0de849b0879020600281c913dd01ee11881ab046a035406d81bd103e10f203cc9f9135a017c03c8751080227e441d81990622029c12b8bcb09f2219a03cc0df12fa095c118407793ee27e44d68a6480ab27dc58189f8807b27dc4fc89a90b56002c01e8199014e095c4f78a2f0e32004429f84f903c5014e04e8346809f013c4b7805500a6136a033cc4f13f1014e17b80531c5e019c1be407580e207f434a407193ea0144673406d8bd222c42d48163169609cc076406b82ea311a033c58b1bfd01961f18aec80c3008c0428c92809b384c02685cd059d017e4b689ef0d4624f202cc9f9162d015e2ee88be802b157c00a40559c6a0c02029ce350f95013e7048e1a809b381c457402d805a27c2025c0cb19dd011e065869a80870c844fc40418e3607c201ec9f7136a20e43d54033977e0da200ac56b002900b60cc81e30362051a014cd87073e076a013cd8705b900964fc89c1135220dc3b7402393de28dc4f940158c9206042c0401393f220ec4d6887080231da433f852c801727e44d58a64800f03842ee8a9c800b27e40038011160627dc0058015000a001c019801313de0a3403a8023043627dc14684eb0fa20e6c1cb8075172a015c4f880cf16d605bc163835500961b0c3e98153029610ec25784b10052144c17f819102d9008e14684ab100e008a00ac013001627dc4f78011000e00cc2b9828d09d630342ee8acf16860234043803906e630ac25584190a6a1b6a009c00700222c0c00380130a8e27ba009c013001627dc0088033000a12ac40389ef004a0b2c4f789f7051a0f5c255880709d6270c0138a19002a176c38e86290ec22f344468926802b145402b881f095627dc14684eb01ca097c12687d300a6) (q (ReplayFast.packedGroup 5 0x1d8404f857b1682091c12284bb09ea13dc27886df150a0fac4c9401d803a20ec3b0801f001226fc37e872300e62e744f982c30d5a25a40f580af033e1c5c5728683143a14bc26a840f0f06001c25d8a670bfa207431084e500420da200ec01d13e9008602e837510310026356896d1279001e003896d128d001e003800913e9001e4a5801f004217dc47289f3000d00860cc8025107600bc00f800304ae00a44f9800913ea00840f08cf5107e1a0c29780270a2a25fc0118751083e09fa013c02913e600244fa8021115a20ec0134029803e001c4a54027913620ec2cd89a5133e0664053801d004e1a7c12b8745032a046c21b85cf1145009e00f89cd129500864208020804b252c00f82db0047145447081d880431d242a9401f800200940024013802e004a00ec7830a8900564f88ad1158628a2003c515000e2202009c01f025d004642389f8801f0a2c4fb4005800a003619d80008017000c62789f88007000c005896d057a27ba005c00b146e27ba005c003001600344fb89ef12da1a8c06989f307ba0b045c8897d033224f43a8822e801b1bc452b400b93de003c4f7800d0015003e4fa89730d4624f2006c00313f21c4c006856713ed003611f8a3713e5002e0cc89f51856002c006800301a6003c207801111b627d2008c01300222a6a007c00d000627d44b9800f0026241c008c4f90021004e1a887510c120742008c9f910762b9a007caa1102601742008986801b27dc00186808017000c4fa80d30802029c51880fc800f0f7416585150ea2239a001c00d00d2000c004800c8007004400689f90e2e001c4f7800d0d6e27e44fa860f12aa25b412c89f700160a3451b88f1193e15a400787170a86000c575803913aa20bc2ba878304d2281444e82fb102d000e4fb806f00fe207c1f480c5032a13b4567843d0116000c57e80fb093a12841648b9280070fa42558adf00de0b2429a8a1100fa000a008c00d0cc227ba007c9f90ada27ba006c9ef001a25b44a3400d93de0034007840913f2002c16184ab002220ec51b8a09000e02bc573819f09f229ac090803280232ec4005400f93ea30ac168400d93f2003441d88b1111d00365d8800b93e628dc4f7400793f220ec0a2400384ae029c0ee400193f2008c02f800113ea0b0c00180070812305c4134007800227d4011805f08120b0c00185d713de001c41384c903fa2584009800b13e201cc02282630922271c27a837f06d217bc05f812b09d2003a005c00b000a017c00089f50006132401182c312c210240fe8677014e098c2eb831b104e0a7c009817501e60664291802109222c945b2804906aa0da41bf801d16b6) (ReplayFast.packedGroup 4 0xbe000c16885e90001000e002896d13de04ea000c9ef00060114000805f13ea001c4b68a3713ee04ec4f982c3000a0c7c1f4804b020100060058009000227cc5d8800713dd002e50589ee8013234c00888a5116e003c004801513e6002c35b80130a0e067c008800d049233942778b8c801f00544f788d3002222943d88007001d00364f7801704b6095c00640178016141c004801513e6004c4f7819f000e031c4fb88e90daa0ef454a8368802702940094015800a2d644f74013803a27d400a80130012006c00c8017018e2dcc082808f13ed005600e89f511a600444528009007e28845b9801513ee13ac3eb828d078a2e64388401d93ea00145ac89ee801b0cb44f84003800612d44fc400380060032005c00b0019001e00389f8802b06844fc401396be27e2004c43913f1001e41d8a3713e617a400984f900121ab4003801f003a01cc4b680150012007400f84ab058602bc00984f9109a096c3c08ced00a2029c0228694802b12ec1f6819f12921b145af86fb00961a4400a401d80860074356800713ea25ac12c894912aa14dc3ac87730975004e3048043003a00243568007003e1bf453c8ae5033e018c2f48b5f002627d429b87590ee612ea009c6830586011c02583750026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000884080004000000800020000000000400200080000000a0100080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000884080004000000800020000000000400200080000000a0100080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000884080004000000800020000000000400200080000000a0100080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 44, 53, 55, 87, 101, 114, 157, 175, 202, 219, 226, 231, 235, 250] 0x4000884080004000000800020000000000400200080000000a0100080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j8.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j9.mp hpred)
