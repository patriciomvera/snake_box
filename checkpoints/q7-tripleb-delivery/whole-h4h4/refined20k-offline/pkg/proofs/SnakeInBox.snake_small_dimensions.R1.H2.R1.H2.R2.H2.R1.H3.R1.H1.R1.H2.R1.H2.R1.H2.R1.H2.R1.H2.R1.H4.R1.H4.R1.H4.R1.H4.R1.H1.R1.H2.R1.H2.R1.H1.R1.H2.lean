import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xf21a433865) (leaf 0x13766727e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xd0d9a244)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x14227c1081f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x103e003fe)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xb613425843) (leaf 0x129822)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xb0d5a2b2)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11ae2e26e)) (leaf 0x1f23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1da3ac728ad)) (.fork (leaf 0xda1ac3284d) (leaf 0x14267d284))) (.fork (.fork (leaf 0xca15422843) (leaf 0x12681c)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x17a2b44e88d)) (.fork (leaf 0x13e2744d893) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x10fe18268)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x610a212422843084)) (.fork (leaf 0x12622c41803) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xf7de825a)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x11e80c)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x129e4c276)) (leaf 0x1ba3544e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 9 3 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 23 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 0 2 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 34 6 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d239c64869)) (.fork (leaf 0x1d61bc35863) (leaf 0x13be704de))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xd7da8248)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xea1942a845)) (.fork (leaf 0x1aa2744a893) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x10a60d264)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1021e43a869) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x12b8a6)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xb8d6a236)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x122e3e272)) (leaf 0x3e86f0dc1b63486505a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1fe3bc738cf)) (.fork (leaf 0xde1ac3382f) (leaf 0x147e88288))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xe35bf37c)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x17a2ec5a8b3)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x114e22442)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0xda1341680d)) (.fork (leaf 0x13a2444688b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xc214427849) (leaf 0xfedf63ea)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x120810)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13e84c)) (leaf 0x1101df))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 11 3 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 2 4 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 32 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 14 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 28 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 22 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 37 0 (by decide))⟩,(bitC h 46 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1d21a432849) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xd45a1246)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xda1ac1682b)) (.fork (leaf 0x1a224446889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x107607262)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ea1d432835) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x12a8a4)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0xb4d62234)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11ee36270)) (leaf 0x1be36c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1da1b43284d) (leaf 0x145683286))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xe0dba24c)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x2b3))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x13583a)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x18620c21803)) (.fork (leaf 0x19224444809) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xfbdf025c)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x11f80e)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x2c43883906a0cc18c21022) (leaf 0x12de54278)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 10 3 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 24 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(inc h 1 3 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 31 5 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 13 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(low h 49 [51, 53, 57, 33, 17, 113] (by decide)),(inc h 35 7 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1d61ac3182b) (leaf 0x13f677282))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xdbdb024a)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x20238440861)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x10d613266)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x87)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xf3de0258)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xbdd742e6)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x126645274)) (leaf 0x1ba36c6a85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xd212422809) (leaf 0xe65c5250)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1a233c668cb)) (leaf 0x1ba2f45089d)) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x117e2826c)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xbe15c0f817)) (.fork (leaf 0x15e2444788b) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xc214426849) (leaf 0x101dfc260)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x121892)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x1346614c0)) (leaf 0x1ea3a4728c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 12 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 19 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(prev h 3 7 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 33 6 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 78 [80, 94, 110] (by decide))⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 23 3 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 37 6 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xe21a432849) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xd259d338)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xea1941a825)) (.fork (leaf 0x14224447889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x105e04262)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xfa1d432835) (leaf 0x1468dc))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xea5cd252)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0xb2d5e2ba)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x138840)) (leaf 0x1ba36c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1da3ac6686d)) (.fork (leaf 0xda1ac2682d) (leaf 0x1438d6))) (.fork (.fork (leaf 0xca15424845) (leaf 0xdfdb824c)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ba3544e895)) (.fork (leaf 0x1762744d893) (leaf 0x1578fe))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x11161b268)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x18624c41803) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x12e8ac)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0xc357f2fc)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0xd619431843) (leaf 0x12be50278)) (leaf 0x1c237c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 9 6 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 24 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(prev h 0 6 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 13 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(prev h 5 4 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 35 3 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1d632c5586b)) (.fork (leaf 0x1d61bc3582b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xd9dac248)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0xbe16c2784b)) (.fork (leaf 0x10f195) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1338b6)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xf1ddc256)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xbbd702de)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x124e42274)) (leaf 0x1c23746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2023c4768e9)) (.fork (leaf 0x1de1bc3584f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xb212423809) (leaf 0xe45c1380)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ea3946a8c5)) (leaf 0x17a2844e895)) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x1368bc)) (leaf 0x1be3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x7a0d40e815)) (.fork (leaf 0x19a2b44688b) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xffdf83ee)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xcad8e240)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x13365f4bc)) (leaf 0x2023846f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 11 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(prev h 3 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 33 3 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 14 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 78 [80, 74, 94] (by decide))⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 22 6 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 7 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 37 4 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d239c728a9)) (.fork (leaf 0x1d61bc3686b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xd5da4346)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1722dc1c837)) (.fork (leaf 0x16625c49883) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x10960b264)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xee19c2b837) (leaf 0x1478de))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xee5d5254)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xb6d66234)) (leaf 0x1be27c4b88f)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1398c2)) (leaf 0x3e86f0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1de3ac738cf)) (.fork (leaf 0xe21bc3384f) (leaf 0x146685286))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xe25bd24e)) (leaf 0x17a2ec598ab))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1b627c4d893) (leaf 0x2bb))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x113e2043e)) (leaf 0x1ea35462855)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x19222424809)) (.fork (leaf 0x11e23445883) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xfcdf23e2)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xc758723e)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xd219431825) (leaf 0x12fe5827a)) (leaf 0x1be36c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 10 6 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 25 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 1 7 (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 14 3 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 28 4 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 21 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(inc h 6 5 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 36 4 (by decide))⟩,(up h 111 [109, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e23b4758cd)) (.fork (leaf 0xe21b435865) (leaf 0x14167b284))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xdcdb224a)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023c440871)) (.fork (leaf 0x1b22644b889) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x10e615266)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x6704e)) (.fork (leaf 0x1021fc3783f) (leaf 0x159eac556))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xf5de4258)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xbfd782ee)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x13b8c6)) (leaf 0x1c23746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1021c437851) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xe75c7250)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1de3ac678cb)) (leaf 0x1ba2f44e88d)) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x118e2a452)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x102dfe3fa)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xced96242)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x13f8ce)) (leaf 0x1da39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 12 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 19 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 4 4 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 15 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 78 [70, 94, 110] (by decide))⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 29 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 23 5 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 8 6 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ee39c638a7)) (.fork (leaf 0xd219c32829) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xd1d9c244)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xda19416825)) (.fork (leaf 0x19e2bc4780f) (leaf 0x14f86e))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1318b2)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fa3d4798d5)) (.fork (leaf 0xf21d42a835) (leaf 0x14d693524))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe95cb252)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xb1d5c2b6)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x11be3026e)) (leaf 0x1be3746d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xfa1b43584d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xdf5b724c)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1da3345688d)) (.fork (leaf 0x17627c4e89b) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x110619430)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x640a813024043084)) (.fork (leaf 0x18622c41803) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xf8dea25a)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0xc2d7e23c)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xce19431843) (leaf 0x13c848)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 9 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(prev h 0 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 30 6 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 13 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(inc h 5 3 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1de3b47586b)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1418d2))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xd8daa248)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xde19c27847)) (.fork (leaf 0x1aa2744a815) (leaf 0x153876))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x10ae0e264)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023f4768bd)) (.fork (leaf 0xfa1ec3585b) (leaf 0x148860))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xf0dda256)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xb9d6c236)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x13a844)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1de39c678af)) (.fork (leaf 0xfe1bc3582f) (leaf 0x148689510))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xe3dc037e)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x17e2ec5b8b3)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x115623444)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15a2744688b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xff5f73ec)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xc9d8c240)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x132e5e27c)) (leaf 0x2023846f8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 11 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(inc h 2 6 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 14 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 28 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 22 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 7 3 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 37 3 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f23a4738e5)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xd55a3246)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1622bc1882f)) (.fork (leaf 0x1a228448889) (leaf 0x151872))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1328b4)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ee3cc738d7)) (.fork (leaf 0xfe1dc33837) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xed5d3254)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0xb5d64234)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11fe38270)) (leaf 0x1b634c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e23bc738af)) (.fork (leaf 0x1da1b42682d) (leaf 0x145e84286))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x12781e)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1de39c578a7)) (.fork (leaf 0x1b62744d81b) (leaf 0x2b7))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x11361f26a)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1322240c809)) (.fork (leaf 0x19226444809) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xfc5f13e0)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xc658523e)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x107163) (leaf 0x13d8ca)) (leaf 0x1be36c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 10 5 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(inc h 1 5 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 31 7 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 28 3 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 6 3 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(bitC h 48 0 3 (by decide)),(pinD h 36 1 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1d61ac2582b) (leaf 0x1428d4))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xdc5b124a)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xda1ac32863)) (.fork (leaf 0x13225c4a889) (leaf 0x15587a))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x10de14266)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x5d03a)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xf4de2258)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0x11d88a)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x126e4648a)) (leaf 0x1ba36c6685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x108a0f) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xd214424809) (leaf 0xe6dc6250)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1da3ac668cb)) (leaf 0x13a2544681d)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x118629450)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xee15c1b817)) (.fork (leaf 0x15e27c4888f) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1025fd3f8)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xcdd94242)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x134e624c2)) (leaf 0x1ea3b4728c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 12 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 19 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(pinD h 4 1 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 33 7 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 15 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 29 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 23 4 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 8 4 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(prev h 37 7 (by decide))⟩,(up h 114 [118, 122, 98] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf21a432849) (leaf 0x140850))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x123816)) (leaf 0x1da2f4568a5))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xee19c1b827)) (.fork (leaf 0x14224446889) (leaf 0x150870))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x106605262)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xea1942a835) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xeb5cf252)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x11a804)) (leaf 0x1be2844f897)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x11de34270)) (leaf 0x1be36c698cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0xfa1b43284d) (leaf 0x144e82286))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xe05b924c)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1762744d88b) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x111e1c268)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x12620c09803)) (.fork (leaf 0x13224444809) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xfb5ef25c)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xc4581300)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x12ce52278)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 24 5 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 31 3 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 13 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 27 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 0 (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 21 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 5 6 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 35 5 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1d61ec35863) (leaf 0x13e675282))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x12589a)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x154878))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x10ce12266)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x85)) (.fork (leaf 0x104a07) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12c828)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xbcd722e2)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x125643484)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2023c4768b1)) (.fork (leaf 0xde19c2782f) (leaf 0x14968b514))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1288a0)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1de39c678c7)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x11762726c)) (leaf 0x1be35c63857)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xea1541a815)) (.fork (leaf 0x15a2744680d) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x130830)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xcbd9031e)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x133e604be)) (leaf 0x2023846c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 33 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 29 4 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 7 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 37 5 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e23a473869)) (.fork (leaf 0x1d61ec3686b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x124818)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xba15426845)) (.fork (leaf 0x1a62cc49883) (leaf 0x152874))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x109e0c264)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1021e43b869) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xeedd63aa)) (leaf 0x19a31461845))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xb7d68236)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x121e3c272)) (leaf 0x3e86f0dc1b63284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1de3ac7386f)) (.fork (leaf 0xfe1bc35867) (leaf 0x144858))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xe2dbe37a)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1b627c4d88b) (leaf 0x2bf))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x114621440)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xba1340e80d)) (.fork (leaf 0x19623445883) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xfe5f525e)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xc7d8830e)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x130e5a27a)) (leaf 0x1be33c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 25 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 2 2 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 32 4 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 14 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 28 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(prev h 6 6 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 36 6 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xe21b43582d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xdd5b324a)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x2023f44087d)) (.fork (leaf 0x1b22644a889) (leaf 0x185703604))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x134838)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x79072)) (.fork (leaf 0x2022043c841) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x12d8aa)) (leaf 0x38c358670c818e30843046))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0xc0d7a2f2)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x10aa13) (leaf 0x128e4a276)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1021c434851) (leaf 0x14c691520))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xe7dc8250)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1378be)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x13e26c0f81b)) (.fork (leaf 0x19e27c4788b) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1035ff3fc)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x122814)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x136e6627e)) (leaf 0x1ee3bc748e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 12 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(prev h 4 6 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 34 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 23 6 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 38 4 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ee3bc738c7)) (.fork (leaf 0xd219c32849) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xd159b244)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x7a0d416825)) (.fork (leaf 0x15e27c4780f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xae15429843) (leaf 0x131832)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fa3d4798e5)) (.fork (leaf 0xf21d432835) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1298a2)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xb155b2b4)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x11b62f26e)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xda1ac3282d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x18a19422843) (leaf 0xdedb624c)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ba3344e88d)) (.fork (leaf 0x13e2744d88b) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x110619268)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x2402803004003004)) (.fork (leaf 0x14622c41803) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xf85e925a)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x11e88c)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x12a64d276)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 9 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 0 3 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(inc h 13 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 34 7 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d239c54869)) (.fork (leaf 0xf61bc3582b) (leaf 0x141852))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xd85a9248)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xbe15c27847)) (.fork (leaf 0x1aa2744c895) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x10a60d418)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x110a1f)) (.fork (leaf 0x1021e434839) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xf05d9256)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xb956b236)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x12363f272)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1fe3bc738af)) (.fork (leaf 0xfe1bc3584f) (leaf 0x148689288))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xe3dc024e)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ea3cc5a8b3)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x11562326a)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x19a2444688b) (leaf 0x14c868))) (.fork (.fork (leaf 0xe214427849) (leaf 0xff5f725e)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x120890)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x13e8cc)) (leaf 0x2023846f8dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 11 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 2 5 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 32 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 14 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 28 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 22 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 112 [111, 110, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1d21a432829) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xd4da2246)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1622b41882d)) (.fork (leaf 0x16228448889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xba15429815) (leaf 0x10760740c)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fe3dc798e7)) (.fork (leaf 0xf21dc2b837) (leaf 0x15069928c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xecdd2254)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0xb5563234)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x11f637270)) (leaf 0x1b634c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e23bc758af)) (.fork (leaf 0xfa1b42682d) (leaf 0x145683504))) (.fork (.fork (leaf 0xae12423843) (leaf 0xe0dba372)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1762744d81b) (leaf 0x2b5))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1358ba)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x12222408809)) (.fork (leaf 0x15226444809) (leaf 0x14b866))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xfbdf03de)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x11f88e)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x103163) (leaf 0x13d84a)) (leaf 0x1fe37c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 10 4 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(prev h 24 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(inc h 1 4 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 31 6 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 13 7 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(bitC h 48 0 1 (by decide)),(pinD h 36 0 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1d61ec3582b) (leaf 0x142854))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xdbdb035e)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xd219c32863)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x10d613424)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x4f01e)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xf45e1258)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x11d80a)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x126e46274)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x10116f) (leaf 0x14585a))) (.fork (.fork (leaf 0xb214424809) (leaf 0xe65c5388)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ba36c668cb)) (leaf 0x17a2744a88d)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x11862926c)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x13e25c0f817)) (.fork (leaf 0x19e2444788b) (leaf 0x14d86a))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1025fd260)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xcd593242)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x134e6227c)) (leaf 0x1ea3a4728a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 12 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 33 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 78 [74, 70, 94] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 23 4 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 8 3 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 37 7 (by decide))⟩,(up h 114 [116, 122, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xe21a432829) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xd2d9e33a)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x7e0dc17827)) (.fork (leaf 0x1a224447889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x105e04406)) (leaf 0x19e32c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xfa1d42a835) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xeadce252)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xb355f2bc)) (leaf 0x17e2844f897)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1388c0)) (leaf 0x1ba36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xe21b43282d) (leaf 0x144681286))) (.fork (.fork (leaf 0xca15426845) (leaf 0xdfdb836e)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be35c4f897)) (.fork (leaf 0x1b62744d893) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x11161b434)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x11620c05803)) (.fork (leaf 0x18628c41803) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xfadee25c)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xc3d802fe)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xd619431823) (leaf 0x12c651278)) (leaf 0x1c237c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 9 7 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 24 4 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(prev h 0 7 (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 13 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 21 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 5 5 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 35 4 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xf61ac3182b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x12581a)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xde1ac2784b)) (.fork (leaf 0x13e2644b893) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x10c611266)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x5)) (.fork (leaf 0x102a03) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf25dd256)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xbc5712e0)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x125643274)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2023c4768d1)) (.fork (leaf 0xfe1bc3384f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xd212423809) (leaf 0x128820)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1be35c678c7)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x116e2626c)) (leaf 0x1be3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x13a2540e815)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1005f93f0)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xcb58f240)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x133e6027c)) (leaf 0x2023846c8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(forced h 1 0 (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(prev h 3 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 33 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 29 3 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 22 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 7 6 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 37 5 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d239c72869)) (.fork (leaf 0x1d61b435863) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xd65a5348)) (leaf 0x17e2bc5388f))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x20230440841)) (.fork (leaf 0x1a625c49883) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xba15422815) (leaf 0x10960b414)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xee5d53a8)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x11b806)) (leaf 0x1be27c4b81f)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12163b272)) (leaf 0x3e86e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de3ac738af)) (.fork (leaf 0xe21bc2782f) (leaf 0x146685508))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xe2dbe24e)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1da3ac568ab)) (.fork (leaf 0x17627c4d88b) (leaf 0x2bd))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x11462126a)) (leaf 0x1ea3544a855)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x7a0b40e80d)) (.fork (leaf 0x13623445883) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12f82e)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xc758730c)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xea19431845) (leaf 0x13065927a)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 10 7 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(prev h 25 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 32 3 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 14 4 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 28 5 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(prev h 6 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 36 5 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e23b4758ad)) (.fork (leaf 0xe21b43584d) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xca12422843) (leaf 0xdcdb2362)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x2023e440879)) (.fork (leaf 0x1422644a889) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x10e615428)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x6a054)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x12d82a)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xc05792f0)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x128649276)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1021c437831) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe75c738c)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba36c6a8d3)) (leaf 0x17a2744681d)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x13783e)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xbe16c0f81b)) (.fork (leaf 0x15e27c4788b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1035ff260)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xcf597242)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x13666527e)) (leaf 0x1da39452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 12 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 4 5 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 34 3 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 15 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 78 [70, 94, 14] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 23 6 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 8 7 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 38 3 (by decide))⟩,(up h 114 [118, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ce31c53867)) (.fork (leaf 0x1d21a433865) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xd1d9c336)) (leaf 0x1da2b45582d))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x15a29416825)) (.fork (leaf 0x12223c46889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x105603262)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xfa1d432855) (leaf 0x14685c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xe9dcc252)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0xb255d2b8)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x11c63126e)) (leaf 0x1be3746d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1da3ac668ad)) (.fork (leaf 0xfa1b43582d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xca13424845) (leaf 0xdf5b736c)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1de33c5788f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15787e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x110e1a268)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14624c41803) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xf95eb25a)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0xc357f23c)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0xce19431823) (leaf 0x13c8c8)) (leaf 0x1c237c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 9 5 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 24 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(prev h 0 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 30 7 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 13 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(inc h 5 4 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1d61bc3584b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xd95ab248)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xa213c2684b)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x10ae0e41a)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1488e0))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xf15db256)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xba56d236)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x13a8c4)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1de39c6786f)) (.fork (leaf 0xde1ac2782f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xa212423809) (leaf 0xe45c124e)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1ba354668c5)) (leaf 0x17a2744d81d)) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x13683c)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xde13c1780f)) (.fork (leaf 0x19a2744688b) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xc214427811) (leaf 0xffdf825e)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xca58d240)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x13365f27c)) (leaf 0x2023846f8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 11 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 2 7 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 14 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 78 [77, 94, 14] (by decide))⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 22 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(inc h 7 4 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 37 4 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1d239c728c9)) (.fork (leaf 0x102169) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xd5da4246)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x720dc1a833)) (.fork (leaf 0x1a22c448889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x108e0a264)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ee3cc738b7)) (.fork (leaf 0xfe1dc2b837) (leaf 0x14785e))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xeddd4254)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xb6565234)) (leaf 0x1be27c4d897)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x139842)) (leaf 0x1b632c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xe21bc3584f) (leaf 0x145e84506))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x12789e)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1622bc568ab)) (.fork (leaf 0x17627c4d893) (leaf 0x2b9))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x113e2026a)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x15222414809)) (.fork (leaf 0x1922a444809) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xfcdf225c)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xc6d8623e)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x12f65727a)) (leaf 0x1fe37c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 10 6 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 25 3 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 1 6 (by decide))⟩,(up h 79 [77, 75, 111] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 28 4 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 6 4 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 36 3 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xdc5b1360)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1d239434865)) (.fork (leaf 0x1422644b889) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x10de14426)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x6604c)) (.fork (leaf 0x1021fc3785f) (leaf 0x159eac292))) (.fork (.fork (leaf 0xde14427847) (leaf 0xf55e3258)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xbf57723a)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x13b846)) (leaf 0x1fa3746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1021c437869) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe6dc638a)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1be36c678cb)) (leaf 0x17a2744a81d)) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x118e2a26c)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x4207c0e81b)) (.fork (leaf 0x19e27c4888f) (leaf 0x168eca592))) (.fork (.fork (leaf 0xc214426811) (leaf 0x102dfe260)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xce595242)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x13f84e)) (leaf 0x1ea3b472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 12 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 19 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 4 3 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 15 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 23 5 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 8 5 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xf21a432829) (leaf 0x1408d0))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x123896)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x620bc1682b)) (.fork (leaf 0x16224446889) (leaf 0x1508f0))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x106e06262)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ea1d432855) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x12a824)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0xb4561234)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11e635270)) (leaf 0x1be36c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x10f1ed)) (.fork (leaf 0xda1942682d) (leaf 0x144e82502))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xe05b9370)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1b62744d88b) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x111e1c436)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x14620c11803)) (.fork (leaf 0x15224444809) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xfb5ef3dc)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xc4d82302)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x12d653278)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 24 6 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(inc h 1 2 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 31 4 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 13 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 27 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 21 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 5 7 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 35 6 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1d61ac3184b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xc611421803) (leaf 0xdb5af24a)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xb215c2a853)) (.fork (leaf 0x16e27c4b893) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x10ce12422)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x7)) (.fork (leaf 0x10817b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x12c8a8)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xbd5732e4)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x125e44274)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xfe1bc2782f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xb212422809) (leaf 0xe5dc4250)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ee39c6b8c7)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x11762744c)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x7e0dc0f817)) (.fork (leaf 0x19a2744680d) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1308b0)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x121812)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x13466127c)) (leaf 0x1da3a4728c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 12 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(forced h 2 0 (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 3 6 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 37 6 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f23a473869)) (.fork (leaf 0x1d61b43584b) (leaf 0x13be70280))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x124898)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xda19426845)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x109e0c416)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1021e43b839) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x12b826)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xb8569236)) (leaf 0x1be27c4781f)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x12263d272)) (leaf 0x3e86f0dc1b63484d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1de3ac678af)) (.fork (leaf 0xde1ac3384f) (leaf 0x1448d8))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xe35bf24e)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x63e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x114e2226a)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x13a2340e80d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xfedf625e)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xc8589310)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x13165b27a)) (leaf 0x3bc3f8700df1ac3384f05e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 2 3 (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 32 5 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 14 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(finish h)⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 28 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 22 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(prev h 6 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 36 7 (by decide))⟩,(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da3ac728cd)) (.fork (leaf 0xfa1b435865) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xca13422843) (leaf 0xdd5b3364)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023fc4087f)) (.fork (leaf 0x1b22844c889) (leaf 0x15687c))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1348b8)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x2102202402803004)) (.fork (leaf 0x20220438841) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xf75e725a)) (leaf 0x1101c7))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0xc157b2f4)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x12964b276)) (leaf 0x1fa3746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1021c428831) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xe7dc838e)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1be36c6b8d3)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x11a62d26e)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1422741081d)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x103e00260)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x122894)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x136e664ca)) (leaf 0x1ee3a4738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 12 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 20 3 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(prev h 4 7 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 34 5 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 23 7 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 38 4 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c4c4b887108a0f19d413f44dd916a17bc33344db8e961f343d044d98d0a198a26bc75304dd135636a882e89a722e4168892505990b4616888b884ff1ecc2a8857e84f309fc13c826c89a30f8c1f480cf080609c225cc28b0971133e4458876899b174430f44cb869a0d2413844c98012218444988a8898f22f4440888f0985131638a896d0e31130e43c88bc89831c9438f8272897f1f143e788c8897b1eb43d288c889730a0c13644b78ba2172a25ac62912aa188a259c0f301ea09c2257c7370e7609ba254c1f5121a07c2251c71711710eee1d783bb0e6a1e7a250c2d705ba09c224fcd4f1abd0d6e1ad8ba2893b0d6c5d0447f86b62e7a23ec35b173911ee1ad8b9a85c70b8c55c447985c62ada23bc2e3156911d61718ab288e70b8c55842ed85da2aaa238c2ed155111ae1768aa688cb0bb4552445985da2a8a17ec2fd1519112e17e8a8a887f0bf4544441d85fa2a1a20bc2fd150910560058a7c881b0d6451343fd86b228921fac35914450fce1ac8a2087db0c445024345868a27d21efc34513e50d4e1a989e686c30d4c4f242f993ae0d8417c89c887af0d844e243d591621af21e9c8ad0a4d017e457805e87a31e6c4bb879e877f225435c8808877b22cc05083b301c90e5644a887487271d2c3e68798870f0c3c13640ad815a09b21bac0e911650dbe5db8bb904c71aec13188b886b72e5c0008b98805722cc072802b01d50d5602d88b8866f22dc155806905650cd64fe89ff01210bf6540829715050bb654f85d715410ba6547890715210b8e55682b7155d0b1e2a988b481c729b453588ff1481037e52a80df14ad002e0058a6714aa295c0ed800b06ae0d6453380e3142e289c51c800b06b20c4453380e314d229345278a41146a28941b78a1483b728ac47e8a2c81c7295c52a8a0d11e6283a005c37501c60d64514835714360d54505834513f6076c17182e905da0bf4163800b1aba356c4c5400b80162662163c2c7134d0bf619a89b085db0bf44df42e985da273a171c2e313bd076e19b89ec81c70d641ab8311068a0d4c51e8a3f145628b45138a17143228345078a0713ea279c07182f905d2271c4e489c3136e076c4da40e393ae27444e980e306b50dd61ac8357062229445298a4106ce28e45138a1906df28144fe88eb13fd0d9e5208a2b11f228b21b0c361136609d44da436185d226da1adc59511650d6650e82a3143d0d5e188835514110c461ab835906220be417489d913b6274c4e389c9138626dc0ec89b486b30d4c4f44357868a27da1aac35506a60cdc4f54355868a27e21a9c9e10006278a1a2c9ef04ee27c219bc2e306222772171c2ed05c62732176c2fd05da26f217ec33505fa26ba19ac335066e356c6ac8988866f002c4cb4335858e2692188c2e305f2272a171c2ed05c626ea176c2fd05da26b217ec2fd062235646ab89868623002c4ca42fd858e268a17cc2e305d226e2171c2ed05c626aa176c2ed05f2355c6aa898485f3002c4c942ed858e2682174c2e313520ba41768d531aa22602176c00b131d0ba6163899c85c70b8c1748d551aa6260a174c00b13210b8e4cf82c7915e266a005c8ab13190026004893f00150b16004893d00150b0e004893b00150af6004893900150aee00489310015001e004891b0015001600288d9000d0ade00288d7000d0a8e00288d5000d000e00288d3000d000600088d100050a5e00088cf000509de00088cd000509d600088cb000509ce45888ad118909c645788ab118509be45688b1118109b645588af117d09ae450800a84d321b4005426790d6002a132c8690015095e3f4800a84a71f9c005424f8fc6002a121c6cd000d08ee365800684731b1c00342358d86001a119c6c1000d08c62ec8006845f1724001422d8b8e000a115c53b000d08a629b800684371474001420d8a2e001a104c50d000d07a6284800683cb141c00341dd89ba000a0edc4db0005076626c8002837f001c26b8004836b001c26a80048367001c26980048363001c26880048327001c26780048323001c2668004831b000c26580008317000c264800082d3000c263800082cf000c262800082cb000c261800082a3000c2608000829f12e4004414d896a00220a5c4a3001105262508008828f11fc004414588fa00220a1c4790011050623b8008827f09dc002413d84ea001209dc273000904d61388004822b09bc002411184da0012087c26b0009043613480048217099c002410984ca0012083c23500010416119800081f308c400040f7845e0002078c22d00010366115800881af08a400440d582a20012069c14f000903460a68004819f052c00240b7828e001205ac145000902ce0a180048163050400240af827e0012056c10f000102ae0868000815302dc00240a7816a0012052c0b30009023e058800480fb02bc0024079815a001203bc0a9000901d6053800480e70294002407180fa0002037c079000901b603b800480d701d4002406980e60012033c07100090196037800480c301b4002404b80d60012015c069000900a60338004804f00ac0004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x22ca28fc2770a3d16962d488b28b47168c459443f8b4a22ca1fac66311690d4e32f88b483b7002425d40c1887e030453a80e314d629b453b85b514ae296c522835314560b1c51640c18f1e0fd452b8a5503b60fd452a878f01820d4c5238a2f07e61cec19a83df06c21da41eb89c111be270a0edca41148a076c1a940c19456030451647dd916a19844ae86648fb322d433a862c8f831ebc2a883d08f770a4414c826c8f6322f444b864b0d9d1eb606480c704d914d627585348f4f22cc111805501c918ce576863315dd18be1e5826c81d703ac45944df84ea1b5c27f84de846312d4118862f04e50b3645c82c9059a095403682708f4b216c3cbc83112ea20aa3b4c76913a90fd61fa8a5e8a3b147469147958a3a34823c7c3f514c10cd619a8a008e771cec508478d82ba057c1c3478b90a220c2352c8b7007601bc15643ed83f607e445b8271048e1a941594289850a0a2413d83ed10551e0e050822303d51c1638288b68f03074448481d48eff341442e8d068efb303416f8c0e8e5b09dc185872c8cab2cf432a8b3e8ef70c441dc85a18b42039a3bcc02b04e11dde45b82ab02220ab23bac6f305261e6a3b9c641035e09cc3b8c00504e11dbe5be831116f51dae5a48b4b167a2cfc598891916511d066068727181d0abe15788b68d131a1432f45f18abe197a234c46910ce22e22f5c8b705662374157458984960c922b2c4cb082b0c041c4832c8807135c1e843fd90be1a7441543ed90be22e21b3c24b091a0f8a1acc24708060f921abc5eb0be209ba188c68911690b3e16788b885fb1804301826e85db09d426f42e98bfa17d413742e38e821cf413740df86960d1c46340dd981a0bbc607400b85d21dac17182ed068a2a7417e83fd07da002c188835706b229f45358a7f14560d9c06e8a2d14da15944ff40dd940a286406f8a2d145629b45358a0d141e03742c488b281bf289c50a8a251476293406f8a6287db0fb451a841501c629221fec41501c60ff45268a65001629fa3b5c605158d0ba656c8ad70ed60ba4564476b868a2a64238847908971814562434588961dac1fa8a65068a0ff4527476b94f60fd452f8a5514ae29e4536890114d50fd61a28a4b14920d9c1a9c2f914610d1617c83ed146d0be61fa876b0ede0d141a9876905f11dbe19a8a028ed71cec50947698ed222cc4e9850313a11da64e8805d13a51d9e5c4800717151d965e28005178d1d8e5e986f317a91d863b088b319320ee464b4761992e0ed464c475f99fa114467f475d9a7e0b146a0440d9a8e00246a443fd87da28ec206873b06ae285a1f6c3fd0eba0cd41f6475d8e762852302cabb116a181455e474389ae09bc372879889a30f0c268473b941a028c507473394d629b42e085bb04e5010e27788ab00851cb6042807e8e4b0c0c11e832c854b0a9c152832c8e4709cc390c2a304e11c7e12d8291046d1c6e45e873f08891c66375850e8e2f0004140823f046d1c3e418897910591c2e3a385210a3d08363118231041a09ca118c61f0462188a381c2ff05ea09c222ac8b708aa0cda380c8b700760bfc15646fd89321b6437cc0b30def026413846d9826219c2367c8bd10ea25f443c4387861a0e1a366c07300ee073a365c82d12be20ca364c8bd112a21d2086c339021a0cfa363c8b30b4a08a42d7c5af04e51a9645b81f703f207f413882f10d4a231a362c1b7037209b2222c88710f510ee21d8445118d1b0e47681d28d830564090819902fd1af60fc812103a91aee01e80da8d4f04dc0f546a5916e10ec17982b28d4706e403f469d8dce1bb4137469388860f241f1468f88061014138468d8e5a1ccc13942299166169411485a28cf71284156467183f207ca059c1eb03e202cc334c1fb04e1194e2de85bf1191192640c88151026205c13985b70b722322322cce31036339231fc1cf11d2074a228c451109222da31dc1230a151716202812307cd14163e387d31191017602e85051171170e2e185c5119118de290857e8c6b02c413844d78eaa135a316c8b50bd2193c330462b8db609ba310c7530c4118a6692849b1a4d188636d879a8c1722d433a860a8c2f151c3d1454b8a961d543cd4613916a1a0c32586648c2319d4330460f8dba20b2305c8b50bc61514303c6850cc5177e34e85dd891a0c922edc2cd117117665798b088ba72cf40ff8b3e8b9b16c42d985388b2f1f543d1458d8b1a165c2c245c78ba6171a076c0ed1165142635c88650a1115063d985408b93120c0e945c7912e167e405896d101d16662f485cd0b95165668682bd1a1d15ae3d9856a869f31741a78c5e8b17338c6728821104609ca077c0ef116503a645988ef01d115d66188c448ae7329415d8ca68adf217c41a453d9a5214f22b5c6d30a1d154e45a85510cc915062a886d30f3914fe45c846705990b0e1618d328a7b0b0c698453b902a204c46443b58fba0ed445c45399126223c46445378ea6146229ac6750a8a1602299c8930d1622a2293c5ef106114962a8879e8a470ca4490832a880f338c2038ce48a3b34742478d1e858734b41618d2e8a371b6c3a986930d21145e3d985470fb2145a28ac8b30a02145228cc6510c9e09ba28bc6df0f3914463a885108a2b22cc34285450b45144e2f388348a231d3c137450f8a8e1f543ce450d8e421c8c464450b87ca24841f345099172)) (q (ReplayFast.packedGroup 6 0x9b4362811291e7205c40c8272819f092c1f183e9019e1592478c19d00761fe2475c8ed065523a60f988f503e9123e24785a882c717bc4208834818b0a14062816291bf1a7c348462f879218ba10fc21f044a231a46ec127089e092c1b3893307c119fe33f866d0cc5236e11e823691b3048c0bf48d7916e00d445148d5848208da469c199033a132a468c15b06a5233e2278127119b05dc4878178919706640ce8270918b023419248c387560e02451c8b70496113c155470f8bde211c387463b813e020c31d486d842e184a42ec03b033a05f242ac213023605e2425c8bd110e16a20b1c03302c61faa424c5570a3d0a6e14d829d04d9209e35987f4904b1bc43cc47b5873a1ed445b481b98d60d3a40ac8b50bee158c1a948139986335223bccb7191a11da403cc6318ed1f8661c8c4c8fbf304c614477397ce2ff23b3cbe718051d8e3b387628edf2d0c5ab476996862d723b2cb1916591d8658c8b3288e711cc584427984f22b923afcacd15c91d7613c8ade8e772b3456f47238e761c8c42e8cb88e771d8466247238c0a11dc42a8c8e8c0b11ec4258c7888f710744248c64883b10744138c4e883b10744128c3a883b0f5c40d8c2a87af0dbc3b78c1486df0dbc3b28bfe86df0dbc1eb841d08f62eb21b7c36f17d10f5e30283d7102a2dba302c60510262d62302c605100e2d12302c6050ed22cba302c6050ebe2c6a302c4730eba2c2a239c4170c0a2bd220bc27908e62b8213cc459082e2b3a016c00f001a09d402b827900591afe1da87de85ff0bfc394872b05ea1c8a351c639034e1dca2ccc8b50bee1a142ad865e8b2b0a5c3278598895b228c3f044ab91461afa031c4ad00c50116255804485f30be4436436185f2296c1b0873b14e5116617c84590d46297228ec5950a3921a62ca886890cf219c43448c199be33c245fcce119dd22ee66f8cee916332fc66848af997e333a456cc8308fd22ae62c8c709153316c63748a798b231ba452cc31188d22866048c1e913f302c60f489d98163082446c47517e50d6e5b1835a91132d941ad488196762d3243ccb3b169d21d65888b248017002c580486f80162bfa436ca5b08b10be643682f9146521b65178a46881b34dc20644799a6a1032238cd371a75112e69a8d3a8183030457443b981822b9a005c0c100162baa1a2c3b915a10306436844b08f211c40608345153521b61dc8ad490d70ee4569440d9a721032161cd2b0585147668d851c90d3346428e47959a2e1e522caccfb0b29219e67c8594893b33dc24e486199ea12723b0c85d196911fe64a847e88fb324c23e4573992215cc3b08c9e8ae715cc656485d90aa21746458761193521762b98ca890ab31d4425cc611093312c413cc37104b309c40dcc110edf2fec3b2c36f17c911d65d9847488d72ec42354465975e11923b1cbab08390dbe23d87630eca2ea41b78bba8ecb1d945e447638ec62f5a1adcb7706b50fce5b983f287bf2dc41ef476796da0f5a23dc81508f61d9c5b5876f16fd1d9e3b38b8c902b2d54409cb41100f2cac3b4cb170ebf2c1c3aecaf10c0b2b74239c417159511665388360882f1cec302847308b22a4c53784168c0b181455f473b94b21a8e5178a42866b270c19a449f93820cd2206c49f081a1d746a2440d881a353224fc49f0d461d746a146a3881a352a2cac5951a161d7c68145958b2a344a24ec49d1a121d7c680449d8b2a344223fc47f0ec2328a23fc573196111f623e8761194111f62b98cae88ef11dc3b08c9c88ef15cc655447588ea11dc1b78bc288ef1d945e844758ec62f7a235c46b08ea0dbc5e044758eca2f3a235c76317b91196232846b06de2efa235c765179911963b18bda883b1074232836f177911963b28bca883b1d8c5ec435b86b610743b78b86883b1d9c5ca43f3893a0fcc3b78b8487e71d9c5c943df88fe0f7c3b78b8287bf1d9c5c843d788fa0f5c3b78b8087af1d9c5c743b9877211dc0608a9708d50ee63028ac286c30d8423a8465083a2a521b0c60515810cd61f9873b066a0f7c1b083d70ed10ed61da83b91165058613b809b0d45044e14b81610266044a348c0010dca1ad43484803858a229a38fc8b50d0a17c205dc0010e3d01fe13b80bb013601fa385c5f111691b0e13b870a8ce307e409086c30d79194e13b809f00fd18ee13b86a2880b101431d4445888a22f2324c12d0ce118de40988150ca61922299c5490c6d142628488b88a37000428d4009801214ca146c28504fa0a341c988b8896f0a5c25b44bb88c600241d684a7097520061a188f10679010e02188b68fff16044a485868ffb1e6c4a987a082a7044409e83e4825f0adc202812f0332048c0a947f982f6240c0be40e981d203b2331c663116902e615180b88feb000434842bd857a21ba388c711117112c616284b08ccb199445a46618cc222d2264c7d3099108de00082368e131c2445b47078e0e22da262c4c511711c4e38988b88e2b1c5445c47ef852e044a1e0c2bb07811fb613b807e85570aac45b47eb84ea00b2154c2a9116d120615e848080f7000c03d45cb852e172a165c2cb11710ace15988b685630ac445b42ad855a22da3f4c2c5114d0b4e16988b885930b2445c47e790f222f23f2c00911511f8e43a88bc8ccf199c45a478f90f622f22d4c8771179039e07388b281cb039445945a78b4e) (q (ReplayFast.packedGroup 6 0x15562aa8a1689b70e4c4a784da949b1eac45b47a18f42253c3cc4a4b8f9a22e24bdc4b312f519a60fc866894931d243a6826e89a3123412484d093671eac39f89b30c4209ba523c8f3101d248e45c82cf1246176a46ac25b060623524d8c73f1361179627f85e509ca0bb2522c7b309d61602521c73f0f5e1e6a353c4990d4d136626c88b49437286c3cc491d916e0abc48e82ac8b1322dc220867a835b1ed43d987af116e16220d4c1a9035a231a001c41104e220840014a3f8eee1a94138479f8f6a1e7a51ec549199528ee310879b0dc2146251cc24504e128de48e8328946b158c2b0826e91ef039447b80e694670cfc491833c8c6b05fc033863494631b944ef4a2f916a243c3084a2980b614fa513c26304c22556408895510152896050833e944701440744a1f8892287a510c5db05a211a41318808943f00f40bc467b916e09f433d4003800609ca50ec6b70fe9286e375874291df07cc47781ee9433154450bc7b30f35284636d88fe904b1e644128a10942b216c5074a138de228463778518941f1b7c4cc4a0d908e20d2503c3110d02281a505c865077d282613786b70db61fd2503c0a103d5281648d8352940702d4138450789d6141a500c21714011aa6035806502f9146e354851a9403046c03349ff8142039a4fec08b065127ee1ba807501c927e65fb88b9182e30643a08be30ee515662ac896893ef225c3f144398872115a0d7caed15de069c0d7827091d70ecc392c0a1067116be181823d11d61c922d6c5ad0b5d27d645b824b08820aaa05bc179016e05ea4f9c6d313e31ecc3ce49ef916e091415949ed8a0210fa46dc30304be236a4f5c6e913bd27a6220836693cf091c1f049e5814a01e40e544e98ab617b427e84e893c70c4434081f293c3278419149bf811a26fc24689e1925e0c924efc7d50abe1e6226cc55f09b1277615b8272849b093445b49db84a2127c3fa49a7916a15443ee4723934e32cc094833512da1c8c66a48ad934e22b223bccb3134e11da446c1291966269c19a896d0e4633622b9c9a70ae521ae094886a8ec725b43b1446592da1192235c96d08d521d64b6888c877304a41dc434582520d1213cc335025209e2060c12901810dbe094896d066a0dba20ec33512da04a420e43d7866a04a44b683d718511d7619a81290eb911ce094833508e5105e0948335082d1166094833508b1038e094833501c5219e00588748eff1dfc433451d8efe1472434c77f10d112763bf849c90c31dfc43048b1996622c2457ccb3115d11f64d3847c88ff269c642847e93b332cc65d4549996632f224ac5490a9a09ba1d8c49508ba0ec411384a703b504de09b87ee93af15643aa879893ab09b41c3825f0671019e0bc806702fd274e125838906020c92344c689116927462a185fd1249273e2e98b48939b20dc41e88c8939722cc0d884f50d8d1e163c2878e939309cc47986af1019271e34285f90cd5271635a897c8e8f1d143a3826e8a470c04265852285ff303417f8c0e938722e428088650e212706140828704d926fe046848d0645226645e864b11321f8a4dec38d0a4526ee53685b514d50d8661a834f06c1256624c813903d9197e479859e8c2722d432588b50c261a0c4ac865e93730ab44dbc2d905b6231a4dac7cd0f4526ce37089b18f561e6a4d7c08703f60752243c48d090d26b645a83f50cce156c28c49ab8efa30044d4cbe117d5269616187950a7a2692437c2fd1055127e36886d704dd0d5e4238356801704a4437800b03422b6a005c3b9001504a6547812915210cd64d4833509de127a4d4c8b7093e010419a49a799120e7464349a59a7a1032297c5590a5e147a4d1c633159126860938178809b013401787ea91b3066446c499f84de0ba42aec55d09f60bb24cec2590692200211cc239101d00c602b80310fd5266e2d885b3119113de459827309ee1b1a4b3c44f024e233c1f1803512cd26664238512932f09043e1c25d046d0e763e1839d116d265601a87ea847308e4404494581a609c2384c9450e110b961728270930733ac676840719a6335a34ac6950fe9121e0468982889b113424384b086c330f417ccc5118cd038e17c80e306c1264e60b899197d630020d0caed03422bba4c7c27504d926366638cd6931722cc4c4c0a101c9261e576864115dd261658a8b1c9307049c0e64981824e0f9a4bec6990fe90a5614a828f04d925ee04a80b892d722e438a896b094525e6576863915dd25b65d28251174d1006200896c928b251438349758a0222ca2e5c5cb04dd25ce62a8c6a92e320ec42288c886af0d5c416496d87fe231a2f0c5e10bca09ba2d3cb1d16611426280850889c7138c176452d916616b429685a692d314c428f445788ae10da49fc675127d259e11f826c92c3175c404495f893204e43c149578f521edc29d46a18d421a424a9c8b7089200f4155494983de242c0f8494784de246c176493f8bc619aa482c17b120a060249ec24906920cb249dc651121e13a428c49398bf60d4a498c35312b21992492c4e705d9248610b8664923f07e409688e8923717dc2f9826e92230574136420d8e221c5411a820c921f17b42f4826e89d313a4176463b8622028c2d140c3861e030c31d490d8bf2217c4154907855a247c158490183f602640f748c38f5a230a47fc69b0fe923f624d87e291f3) (ReplayFast.packedGroup 6 0x2cb645c88650d5e1bac383c4ff09450756334827101160752119c23504661c1c26b822f10b608e2121c34111ea0d0a11ac235048625524d7c213135d0fa61cd83e89657048c0be4b1b91720ecc02d8b1a964b154457f4a8184de29243fa496b950225aa58dc8b908ce09f41644113823e044a58cc8b908ce0a4c1644a2d847622cc52a89bb082d28ae33481f488b3116411dca2b058e28b2119c2330476255258bc5010fb61c72589c9cb18092606221898096171a1c43187e496131b74371826e840b128410289b6960f049c0ae81cd010a2352580c125039d116622c80e31376295a383c8b709ce1b843d9870695ff19d41fa49bf89ce1c1a4b7c80d12de203a484c06500da0aba1f4c24b137d0d66123835912120fa257ec5850b062504020821702f127761c289dc95f713fc57a472589321c9257ac54f12492bce130849911d52bc645a86730fb92bae6068703181d2ba6050833a95cf0f7c5a38b5a926330344988c0e95cb01ac02580e695c30b1c3da836b07a12b7e181826c95bb243445a499d825607ba4b6c5d710190cee19d8338925f10142b9433b925e0cea0d4c1a90ff10d861b08a728ae7132c4ce833f012e09c223dc11d07c50cd6192808f065904a64588573025225b419a847b18f90f7e45883de88eb22c423a476391621d8a1f9c8b107e52226458888886b722c41ad436f91620dba1ebc8b107ad24ce246812707c224cc1f14a91912e2a4256cc30106720cf41d480de95af0dcc1bc8338949f151c5274ad58a8e1ecc3d14ad38932026419e46238bf21a14311450f8f6a1ba42874ad190b220ca057c0b1015e05fa567c0c900aa1faa566c8b90faa0832565c8b50be61c7a563c7bd09d615fa562c301060e0f42267c8bd0e7e133a4c2c8bd0e961f8a32acb490ed619544c24ac3891a0732560c4fb0a991cae606872b181d2afe37584ff0e212af66738ce90c8a3304409400399c63394411800281bb303460780dd05c9036e04380da9577074c0e78217012215fa2d1c5310b4517ee45a864b0bf525ee043897a83fb07f40fb88c6957307e409888ee956f20e442988348d1b30343468c0e956b22e4236805b05912ace36f89b091cb114422788e510592ac642d841910612abe18387e2955b23a40fc86f88b7b02841d583388b6f16dc2de858a91632da410b8b66818322c4060891515c503060608afa922b2bb4577891515b52aae6128c23060d000e671800319c915362a6892495531244443832881b3073406c81ce954f09241f04aa589221f9a1e7c1b7079e04da551c8b5154317e44a64a9f811a084c54ec1cd1537245c0e54a99809600a40c045fb916a1a042fd8352952f22dc220823f0555138e37084e28ab71b7c42d883f106900c60af80308aaf155c2ad826e94d322e402d83af0591067e0cf819b118d02961388669011601de0528a6900ee02e24adc83312b620aa54ac8b3075600aa549c8b70712092c19b445795921d7c57b8af903422b6c39d42e38d320b8c3fa443d887a115a281c5450cd5033642f851280bb140c02e88b2808b01140664a918baa216c404488185da24944404a218d3a17924eec38f118d2766673849c9373074c47681d492331d2c3e8879886570cac476832c9103010445b4879910221e459e8b3f166a246459448af8f561cfc3d1422b8b0208ac2bf4731802200541c3825b074e0ce22a4cc0d181e1df439888b6887722dc21d89b888ff11fc2a4446588fe22ba1efc3df08c90ee61dc8afa9163030457e45498a9222c2302c549199911de2b98c6318f911d623b896d066a04a4302446b88d625b423a8bf493a311ac5f849cb88d62fba2b9c57313b111f6640847c89a7134c51049c582ce054437882e8849b063434e89db049a1fd24ccc85b133123563dd826d0c5e23524cbc28f0612265a462c48d1189236e0c989ca806302f401846d18da2271243bc6dd12f9177e34c85de8e9f1d3c413467f8cfe22d23e1c8bd110e21da3a6c2910f850f3637189d085070a0c1e688da8ab31d342ac49318e521c0c39589dc8007104c00140bb87920c0c12080ba889b0e642264717878a0c3412f8716920f24c445a48df920e22da39ec73d11bd0f4e04883d28ebf21ac3af4a8f916602540754a8d8de21bbc1374a8b912a1e3a544c6470b512a1e2728580950b049c0e547c3879a1f0a541cc7f08f92a0634e88b888a7114c2584a7f910e1e3a53ec4eb09da0aaa4e8c4fb13a129ee4db82b294f30ebc1c048e3916603ac47180ec915b22b445748e58dbe22da239c41708e617640d08ada81df22cc07588e501dd01de039807703a129de42c816294eb319c539c9d918f615ca538c67512c9293600f80170cd202544a4477584fa29343ba4a6f81fe16d44594a69811e02a40e840a580f202940e849418b0625042c243238f6a1ebc3d98323049622da4bdc01f003a005c334897a94cf29b453580ff137622ca532c6e90faa1e6252cc07914b1298e45a821712cb0fd44b2866094c31a7c3fa4a5f91721d0445b492d981a24b46074807900e11da52ec8b507ea1984188896503e1296e50c862b8dc218aa52cc0a5039d1c5645c87d50a021c52529c8b30faa168a528c6011055293e3ea87af0f45285e0c088e102fd253645a8353129a199a174c85b05d220aa4a7c13b04e101f60e6807d03a5075e246808d03ad)))) (q (q (ReplayFast.packedGroup 6 0x127436c45e58e6a254a27bc1b109ed176628287a28b4b1a7c35a87f48b0b126c22245758c72190413943cf82360f3a068c2170cea034227ac5ad11b613d44a585a48a7b2a343e887a289bf046c3f74007800e22d2241c3ab13110b6609382d888eb1ba4527447392862d942c1445d928216142778178805f00bc3f5443d8dbe17f457d4427903a207c464441d89fa249220cc72904e5105e27f888087cb334c66b8abc82971e540a540078aa2001a16cc491110e0f8a003c007117a191c2674007917a1cfc00342c3842e198202fc05d00bd08ee581823b08e504a65558b03047604a215ecaab04762c0c23a42bb955608ec58188b10e4509e65558b03047622c4446422f95561f7a0f9caab1149077e555857483b308ec13c41c795562c0c11d88b1083906ae11d875c830f08ec20b40e38476038a0c1cb030bb1054e581886680172c0c0058b11164d053e31482c2829718a429e4149955630b20a1cb03161d05065818b0c81af2aac6174007917a10842138429084a001c0a1843d028222e42fc884b0c9e194434e818703b1001e00381830296085c33a866f0cf2195c32c88bd024e108420c86510c9e2c240a783e3091212440a4864b037610a40bc84ef02fe216c41a878f1072126c0a985390576035c23188b909be1b4428c414b824e1064210814a830706ac0038217024e06ec0c1848c8357049c20c84210295061e35a8a6081af07f406b88c6829705340a540d781ae06ac0f985d70c4d060e2108419084e0fac0e981cd01b20c7a003c8bd030622f4093842108321f743278651000e2c240a783e30919001e003848c8307290c37786f1105214643304153892219443278b090c9606ec20c842910b6119c3c788b909361b4417e851916e2249442384fd11661e0c05081871292071c0bf414f90b620fc2fc8834829b12442d4414b8f860f8a06cc2b3066e04f433440078bf2001c04881bb16e622f409384210832109c42d83e307d6073c0e680d9110e24dc0a581fb042a1e3c22e849b0bca175c0ef880d04c62b62003c1bb117a192c0c186510c9e1a7421383d7024e108420c8429045e001c2138419045e06ec45e81270842221c3c7849b0bf2123454983eb027a19a40e785e50116280a003c3e507c6054c24885f9029a0af41078007116e216c3c788350936053c2bf839d0f721efc19b8b7702fe20ec29c42bd884e0f5c20c82bc829f010430a8178829b22dc20c84270852216c0a7814d04361be419b803b00de20d41ce87f90c2a15fa15ec4830579066e107819b02fd0af645b89dd055601043d7857e830722dc09384210832109c45c84630fba06ec0c1809105b20fac0e781cd01b2052c10a8a7a830722f42138421083222e43ee81bb0c9610a423183d7116e049c42d822f05ba0b7c16b818311720b5c16e86690376108420c85f9024e111424d848d07d6179452e80b50d9a12820c1c3e507c605242488489136e1e3c003820f1126223c24d8b77030605fc020857f0f721efc4b888c9103a0af216cc8b70912120c3c0848309120b6431889b68f030acc1c289dd0c6307f41078780857b18c415e4b7781ae034c37c445d916e117434789dd066d2dce45e8127084210645b94b758bf220fc36a856e96e722543c7844509220f8a5b8c64f0ca21a7417e883496d72dbc45b8b6b05652dbe3de84ef0afd05060a084210832049c1f2422f85660e7445b83d7045e0aba4a9c6e912a52db635c88108fd701243f54b6b873a08ba4b7c5cf103225ba53dc9dd14f52da63d785510f3500b613687ad006a00b25b3c09501cd2d961ce82aa823b04743f74b63806a03240164acf806a2b3a110c22101f62a3a4d2c12b0fdd254e3d7855113690766137849509fe07644a3414987c605241f243d7916e0e444a9436f96062aac11d836f0fbe2d141eb46d98c5221a44d240d18242285c06881d28c7704c40fc86d90c7607ba5aec8bd0e7e212a106c501045208323b4c7d50dd21e721efc76907bd2d6e2eb861e96b3113c0bc4b5791661f544f64b55827e03541384b4f814e01b44a74acd84522b325a6c8b7089e0aa25a5c12715852d165fb892d17f11dae59b876a945328a445c4b05908e149a4a1c5831286161a0ecc4e703ba076445b8881089e0aba581cb0303762c124e7cb29166a273a599c03b055925ae0b288b909fe25aa2f2c8b507ea17945994b438206039a4dfc8b70f7a26fa5a0c23f0f592cee10b866296731eb44594b338d0a22ca597c03b05ba2472596c03b0cf52c1e51e8cda95ff1b94375826e9223010415545e5940e0fd2002c005117917862fc87a48b13057c48841d58ce207522b1c76f0ec50016002878e846722dc13880390b1100160028647116908be020857e843702d406a88e8800b086c3a98233000a17842b1822f10b608e22b1c4d70a9e139442d8a8d04720bb430d8aff116911a62a786eb0bc908d63f0880684670ba442d8a8d045e08e2002c12704661d4c10d8235037606d400281b108922c1c10b820f042a22d432585191236193c2b183f509b20c4445980a1165a09f41d9846904fa158c48d844900760b74028891d09ce1b8426f89470c36134a234c669016607d424b84930bae26dc11c886508d20b4c51388f31042092c24683e0960f06ec45a8519165a112409380050ce20754033815f091a19c458380670149) (q (ReplayFast.packedGroup 6 0x3dc105c8b300b60f2c3d6876e82c722f432384ce822f2a340b140f1917a03c433a85510c5a045c32886ac822f19d44d340778cd201dc13840f1874e182c47c88b300b61dbc11188db0142039c33a82c7117a1f6407881131681040e459889b14a503c645980c908ce016c084822304a222dc56387bd09d614842c0820b1136040c0788271022e1eb25d0c2750a31079e0f081e703a5044e0db8112973b09b43628112818b030c062826c92a319d45ce420b916e29a44a8849f0415140e33a8502973f18fc0e78091158d2e7624a8660972f0c445cb4b9b83f207ec1194b998abe1f4431588ae89d313a4368851894ff29fc45e4b978cea151433147f5907620d2384c2630fe9082e38488b6840f082c103827091f322cc02d8223104d045e08b88f8810f2a343d14077810e01da53bc6e914ed04463af863315ed0426084811105a92e4e0fc8b92904f22cc1d98826972b1be4491c05305ba248a5c9c1250c7d031602c80c497230e9c1c0495180b60ebc534872705a9199e33089510ccd2e3e3398b478aa219821f9cb4707e51e9e4e587a6971b105c3fc4a53820609c2419cc1b01ad13063a08be287ab1bfc419423984720f52147c4c1117108de1478236938722e45fb8741045d25d645c8bf90efa2dc2040c08104d9258610989a0881b25d452943eb8886049c24683ea829f053c20644f984c62582260c4c109f1142645c87db0a11168e45c86b90fb6270a2abc6850be6246c2ab85a2971713fc2a64b8184c61ae42de41b1832606c22cbc55f0b2d11f6633847c96db222c23e4acd917222cc34287d51599138e48d84e296c3274460244f989f2128a2e5c91b0b952846508826e94f31eb453c43cf82ba0f3a5aacb6710190f5e45b828507ad11e644a8b6c83e707cc23c4b2f916a191c33989a695f3088c05083ab0cb10bd65f188b7161e05246068c0f05ea1dca444c05d0c4921d6071873a8f4f3014351cc1b07710bc65f082f085ef1eb43d342f18ece2c3c0a4874117f21dca102c1fd05ee0bc2101c205040626da28ac01f012a02ca0f7c8ef03de028c28a45438d462bb2171c6db031a0b8a20ec6d70a861072235c88908d50d6e1ad846a88e3222443a444b86b621d20a7c14f08e107ce0a7844a81af035c0f94af581ae310a1dcc0d71881050e1dc8142818303040a143f396c20fca0a0caf90281267e546899e8d77085c35d4ac1970222f246dc8db116517c62f888b488eb1cfc23a473790b2212a318c7370c611b660b286d8957f2cbc45b496b82a225aa558c5f71581288e55f88b8849b062c12644d1803e006c26849db831606344ed49978dc22bd243bc45115610f161e2899689d31b5c274481f8e8a21da1eac26307a902a60548b5481cb207c07240f5916603d4511407f810601fa213c42719c90dd6028810306e92e2610b8660959f0a1c5674161810a0582049cadd19d502060498080970f055c0aa826c959f055c5674b85811602e25b3c6790cde14ea56ecadd19c5226e4598a6f16cd0a86374882a853f0a7c15047df91361f7a5c1c31106a52dae5b582ae87bf2d1c1ef4221844222ca178c2f10cd1273633481d089eb19f44e641b1916606c427a469996121a64137418383061d825c0c8850f1d185e36f87d10c2d14f63d785470a790be617c847c88af115c0a04149983205225bfc681129915862b08a8c8cd717e43354b0d94da040c535476f961a22ca3b1c76f0ec51c866718ce50b16104c2088720904f209c4594b7d8bae203a40bc03b16991abe40b86af102128961d58a2496f7088c0724b798dd220aa2f8c6830be12dde3028cda8e5301042bf42f58e520bd43b185750edf2a843b74b7397c622dc45c8bf90efa08ba395c97905fd10666068c0f0e5610624fcc6b513850826104857e925b052449689f896e330045874b59807a2d625b2c2b704e12d7e5af83f296b700d4362463b957218ea4a7c06f129d2bde57b8140964f25e43994b1185ae27ba351c6a315dd2c3e60b8148961b088c1de42f185e207f2581c91703d92bee0db81330f052b764528ce49207192c4a641d1839e240c0e84ad983062c7a55ec09912912aae13188089543060c3b24a8986021cbe26583428a93303460785490e5e232253dcbed180129865ad81ee9443305c0a48c3c941b00d43fc4a079172095416b82d08aeb2bb457781af054615d2501c8b50d022a824c9c03502f11bde6288a7486870d0c19f82550ded020604087ec9313027c329810d010209c24a9c8b700760b74157494b88a220c24a0c8a507c124de05087a685630ac445b49258dd22b7247bc19d00d21fe211bc25b046d238645b827b14f5195e32b814885630acc47082b091b7031c04e80e4916303e436248a58822104c138488d86221a045038917014207b2445cc3f18a20d3c63348678aae09bc27e82ec909717bc3914827814223da40fc31106a5138e27884e2903b1df45f0422f8ee608ba34cc69914391fbe45b839105551fae45e888b15111f9625e85d88fbf1a1c3f247bf8dd220d23cac91f0df11e06447878e8ebb047c3f746ad951a290a1a8c09701fa0d4405c46958d5a1a52391c6d514191b660a88a208cd71a04335469f916a17bc33042098412160a32cc10d0165195e5fc88b9116e2f8c3be89928c831ebc2bf42a185421fe231cc4ff05d918c634f88268c53) (ReplayFast.packedGroup 6 0x18c02f450d8ea6059c0c5818d0d6a2c644ed85df11da0f8a262c8b90a1a141426240ad8de602b445b827b116a243445c410580ba13fc28c80e4815b2edc45a4027820a009c0564bb78bf21e9254ac8b301422a52358c8f304e61ac44aa4367824e113c1b342f185e222da2e6c5cd11792e9e2eb89c8954f1284169430d861a22f2473cb2d0cd10b4e45c82d111ce0b4a391c85f0e452a6e034818094d322d43428519154526c645a864715e11fce2468241115d172e2e885cb0fe6203a314c3af136116b66738d150c51073604281b9039910062d68ba686670cc419981ec87070e2c1c18400941322945538270825f07e409749fd824e123454d8b4a890b07ec24243eb878609c4347824907d5034633a80d114112516033894493df0104156413b848a27bc09d832a918b092c46249bd91720a4c4fe46e3824e0234246850b00ce1b8c4de4903920622d24fec46714d11b8e05481ca89630f0c200850a894b129425841cf8116073a242c08b03950d7e242835f13f9153637182fd0a992ed6224891c8f9723243e587109767022c1a68328976306ec32386bc86ab24641c983551165226645e874b11312ebe45983b301cd2eb625081631757022c0e84ba990b21ba44ad4ba78ffe161c2c08091073a0c9240bc3b507561e7234dc8b705ba205a326c69b143914be326852e962f219458b4ba584c61ae419e4b9d821627ba5cbc85b141d20264328808972b193c25b4b7f908e03325bdc091011a141a4efcaff13bd2dae032802901cd2cb6029853e85f7085c33a80850b12019a179c5eb16d508160fc81fb040a0bcc17d8270803322dc224801700322cb251cc7b5099628dc196808b14710b8617081fc966f085c4d349eb93d62cae300860309ad2c6613784d70d21282647882708f831cfc3e047bb8e962822101c7bb0405081e096820688f7110c23d4729916e0c9415580910e512af645a891b0e3d2a1610781d28b9717442e54a7d842619a403b81210c7d22be0938692811f1b4c4574073811e01cc19f4075814e01d419f4a37946e0c9a32acb1d139e2cdc32a49f18dbe27c24fbc5d70baa07aa4e1c21703761982197c24b065d26c6459826d0f5a015c4fd49a188a2211c0bf499b917209841d38ab5013a0a52433c69d10cd1c960ce80290ff1097e12f8724930b246c5bf47278e4e128a4b2c2fd12c924d645e873f0b51109e2138ce2813722cc04d8b7a92570f0c3478980920f18bc5ce48ff97c2270a44dc8b9059624ac16848718d6a23fa40fc8bd09ae16a23f6c0850fd9200e339848d0116035610b8a84816b035405a81ec8ffb22f432589f68f57085c09381788d17154433082171341199e45b838913e9185e24d80a10219173632587e28b6706ec32381d08b630c1c18087fc8b1f22f43a586c889db0c0446144e98f661d2c30b44bb917a22544c243db84ea18ba157c33f076a1c42105c4cb11a62caa078c44f116e1b54228844315a1016602c827d116e0a4c3798551136222f202cc8bd0aa201642f78a530fb2194435640c58a3223f202cc0591166016c07880c5046e1dbc08987ac818b0f2410540598bde0e9c45e858f0ca2193c0dd80c50f62016427488b701e21eac33a893508ce2e5c48f85cd0936224c44784bb07b60abc3ff85b10b6613b22e6c58f117a17343c7887f110a194432786750f56198c33f868b151a1ebc04387c9119225c444d45cd8e7e22f22c7c5ef0cea199a274c4e900b219d43d584eb0ffe22f43de85cd0e7e163a274c5ef0cea199a062c0590f5619d445e80f108ce1ec41d380c50376193c32884e9116e11042f7867f172e0fd448f868b1006126c44784bb055e1ffc2d984ed07b5200e07884e9116e110445e873f117a0b643c744ed92e21a7442c883487b7247c0848b94855f22dc2768a7d055e0e3c25083db157913a645e80c500b21eac33a84eb0f7a1ffc2e680c50f56016433a84eb0ffe13a42c746998c562b522e6c8710ca2193c33a85ef108e200c584883510a217322c7c8bd0ca2193c2f7884715822c243c7883510fe214442b899a89d322f4328864f0cea1d143a3890f07ea163c371893a818b19d42f7866680b3207c1e483cb018a207c45e8699074e030c317827500b2241c439851909d22e9458c49078f561a1448340c5818a22da34cc81f079622f436780c30c5e09d434c481f81e2044c40f88b7046e031240fc1130f5622f407885ef046e0e9c061826d04ea016439b8b1904c6207c28c8688974b098c1714ba38d0a24fa5a3c12516820f823d5c2c70abe22cc02d876e8d331464000864f0e8e13a440f8263074e030c3d58b1885cb0bbc17244af895e1a625a0c0d3016a065a563c5db02160b22529c675168d28ee131870d0591226e42888348f570164136430d8a3216a211bc30d046d042616b8108899f077c45343dd8c561e6a0b1c2d705ba058a1edc2db04090b9e33482e703f9081e0ac88cb032d080e018826c82c7081c101410984aa0b4a07bc5d7101103c645e80f10de60a4c13e88b70e7e2862078c8bd08ce03c430588b300b60ecc08480f70e7e058c26783db07ba1ec405082230ede039c16387c11246226c0dd891f14b209c2267c8bd0e7e22cc1d9805b116e1eac3d888f90142088c3b780e7058e19d45228a3b020623f4267489b8cea1a7a267c12d03f207b207bc60b01e2))) (q (ReplayFast.packedGroup 6 0x2fce18383490485267e45e811108b229042bd85670afa2fcc3aa8753133e05945344bf38f361bbc3788a68957f22d428c8abc852322e412d829086ef16241bb429185220b2238fc71f116918ce56d8633166928ae32a8b5e8c83154432049d78faa275a47ac7b30a9503de265872f093603da3f3c017003e029222ec4cb08ba09c21a1cbb9116e17e44a587e7157d03de1a1824311ea098c12a80f71455041e12d810704852fc617e882a96e319bc33c88c8962f01742ed4a238bf2216c41a455b8bf2156a44fc8b90d722194511489d913a227c5a28c0493db27b445947db8d722c5a39dc4590e7516ae3ed85aa96cb2b6c59a494b90b617e44a5471f8bf21c7a5a4ca67161a2d9439949f993f222e259acae315ed2bbe5468bca95db12345c94a9b89362aba54cc8b9003e00845f84a61929229823dfc29304f6178445b46ab90b21efa2cbc6d30b2d07b6188868103d90d661ac86688adb15b44cf46978d561a5c540435d966a2d2205cc0fd06ba02e2321c8b917ee1d045b8463d95da2bbc31e86431191203e42d880e929f090c1a684cb1532226c4a78a9a815b0c040564bf1874e2a9a40fc6f1103d2fbe17e8bd297d319443278bd289ef064427b487b8c9e21ea27bc19309ed0c36375830c8bdb17b426b4be783160312552cabf0e5d14de2488aa50a6e1e3a5f2c39903f9206624d89548fcf1bcc13e882a8b4720642e7880c8aaf126c3f3440d91661f4434288b90b46103428086eb0dca14c42ab84cd04dd2f7e370855c92c7258c45e4bdd88a211244184ab5916e19c42248019162209c212ec8b904ba2ad208bc85b022d2f6e3e68540853b09bc315829c97b31ba44864bd7917a193c25d4bd5917a19442c7497f8f3a25fc3cd4b958f662e520d8c68503612f4e34e8b02854321641504a89874e2a22553c8b904f62a9a5e8c49b15492f3e2f7850296b3049c5ac4905889e24124f5c6e913d52f362658a36979717e45e4c85b105527ae4f58b02920b236446984cb00762412566c8b90a022b324edc6b513b52d0e459804f16852f1e26b8a188aab1b7c2aa44e589ca0bb42c0805d02061dea5e2c451088220c20f3c75d023e079a20ec603083925a63a88968928722dc1cd803d114511ce4a184729787092c20a4afd860224f20cfcafd033e22da4cccb091331269603e805e823304644d24bc18de20bb209bc11f026d2efe05180a111661a142af840c977b2bfc3e68710977709bc24f86fa977322dc224827d157d184645a85ef0c212ede45b824b0d352e8e22481990ff128fe39f87c293ab22d40dd85f90e3d22be11f88ae922312644ea417b916e00d44888a3f02f5264e224862f024e264a5cac62b0f392656342831107790a2e0af828b13292e3e459855f0faa08a25c5c5e715ab216c418433d90b21aba12cc25906920cf2524c7d50da62b5214eca490c9900be14e802e8903042c240411d84da18bc08e469384821a4a5c2c0a1145529be536810314d515be374856e93df13cc176497d893e25f23cfc3890f3d153e3a587cd0dd6153c3d1854f14de22dc37585fd16060a343da86b90f9a216441a845109fe27ba581c859105507ae58181ea93df22dc388871d05da0b7c4f74b7f82ce0544437c85910dd2ce60dd87e292c7225421e89630fc529be3a587cd0f661bac2a787a294a706ec3238486947702645c246318dce18c2507c5b7084d268653780b8931315443e989f2930b0044007805d0a022ce44ca44cd8a022194266413f822a04fc1f0408f8faa023a4b2c22300b6065a202c44308090ea625383a892a322dc1428a92928b098c35c82428ccf22dc14286669287161c4a18041808222da46bc8b70516235a49bc4d711790ea61d481da890f084c243492386de08d2489c8bd0a221b22171c26305c5073e24681ce8cd7192c3354911806a02da43dc26f09f6251a426c8b704fa24422e5c1650b95050e0a18aed01820d14564891315dd19ce228884c81970b1c06540d18ce60342433c1b913111cd636a8b7e820716d4081453d8e6a14f2314c629116504ee09d88b690c7261445a485592ca22d23efc95111690a3e0c9828e8aaf155c45940638372018a2a6c1510a99185e44a861681ab19cc06a47ab8cea1eaa084c10911711f5e2a28ba28e5b294c45a4715971e22d237dc5f717151b8e49188b88da3218c3ef468b90f622f2297c5f3172914363aa852e82270f2c0894457876a28ea14cc7450da101fe0dc807e80630a6401842e382ce0b8a088c11108ad131645b838911ad11760458a36887b2a2c45e441f804200740d7437d8d8a28aa1bbc03d10a90dc61228349065500263eb88570011067e2c1821708b9063e49b88b2818b135c0624105892e124c0cf40ad8996090a031c09f0e59017e1f3894502fd011e5a582fb014900fe45a8551116a00fc056829311720ddc21788bd050a22dc5ba841f06ca049c286403f815a0a4c45c88b5050a22dc14e88bd0bf2217c20f843506e20df43798a0f106a00fc45a85f91172217c38f87150ca2193c37d8866807f22cc02380a1015a0a1445b86f3116a17e414988b910be20d44218a0f156e0ddc21788bd16ea107c21a837106fa041445a805f0ca2193c4a3803f12c1017e45a835317121a1c33e84c5111e131c36786e2808f028421e85190586049c072868b15322684021818f008e) (q (ReplayFast.packedGroup 6 0x31c16388b70886019c2c480010dae22f428c8939062202845b54181976a22da0b5c74b125901be45a86d711ea1464502406b916a135445e843500d61ba40b580670bfe217c0c0806f083612341f181cd048216244864435858e26c220dc85f10562dd421a891c82d705ac2288a2b10be20bc2fc88b483030604033841b08a21b2a0c0c5ff086220aa035c18100d605da26ac5bf009606040bb806b8886217c2ff84d48097012c03580e889ab113c22884d5116d16fe014806501d10cbe246832e8b6f1a144f6458b9652174c3b144278b6e162c2df842687731a8c4d583b8957b2cc4558c5d315cd0ad612582b48fe31a2c3f889548aef15dc1784a8b90fa1a2a05ec3110d0207c2024c8b3017a01221b2c37b18e5067637987b506ca1e6a03dc19d00a601ea100c4a1040226da241c48311650dbe39d8aa10ac62fdc45c822f0a1a0dba496c7b3125929c65f687668cbf175c32f4a5f96ce198a524c38909d928fe1828ade8ca706e43294a3b8eca2a8453385428e0f22e443287069457110c033488b82b21124478468d9892222a20cc68d083222dc3be88b881bb03745758a5e943f20cc3f680d6943b151434289388c6705043198ac880730e4401c495f84c212641d98ae892b307e4580492983f62eaa2e5cadb0b95246635183b90fdb2d1460042cf859e24a416547df8abe2462015c8b3014200aa23dc26d0c5e11ea1dec8b300ae0ef22f5c8b705ae17aa347c09f060a1fb2100c099092608040f8429583762972088c169031619443ef401391720054009829502210d660fd868f06b1245e18886628aff110c3d5416f842e084c2bf413d919605bc124813d07c12456465827100ca1fe2277c0a112be245c4ac404189de010222cc1bb06220d4a0a0c45915ee050448a873a807300e446f4a0b8306174c57349ff874e006c12a80ac93df0684550471d9166088c4ff4705891a2a7a175c62b0ee10b9e38288b485c30b84175866885c30b8417341db876e076a382c90f0ab113ae45b84eb0f661c122e4c8650d721c720fec8c703fa1722291c3010a4624f403c827093a3192c1a949039652174c59883f291ff17e41a946db9166157c36d40e381c62bdc0a0891510e9172e47f8ae3028218cc564887482a7054c481435b80161d8443c89cf06b5139618884e4831b06342e541d991fe07621dccc1d0771272e60e8af481af307406b49bd98362bd244ec9d1113926d64e88c0690d7272c44e414382862c8a060c0c116411d860608b2280170304005423b84761d823b2c23b0ec91d7e11d8b1e88b311643af469788b221aa071c0e30ebd02063d680808bd31a5c13745038bd2140a4c2c287130925f60c6897c8f171e2c45a47098bf21c22472c44311c926be3a58bf2933f2a2c45e47e7803a1f9a09bc1b7026d253e58888b68e9315444f846fb947e22f2147c191051d058606381608b37059c2cd402f819200ba2a6c1670a991b5e36b86fa8db72b34459464d8db61d24326492d8da626d2481c8791205244636a890c86b72d7c1ad490394560d6a47fc0e310d50d7659485d306b917ae12385ea91c703040058b2310f1231632786ac90f712443454871951a20d2424c7fb198120761e789108f232dac5728176899b17cc266478b8be61a22266c68509991dce47f88b68ee31ecc2a8897e82c30c2c0b0409b91660ebc04d476f8ba2282a384c68112051af604889cc8d77092409f8326886f110c2c484368b2b17442ca409b9166016c04d45fd90761e2a2faca67161a1dc4399411d8b1204722efc8b300b61dba2eec13507c5012645982710966012407445ab86020dc2047c55f011d166e0c68511143915f616386628af713ac115457792ea24b4587445383f60d3451d439f8da61d4c438409784b61eb2040c38701010186030806d01d101d6459809700ea238a0a4cb0f02922d143b9421d873e0874229456787362312252c0c91165122e04285dc8717122c10a838b0949157627089ee8ab322d42a88a708a07193c34285028a5722d42fa864f0d1114365368a6b14ce16ec4984377858e0d4a12ec851107220d2075c8b3075603aa113cbf911722274450881d1395080e3748ad083b7089c0ed407f80fe2b2433a88b48107020c35e407f80fe22f208dc5010b55044645c83af04b903ce3708ab080ff267c0888459148215ec2b3857701c6295407985fd0c16157403f811b040622d452486e111722afc28c85590f22028c47e8730840722dc11f83d68237044422c8a410aee267c07980e314aa159c2bd85fd0c162cbc2ae807f116a0d141018a490dc222e455f8519006209dc28687910d8a09b4295811b11fa26bc57d854316c9080e05f8217116e2fd44ea83910406020c2c48b588407085c35d86bd096501fe22c8a4101c6295400086e50db622e445b820300fe0c2a101c44908b229040718a5506ee080a2aecb2f0c1622d42b3857b0bfa15f42bb82170f460ed43ea859b0fa222e401880c30f22157400086c50406162408d8a1f116e0e34180808d0ce2177c384894e8f23194442445fd8eaa1d4c3c9855d916a21ec55e40f3933e03cc3aa87530f260ba2079c99f01e61e445e588b481e7044422c8a410af615742b3857d0f461bbc53440db81e6036a2aec5fd0de21572085c8b9137a0a4c1d7805b021614fa5fac8b7007a11241c882850eed) (ReplayFast.packedGroup 6 0x331c23b87e110961dcc56485630e762a845938764808f110c093848d042e011a05cc3b10171017e45e805f058e22e40ae81e7116a1f7410b867506ce2f64093848d0856078a0f3c8b9116e22d4488805f116a0b1c3ee8127042e22dc45c86d7091a110c3f9829b00be22d43f981e7116a22dc288815d0e6a22d214dc6d30f6624b414b81cd0541057645c88b5053605745ec848d06ce049c3f989a7042e07342c4899282bb22d445c88b7122222d445c88b70dae049c02f82c7091a110c3f9831500be22d40ae87f303cd0c564d386d30f66085c49681cd052e0a862c4826d004a1eaa0f3c3010886049c163848d0bf20f1c55187dd0d120b0c18888b313fa07343d688fb01420bec2c483cb036e079c32c415d8fe622d445c88b700be2f6c0ae88b9116e22d45ed83ee82bb219428488b30f5a0f2c0db815d09be175c1df429b80be22d416386750fb9078e0e6899280bf22e402f88b50bf20a820bcc30b0915017e02f83670fe622d40bc8675134d05e62238589166e264a02fc8bd147a22e445b8443024e1fcc14d81e3116a1b5c0bc88b9116e22d4288805f11661a1455141798a8215ac36987b30aa20ed42a5892d088e0b0c14b858913fa09b45bd817900462e0c4c541e3947a1fcc0938443116e22e445a86d703c622dc45c8a3d116a0a6c1f884a70fe6111c2c48301116a049c221848d01420eac4d3803f042e19d41c089fd090a019c18d831507c2251419f88a51031129e45986851545078e2a086d30f6615442a5892d0586111c14b89fd0b1209b45bd894d02f20c44011882e80bf22d439b805f0d0a2a8a02fc3ab01421fcc22385890602129c1c58127088612341b489a7127a2ecc10b87ab00ce05fc02f827103aa18bc0d181a50046037c24181e3067d24ae56e89768a2322e436b876f112a14443f143f182d622e214dc7f3024e110c45c88b70786134414d88b50e6a12642238589125622cc4978541134e1ecc2a883b507e10a6e1e18127088622dc45c88b5143a22d445c88b717b60a6c45986851545287624c83ef0a8215ac4d387b30aa20ed41f888b2925f129c05c492b824e12342a286850fae24aa39ac8b7091a0f0c22184d1024e22e45ed84a7125e22dc39a88b8925f02e445985450d0a2874495c921090a017a05cc38b088613441e787f3024e12340b0858904da00bc4958669012a022c242820f017212c21f8c2170cea2b14014892e87df0a6c2fc88b30a8a1a2214dc48d0786260422184d1079e1fcc0b0858904da0a6c01785f9086e24ac33483ef07e2253404a81ec947b22d42fc87a5116d18ce34b8632941f33ac502ccc710d3335c2d6c8690b5925de624834f12ed258e45e874b12c525de453897693ff11f423288aa838f1dfc0e34013917222cc009809a93e70f9424e49f18dd22c0a4d5c54713e1024e049886092ef22b44bb48bf8efe22fa0e3c1c7029d06860d08b3483b306840ec497792e625da4becbf711722284260886a92ef22ec541877f160e22fe0a78ceb038d22ae45d8b070efe33ac0f981c790c2052a094c1c718d204a223bcc6708ed0aee15d8ce89027204c67446058c0a22fa43cc60519b921a651e88be9063315c63647a798aa22aa005c00b10f11dfe68a877e8b433454434414b9a2a052a127c799049e1e6a28fc3b506221682272c0910a3d05c61da84e4827b05c409e418d82d20632157ca33055d14de24d853685ef1e9c45a4225892e0892008c01105ed16de2db88b28e47179c391475f964a22d2384c02113fd044608888b48317062c4be468f935622e20edc49703b5111e0dc868e878f1c2445a423b8e2608ea1c5c447071504de1e3813687730ee44a1471382821d7a120c241170d07660ec8af68c87216c2fc8830856b113c15a45b9916e2f8432144a3977a22e2213ca0f0b72109a240c10f09010a2e45c871312ee128a02ac055051527b639f8a4e8a971e6c2a587531235089611283a88f4f246c344474197c222dc45c8bf70e821e9a38ac8bd0c8e17e438a464397d6190a277c22309dd272e0b0862e90371fcc40547ed9892206c3f68c54937b3124453834e8fdb26f43f689ca8b8329b42e08a6a85ef22cc05083ab05ed1fbe2f7884510590a0614087ee92872fdc45c8b61128526c604c834d14651fbe01e844f047e1fba4d5c25515310abe45c8ba5055d15ce18083ab0ae507fe59f81ff16791066010801f01b906fe0da81bf0831250e35184c10d951a363468a72846b30d41a78234924f22dc01e839b0496250c4938b4c925b135c3cd407580ea09c20c1c183156105260a48c3c9233191c45e41e9965207a201cc8b704f60b7401c482f876a1f544c54207840e09c204dc8b30f5a026c136480b82c2241a3fac60112251dee58789ca82d715440b547638dbe1dc237cc5ef0fe91bd637484da8b071e242c143b996c20ee2365cbeb0c9107a656c8abc83cb07a40f2469b82b605645814649936a2462291c6a90a45165e1da83ab0f41161e42c8a5088f722dc12588d708f507960f285868a2b167c405826316350f5637a83d489ab18542934435858e1a7a20dc49b0c921be2037c953033a1a6a035c0170a2901963d984d70b2d00a6035803b116e00a445a86d5121900a626a806b058e00ec45b8065005222cc20d89f30f661b4c050877b117a1884037441b80d600ec45984d5116a))))) (q (q (q (ReplayFast.packedGroup 6 0x154417f83c71652240c2e98b3108d625f40ef802f19a6191402f8c49069e229c5a88ae7128625cc0948023116a0bfc1e3802f00be0d3c6248c35162a29043198b1d0d2e030432a89030ba62ca45988b5115ce250c4b9800b08d625f40ef88a70c8a334c45c814717c604c46398a8308fe22ec0d287531462295c15d8c3d18a229d45bb817b100e08343f08ac9023506960178cd30046191445a82ff078e017c1a78c49186a2c545208633163a1a5c06086551206174c5948b3116a22b9c4a18973001611ac4be81df114e04c46398a8308fe22ec0a38be315b606940178cd30046191445a82ff078e017c1a78c49186a2c545208633163a1a5c06086551206174c5948b3116a22b9c4a18973001611ac4be81df114e04c46398a8308fe22ec0a38be30aa222e456d85f70dd611a431c8ac90e760a8461e8c5114ea2ddc0bd88070fc2046c52b8685135a15e438c41a58a32269c33a8ac90e760a8461e8c5114ea2ddc0bd88070fc2046c5348a56825322cc52a850113761a1430582f703562d5c5c78ac917c60a842da8c3d08a631442a1893108fa04a415e847f0c0a2ddc0bd411b95b6290439d85d316522c5408d417b99d633241f2849d0a3a052c0a7413185fe051c22488b9078e22d4011802f177e0a141c481610b560c0409880010ea61a4435086b50fe20cac1558337093600d433484cb0d8a2674136413182f622d417f8301071216ac1428147089222e44328519134e085c098850113aa133433884d7018a123c5c0845d0e020a2a098c8b90dd222d41e38023005e0bfc02f814717c60c040bd834f189230d458a8a410c662c7434b80c10caa240c2e98b2916622d44573894312e62b6c28c89a70cea2b2439d82a1187a314423e8a57053608bc3f08477034a2574343866f117221940988023005e19146698b7719d622d41e3805f069e312461a8b15148218cc58e86970182195448185d316522cc45a88ae7128625cc005846b12fa077c453847f1172219425b883510922812098c4d7018a04c434388650aa223f43d1888d1702255c4b641a58a322a8a0bdc147116a22e42a885f70dd6105c3334147804622d45ba88b8826322345c087c70bae2d5206ec55108d2146449f405f917221942a887cd0ede11e41df840d113e1ae402f85d70c3622345f384a280bf22e435c88950f9a2c2c44f874b00be1b9428c839480bf22e443285510e221e8c30c87a914bd00be45a8551117200bc45986850faa217c2fc86e900bd00be45c83c7116a2efc24c8147034a0c1c12c8adb148205ec564873b186a2c543198b1d0d2e030432a89030ba62ca45988b5115ce250c1a78c4912e6002c235897d03be22a401182ff005e31cc541847f17ee2dd45f182a1187a314453a82830d0a223452b8131053608bc3f08807199221e432283fb0c0a33ac40085a1069a132c0a780dd035e2c340a5827913b10a0e45c88b505fe0f1c0a381a50ea61d5448d8bbf09320c1c12c82830aa22a8c33181bb1572011a110cceb0b59069645c86e91172008c45a82ff078e00bc0a3855107a21ea43db8499177e1e842cb87d30676217c2fc8835106e0fec44686630cde2dc429c8a8a82f722e41068022828f0f1c45c88b505fe00bc37a411b853608ba017c499177e0a0c14283890b560ec40b0830107560dbc22483cf071616243d6826d005e00d433487f9034a1fe40b581810556051c128811b0dca1d3a08dc16b04ea0e2c1d583010a32046c4d3821702f6022c1af822106a106962b9833f034a068c06f435186a2231a1b7c6750bc6182c3af89a7062206ec35386fd062b1eb454a42ff916a008c45c8b75116d0bde36b80650c9e2b2a17ac94510110aee5fb8be30c662c745988ae717d6300445c8adb161e0bd428681aa85432fdc5f18beb1802174c59488b9162a0bd214dc5d316522c54520858b0ac606d64bc8765147606d4399411b8a8a1a1417b86650a6225a42b4811a8477332443c422f95b608bc20f836e845f2fdc45c8adb045e1cac1b7420d90be1ba442085128307181445f415d9562060c4d1823a80bf22e410688b2804722f402f81bb091a330461a8bf711722c545208633163a1a5c060865500162b6c45a86510c96193c59489030ba62cc4235897d03be05741258aff024e237422783e119a62f643f9829b11722f643f9848d10ca19443278aff0aa2092c2f184690db6146426b802307a2296c1ce80ce85372b2439d8b5115ce250c14d824b071205e40f3429b98e6136c624834f114e25cc2328a83160e23041478be317d6300417a8c3d18a229d4663898319ae16842d6814f19ca052c41188210826104424e82ff0e66011c2ba82bb0bf2136452b428f8dae2f1a067c9e1010a11ea011c0010882178c33a8551049612341c4828502c20a3c333895106020eac0678729079618bc3c387ad004627e448b898a851f12345bd89d283cf22e4246886506ce0e2414287f30b1218bc23d8035130a127c5dd82b50d6a1c9a0aecc3514821a5c58a80c10c6619540058b1d00be22d4325890308d625f40ef8b291662174c3278651091a330445c8adb116e1d0436b849f17762434000855102d601943d984d7189222cc52b892d069e1e9c0b089730d6a11940938443017216245a88cd315ce21944ed85b9051e146c1f18c3d0c5e3144017847d0e422c1c67585ad19ae) (q (ReplayFast.packedGroup 6 0x1ac45b87f30aa205842c4822f078e22d4246812707c6092412885f90a1622cc1d780a10f6604c4106821705860fd418886df0436166c28c854d09ce01742c08103175d08be039802305261fcc45983c702c210dc23185890872001c45a848d024e110c1f182490bf2142c1c583af0aa202841808131041a085c10783f501be0c441a0821b0582262c5d7836b0a45078645a864b0d021ff440a83530be6135a035c367079601aa003c0731166001c01140af82c2263a035c27d0fe60e24117830b14f1001e3f98443116a154424680070e72225421e86c90eea1d6c3ac87570376194432783bb0d5a05842c4822f116e01ac58484af04ea15344df84e7023a01740b785d7015e1f9c11c40078fe6110c45a8551091a07841d988b50bf21fcc22181270aa209f41258367000e1cfc1e5843114921f045598b6902122ee437886ef0cd214644d38aa3058600a440186351119078645b8ab30526058438481310b1207841e5862f09da1eb4026831f1399078618080a1024e12341f18321063a0c5c0e884ed146607843ae423985ca134a117c7f30b120d9c5b1862e841b049c4d240ff916603fc54741f38c9e1b22094cc49187a1fb409441e78f8a1f3c2a884bf16e219f433141cf90fe1e020d5ccd319822c1c46085d316522b6c5208ac90e762c5414d87670aee30f46288a75198e335c4c185a10b5a07cc6718ce50296208420881aa836b20840d5c823093a15d43998923102506960dd813100521cc2039c073117900be56d8a4115921cec017419d833a0aa20c5c8b50a321cb20bdc03b056905765ea8bcb17ae2a32039c8b500e627145e586ef0a32163a098c5f903761b144a683110d0a12941de4073917a01cc58a8a410c662c741e38b2916622d445584073917a01cc45a85e710b620ac37789c50aa219d428c869e819b0cec12a80b280e722d45a88925019a01ca077c48d11b903362a8866b0cf21a042fc885b0baa225c3d28ad5091a2f2c31388b70dde09a4339884f0956237411c8a9080e7008c5208697162a03043198153124a19545af822717f22d8407285f9024e27143d28bcb12962f8c32b86ef17d626f428c87ed091a01cc24c813102b901ce0118adb14822b2439d892519a627145e586ef0a3212342a885f90586330423287a51296049c5648c4919e61c7c4a689a71166295c18883b301420a6c3c88b73187e2db462880cd115631cc56e879303f6279447e80d501de0d94039415d8bf21c7c4a6814d911a22ca098c3f707f20f9a072c833143e1df44d440cd9982334c5418b0708fe23043bf81f3029621844c18cc7069e29d2011c023117900be55089a3005d031e52b8a0b02ba29b45358a670b76150a035cbbb0d66062a014c49b0d9d008e01488b50f62008a014c029116622e423a8022805322d40118029026222d445c802916ea22dc01187c10bf20a2442f83110d0a03940dd86510c9e19741fe869d019a126455c806b018e18c428c84ff110225ac3818180819b22d433e83110046033424d871a819b22d445c802301421f040dd89f7019a0c1c4398b81101103362fc885f0ca2193c34e8835107a20dc222888f0a721ee4066413191721794098849b0e3504c6098814d014222e43e083ab026219442fc864f16ea22dc42f844f0d3a06ec14483070e8e04345c084ff0e0e298433483890e0105362fc88b910be1944327869d106a20dc2d28a7f0a321254449888f09fe198c30f8b71100a1c441298706826317e44a640c783760c4418080a10756097c063865881cb00a401188871269031e05086a7062900a601488b50bf227c445c4029916a008c01488b90bf222dc36a87bd1446031c55b8843154619f4367888f019b154439f85d8805322d42fc88b900522534327865100461f040b081e6818f193c3288299177500a645c8023116a00a43e087390cfa1a1c34283110bf222e442f86c903761944327869d106a039406480c7019a1c5c1e787ac81cb028439c88b9152a120c072813100ba11e421e86b904ca22143e540cd877e10f42eb8491115e0472014c0230e7e22d445c8023019a00a40a688b9116a008c066868500521944327869d0f5e19743d187c70f820c44241805d0bf2028454a813110be20d41d5867d0d0e05ec36b88810ccd05ee3278651037622e43e08441050a146458c82990d6a0944145800704ce23241628ac1093607c432c83a906c60fb20a6c7c101920eac05080c7103a17e442f86510c9e1a7441a865d037619f4342831108820a143d7837b06d605345b5817b0dae1a9454b85890ff105ee32786510a322c6414c825108a9053641a80a10262196424d8ac110f61764457826516fa0472072c44107860d6425440298cfa1a1418886cf093622342eb873f0f821b3c24d80a10756049c22085f9029a16a4457887f110a1544161802901ca032406386c50c5e02cc12382d881cb217c072805d0c4a1ebc374856f04d217620a3ccc119a61c8443440cd916a17e43af88b50cfa1a1c45c885f0bf2044401181470c9e197434e86d90df203343a38845117204c446487b90bb1051e45a8675134d04c643f888f0d1504a662889fe823718dc2cf400399c6000c1ec805f83f6073a011c8bd116a22e4011885f0bf22de2017ca41036a2a82011c8b5004630d45fb88b9162a29043198b1d0d2e030432a800b15b6) (ReplayFast.packedGroup 6 0x2b6c5208477198e260c2d08147029e17044c3814b057a27ca023c007000622dc2168366800f22f445a8007008e0f0c2f04047800e22d4011804b0bc222d403185450d0a01340dd86510c9e01842fc8663078a1014384804680c722cc4af406194b603cc26b404d916a15142fc86888097001c45a80230bc2012c328864f05d60f142fc804d0a8a1a14331844309a2015a026c8b50096001c00185e10ca2193c175892f1165012e45a804b0a8a17e4344404b800e22d42f088b301721b7c3b84007800e22d400185e10886049c01180cd052612343f9837f06e60de42a8804d0e7e22d42f0804b09762f5c21e86510eb22e643dd88b304ea272a025c8b502d615441b9837f091a17842218127052626041f18135064227f410b8b970fba194432785b3173219a42df80610096108c0be404d8e12018c2c4804d116a154424683170642090c4fe82e3042e1f7432885b30a32246c33484e717be198c188802a809b0f8c1f0862f01fe0134138866901a605d43ee81bb023a16ca0bac2170cea05fa08ecb9f02fa02445b74115891a085c33a81e281ff07ec04589b10b6600a2075c2dd02f5001e07f8003116a1784093848d019a008c3848115000e0da43f9837f00c616242a88443023a10b42fc8131041a085c26c866311660c4405080eb0436148a08ec42d1301001e45a860b0bc6001a08ac8b50aa2078207fc8b5000617843f980cd0046225408a88b5000617840938443091a03fa08ac2750d8a1b5c2f08293084a216c1e6854d116601741d78161059213e408e40ff885a0f8c12880ff0e9607ca07fc9130ca21464584859a81ab23044c181c6800f123445983af116a19d41b4837f06f215443968a4516f60ca419289170376045400340cd916a049c3d985510c4203340798685157e14642a9893912421d54246857f0a4a010406a8a9c819b22d42a88ab301990356048858d09c9033652b80cd1892290434b8b15018218cc32a8b5116be054c58e800300e62b6c564873b018e2274221812718e6334c2e98cc1186a12341a781df114e22b406a8b2905362fb4324897315062c1c460842d13020f8c1b3813517c20bc461e8c5114ea331c4c18cd70b4208840a78ce5036a052a06ac8b50aa20782066c763116901ce45a85510c16178c3ec875f02221a1c0d5400792b2001a030c8b300a201842ed406b871205e2006c44711a9001e07f837504e1000e01180730006003401180730006001a006c00d116e22d41e18551019a22cc3b1895e801b0f0c1b34007878a0a4c45a83c30bf2117c2a8848d0886171421b84d1001a1b1405c80470c0e22ca001c8bd00e6000c06a802300e622d4001800700d61d2c5eb84bb0fa2194434c406b916a01cc01185510006182c149806b07961fcc22181270d0a1234180870902ea085c02b81cd13fa121449c826d05f609c42bf817f004a034c5c8831b07c105d600188b50aa21a142fc866281ab22d42a8860b019a0f2c3f98127091a035410b81cd0b1209b44c98275116e1ecc3108a6881ab22d434285f90cc503363f98443024e22d4342848d0bf20f8c331870b0492015a035c7f30886049c45a8685091a17e41f1866304921a2402bc2170886049c0dd8b4b13720bec33440078526110c09388b5091a22dc5dc84c504960d9c1c4862f07c20c2c042832f015203542d989a68007290434b8b15018218cc32a8b5116be054c58e88b500e6008c2a880070bc619d4331868116522cc42e98ae7113a1a1c03581110fb206ac5f18beb136a287c02b83c9116e09f44d381bb0cfa0c4400181750f6a2a344bf4003977222dc220827d1166154405083b3019a216c24d8be317d622dc6398a8d0d5a144c37c8c35108a000c4ba84690e861c34496850512aa09ac3c24175824e123423d89f502ea0732001ccc119a631241a78be317d619244b98a83160e26f445688b3076630f40d48c51032229d40018a0e835719d45ca89b30a0e29143d9862b0af60bac12b83d3051e1afc256852880af22d42a8800706ce015c45b41a9916e26d44598cd3198231244de87ed069e028462888ad150629d45838cc71306051c16e8b6b123901ae011807300d6001a043c27109962682035c8b50aa222cc1498057116e199c03583c907962922035c8b702e627a202bc8b50bc61f640888998800f01cc45a855100ae295c5208b150c662c745a88adb15921cec0638007186a021c3f98443024e1234035842f04960f840d4874b09762f5c5ea8763151a1e6c1ce847b01b202142d941a994ae290458a8633163a2d4456d8ac90e76031c0038c3500ae01ac1258073010e108421888b50bf21a5c060865516be15440f0829b17da19246398153113a077c22188b3091a3304624834f03b61e9c4b988ad150606ac5f187b30dbe188450c83070206021424581b9146e25641cc8397054e0d2c0d484ca8207264c3178ba10585021e039812713d201ae5208697162a0304319865516a22d7c5f08beb136a22dc45a8c7302a622740ef8adb15921cec66083c70ec60a6c62489bd05e20d3c45687ed150606aa02bc0730fe622cc011806b116e040c45a829307961eb43d981270aa217e421884210dbe288c12e8161108618bc02b804d045e22543a58bd717aa021c34581e708ae09ac4aa422f916a17e43848131132a2cec0ea410380e6110c01188b51166))) (q (ReplayFast.packedGroup 6 0x1a8c41687ef176e25dc30a8427073a1602064cac902822c745988ae7077225cc5418b0701aa331c1b085e10cad02d645a88bd112e173459580b4818f000c0238007116a0d9c0938159022a0392053c8bd0a8e1d2c3e88825097501e6679854718e622f4520869701722f8c053807916a5029e56e848d186a22f46698cc1162a002c060844b1142077c4bb86a316262d7c1ae8897018d026e42886f880f3140c3eb865115dd010e0fb8a84801b0c042468bb315fa09c2003c047000e06ec38f4007917a22d445b85e10006011c45a854500f222dc45c87b3000e016404d80e2800f000c0ac8443116e22e43d98467024e1514246800d074e0a4c1c583010c160334112870900be232c3fc804115760b845968006801b000c45c88b70f66123409385451356188436f88f50b620bf4053811300be00340ac84430a8a22dc021857d0cc21674064400d801a09d453440e58bf21362071c8b90006119c1128293074e05642218127091a0e2c384805f11961fe40208abb05c2239a066c48d02b2110c09388b900fa1b0451588cd02fe09c409e825505a503262a68518816b192c2f840a78dbe151431089ab0a6a164c2c8893b179d026e2a38ab280f301e445e40978c961a0c1a986030fe901e602384e9116d01ce246808b069a0c041934047808e22f2037cb1514ae038c58e8b3103fe2b9a023c003117222cc02d8a5719a62fe46608a410d2e2c5400580c1078e2ca41ae85d300e601e467988b500de09ec1d780b50bbe028438e8b5101922d7c2358227008e22e42ef82c711660ebc02d871d0d1e0c0411180f30136005c0538b85048604cc04b409b9166088c48f85ef11720ebc02d871d0142177c13d809b154e12841668b6b0202096c42d846f08b621dc3d68b0515f603e415640479592038c58e8b3115ce2d84072804703761b1411f823704b61cc408382d10052029c16e85e1186a2b745f18657069e2fac4de837f0251011e2278127117222cc1d7805b0e3a088c46d868f04f6247c0668017149a03ec022841b170a125c24485d70402011a066c68f11722a9c066891481f3124c4ee40e784e2039c4f340d983761b2205ac895117222cc03783af00e609ec00183c70446092c246838902c202d4093844f098a0d9c4a988a305620f844a780d905b604740dd81b70d8a2abc36780f9065a04fc553812d06650476093848d07c222cc1d7822300b62a1402281d504e208540b6840f11c211bc5a340f38376184205ac0790bc222d2037c8b500f201bc3798bca80df1234039824b14821a5c58a80c1078e0d740058b5116be11ac1138c7300f222d467988b90efa000c459805b19a62fe4660806f0bbe113c08e8be312a62c4c41980b50e7e0c1c61a80f30d46007449540b5917201cc1e38003116601e445a848d0bbe092c08e805b0766281c111844f12a619a409383e10142154405a805f100606ec3ee40b58136039c0dd88fd016904762a885550dbe1ecc310875510b62fc2037c073049622d42a888b3117222543b1874b024e113c0378b3900be0ecc44a874b167201cc00188b3078e088c45c805b0135039e45c84a104e2043c169409b940e247c138407980e6000c45c88b300b6119c0898079075e2b3c148809a80f322e445983b3116a22e4233827d1166088c02d853f158e0b74103801d012a039c5a780790aa2123408e83230c061804414892c827f18a4184833480e7000c03988b5116e05642f04073916a22dc2f08003117222cc111805b08ce110c0898073075e0a4c08585db172e23dc10389fb05221eb2039c4431172000c23381271166088c02d874900e615443d986df076a188450c88f50e3a0bf4354811d026b09544d7411d824e19a4103880300be06ec33040ff898a024a079c8b90766281c22e40cb827e092419640718f661b7c472862111ea0bf2022c6cd14b2039a021c217119a00940ba80671196010c02286bb127a01c41b580ca819b096c5c340c784960f8445285d5101d02e63d986210dbe23d41ab404790b62aac1694003800622f2003c669038a1aea001c047116a17e442d80b9000e000c45b8127085a27a205cc04b1055024e125838906ce05e4317404b916a284c38f4047808e249445980230172011c6798a57000e22dc3be8be314821a5c58a800b018218cc32a8471163a000c56d8cc117f222840668ac910ea22d40798b51078e2d7c063829b16262fac32b8b73014220cc3f689bd08ca012c049826109322b5a049cc4916da22dc13d844f1982334c58388c10efe053c2468301152603fc049814a809702e4624800714822c543198b1d019a295c56d8ac910ea2d440638657078e0a6c5b98c3f18a233045f18697018219545af8023116e1df4005847117f222845898833137a2fac3f6846516da174c59480f304f6113c61a834f152603bc3f0804a81e7011c52b8adb019a2b2443a8007116e2f8c5208697162a002c06086330caa11c4011877d17f2228405c8c4919e62c746608c7316a20f1c5af80c705362c4c5f5865716e620cc3f6868d16da26f42328cc710f203cc203818281e7334c06a40cd808e033445a40d38cea15443168a8c819b179c08886750aa218b442d8a8d12b502e6023815d1169002e060800a80c71e345b1881c80c3154433a82950e59013645b844104fa091c16b82b28097334c6608b071182) (q (ReplayFast.packedGroup 6 0x1f0431683cb0fe6088c125848d001a18bc51f86c504ee111c245891f15fe2b84022804f0ea60372034c01306cd019e45980a104460eac4788a950f22056c16382c2805722cc05082230052184408681eb058e04b4015807480cb07cc5e9403b94ae2c3c2bb850d030e00ea029c8b3075608fc12387ad01021de2027c3cb04961234220862f147e02145e681ad009e242428f879c808f19d42a8862d0ab217b43fe40459166154411186750de612e404289e1013a0c141ce8bcd125a205c5a18a86801b000c0038013001a11d436a844f024e15ac246824b07c21a6c45a85450e6e0096227812710ba092c2468bc313a6159446983470696241420580a70169006e125806a801b004c0038003116a006c01288b3001a1ef436a844f024e0a642c38b7f15a21a6c43784950a321d1c37f8843107214843618533033e028c0ba87b1039e1b3c24d889304460eac2e181eb030a1c72006c6d5089e049c24683890e1e2b4434d885d0dfe00344e98199012205d413f40258036000c01240438ca21d443f1401b802603bc0098007116a1f04125848d0da623d43d98551158a18842a083b51166000c4378441024e1a6c1b383e10086006c0dd8a2e80872174021824b091a02142458327054e082a021c62f020609d401a826f174608b422e84110c2e145201dcb151652174c01d4013917a011445b8007116a023c00388b7116a004c36a890c8027000c45b8007008a15ac0098127091a0f0c230815908860e2c4c084050e46066c11284b10742010a022c8bd0006004c45983c709dd010e1ff848d03360e0c06f84b10a46003447b83c0807727bc2b14013917a001c00988b50a8a00ec327878a807722dc20e80648027004c00388b70daa2f2c45a40259166044c008881a80271fcc00188b30026044c008880a802722dc003856b117a22dc3d980070da6000c45a8551143215043108755076a1234437812701e21a4c00981bb145e0bf44e188cd0d8a00940c74013916a001c0788003116e1b4c34d81270f822f6c1a78a190eaa1ecc2a886210a820ed46248307186a290434b8b1500162f845a8844b116631cc6698cc10182006c56481410caa2d7c43581df0446229c456803b01e222dc369869b076a004a01dc74112e62a0c583803b116a0bf4078869b024e21bc246855110aa298c0ba8ac300fa019c46c88cb010a282412485c707c60f6c496403b9652017c03785b906c2331c66b822115ba1c94354871c8037123445a85510f66088c5bd8675121e0b9c35d818b0cc6247c0508170802722cc02d8127091a1d5445a80450026192c43140139166016c48f871d026a2452003c00701de22f400188b9007612340038043078a22d4093801b0bfe2e1c0098545039a085c3428662802705540ab8012803722e400b801b1196049c1e2805308da04dc023854500d20c44036845102ea17e4331406d917211b402980170036232c0348311078a04dc0238545116e17e41e6868907ea29a402b860e80d304e40cb40479172014c23688b3075e1eb4130899b059e01b40764043916e000c45c803b00a6006c00b800708da22d42a887490ec61b7c09388cb076a2864130830705960bbc034804309320ce4038809f02fa09044994043916e1b7c42384ea807700ec00380ee807722f401d88b50a8a1234021808b03f6200c2d989c68087010c001803b000e22e409782710e1213a445b4043807622d445b80071172000c27487b304c2010c1a686df0b622b4a021c8b704c2145c36f8a19025e26bc138403b917a000c4598007078e13ba003c8b90006011c0038079116a1514039804305ba00ec03d809710b616d405488cf117209ec01d82dd00f616d442d8545089e085c3ff83d51525010e021848c815319d426a87fe808702a403c8003000e010c34788b9116a01cc3348047074e151409381d3039606e40db80f312ce233c01a86c5020e0c62054c217116a0394023407380f2000c003868f1172011c45e88b50a8a09ec2278127049612341c483e100e610544e980eb001a232c1a580a9068e102c05380b503a606ec0798a1702b61a2205ac215037a087c10d40a7916a184c436864b0d06234450b4043917a22d40218047112a1b3c328864f0a79025e305888a808722e4003807904f6113c093838901d6010c4a780b51172001c001804700f222d42a2809704f60e24125844f01d6123409383e1042a029a05ac1d50376163a021c0031172001c03c8047116a151404b827b071203ac24688bd112a113c0938043000622e40038079008e22d42a2809704f60e24075844f091a049c12583e1042a029a021c485016a12340938485117209ec1c480eb089e092c1f080210812032c073830707460eb41b680d9089a010a05ac66903aa09c446581bb01e604b446c8177155e234415283110665010e02181fc814f1234125868f0aca274c20a840f025a102c0de83470662087c5564097916a025c45e4079917a011c2a380790096290a03ccb51116a31cc0238cd317f233045208697162a002c0608c35014e31241a780c719e602d4594835d0ba62d7c235822703be229c45680c9186a290434b8b150182011c45c8007117a031c05a835d00162d445af846b044e077c45a800919e6113c09380a70a8e31cc3be8cd317f2330405c86110cea17bc0798be30ca2017c58980d300f2) (ReplayFast.packedGroup 6 0x22f4597802301ba09f445a8bbf10ca000c2a8873f0df61cf42c281bb0c9e194428c8bbb15fe246c27f841700f201ec0fc84a1030100b61c4838b0e1200b40dd864f0ca22bfc07183430cd2013c338820f01ca125c24989b703020acc0208251163217dc31c404f917a22d4597800301c61944327804f116a22f4328864f06022cbc01180d300261124001849b10e62e0406786d71421013e45e801301a62cbc011806310ca000c3578aff060201a4384838b07120e9c13e8449116a15441a18aa500e209c424b849309220a8c22980fb01fa10ec345827300821d4c26b84f3128d00b6009838901a622f4597802300c622d45df88650892000c2a887dd042e00b433881b700ea000411e8731093623f402780650f26246c27f86d701bd00b645a88bd0aa21f740b083010026034c597802300c60e9c5df88650892000c07386d700ca126c398872f0b12280401640e780260e2418088bd165e008c1d380d304fa219422488b506862a945e8807081cb1cc4477812b00e9038e328864f073e2eea06fc84d05d901d60b080d300ea004a06ec865117a2cbc0118003116a154445982f70faa2754342850109ee08a405e870906862a2433482b70c762e9c0f740c981a60f2c05d80130712092c14280eb0b1204642b2402f948218cc2d38ae715b63124564802f0ac603246288831150611fc53a8b77124602d205ec49b0932219435788b30faa151c280822909ee291c2e786c6801f003c57c8afb070d02e645e873f110e1cf418689ec816b02d446080bd0172053a06bcb2f117900ae20f85751512126c01540b9829602e467380d71025036645985470dd229943b48b5713ae1d4c2b640d78c8a3302062c0c5028502a6624834f01521df4055406d917a01b45ae40d3916a034c0018bcb0c8622f437886ef0a321fec3fb852f103d03563e786d081a72cbc45e40a997ee22e405480ab09822642067c3b311d60afc55240cd8ea61d543c982e8819704d422e40c994e20522063c669040a2cca062c697034218ca05ecced0b4102e6676849c816b332466b40ab9066229a054c0d7114d029e389876a81472c3c61f406180c222d2026c04d1735027e0268232801b117c006409d81ca22d204bc1cf117901be03788b680230a0445b400f801e004204ac94f125209c2049c163175a04840e9408f89c213c45e0407d917a21f4448878e80f702540fd8079817a2982039c83700e501d62c4802c80e7214c438402d82c200b2038c5ab08b901be14384c4808708f4021406d8aa21944462406b83b218ca031caf3061e0ecc050806280d3173c43281b30326168c523849b1701019e624834f12e5019626187e3031a135a02aca41116629544dd876480a7312411a401380a6004c45e88b50aa2191c5784053916e156c45a404f82d2054406240478446081a012c83f0049011645e8895110e1ce4345404386121d3201fc6a30d9610640df857503d100ee3898b3080570014261402798920d3c17c4025879a29a436e8a228037174c1ef401591661f44296400d90b625ba003c017000d000e00188bc800f007c480890b0f29000e003801508ea0034022800700762164009824b091a00ac00d801500060d9c02188b50a8a00fc37980271382256c08f802507c100fe125848d1526159409283e1175200fa022c48d005600540098003178622d42a2812711a6029a021c451040500ee0158013001a0a1407f402b8056005423a800680570054003803b0026092c246802b002a003400383c90a1e033a01dc9eb116900ae0098366802b000c459801509de22d43258a02802b00ac0018013116600ec5678069089e049c45a800d000e01143d880151166028411183ab159e113c0938159050a0f241e5888b0c5e10b436283870f5a194c2a888c3123e02442f28385071e014c4338105053e05d4179401580860054478806702b62fa200ac8590142088c1d5804f0142088c14b8015036e02ac57d88e906fa126c01481fb048e19445f787450d6a21ec023404f870e013c24d80290c9e19445f781670e8a21ec42c86cf1672146400086b5049a0204023404f8cb222c42de404792822042021c739112a010c2fc8064808b000c00988b300762b3c006802b089e049c0038093091a092c1f0803f0006004c01d800711662b3c04988b50ffa1ba43a9875510dd00fe2468bc306960d1c4e9838904961ba4101803f0d36115415889050aca051405a402b808e000c4598007002622d4034803b008a2b3c1d585e510b200ac2f78675159e0f241e5862f0f5a0e1c32980910c821854355402b92b61bb4373851900522bec1c3802a808f000c0038013116a00ec3d8804591662b3c04988590dd2256a01dccd300d222d40068be3000e31cc3e085510dea011401d88b50aa2078201dcbd9198231241a78c3514821a5c58a800b01822b240a0865508e22c74481886b03be229c45680031166088c2e98b290026113c246812704960f8452b800702b2222c5a8806f17d61b2c4b98a83160e011c1108cd7084210bc6638361007630043b38bf70ac60ecc02d87651682299c53784a1021e0b52023c48d15ba011c045834d06462b12023c48d19ca2b74209808b1799011600388b50aa222cc0068013000619d45d4862d008e011413a805511ae135c5704045800e22d403488b3014219d42a880030026)))) (q (q (ReplayFast.packedGroup 6 0x2fe45a880c50c66001c06b8b150caa2d7c59485a70ba62b9c5b08003117222d4069801312be1df42ad8be3177226443bd80670016009c0108c49000a004c45c877d116a001c45e80d312be2d4406b8b1500062b6c5208ac90e76156c5dc86331652169c2e98ae717f22f8c4c8800b18a202841a78a7508ee31cc1c487090cd2003c2c58b730fc230d439f81a50b0a006a010c013000a22e43be8bf916a2290456d80c50c66001c06b8b150caa2d7c59485a70ba62b9c5b08003116a156c5f189910ef6019c624834f02a6228405580d312be334c23f8b77016a02ec2468021000e035c09380051172034c05d8003116a156c5dc85f90aa22b6c5208ac90e762c545a88013076609f42c5829b083e295c265868913aa136402f821700ae27f455a82550626090a010cb73004a001445c80d30176001c06b8003116a156c5dc88bd01421cfc03681a50b0a0584037807500422a22012c05318e6058403a81310191008631785890231006e0728a88801f1c2418088bd083e00ac0d784cb01162aa2005c8b9117a28840518c3516e6221c036858b0e1200aa003c8b30c16001c1e388bc800f22cc4dd8a5514821a5c03587611592029c51688e30026001445c877d17f22ca42e9803b07e611ac1138007162a015400d8b6101522d4414d8a7b0ef6019c0028bf914f622e445e8013116a0d3c459854700061df462480d30e3e009404e81bb17722dcc10b80a30ce23144013847f001619c400288b901a62ee42fc88bd0006004c13e83a707121c2454480ad156a029424d82a30a6e289c04788f2801731cc0368a7500a608ec09380b500be0fac6694007965e22f2002c8b5117a00143fe87550ea6192c4314005917a2cbc00188b514ee22d445e802d0ca2193c57f8005000e088c0dd891f001e13bc0508b2f0016034c009888b0892000c2a880e300420c0c1838305158a286c2cb824f0f6e1ed43e9802f09361a2c248892904e209144f08091009e034c0098449039207144668035120d013e0fa85d70266046c2cf84b916ce11ca017c0a10446034c0098afb01660cec25c8b9c8043034c00980051116002c0038223005a06ec48f84cb116a22f4328864f15fe003c2248021005e034c0ac8013089222d42a888bd07321ed41cb854b125a04145c6402f84960caa016c00501a6004c22488b50aa200b436082170fb900b600380a1000a088c0698159002611240168a9b15f607ac51f8189141900b64d380d300260014445800b0996001c05084ef0446056422488b5005a219426588bd165e000c45a85510026126c5e8806514721bac40a88170c3a0bd2016c1eb004206240ba81c103862f32010c0a104461e0c40080b30cb207c40c4819509020dc41db83a517c9003e00280070446002c069801311160e2456785ab001e06ec48f8b85099609c409985af0101003e0098005000e002c069888b0892008400786c080430e24180807109962f445124007917a2cbc00280d30026222c00188b50aa222cc3ea8021001600140698013111611241c485ab0cd2001c360812d001e06ec48f831111661f5445e8b2f000622d405e81ee800f034c00980051116002c1c485ab0cd20c0445987d5117a2cbc00188b50aa201c42658271092223b419582a30132021c12889d5000e126c24c85570d16193c3288793163213f421f83110cb623a42ae865e804327544328bbf0d0a140405e80211292193c328866915fe286c1838349055d008645987d5116a154456585b7134e16642b88402801f085c45a85510fb9002e0698013000a222c45e8b2f000622d43e0873f0df602e42c281bb001e22ca002ca410d2e22f45978b1501820d740058b5116be11ac2e98b29159205042d38ae7113a000c45a85511892008c5df802d18e61f0461a834f099e013c4af8cd300c606ec327865101c62bfc5f186cb00d2008420f81f90ce2085c04e85f91446295c52e87f7005e126c0028b4880d322f45978003116a008c432806301c60d0c0dd801301a609f4224855100d201ec1838ac50d161ed4248809480f722f445a8b2f004600b43e0804f12be219400180690d5e018c0718343099630d45a885d316522c545208ac90282169c573869701820d745af8be30d9606ec66983b3001611ac44e8c49069e133c639894501ee090c2d182550bea09c42ba802f08a6038452b4069917a22d401687c1186a2d442e98b29165e2c545208ac90282169c573869701820d745af800300c6038c5f186cb0c9e194457f8023009e257c66983b3001611ac44e8c49069e133c6398bbf10ca154424d8893111e21cc19d83d113be093c13187b714ae18f42d185f5005d018e45a88bd165e008c01687c1009e257c6698a410d2e2c54060835d00162d445af846b0ba62ca456481410b4e2b9c44e8c49186a0d3c2678c73177e219400185510fba085c03188650da626242a0839f11ea1f1c3868bbb16ce1744406406397c6018c36582b70042107c0fc867113aa295c0178a6d14d617045a485bb13920cf455185d7093607b2031c8b5117a15443ee821707662efc43280130686018c54d8bd1019623f2031c3b30026034c13e8449117a2cbc067833b06060c1c12a82b9091e06045ad80a4809f22f445a802d1166133434280d8805b004c06988bd165e008c13e88b5177e219422480030aa20374016801301a6) (q (ReplayFast.packedGroup 6 0xf72030c00f1569014e02980d28013002445e401f803e22f2012c0251179017e09a88bc8097012c45e405b8fbe22f202cca531179013e29588bc809b0d5445e4049956622f2022c5fb1179010e41288bc80830e4c45e4035851a22f2019c651117900a639f88bc804f193c45e40238b96295c03f84d880131cfc004400d836e1b14019804880132e5c45b8551001a126c04b8009005217bc01a802700b2216c0118029004e00d4220827d0bd6003424d87b106221a1441388b300a2028407980b280470fd41a9866d037619443278871151a20ec4b88609073612f4313804d0f46175c3e480231165009e04b80090bde22e442c86e90df220d442287e50cda19f41fa400d8fd6025c00480290bde00d43678ac110f6013c0dd864f151a026c2a8839b001a22e43f2866d0cfa0fd2006cb9304fa027c026800d0cea026431f8a5d0432084424b8493136e05cc46f4009804e1cfc33a80350052224c36786510c9e01644cc88b704fa17bc42b8bc50bd606ec323887b1726002445984b3151a2c2c1da868707ea15f451a80f501d21a540208270804f009c45c404180ba0a8c1184029805217bc2fe873f0012157c04b867f097a010446487c900961e8a020c885108a19dc3f44029806a00a439f88b3175222e42f788f917162f2442d89c50dde14641bb843511fa0c444468609104e175c4444029975222cc45c83b3006a17bc42d879712b61bcc2938451117217ac4598041006a216c4ad86f30a4e11442f78797117217ac3d880f50cd222cc02e8029116606ec367849b01420182014c0a100f200a4328864f1519010607484b3104e0c4402081bb08b21374306852f0ac1010601a800f15d900d600280450005003600b800c803f023400f40278d0e132200dc8b70736084c00d4025916a192c3408352804722d44f189d111dd008628c88bc803f084c0908bb1091e2a7a00dc92915690006000802b024e1c1200ac6b9000222f425d874b0a9e193c328851914221a841eb400d803e01da000c013000a009c0018285089222f444a874b001a056445a84bb17ae013c34581bb09220e2449480010036119c0ac874b0892153c0b58aff0a3200644a786a1119609c4158812d05be259400a401b8036119c14283af021628a402d822305ba081a00dc8b30fa21a644a780d1116617e426c4001800622f400288950e9622d43458491008a009c25d81bb113224a40098389009e2f5c2a8800d02b2112414288b90a9e05ac57f85190bd200043508337055600d4180813b0036004c1c482ab00820cdc09d827101a20adc200401b84e222cc096822301420df200ac7db1165003645a8027004622f40018005002612ec3278651001a0f3c0218015053a02bc02f4015804e008c0098005001a010c1e784bb037622f444a874b0f1e12441c48449050a00644a7866903a202142c4826d16c6017a006c0050006009c25d81bb117a22543a5878f092224a4441801307121944327855101aa008c2248285001a059c32686b70032253c55a87f112aa19a4031400d800a009c25d81bb117a22543a5878f092224a400983890ca2003401182850a32153c48d805f002a0ebc10b8671156a128458b8996802b22f40028003097614640138651123622543a5878f1106124400983890376154406a802308920a1400a88bd004e008c3da87b300260a14002800d02ca05442a885f7004a017c1d7878901aa000c44a83f50cfa255c4aa82630592017444089f4802b0fd433e801512521b840ee8019129e2ad435e816e802b1e8c3e2853b0eda2552006c8b50aa2001406a80270046118c22f8013050a000c45e84bb112a1d2c0dd864f0ca200343c7838b071212444418929002a0ebc010801b00ca146448d854f00d6001400188bd09761464328891b0e9622543c7888300fa193c2a880d507ea19f4034806d0f5201cc464406d917a0014001874b112a1e3c441807d0f4601cc25f406b842e19bc0498ab50f6618ac4cb87a300ba1f1444d853b04c62552034c78903ba08aa032c0270046117c45a8003000a12ec0dd88bd0e9622543c784911252220c009838907161944327855101aa118c224828502ce193435b894f156a031c3f8895500c7085c0e88a810c6e02442c14021804e008c22f88b50006001425d81bb117a1d2c44a878f092224a40098389071615442318449050a008445e8005000612ec328864f0aa21934271829c8043253c55a80c7042e0744048820903ca1e2401086b70fe2166a010c6510c9e14642708946802b154400180210029017e45a88b300be156c001405f804e008c00287d100260a142a388bd13aa1d2c4cf879f092224a455a82170139015e22181270bba2602019c8b7072209b44e080330eed01563a588bc80a7001400986f304fa292c3d0404f917a1d5432887e2807723fc45a402f889200f40bb402d88862582001c027000500ae38a88b4802b005400d402792c60012012c01301a609f400287cd15fe105c27f85c905be060200ac00511661a1400a4021800a22cc2a281b080371ac4002400f965e22f2005c03d089e17ac123819c800f31241a786f6800b001400988b9000e002c1d980d304fa119c37181090cd2016c1118207117a22d4045848d100616cc4d3400b917a0f1c06b8003116a22f400585e30b2a044408b400b95b62904564873b000a) (ReplayFast.packedGroup 4 0x142c7843d037612440fd81d08037005449388b8800f001c2c7800700aa005445c81bb1232009c0198043151a1f3c3e2897f0f6a10f451184910ec617e445b803500c2006c10b800307ea01f427a400798e600140178049186a00b401e803717c201642ad8add142a2b241a286df1446210c660834f000a31242fc8adb002a2fe445c8b5100460094344803b06b61d844e788b314ae1a1c33e8b5f0766257c05088751626089c669803f099e019c4568a83160e08844c68007008206bc13881e9024626443828a21098e1522016c00500b200bc5cb80050bf2005445c8b89008a00c42ad80bb0d1200ec188882700a2049c016848d0d8a075c21880570cd101162fc86891165010612a805f11fa0cea017c02f00d622da017c005116e112401e8015117201b4002800f042622dc224803d002a22e413e812103f202dc01784290866057c05881a703460114020825b0b121b140414041800a22dc01e85f9002a22e4020806f1172017416483b5076622cc025804f09f624dc3cc406f896a01bc1888497092623a44db81bb17a20872037c85b0bf212d4311814c80db19ec1cd406b800a00241f44041916e0ab41cd4015802a001409380650e0900562c786e9008201640698015000501a648c871e801722dc16b800a80cb2cbc45e40638f66))) (q (ReplayFast.packedGroup 3 0x16003800517aa2f5c546800117950016003801511720194002838d060217e43df885b0ab622dc000834317ba2f2c4e2800f019a22f2007c94f0dde008400f87c3091a1172003c0070056004c046821313f9001e003802b002a22e400780170376009c0198a8d0f361ed400c8017037600ac2434019800a034c0298063087a016c0268467089200644a78491116624a40234017802e00ac0938704802f163c002400f8052015418385670009001e00a88b9000e034c49385e1000f003c36f8a19000e015400282130112005c00e84cb12f622cc03489fc801f22dc007802900aa0c1c2b38004801f003c003808b0036) (q (ReplayFast.packedGroup 1 0x1e4c01088b700720e6c3f18213091a17e41f4849b0012030c38f81270016004401e844f06a622cc53e8177017e036c44680b10019000600380011795) (ReplayFast.packedGroup 0 0x116a15440028003000e005445c8065074e000437886ef0dbe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008840800000000008000200000000004002000a0000004a0200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008840800000000008000200000000004002000a0000004a0200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008840800000000008000200000000004002000a0000004a0200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 55, 58, 85, 87, 101, 114, 157, 175, 219, 226, 231, 235, 250] 0x40008840800000000008000200000000004002000a0000004a0200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
