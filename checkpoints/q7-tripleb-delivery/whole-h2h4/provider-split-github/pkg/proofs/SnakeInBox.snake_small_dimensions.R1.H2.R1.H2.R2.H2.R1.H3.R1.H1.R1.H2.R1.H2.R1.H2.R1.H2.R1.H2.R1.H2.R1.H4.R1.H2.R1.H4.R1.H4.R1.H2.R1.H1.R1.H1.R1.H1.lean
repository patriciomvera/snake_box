import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a233c48851)) (.fork (leaf 0xda1ac3284d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e63ac71863)) (.fork (leaf 0x14224447889) (leaf 0x110619268))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1822fc5d8af) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1c23646b899)) (.fork (leaf 0x1021e43a839) (leaf 0x12e82c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e22c457831) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1d638c5586b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x11e88c)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e61d439853) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1d62ec578ab) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1d239c72869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xb155b2b4)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x18628c41803) (leaf 0x105603262))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1722dc5a899) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1de39c6786f)) (.fork (leaf 0x1be27c4d88f) (leaf 0x140850))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd159b244)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 0 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 9 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e635469893)) (.fork (leaf 0xde1ac3384f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ce2bc53827) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ee3a473867)) (.fork (leaf 0x16a2744a893) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1ee39c6b8c7)) (leaf 0x2023045f8bd)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1f61ec3583b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2e45b837) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x120890)) (leaf 0x1da374668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ae34c63897)) (.fork (leaf 0xfa1d439855) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1de2fc5782f) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1de3b4758ab)) (.fork (leaf 0x17627c4e89b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xb956b236)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e639c728e3)) (.fork (leaf 0x19a2744688b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x20238440861)) (.fork (leaf 0x17a2ec5583b) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1f63cc71873)) (.fork (leaf 0x14227c4e891) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0xd85a9248)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 2 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 11 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1b42682d) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ea3945a875)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ca31452865)) (.fork (leaf 0x1a22c448889) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1fe2fc5d8af) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f63746d85b)) (.fork (leaf 0xfe1ec3583b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x15222414809)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ba2844e895) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11f88e)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b235c69897)) (.fork (leaf 0xe618c29833) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f63cc758db)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1722644a889) (leaf 0x139842))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xb5563234)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1be35c6789f)) (.fork (leaf 0x13623445883) (leaf 0x1328b4))) (.fork (.fork (leaf 0xb615429843) (leaf 0xea1942a845)) (.fork (leaf 0x1822e45a899) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ee3d479873)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xd4da2246)) (leaf 0x1a233c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 95 [93, 87, 127] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 1 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 10 4 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xde19c2782f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1d22a452889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11862926c))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1f63cc6d8d3)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021fc3785f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1422741081d)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de3ac738cf)) (.fork (leaf 0x14227c4b88f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xcd593242)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xfe1dc39867) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x5b036)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1de3ac7186b)) (.fork (leaf 0x17627c4d893) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd619431823) (leaf 0x11d80a)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1e6394718a3)) (.fork (leaf 0x19e27c4888f) (leaf 0x10d613424))) (.fork (.fork (leaf 0xba15422815) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822f45d89d) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1822844e899) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xdbdb035e)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 8 3 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(prev h 12 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1c234466891)) (.fork (leaf 0xe21b43282d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ca2d452825) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1d2394628a5)) (.fork (leaf 0x16224446889) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1822fc5789f) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1f23646b859)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x14620c11803)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1d632c5586b)) (.fork (leaf 0x17a2744d895) (leaf 0x12de54278))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xc3d802fe)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61dc39853) (leaf 0x12a824))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1422644b889) (leaf 0x11e635270))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xb355f2bc)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1be36c6b89f)) (.fork (leaf 0x15226444809) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xf61cc1d833)) (.fork (leaf 0x1822e45b899) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x2023c4748b1)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xd2d9e33a)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 95 [96, 87, 79] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 5 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 0 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 9 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1722a453889) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ce31c53867)) (.fork (leaf 0x1aa2744c895) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1b235c6a8d3)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1021f43d875) (leaf 0x130830))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ee2e45b837) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1e23bc758af)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xcb58f240)) (leaf 0x1a23346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1ea1d432855) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x87)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1b62744d893) (leaf 0x125e44274))) (.fork (.fork (leaf 0xce19431843) (leaf 0xbc5712e0)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1d6394718c3)) (.fork (leaf 0x13e2444788b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xea15429815) (leaf 0x1d239434865)) (.fork (leaf 0x1762ac4d83b) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1822844f899) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x12581a)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 7 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 3 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b6354698c3)) (.fork (leaf 0xe21bc3384f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11462126a))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x1da394668c5)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf61cc2d83b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc758730c)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1b235c63897)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x17e2bc5382f) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23a472869)) (.fork (leaf 0x1b22e44c889) (leaf 0x12263d272))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x11b806)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fe37c6789f)) (.fork (leaf 0x15626c45883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xe615429843) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1f22e45a899) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xd65a5348)) (leaf 0x1de33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 6 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 10 7 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b235462855)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1de3ac738e3)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x14622c41803) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xde19c17827)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fe3bc758af)) (.fork (leaf 0x17e2844f81f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xcf597242)) (leaf 0x1da3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ee1dc39837) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x2102202402803004)) (.fork (leaf 0x1822c457891) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xc05792f0)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e639c718c3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1de33c5788f)) (.fork (leaf 0x1822f45a89d) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x14e29451883) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xdcdb2362)) (leaf 0x1e2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 8 7 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 4 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 12 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e2344668c9)) (.fork (leaf 0xfa1b43582d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x10213d) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1a224447889) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822fc5b8af) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1b235c64859)) (.fork (leaf 0xfa1ec3983b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x11620c05803)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1422744d88d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xda19431845) (leaf 0xc357f23c)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61ec3b873) (leaf 0xeadce252))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xb255d2b8)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x15224444809) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1622bc1882f)) (.fork (leaf 0x1722dc5a839) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0x2023c4778b1)) (.fork (leaf 0x17e27c4d81f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xd1d9c336)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 95 [96, 91, 87] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 5 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 0 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 9 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1de1bc35867) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x15229c52889) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1d239c53867)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13683c))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1da3ac668cb)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ba36c6685d)) (.fork (leaf 0x102a03) (leaf 0x1005f925e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13466127c))) (.fork (.fork (leaf 0xee1a433827) (leaf 0xca58d240)) (leaf 0x1da344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ee35c63897)) (.fork (leaf 0xf21d432855) (leaf 0x12c828))) (.fork (.fork (leaf 0xd214424809) (leaf 0x85)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1da3ac718ab)) (.fork (leaf 0x13e2744d81b) (leaf 0x125643274))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xba56d236)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ce394718a3)) (.fork (leaf 0x19a2744888d) (leaf 0x133836))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xea1cc32863)) (.fork (leaf 0x17e2ec5583b) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e638c69873)) (.fork (leaf 0x1c22844f89d) (leaf 0x142854))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xd95ab248)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 7 4 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 2 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 11 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ae35469893)) (.fork (leaf 0xe21bc3584f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13625449883) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x17e2dc5789f) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f636c6585b)) (.fork (leaf 0xf61cc3585b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x17a2844e88d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xc6d8623e)) (leaf 0x1d633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be3646b897)) (.fork (leaf 0x1e61cc31833) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1f63cc7587b)) (.fork (leaf 0x17e2bc5582f) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1722844c889) (leaf 0x12163b272))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xb6565234)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13623c45883) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb615429813) (leaf 0xba16c2684b)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1f63d479873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x141852))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xd5da4246)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 95 [91, 87, 79] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 1 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 10 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ba3646a855)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1d22c454889) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ae2644b893) (leaf 0x13783e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1da3ac728e3)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fa3746a89d)) (.fork (leaf 0x2022043e879) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xda19416825)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1de3ac7386f)) (.fork (leaf 0x17e2844f88f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xce595242)) (leaf 0x1da374668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1c23646b8d5)) (.fork (leaf 0xee1cc33837) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x72064)) (.fork (leaf 0x1e22c4578a9) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f63bc7586b)) (.fork (leaf 0x17627c4d88b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe619431823) (leaf 0xbf57723a)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1d639c718c3)) (.fork (leaf 0x15e27c4788b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1822844e891) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0xdc5b1360)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 8 5 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 4 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(prev h 12 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1a233448851)) (.fork (leaf 0xfa1b43282d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1da394628a5)) (.fork (leaf 0x16228448889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c23646a899)) (.fork (leaf 0xfe1ec3983b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x12222408809)) (.fork (leaf 0x1ea2d452895) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x17a2744d88d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xea19422825) (leaf 0xc4d82302)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b235c698c7)) (.fork (leaf 0xf61cc31833) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1622bc5582f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1d239c54869)) (.fork (leaf 0x1b22644b889) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xb4561234)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1922a444809) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x20230440841)) (.fork (leaf 0x1f22e45b899) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x17e27c4781f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x123896)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(prev h 5 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 1 2 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e635c69853)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1622a452889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1be36c6b8d3)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c23746689d)) (.fork (leaf 0x1021f43685d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ee2dc53897) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e23bc678af)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x121812)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xf21dc39837) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x5702e)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1b62744d88b) (leaf 0x126e46274))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xbd5732e4)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1d639471863)) (.fork (leaf 0x19e2444788b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb215422815) (leaf 0x2023e440879)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1822844f891) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0xdb5af24a)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 3 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 12 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b635469893)) (.fork (leaf 0xe21bc2782f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16a2644a893) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x1be35c678c7)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c23746d89d)) (.fork (leaf 0xf61ac2d83b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xba1540e815)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xc8589310)) (leaf 0x1ba334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1be35c698c7)) (.fork (leaf 0xf21d439855) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d239454869)) (.fork (leaf 0x13e2744d893) (leaf 0x12363f272))) (.fork (.fork (leaf 0x10415f) (leaf 0xb8569236)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13a2444688b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xba16c2a853)) (.fork (leaf 0x1f22e45a839) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f63dc79873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x124898)) (leaf 0x19e31c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 6 7 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 1 (by decide)),(inc h 2 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1298a2))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d239c728c9)) (.fork (leaf 0x16e27c4b893) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1f63cc758e3)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1c237c6d89f)) (.fork (leaf 0x14624c41803) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x620bc1682b)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x17e27c4d897) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x122894)) (leaf 0x1da3746684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ee1dc33837) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2402803004003004)) (.fork (leaf 0x1e22c457891) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13c848))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xc157b2f4)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19e27c4780f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2d44e83d) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15629c51883) (leaf 0x144681286))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xdd5b3364)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 4 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 12 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c2344668c9)) (.fork (leaf 0xda1ac3282d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1da3a472865)) (.fork (leaf 0x16224447889) (leaf 0x110619430))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822fc5d89f) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1c23646b859)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1422744d895) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xc2d7e23c)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61d439833) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x138840))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xb1d5c2b6)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1c237c6789f)) (.fork (leaf 0x13224444809) (leaf 0x105e04262))) (.fork (.fork (leaf 0xc214427849) (leaf 0xde1ac1782b)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1de33c5786f)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xd1d9c244)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 5 3 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 0 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 9 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b635c698c3)) (.fork (leaf 0xde1ac3382f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ce2dc53827) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1d239c638a7)) (.fork (leaf 0x1aa2744a893) (leaf 0x115623444))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1a233c668cb)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x13e25c0f817)) (.fork (leaf 0x1722dc53897) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xc9d8c240)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee37c6b897)) (.fork (leaf 0xea1cc32855) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb214424809) (leaf 0x5)) (.fork (leaf 0x1de2bc4782f) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1de3b47586b)) (.fork (leaf 0x1b627c4e89b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xb9d6c236)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ce394718c3)) (.fork (leaf 0x13a2344580d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb215429845) (leaf 0xd219c32863)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1f63cc69873)) (.fork (leaf 0x1822844f89d) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xd8daa248)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 7 3 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 2 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 11 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21bc35867) (leaf 0x12781e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x340580a012223846010) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x19222424809)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1422744a81d) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc658523e)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1e61cc31853) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f63cc758bb)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e23a472869)) (.fork (leaf 0x1b22644a889) (leaf 0x1398c2))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xb5d64234)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1be35c6785f)) (.fork (leaf 0x15623445883) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xde19c27847)) (.fork (leaf 0x1822e45a839) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1f63d4798d3)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xd55a3246)) (leaf 0x1a233c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 6 3 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 1 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 10 5 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ba3646a895)) (.fork (leaf 0x1de1bc3384f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1722c454889) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13e2644b893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1d239c728e3)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ba3546685d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x14227c1081f)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1de3ac738af)) (.fork (leaf 0x17e2844f897) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xcdd94242)) (leaf 0x1a23344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe1dc39837) (leaf 0x12d82a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x6a054)) (.fork (leaf 0x1822c4578a9) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1b627c4d893) (leaf 0x128649276))) (.fork (.fork (leaf 0xe619431843) (leaf 0x11d88a)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e63ac738e3)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1c22844e899) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0xdc5b124a)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 8 4 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(inc h 12 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e234466891)) (.fork (leaf 0xfa1b43284d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1d239462865)) (.fork (leaf 0x1a224446889) (leaf 0x11161b434))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1ec3985b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x18620c21803)) (.fork (leaf 0x1ea2e45a895) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ba2744d895) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xc4581300)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1e61dc39833) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1622bc558a7) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1d239c64869)) (.fork (leaf 0x1722644b889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x11a804)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be36c6789f)) (.fork (leaf 0x19226444809) (leaf 0x107607262))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1722dc1c837)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x123816)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 5 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1e635c69893)) (.fork (leaf 0xde1ac2782f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d22a453889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1ea3cc6a8d3)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1c23746a89d)) (.fork (leaf 0x1021f43a83d) (leaf 0x1308b0))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17e2dc53837) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23bc738af)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xcbd9031e)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xf21dc39867) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x5602c)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1f63b47586b)) (.fork (leaf 0x1762744d88b) (leaf 0x126645274))) (.fork (.fork (leaf 0xce19431823) (leaf 0xbcd722e2)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d6394718a3)) (.fork (leaf 0x15e2444788b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x2023c440871)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1c22844f899) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x12589a)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 7 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 3 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xe21bc3382f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13a2644a893) (leaf 0x114621440))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x1ea3946a8c5)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1f61ec3985b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xde13c1780f)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23b4758cd)) (.fork (leaf 0x17a2844e81d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc7d8830e)) (leaf 0x1a23346588d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1ee3646b897)) (.fork (leaf 0xf21d439865) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x15e29c4782f) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d239464869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xb7d68236)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1be33c4f85f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1a233c2884f)) (.fork (leaf 0x1722d44c839) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f63dc798e3)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x124818)) (leaf 0x1de33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 6 6 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 2 2 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e61dc3a873) (leaf 0x129822))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023e4748d9)) (.fork (leaf 0x1762bc558a3) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1ee3cc738e3)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x18622c41803) (leaf 0x103e00260))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xee19c1b827)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1de3ac678af)) (.fork (leaf 0x13e26c4b88f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x122814)) (leaf 0x1da3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1dc33837) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x610a212422843084)) (.fork (leaf 0x1822c457831) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de3ac5586b)) (.fork (leaf 0x17627c4d81b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xc0d7a2f2)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e639c718a3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x134838))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x17a2d44e895)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15629451883) (leaf 0x143856))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xdd5b324a)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 4 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 12 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a233464851)) (.fork (leaf 0xda1ac2682d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3a472865)) (.fork (leaf 0x14224446889) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822fc5b89f) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f23646b899)) (.fork (leaf 0xfa1ec3585b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12620c09803)) (.fork (leaf 0x1722d452895) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f63ac5586b)) (.fork (leaf 0x13a26c4a88d) (leaf 0x12d653278))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xc357f2fc)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61dc39863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1d62ec558a3) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13225c4a889) (leaf 0x11de34270))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xb2d5e2ba)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19224444809) (leaf 0x106605262))) (.fork (.fork (leaf 0xe214427811) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1822e45b8a9) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023c4748d1)) (.fork (leaf 0x13e25c4781f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xd259d338)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 95 [96, 91, 79] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 5 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 0 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 9 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1b635c69893)) (.fork (leaf 0xfe1bc3584f) (leaf 0x128820))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1622a453889) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1de39c53867)) (.fork (leaf 0x16a2744c895) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1de3ac678cb)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x104a07) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xba16c0e81b)) (.fork (leaf 0x1722dc4b837) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1e23bc758cf)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xcad8e240)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xfa1d432855) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1762744d893) (leaf 0x125643484))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xbbd702de)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19a2744680d) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xee1cc33863)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14227c4e821) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xd9dac248)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 7 5 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 3 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 11 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ae35469853)) (.fork (leaf 0xe21bc3582f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1a625449883) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x1ba354668c5)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f636c4d85b)) (.fork (leaf 0xf61cc3583b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x13a2340e80d)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1422744681d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc758723e)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1e61cc29833) (leaf 0x12b826))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1b22844c889) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xb6d66234)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1be35c4f85f)) (.fork (leaf 0x15623c45883) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xbe16c2784b)) (.fork (leaf 0x1722d454839) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xd5da4346)) (leaf 0x19e32c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 6 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 1 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 10 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b235462895)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xca12422843) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1d22e454889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16e27c4c897) (leaf 0x1378be))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1ea3cc728e3)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1fa3746689d)) (.fork (leaf 0x12622c41803) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x7e0dc17827)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xced96242)) (leaf 0x1ba3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ee1dc39867) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x73066)) (.fork (leaf 0x1622bc54831) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1b627c4d88b) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xbfd782ee)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d639c718a3)) (.fork (leaf 0x19e27c4788b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1c22844e891) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdcdb224a)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 8 6 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 4 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 12 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xda1942682d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea39462865)) (.fork (leaf 0x1a228448889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1de39c578a7)) (.fork (leaf 0x17e2ec5789f) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1be3746d85b)) (.fork (leaf 0xfe1ec3585b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x10114b) (leaf 0x1322240c809)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11f80e)) (leaf 0x1d636c678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1e61ec39853) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1de2c45788f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1422644a889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xb4d62234)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x11e23445883) (leaf 0x132834))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xda19426845)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xd45a1246)) (leaf 0x1de344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 95 [93, 87, 79] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 1 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 10 3 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1e636c69893)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1722a452889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16a2744a815) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ee3cc6b8d3)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xf616c1d81b)) (.fork (leaf 0x16e29c4b837) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x14227c4d897) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x121892)) (leaf 0x1da3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf21dc33837) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x5a034)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13b846))) (.fork (.fork (leaf 0xd619431843) (leaf 0xbdd742e6)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e6394718c3)) (.fork (leaf 0x15e27c4888f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x2023f44087d)) (.fork (leaf 0x1822f45d8b5) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c22844f891) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xdbdb024a)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 3 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 12 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e6354698c3)) (.fork (leaf 0xfe1bc35867) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x16e2bc53827) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1aa2644a893) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x1de39c678c7)) (leaf 0x17e2bc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1f61ec3585b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2e45b897) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1da3ac728cd)) (.fork (leaf 0x17a2744681d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x120810)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ee35c698c7)) (.fork (leaf 0xfa1d439865) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023fc778bf)) (.fork (leaf 0x17e2bc4782f) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1de3b4758e3)) (.fork (leaf 0x13e2744d88b) (leaf 0x13a844))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xb8d6a236)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d639c728e3)) (.fork (leaf 0x19a2444688b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf61cc2d853)) (.fork (leaf 0x17e2f45d83b) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x14227c4e899) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xd7da8248)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 2 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 11 3 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e61d439863) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762bc5588b) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xb0d5a2b2)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x18624c41803) (leaf 0x1318b2))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1de39c678af)) (.fork (leaf 0x17e27c4d88f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd0d9a244)) (leaf 0x1da3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021e43a859) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x640a813024043084)) (.fork (leaf 0x1622bc48831) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d638c6586b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x11e80c)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e63ac718a3)) (.fork (leaf 0x12223c46889) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ea3545a895)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x144e82286))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x12681c)) (leaf 0x1e234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 0 2 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 9 3 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11465248a60889b174458385d288971c3c2b085d0889306540f244419052089a0b9c17314d910f60a6819f045510de3f787f1150510a62d18b070b41107650b8a211505105e1ca8ad1072d10464378b2f10d106e667d81b919f90ffe3f08b230fbd0fee3a289fd12290ec61d88a7287f31dec4c7427184e209ac1124081810214c4539406b94ea0e441cc806b078e08a21faca6d020e108c0b443f3820e0ed21f6ca0113d105b60b68a6c87c729bc3f787f10d221a644fd89f715061b441edc6cf07ad0f665008a0505f10f5e3f987ed04550f5645d88c715050ebe43b83ae87670b7416f82248763076442183af90f608aa1d6ca7108ea02340d543ab9022205411341b194e206d455d81b08753023453841d994e620fc0ec8842874f0e8c1d2c2d505a208921d1c27505790e7e7828f14856f0adc6ae438b856e356a1b1c2b71ab10d8615b8d5686bf0adc6aa426184c231c21aec26118dd0d6e1308c6c86af0984635434b84c231a2131c26318c50d261318c608683098c62f432184c63172179c26318b509961328c4685e3099462242ed84ca310a171c26518810b861328c3e85b7002c61b42d985362f92167c29b17c50b3614d8be085930a6c5ef42c581c62f0a148c29117650b061488bb0852f0a5c5d242a3852e2e8a133cb950546099c5c342bf85462e0a02bca6700ad0af619b8324857715e452b86ec857317b42f78a82856f35440008d52853320244058a8282d305a4536428f91fa23fc113428d97762ef4142c52f14dd099661d82351879098e62b8c59021b29c40868a76825b31cc63a812d14d50986632824b18cd03966148c2715622ffa066c0cd1825002e0058c231826097c00582870536308c0728bd517ca2fdc005829b01c6308c0728c25181630345ff8bf317c60adc5e9425f97d22ab45f540e598262f2c5518bcc80170ae4072829b17ce0a1c5ec829917920a445dc826304c20994142828d04be002c7898f111691002e0058b5684bf097c5b2428d851a2dba142c28516f909961328b8c84c309845ce4263851e2eaa072c29b050e038c148829717f62ff45f58be517aa2f5c5e68bc517662e9415d826704c62e145c38b8116ea03945b942bb972a16ec5c842b985360a1c0718c0f18222ffc1548bf717ca2f5c15bcbc317762a7c5de42a997fe2fa45548bea85470a8c5b8822d16e50a8e1318b7485372f6c11b8bdc850f038c14c8bc681c70a6c151828704ce098c5cb8b9917222e145c38b8116ea038c5b942a3852e2e9a14dc29117690a6614c8297051e2ea214cc291176d0a5e5cf800317410a465d6822f175d0a3e130828717350986132826117150996142826516f50a16146828516d90a36146828f1e223c3c5a3428f80162d52146c25f16c50a1e130826717110986132826116f10996142826516d50a1614282871e1e3c345a2428780162d4a142c25f16c1099e130826316ed0986132826116d1099613282671e1a3c2c5a1426780162d42132c25f16bd098e1308b6704c609947848f07167d09960058b4c84c7097c5ad426184c2098c7858f091681098e0058b4e84c32d7412fca6716b1002e5318b4a80130024578800a84bb0024577800a84b70024576800a84b30024575800a84a70024570800a800f0024566800a800b00145498006849700145488006846f00145478006800700145468006800300045458002846b00045448002845f00045438002845b00045428002845729a45328a7e8453299c5318a7c844f29945348a7a844b298c5338a788447297c00542219472002a10cc9c7001508263b8800683ff1dbc00341fd8eda001a0ecc76b000d07563b48006839f1d9c00341cd8eca001a0e5c763000d0716396800283871c9c00541bd8e4a002a0d3c7230015069631b8006834718cc00341a18c62001a0cfc62f000d06763168006833718ac003418b8c52001a0c2c627000d060e312800682c717e400141618ab2001a0afc557000d05362aa8006828f154c00341418aa2001a09fc54f000d04f62a68006824f152c00341178a92001a08ac547000d044e28880068223143c003410f8a1a001a085c50b000d0426284800681f3141c00340f78a0a001a078c501000d03b627f800681d3135c00140e789aa000a072c4d10005038e267800281c3001c266800481bf001c265800481b7001c264800481af001c263800481ab001c262800481a3001c26180048193000c2608000818f000c25f8000816b000c25e80008167000c25d80008147000c25c8000813f000c25b8000813b002425a800a813712ac00440998902002204bc2670009025613280048127098c002409184c20012047c25f0009021e12e8004810b096c002408384b2001203ac22b000101ce113800880e30894004406f822e0012036c115000901ae089800480d3027c0024067813a0012032c09b0009018e04c800480c3025c002405f812a001202ec0930009016e04880048093023c002404780e60002021c06f000101060368000807f01ac000403380ce0012015c065000900a602f8004804f0174002402580560002011c027000100860028023000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x4cc08080ea8b370cec2dc451f867629cc4fe85b88a3308bc28f851884bb09745208a5c873327fc53a8a051402166c1cc462b91ae223c1944629846a0dac07780ea8b2727fc2c944d194ea0f242684231800208ec1b4823084a7094c44688dc88a308d4098810301d5002600484508c4f08bc245462594ee28a41f98a708c4730a42f38c268967109c0048353091e12ca310c5a515fa16aa30fc1e7158207aa30eca6f0d322bfc34b411984960f2407e817701e6046220bc41714e9186e3348a6c8c3319bc53643b5876a29da30bc69514dd18563498a6e8c27001c39446118cd629b2307c66d14d90be617c8a728c1b00043984603922e29d2257c25d095d156e11b855a8bff211453945fd908229ca2fdc001046117e64218a728a27000c28945f784a623721c8c39114e917d611a80ea85ef0bdc53942fb85f629ca17ec2fd14e50c061808a7285ff0bfc53945f3845e01da2f8c22d005905be0b78a6c84d3001413445ef873229d21c7c38f14e90e561ca8a7487270e4c53a4439876e29da1dfc3bf14ed0ef61de8a7687770eec53b425984b210e20b5c16b14d9056e0ad8a6a82ab0554535415182a229aa0abc15714d505660ac8a6a8bdb08d42ff41af835e29c20d6c1ad14e106ce0d98a708bd7246453a45e9923629d22eec91d14e9170612e8a5c85db1a4453742cd922629d214bc22f0a31097e00484b2807b00f453540a785da029c6188c270bce30a2053c5c1059a304c12f82cd182617040538297180a2fb41648551051a0b041518587057e2dfc54b8b8084bf2ffc601825f052d029e5f480a717d5175610781f08b9b383c2628e1082a7054c53545cb8de614b42d34345868a227c19343fb87f629d22e4c3710449124600484910965171e4c98b251315161e2c38b92859b0b3460d447788ee3b622e2c4771dad17061668c1c851b0a345df45518aa22f3a2dfc17f0d0229b213cc27504f226ec4c545bd94e61d14459883e8b77199c5364419885a106454045b994e60d143a288468b6f383c43e8e108b6b19fc0c7822b0b67001411445b19a6e084c69a45af9a1633bc67345ad9b821fd46e1459f86462a9c1964425884a29da2cec1070779166e1238a728b3329c40d981ab077a01742714597817612640f8417182e229b22cac9fb13ee2a0a2c9ca75140228145398247072116461948ad5064516364dd84ff1315162643c88751505160e53a8243078e0e5226dc331069e0cb21dcc42b02420fda109c21314e10b6e0fb81e6859f03e408887c0858b0c3443e8a728553191c3248226854f0ee453b429b845a136a143c6430c7a089a132c2b3054e0c8a131c77b133e1f2a130ca6f0d322c2c34a40e394de27fc3028690819b267c476850c801716242c6826104c60a4462a8265059e0b1400580e3050e0a6c61b8c2718722fa415480cd17d630a42c18bbc819b2f0c5eb80cd17d630a42d78bcc819b2f945e98be317f2302c0668c1e858b0b145f982db01ca301a167c2db01ca0b3c6058c21001630e22c6c12d18fd16266418c9085e304b463e429185e216241668c2105220b3c6064589986a0b3460d8c13186630a45598c26859b0a446048c0705520a5e1338bee8523099c1628bf484cf0b342c4858d05220a5c2c382668b1b0a345e045898aa22f422c3cb8f09fa2e422c2cd43000e35122c0cd7d000a35fa2bfcd8b0efe36322bece4311ae39122acceab13463ab223bc4771daa1424769447788ee29d22abcef504ba3bda16ccefd00123bfa167c2c517f20b642a8828717a90b161678557051a0b122abc55117a515566b7875f1ae106ae0d58a708aa703f40bb81708aa32f2c2a28bcc8a9f36ec6e68dcf1b82370c6da8adb1b59153645788a91505152e4c98b271319152634b8a6e8a8f1ff411541d594ea08240ea89168a8729d43a1891d039e08243f045418aba157c113453d8ef6267c4c8453b94de280434945379d160f34746452f94de044c115819d03461a4a0afca6d0cd20614089822a827b04f40af85d28a37145436884368a2f20f4539418594da133c0c286688a2b1b5436c83d68a2333ec67e86dd14dd143e4f38b2b13dd06d60da8a708a1b263458989948a1723a447582268a13284453745078baa045c282c5e10455140e05d8355064d140605d849d064d13fe3c68793044d13a653a83690726138e1e383c9045110161c1838104490ff61fe84051501136653988431636211208bc5d5022e174226bc83f14e51356231836d08b1134e48a8a7489a303cc20b44cf8cca29b2266ca75079203cc1ca439794ea0f24079839689970efc55c83b8838333ec0e08cfc899329dc1fa8a70898f158c44c44779da63b5423b8a0314e5131644588850455130e55b816e898332bc661402f805e29aa25fc84714e512f65368173157205b225dcebf04b23b0225cc115027e177225bcac703cd11261068448896b08ac39f884689630c9c56e8322895b378c6fb44ab9c9e094c72844a99376265a253cedf094d096e12d8ee8894f096c7734481890229ca24fc5d715ea1762124c2490e9229d2246c8db09f61132245c55d0a31121645c88a30649120617e8ad105fd11fe4dd898e88f3264459e898e87973a2c1e58e8c88ef3b4c2348ed488e31fa457c87e688d7221c541425b9dc6096c772445589f6112a229c7a10f561f8a220c82b0881)) (q (ReplayFast.packedGroup 6 0xac61e282b08f2b0cec1a684b48eeb33ec36b8cfc87f7276c4c841fb94ea239c4cf860707f507d60fd81f515011dce08e8a6a8ee327b459e89ea8edf0654538476d83ee29aa131c74504c51dae0fb8a6a834306842a44217842e10bc12f47699c5e0d82300c2270c0217b2089ce071c3903de08980f70c3101e603c85f28ecf37347388de11cc637cc1b08e071c3a38ba3b2cc4b01ea31223b1c0d701a203dc0af4761842a1d7609b81e48d6b014c35a475987ae08ac3a787e88eaf0cec192475383ee29aa3a8ca6d09de043c2e9474d858a08a23a5ceb5086a3ada3a4c6350afa096c2e282f1094e0d7239bc9a115050ac61e18a80854b0a94158859e8e6b1d5439d88e90c191cce09f85d28e4b1c9453b473186522b5c192472f99b233ba395c72b163a13cc4dd87e48e5b1f1458b87c68e5713cc4dd87e28e53149414b472787ae08ac3a082628e4b0f0c20d83bc8e4700041134721875e08ac3a788708a43148414b471f81620cec194471b89a606842ee44df83ca2afc0f542b989be0a6a087ca6d09de03e408781110c361f144d489b913420ae238cc99f0e2f1d14085c7c302161f2a25aca7307620ebc29584b48e2b13942f085a88bff0ebc115873f0bfd1c3657d85488e17177c29c85d68e0f100c1dc470594e61d1450784d68dff14fc14b4415882a0fda375c5e108791ba632282db14d51b860fa820703d511a6509846914e51b7617681410a9116f62ef85270b4d02be5398a0f0b7902ae05580af0449151e2a386d70db61b822a3c6d30db61b7436b854715051b863ff822a8db3269c4cc89948dab06640cb869e859b181c4ae82cc8d9f065428446cd934e266c4ca46b988c61ae20adca6b02aa2ad40ad46cb884a10843ef46c989c20a6a363c7df0fc6072c0af46c586d60da411246c3820617d2360c6411376262a35fca750bba17a43a08607045507f62f481fd09a51af639d860c8d7729cc295861702c217e2284c0b10a11130e53684c302d91ae623489e88b930dbc2e446b7847217ea35ac031015e047c2f846b381e60562358c199032e0892357c23d0bf51ab608085f48d570dfc1be82248d5305dc0bd82288d4f0dd4352c46308b1142610681f7023a07c2265c4cb14ed11a6284846914e900e6535803902f6055a351c9fd11ce27a2350c571052d0d361a688b314e51a7e144828b04491a7647788f1044d1a6647786398eaa1832319cde51bdd18c6539889f09ad18be6f58e048c5b37ac6ff45b59b8e376a2d8c2c11b61161e6ce8db08b0b36746db457f8b0a15fa2c0cd011a2915666808d1a8aaf3354675455599aa33c2096c12d198501460288c9e8aa3321c64f44bb80a232621afcc8719310d2e19085b11b910c8616085811b650b061a582c106420d7c6b3434b8aaa367a160c34b058218cc696434b85e618c468b42f385e618bc68142f385e618b467642f385e6161c66b42f3825a1564662412d81520d2c65840a980a20bcc64d405185c204b4644402d801e0034116805104e200b203bc22f015201f40c98076894b19dc0c385b4891720ac290822f0a7e122a102c4a50409099e13386388547099c60b82a30aae30ba170c26705c2154460c4477897611da31ac63508ed1a5e7438e9a8d2b3a2474c46939d0e3a62347ce651ced1a367328e748d0b38cc1b146819c1a388a33dce0b1c4519be7068e208cdb382c710466b9bc637e2334cdbd1ba1199e6df8dd08ccb36fc6e9465d86b636a215bcd21056d194e69182b68ca333dc686464f99f2343a325cccb19c1002e0058cbc8c77002c65d4639982e0b82133c63904ce2fc231ccbed18090b6677682d886bb3bac16c43499dda3bc2178ceeb1de1029e0538ca2857f029c650400b814e002c6534291857e322a053c63905e20d741a480a70522314a31cc2bf191d18de15f8c8c85b33bbc16c425b9dc2096a23bcecf08ed171676585c489773aa425d46359d4e12ea1c5cea5071515f6751838a86c739041b143619c7e0d82255ce3d095615f472444ab895639522d8cdaf0b0315546cd435b9ada0d6a1abcd6b06ad0d066b483408aff3594190455586be15fc2c08d630aaa35ca2c0c5811b0115fe2bf8d8e856f34cc15b42e39a620b8a164cd2f0591161669582c086bf18cc1af85851a5216c469c45858b0a351a319cd130c6333fc317cce90c5b334c2c3ccc10ab332b41a5cc9705e704b464242e1985a0a8a096c557025a0d2c1798c4d18560b82096c12d18ed155e60a855197da3002146cb8105190e7e5bf828c85b30e7c16c85571df50b6616c8f02873f0e7c2a885571df1154616c8f00897712ec75e85591d6512ee25d8ec687170e2c75d85591d610e2e25d8ec486c70d8c2be8e4c86c712ac72c436186c215f472543618956395a1adc35b06c215546bd43618b0236221adc57f1b2d0d5e1ab835b0aaa35e21adc5811b0d0d5e2bf8d9486830d041ab85551aed0d5e2c08d84868315fc6c9432186420d042aa8d74868316046c143218afe364215bc2b7064216c46a043218b0a353a171c38b05c616c469f42e38b0a3532164c363059216c469e42c98b0a352a160c361058216c469d42c18b0a352215fc2bf06b6029c6288340857f04b463d42a385460d5c19082e3189d0a8e0968c78851b0b242a8828d05820a8c15f85868c13182453745b991e218142f640eb846a) (q (ReplayFast.packedGroup 6 0x1794541476794e61d1c29684d68ecb2bf425f475d845613c4283475394da26ec27d82870d8d1d4653a8a6f01aa036c30386bf034a152239bc42307ed1cce4dd8a6c8e57178c37c85aa8e4719e453681070fce1fa427e843502d11c7e37c86fb086d09764d0825c8d0308f43004679937613ec3ef461f825229aa30cca6d00a629b42188107026a05a21a6c227050e182c1a6460f8dfa07a408e8a6a833f0bb40cf86168c0309442fd423f94ea08fc4cf84d28b7700d42f84531831616ea28fc45b08b1109621287e2898b11bc540446788ea116203bc08d00ed01e60448078829b08343ae4127824e05342e941b7944206da219ce951d2e0f2c73c8e7e827f09dc1398252822b04fc08a85d2881739fc74842a38816099e23384ae81cb37bc7018e188103099c07282a2804b00940fb8a6a804b02c404080250c3e29b40f386450e6226ec0f583290866083c538443394da234c27d86c70a7212321fdcda11b690ab64c3898113d1095e745895d1d1906a6654817f195500de53582290d5200dc0ad410f8fe61caa040c33b14e602045008a6e81030fec5378a7101620ab401281eb0422079c087833b098a29b437486e114e60d0c19a853114ee17dc15884330a9a0efc086810501fe06a4128824f04ae0424300879514da29cc28f834d045a13d411286190be6068c0ce80808a6329c415680250a611806001822914d604a403c82248103020429d451f845e08940948a6a869b0a3c300410f867e0d3419d8a7314ea043c38c83af0a3d14c605881eb04220cfc19d834d098a29b437486e114e60d0c19a8a770bee19e453b85f7016207ac10881e70676131453686e90dc229cc1a1833509de13d43ca810f056229ac09481250a9a04340d4860f0346067429d85310a4a17cc14782250bda1c8a33cc185099e1e5408687190a9a0ac453a45f78f4211d43b8454d94ee0a9c56983bc898b08340158a6a855b0cec53982ad140229ba156ca7106760d3405880250eda187c0f58a6d041e1ba44dd88d109f61f8c36381850fe614e439983b0828329bc53981410a5614ea152c2f106b907d6654867f195505864ef89dd1315042647e8108828305840a085f8836f26dc004410f94ea239c3a2899f0e35042639c860c81ef10d4536402581620094398833f06760cd41a18a73069a0a94538819103260bd42cf88d306aa0d4c5378a01158e065400187190ee229d450b8a210f4207d453b8a6d09de1d4c0f486450ea2043c2a2885b055a26a421981b7021a03dc30c85f7021219e439b87c4855b29b43b1861b0bee042433e86790f8a268420e42a581620094398834d067629cc5388195158e06440c98a6f05ea280425a87710b3e02c4152876b055a07a43128a6d137613ec3228184836f29dc0d683bd078a138c1e181b715010fee0fb8a6a83eb29dc3d08ac70862041c31283bd0e4a09441e2825303ea04d40f442f5850609f411240258162009419f832504ee09cc1298a70804b00945388ac70fe602c43958a6d005629aa129c19103260892105c20b03d106f63f18b1d0fc9054627887e2805707dc08e81e8804b1e6c2d68d991b5a37ec0588e5b197e38946eb8d11004a02c45388ac70ee607a40fb8a6a804b29b464989bb1d6e1dbc7648a71158e06440c98a6f199e13145378a6d137602c43d08edb004a27344e78a0114e60cec192869f131629ac322854c804b339c53b8a21142e333c5378a6d13763adc649879b0b5a36646d68dfb0162396c65f8e251bae34440128ce7199e29bc53689bb1d6e324c3cd85ad1b3236b46fd80b1197e389468887750ed634940f486450ece0cec3d583250d3e3a741fd899f14ea39a45358c830eca0a4415f8c9d001632e43258cc90ca2337415b8cf30cba34243348d1d05c60d5c6d28db91b9a378433587971966331c66c8cef1a0a346416483411b4236d46e58ddf1bea381c34086850d1a1d247388e6306c21ed471740258b9a1e54194832511a61a7c3ac8e9d0f6e1eac5358c8303ee34940f48645004a0fec112899f1342266c03a8a751cd2268c3b28291057e32740058cb90c96332466e8cf30c9e0adc32e866904a629d45358237037a03d41c8841705ea138c01b802b02a1094e6f384ad0cda1a1434687491ce2398c1b08e2f1c3a381c6f98de11b9a36e46d2835705c63474684825319f5131676e8771140211a44ff8a731bce29d4734871f06761eac46983250d3e3a745358c8303ee1d9469281e905220afc3228025193a002c1128cb90c9601d4664830119ba131453684fb030913162e68759098a21b40938ce719fa33cc3288d09056e347432e82e30cd20d5c2568da50cda36e43428dcd0d1a37843a48df31ce2381c7318e1d0ed115360fb81e884a71b6c67e402b8056032a0deca6f0a561b7429d814d037a146c541854d04a51ede53984b5075e14ac58b85fc8f6b387470f85b71c061ece6f38dee8f2f32a433b8caa8ecf29b43228a6f0eea339c6678eb7192637ec65f8d1114e637942db81fb0f321e5c74e83fb133e39a45358c830eca0a4415f8c9d001632e43258cc90ca2337415b8cf30cba34243348d1d095a0b8c33683570d0a36943468db90ece1d2653b8e7b07961a4c7418e950e911eae6af82491ac11e8623e8a768f3f08f4112479b9c6e0d3471c47999abe1d1c6b04797825629aa1fdc3fb131d) (ReplayFast.packedGroup 6 0x40646881008c231d144cf87c28a5f28044f6450f86f20dec11244f58a5a0c4a223c4e50f910c4e3a28a0f10910bbe1bc860082031dec08042eb9c5e0d82172c8ff07d9071627d84ce835f014c2f84101846e0b9402f806900c60c4c17582ef121214bc2f98611020213d40e281af0c86157c3a941af835e29ba0e2c05f00d214bc3ee8a6c835f29c42238a71000220440d787a1102221c40e28a7708ea24620d7c1af051e280453b8105044a02fc3988499094627a2223c227046a0a1c353823511fe204c3d08a0110e2143c4f5875f0e62111c2fd891a8d4f06bc0868813051e16e453a86a707da128c3988a77017e1b1434082248d4f126435380bf0e61246e05f8224923328044f549178162032a42ac6050bd913d627a8a6d0fbb29c410681b114ed04063088a710fba17cc17a810114da06d42f982f5046a29c41d58a77020a06bc2fb8a0114dd1f7627a8a6d041a06c453b44f5937629c433c84fb0eaa1d3c3f1828714ee06c4109820d02bd06d627a8854820329c4106810103691d4e27a86c88c4f29b43a986788c23205429f85230c4d14be538823700be01a44848195158e29bc4098a010ee21e8453b81ad021a041c24582e505d614bc536819514de2804409855f0aca0a3c4f484a30e6219e427d89bb0eaa1f8c1a683d68a5f29bc2968a6d1026280453b819103260bbc17582e50a5e0bd43088731017e094c0008601050e1b1453a85b9044e13d4364452f94da19e427d89bb0eaa1d3c3f182870a5d18460c8819305ea06545378a0109461f744f48a7512020a3c340822d04a514be29786108ea71d543a949098ac6242248ac20f0361244e50685c0921f084c26f490b832a119a484c8a1101e294444c437386e60dd411246a78d4a1a9c1b98224920f137414d45f3817a17ca31bc6370d190286050811f0ee92416054812d098206a464948fb91f616dc539488d9c3212ae4468e2b0955240e4a98e8c91f7383c1898e10903320642be48f9879629da285c50b0e7a183247bcdc115b6370a47ac4fb0fc5235e536813711ad23ce46588a1113111a62348a6e91e329dc1e480ff0a9923be0928129044923b6143898a8e530eac3944093812608a2472ccef1a09154e05e869e8383154c53640098e3a00220dcc1c103722a02471c3b5011e0ef2470c9a913721622413c823104e089a46fc1ed154a079246ec0b70be1236e1e78a80831b33ec4258cfc82ab29ac0fb8154831306240c68a8081eb03d453548d9910e39c246bc42b02d123361e88a76918f29cc12288ba8d8704cc36148bf8a461cf411348bb94e60c0454e82fa916f1bcc53748b38de614b42d148af94020bb2454c9ff13e5229653881b3154206ba44ac99f0edd1d6e3ad83be8f3729d4113869d0f351e063c0860c9127086c0b4489190e629c2304ca6b02ae03d607a860914e9200e2d68dca8fb711d43d089ee83ff0cec16b8730831f1f2c08581ff0455061e6548cab030e063c11445058bbe14121cfce7b0d2618d412d839f1d063a542be85c5094e29543ed4757874a1d5a3eec4990d451af634e86bc8ecf22b445b8a828ecb29cc50087668e970924401860c8e9326b43f881bc8d0b29cc3b285fc85231d2c64a8a6d14d6320c0d48291193a32ca1cfc39f0e9118de3ee868489571f74255457f8e9618da160c7990afd0a363a58799051a0b046db43418f320d02179c74b051a0bcc68d43578f320d5a32ec7990cb90afe3a582be911f1d2c1484051851a1d2c02840a78e96029a190c74b0f320a3419045b1851a1d2c3cc85b086970a343a587990696376a25dc28d0e9612ea3d5c28d0e960bcc68a412d8e960a3409640a98e960a3405442e18e960a3417040818e960a34040464b8016192a31ac39f0c6911de1cf847687170e7c1c5457d873e15f2347c7ab0d1d1a363d5868c86c31f741b043638fba38d41b1488d8f563982443c7ab1cc521fe2b3856b044d1d1e45b85c084931d1c1248a72843f11ec20f8359043e123c12f487d8ace15ac1474873820a17d2423c6f3108d04d60988135044921be53b8869820e06ca42fc1ed155e07ba42cca73044e210c39c84d690ab157c32186c890a316bc6678cd8909f035c277850690971b6c36b822a908f1c3c32086ec908b17f458b85f89087207c41082269083108c0818168907f09cc13b8224907b294c360483b94e60cec24045e79852179c613483997d215945f543a3893a0e8a41ac137106308340f648199d2e39ec73f480d9d161f04746480b918a2262404ca6d041a201e0838170900b096c2e284a70fb5200e3bb877d044d143e25184990a1d1ff63bd89908ff30f4c53b47d9933e265231dc8d3118a12c2005c74b0c761fe464987f70fb2002a3fcc2bf00151fde0d48c808f57396c4808e5c8e9731243a58c49189603d4535474b94ea1824625439f94ee3adc3a58732851b0a34273839e8f331e643d58a728fbb38e445c8e368fb73bcc16c47d98522029a2ffc5ff14e51f5609587d388420fda3e8c0b10ead1f3e09487748f8325744ad822a8f7304dc09c898c8d6705dc35942cd859a29d23dbc57709ea0a6a21ac435084626523daca750c0e1e6e39d84d28f2b15cc2bb822684ab17ec300825513761f7a3bac0310be11dce2eb80f10ba11dbe53a822b0d7e1d0410487ca8edb178427287150ed72bec2d247698bc6)))) (q (q (ReplayFast.packedGroup 6 0x9564688254802300443fd493383e6081c0f645b18b6216d2448c7850c8624ca078c0f10b411fa63f28af70fd11e9e27b86c8884b108c5368a0111a213ec21484d70f4e10923fdc7dd01de22422e2c7fb0455082e0f9820a854b380c1758e1911b212ac7418e6d1d2a39fc23b8e9104b60e2c15284a78b8a129a4a9c45b08be2a0241cca6f14a60f941ee83e907d60f9c41c87cf14d9241629689af02a520e639b8a76902f0f941ee83e907d60f9c3208a6d12ed1e6665f883912090e7e4a9839e8b6b205c2da428d997e20e43cc828c85e720e465f82f28cd7205c33544ad902e12b2028c83900a116c641c8cbf0b6112ee41c84ba8f5720e465f87aa825b20e465f812c810320e404044c1997e1302325ccbf0c95002e65f800b1996338a12dc95304b5129e4a984a6937f205c6ef49bd997e33224dcccbf198d26d640b8de09367022c0d649b18c82267c52988e70ef612a24d7c8b109ce168a382c8b10e09260e3c78982935b0f5c0de49ab91a213dc3ef494b89ca144a30ec2610c39146e11a83b287b7146c1ed8436808b01142f843b1833e0ec2491c1d912950cb61928aab065910f60ec843c86470d5405d83228fc313cc3f0402d806a00b22fac0ef0be9187630b861d08d2248a2f6c0350bd9269607a82ec9313234433c4983914229642b7880a92fb29642b786ec86971584468870b0eb90c8665f881710720c842da88f7069520164a98477100925e648089778e6e29da284c2530a111f0646682370f81001e0038a8092e7233421c48718c0a21c24b5c4fb022e1b1a4b4ccbf107212ec26087f70259258653684fb1376186a2acc5590591257e207815292af267c473898c80df01bc114495591ce1f6247bc8f71b59254e53b8edb08fa3b7240bcdd512a6375440b8dd692a729cc16b8dd68b5f33d42d7495194de1fb43f983d7129f149c4a6c94b0b57169c57985aa834306940d042cf837e29c2088c2cf02222c943e4443d8d0e172c2d180f90879048e322812314d9252e176843d0c2d252607786ac928f29cc40788a10bf121466738cf310a124fe05184f9127d1e4646c8e828f171e2c3c88226928b160416042a383f20a8a1c7c247071d250e67d81bb19f923960df8ccf19fa33644724941841e02ec26f40a586aa02941934827844e209c306493f89fe06f249ec8a311720cb2054c8391826179c05442e190720b8249dccdb19de249249cc4fb11a21faa411c8411b71145e53988b10a5a145a3c0c8230f011e0e3c18789044d22fe53a899f0bb90b862f382e08ee70ebc429885b0ee513665398685117e136249bc32d155e0caa19ec333067924ce27c8932926b29d4114824500d524ce2b686c892630b246828d18889f115c22781e680db01b411443c994ea03cc1e4838e80c70be40318300925f29cc296892e820b041431442c98f320b22160c79905810b8e3cc82e28ca71e6432942b78f320ada190c799064116c63cc85b086971e641a5492f94e6280426b492d93ea1da2479c56311e524ae2b188a31131225e3d2860c884b10842124671912e0304192460b841a07922f6c0b9009e17c20cec60b0bda0674338492988c212ba476c9bb11d9011e2ba81fd034a08aa021c043008e06aa1e0c107078120de500881313d50fb640d83ec906715840c7c6f30dd9051e0a388371066063a466c8cd0ff208a2425c84b14dd249e53684fb0e1e0612400cdc11002370a492cd07199e155a491c0f5072117fe06b80df0bfd1a3e347835e8ba314fc2e84877842607b2421ca7310ee210a008c01700220eca490c0f707e514d609c84488a3314d428c491f94ee10c41f9491d905a279a48dc46908c627ba48cca6d041a04dc1fa47999a4e1bf469240a78f32029c48a8c9c814f029c65b4915995232ac64a8ac5192503de07b8a76887729bc4ff82ec85ff15ac364409794de280429680f50de60bb2043c469087627ba041c083010e0bfa048c09701220bfa3ffc24d0bf50fce53b847507e51f864d687ff0fc115d653a8603163217a22b8c5710aea089a484c17d02f22a02291c523052d236e74a8e071d06387417588d8919f320c2a88a6b196632d40d48c9306bd220605881f7096f12dc0f444cf94da0a1c267446b910211aa421c7430d090cf619e8a808a17210c285488786f20dec3ee464f8c9e33cc673487194ea27fc269486f913e206c44c484f94de27fc36e48478ae215d4147468f982620e4040468d8f121fc44d384f7037916662cc8a7686c70d8c347434186c61a32164c2c906810afe15f8cb68f33029c65c468f910e1a3a1adc8871ce50d5e1ab879906b636aa422c3571b4d21061ab8da486c338c41b047dd817a246a23ec47d14e103de4e180f68dfb1bf4537450b818e142a394c0b50e511d2e06488fd0e951af606386bc8f9f158442346bb8d7629ba340c27d05a21a0227ac8b109e900264dc80088f4329c43d0886e8d671acc53547c381aa213a39ac1331081183e379860e8c3f1bcc37e861f03d104263c18108847f08f411f46e98f061cd2367c6410dd11b0e2078a6a8d431264367469990521a622cec5250d410bbe53b84750b3909fe13f82ee836b1e240da40a1809e028229bce8b1d1a14dc46d43b786f61b0a1a3c84514e502b605687ce836f233c0db42a3868e0a8a04aca77010a02541db45518afe1542353c91514e1) (ReplayFast.packedGroup 6 0xdd61ba85868223120c22f40c5818a29ca07cc0f902211a061b4868089d71cd45364109903e042202bc4fd00ad00b6094802c8583257c16042b989d60ae24dfc2d306761cc21b9c373023f09dc08f47ab832e066441f45ed8f560b0208fc11f0bd90dce16f8372935f06ac02e81b286e70ecc1b98586934b34142ac498399ce24ea276cdfb1c05045e536870f022d035e06b84ec85e70b4c15e42c985e60b222cbc195041e165a4bfc5690ada089a4bbc33b074a1cc2283c8c9028d135628284d50a0d25b63f984f30fd5088667d8cfd0a220882260c4c10aa9140e136850292c3083c0ca84de92bf333c3d544c794a21e1446484c682b312640ca894082af056454a815685230a444dc48cf919e26e2472c28f0e3d0f9648083670e3d07660ec819f07c91d1e5368c9503520c82195c33706551bee52089a10df61d1a2f7c83f0b750e4e260800511ca061a05bca750bde2ad41c9402d816e00b222fc40d08be0d0c10084ae9293046c4a4494d8076103c19f883f0529241e29182268e3f294c1f443db94de0f6c38f8616920b128c24c8a0113d123ce3b485aa8b031604160487791de079a2a3ccfb0a8e33f229dccfb19fa06ee0dd853a8b0f046c2c340e581ca12aa2d9cce71a0a249443b818c837f33ec67e818d037e06ec2d948cd94b21e3c3b048c386b63a0a400c1f303e1160635185808b8b37046e188010b8921de0fa84c0839b07342d1473d990629ac5368c9503521cf2402ca6b03ee2012401c803137d20e66da8742902f232c3ca886e900b29ac01d895e8ff70a3c3f2c2870b8d1f0e68e82e281273a2c4668e8c806700cc04947c1996626e23b0c98f166a262a3aec12502091d4e2528caa8e87372c4df473d86be1302382c4c119b51aee38781c48d4713042ab460993fa182231cc745117d18764fe89f28c07346416445d18de624122dac4e50f89167674587c11d19166e2b8822709ee0a6a2c3c1971291150e28a83da828f227c3c28898815f0cfc4cf8a0f015e166c2928783028d14fe113850b8a7e167221dca750e8a267c50784d2822f29b408b84fb11a21742212c5870b690fb643d834687d729441f643e9940227a21f3ccfb059e33f2008c01114d50f9635d822a8117022c11443dd95061c044be43958bde0e5423489a484ab02ec3b042218da62a0a0e6c0f90b4d030e1a88333064d00460e6822107ce030c1f58a71096e1bf40088a7503da15742a0855f09fe1d5428541cd902600440618a7104420f9c1f584b714de14b437e8a7508760f741f2861d110216ac12a89fd11ce03dc3758a77084629b427d81cd01ee25b4468854284ab0f941ee83e907d60f9c3e98a768443294c0088a7511ce03dc40b870a83db29bc29680e283ab22e44508324839f1cf431c41a387162012062c52d0e09030e062801114ea239c4fe882d0346030c351822113d62924520825514ed030e5378565017e02ec41689fd07ca0f741f483eb07ce0b4c22b83b3046a210c24580c30dfa1bcc0f68213022e1f4c53b41a387ca0f741f483eb07ce1cdc53b40c394de283c29685650c3a0bb437580f5018616aa062c01114ea29bc50780c514da29dc05f81a314e210841f283e904a606542fd875f102608844c441a394e203dc1f383eb002229d40628a6d14ee108427d81a30aca29bc05d80b111ce283c3a98743084a07f40ea860312da073a3a9ca6f0a5a14142d586fd0de607b410988d10a0d073e0e787e4884b0f941f580f50c0a21cc212453b859e08a20d1ca6f141e14b4303819f0a761bf43798877034503161f383eb07ba0f941f4873714ed030e06280c28e17267c3bd89968cef320c3cc454f901e260a0a9c0d70eb9030e0618152854b36b46d1854f1b6a26d44018df3054918263a284d68bb719dc33f822a8b871cf434245bf8e1e0d2a276c5050f8613bc26acb030bb50ab627682a9120e089a152ce07137e38746f782a4822f13fc08b425d99f63412110c97f130a27a20e1ca0114dd004640984d510720fac1f380110dfa12dc53840118e1629b40da82ad09f61dec4588a6f140200443b8852d09aa20e41f283dd07d60f9c07b861d05da097411085bf03ee10a42738609039a157414789e9038629242e183db0fc507364588a6f0a5a10a4272819f129a254439f87e9039a2122385c3e507ba0fa41f583e70e6e29da2dfc4b714e114c6528878f11e50ab61f283dd07d20fac1f387d314ed070e53684fb0ef60ab43b889e912c2088452481c30b7e0f6c54188c30fc5068e0d18530822f29b427d88d1022e189a26ac81314de2804008877114ee13544c28a491482095226aca7714de004426a82e5084a064453842558842108c53684fb01ee09543848a17086e06f226aca6f140220e4058856500220fac1f380f714ee10842118a6d09f613541f283eb01de21cc53844d58fba095421280010426028c05a82e511a207b41a689850fc61bf44a84425884629b42b287dd0002122c11384ff050e1d4a16dc8b110b1095621080bb084629b427d856511a21134385853f0c4e25fc4c289e8808b16a42738152802329dc008819514e100be0178044802320e41f583e711621dec16d83e507d600442118a6d0ef60f941f483eb09f609543fd42db85b6079c53786fd0a5a135441682d308491356537852d116229bc3bd83e7102629c423a84d50849)) (q (ReplayFast.packedGroup 6 0xb045378a751cce1fcc3f6875f109a21744ff859d145a37ec70885df0cda1afc31b895d0d260eec15283771d910b3657d8614857f1fcc289420194de27fc42781a107ae252a075c20d1d3a04dc24e828905160fbc1298a0d10be03ac0a18a6a83473a74536813702e2108c53b4069847220a4409882d104a2cbc4158a6f00d229aa085c4fd07e901a65298a7114da0e8c3bd8d991d3a048449b8a77084608340348a711d3a29b409083f509fa108c52983a314e6042c23488e7010e27bc21f8443135e26f2085ca7512360bfc147406980d2239c4cf89ff13de1f6c24a837708ce0bbc36a89bd00be012422f823705fa0bec45c824902160b343b740698b5a1dec6d68e2514e629b40bd8e9d14ea100c0bb8365126a39a4538842302f232540d482bf0552339c18a847b08de08045ff84eb05c2233c66f885100c20c1c5398a6d08f611bc030848708be1a7c03d81a3090201a467d41a39bce325453681a9057e002c328865d0cd212b4641888f193a1f0473d88fb079611ec23784751bf63b2433686370d2608045ff82e10e7a24ec17188411b7237343a58e071c3a0bac46c8e831d2a068c2058e6d095638647018def0e8636d46d08559199e155a183c909060e120403d869f09650c561b2842314e60ef402f80490902099c247845f062a097a030c33906622422024c061009206b202fc06900be06b2133c33906620ac2100c40314e60cec03f8481060e242410082669457091405b493794ee3a745368121084620221d1c10714ed08e611c8a6b104a204c4168a6d1d3a101c13a8a73074628a453b474d9c2223ec3a6485d90ba21842ec4239945e08d44128e9d102629cc41683a30fba24dc11c8a76926f20b44098a73104a3a7413a8a2b105220ac51783a301820cdc49b88d3014626ec27d8a31146613ec2f085d910c20ffa519ca2d069a29ba518c74f07fd28be414882b036a089a516c505045614e42ec47d1893a1f42515c8251d3a09d44098a73066e20b424e832c850b29d4142807f09c60e52514c137093a221c39b4a11943e05245084a27809a05b24d6c553017a02fc3ee85c90d5d1b2624e89ac89d708d4275822710fe13f4364441794ea0d94158841684cf121c13349e586ca127414089e4935b0a0419142f9937626b203eca73067601f417c472787ae1dec2da87268f132bcc3e342ff8f120aa417f4a25841e094c0f24239847209fa4edc9db14ed288e0b8802902d105ae55e816a8067018c0198300943f089409a805302e908c6128823093b7093c48f4889933e1432441c88311122a0a3ffca7713b608a2119c2330ffd090e53a8229048601aa50ec9830c05286e70d84aa8483090414a4a19850a0be2457c8af14dd28560bb80fb02e1162638087110b11068636e81a10455284e37e81f70b4509c61128271142304d40d7432991a62324194459b89fe166a31cc63914e9260e170857f193a1f044c149bd94da05c447186a886bb22c41ae44478fe6111a2f6cce70bd9055e0ab8a6a858f36644de4259858e09620c3c18714d5131e4518825098d130e0bd804d098528363ee82530c15282e53b86c5099510362068266941312242498a80940f0b4c48e461594de27fc30a4a05841e094c26f4a03883a27ca4f8c4070fa9279620187d493b7138c12783be892322e4196447386a611cc24843a9875206aa4ecc4ad0cd902ae055832493a3280425a49cf8bb22c242e944b3826e12ca099c133044a014c1fa44b3893a0fda1e6c3cf079a2a020c0c1811501087623d821d0965273610d83f4881729dc73d83cb08150e261c483be8a7f0eac29f4133827604ca481c9031d15272e5388475020e06aa434ca7108ea21a2099c1330449272650786050a5a1bcc34849c79a0a0b8a08cc1190451257e420895e916713942f085a48ad715ac45948cd855223324e2c17f0a25270e4f289e31315006e00d89c28a2f2ca428b49c38032007401b49c19b9a19aa257c1f9095d00ae058802a8f9b1d143e649bd9b5a16b42124995866a0ac2418c3a5106119f61d7867d0b11180613e8600931f265423c8643051d0b66458892e84b7096c16c486d8f0a29644c7486b90da2c7443545298a5229ba164cce7059126e637982608a5713e417f43ed8a560fb206bc0d501ad0d8670c836088931f74224487b8256220233ac8451b7114a629686f3033d0e4e1eb875909e606f21aec52910f62122178c2f106b909761c9825c8ce719cc33a8a82916722c427088b2936b1db41d741cf91d2073a4d9c08106bd257e6dc893f9b9a1d2a492cdfb0c5921de1698831866e0cb240fc2dd05be1f7443b481b823a20c240bc67d0a251e9e6cc83ac8ea71d5408445b39c1238721d6c5850b5a1d0a1d0c3a1072906660cc83ac859f0b3c4d98a70875b29c410d83ac8727339c53885b307262492341c7531951176e65485db1955180616e8600887b29cc341843c855b15ac04f82ac8ca71df42af87a686af194c1ab42b7856e0d5a32ec6530cb90d2615b865c84b7096c1a442f184b60bc2335c9b50cd520464da8df48e9726d46f942bf857e26f2053c0a713790b8e68f82e28e6b32d44dc47298ef2205a304c60914e514c640d8530839f20440e746bd813e24fa2ffc0e10bfd19c625186708b0f027c39440c7818e1d2a241c0b30d79117e1b2812108061cda101c6fd0405) (q (ReplayFast.packedGroup 6 0x14fa0c1c1830315109e6558ca919f633f41f386db09490e8e44a8a7484f72c643e2418b831615220d6c3e7035904ee536813b009e0e8a097c12f04f616ea0ffc2d30d4906b60c68a710006250c11441738422109c2394171902607fc539406594da05c454d817280b7016c03281ac8b3f089c3aa88268b3704a4440453391ce14ca04dc5cd0006008204cca6f140214b430b407180e2026404d8a8081fb01b407e82288b27232c3bc892a878f29d412283c70729157e145802e8ab31a74299c9ff04d50576145828902ba1a7a295c4d109a90576081815c8a3b09d4259415d844a17242fa40f382ee03cc0ae41518fe6054228aca590d81142e23489fd08ce0b4c53944a98f1e12a2283c4ab124a386a27bc4810a4e0f5a0e7c78d039d13ae40988e70c39139e53a836709ab29d411484e314550a4e27382930f91130e47e828f09ee027a0d7ca730ade2284379852d035e172a247c21b00aa05d2243ca7508061342242ca6d0846201a240c7890f95055e53580f302ee055a23ec51d0a660a5a225c1210e6d110e3cc8a6a887f11f453b41e78dfa1bcc0f3443d814e320c44740af815e29ca20bc689087904ce0998a6c87db0aa42cd412d825a260a1f1c12d14390eee56f881e85ff203c28342ad81660ab204fc09f05fd0e8e4e68a6c871f130c5364379942a29b21b8c63f0a550dbe1f68a7285b30b64539419786fe065c439426b93de2cbc4f4423184d608c2198c2830d690cb64fd86fa862b0df43004307902a142a17ec8b90c5500863a68e0e803b125413a88768033007400c8186803f008400f818685571ec46cc42a594da0474404426788d228042c98a7315c60e3a022c5a70dfa011211fc6a902ad08e613e828304a609f417a88ef020908064738888835f073449141a3849617320cdc9f9125905b633b8a6a80db05c4511806c8217234427d8a2d0e9e1fb449c406980d229aa075c2990a2502de52987ce80d3042c0518069105220ac409882d165e20945388287046a23fc0758a7714de0d3474e877b137629cc05b8e9d104a29c40758069021620a4409882d1056028c11a8a7714de1b2405d820f025612741a6821f0ef626ec5398a5313a625040f4820b03261bf40fc869f11a20cb41c983310a4e1b7407180f514ea100c20b40b78e16265c53a89a312361f3c53a836509a21b2405d812b093a087c4a0820b03261a7c468832d0726099c11b80b7126a08f40178a2481d7042c11a80a304721dec03489bb14e220ac597882d10523a7427d88d1001203ac430884d0e9e1134225849d14ee084c384812b14de0d34282849f0aca12dc0f286fd03261a7c242816d0fe21fbc1eb85950a4e1bec0cd416d837a279453a899f0c0a213c39340eb80d22cbc468800909f6042c47f877b137603ac414882b050e3a7453b83ff12721fb44f28a750e1629044e9815f0e1210dc53785150c0a05b20cdc5430ab505b6386861482bf113429c815e821701a4414882b050e194c11340eb81d6042c0db877b00d226ec538820d1d3a1274414882b050e194c27d88d11312110414781bd10c221343a7844d017629bc0ce860f05f2141429383e30ab61a2437d8542821703ac538820d104a3a7424e8121105220ac0348287105a0a0421586c9036a1104147823514ee041c4f28a75133e29bc1a685b913fe181432d84d303fa135412485610aca09fc25b814d141a064c0d78149143d03ae03486591d3a1274090882910560a1c5388a770ca61c3c220823514de16e453a845f05120a2c50640c1893a21ea055c711036d01a6538882b10523a7453680c114d604840858e9d093a03045378b2f1d3a29b40348825050229ac416881314e629c44158829055203ac0b68441015629d422f8a76821729dc1478a6d1d3a0bfc106810a815708d45298e9d050229b44cf89ff10aa18144f784950346043427e8a6d024210ac2f484d303fa066c124820105020cec2cf80ab05560e042fd42018ac21bcc282820d0b5605c4293817f0456139445987a30a25068e1b6870682db13f417f40eb9d3a29b4535812114e208341fa8a76818329ac414882b0182089c1168e9d00d229b4538813708562cbc53780eb14ea239c4ff8653130e27bc0d1820d026e12741408535032a02f40b6885e8347202453b416d880a052c1dc40eb893a0a0453680eb06e21c1a060c82514e201a4416881314e608d474e8a6d041a04dc24e83a311ae014c13282af141a26b40608a6e81d729b41068137093a10ac140870706de28343ee81af00a612dc0a4816c818329d447f8e9d13fe181411f827f14ed01a65368a711d3a0e8c034849d041a068c53b891909fa03ac46882a511fe030474e8137093a095402780bb04a612dc1bc8737029629aa060ca6b08be05fc5378a75133e27fc30281fd0bd203043a881a50599030653785050402183c0608a2d09ca0afa152ce9d00d220a44158a7114da0e8c10681a301d6127453b8137044e08b415282550176094c25b83790e6e052c53542a5905220ac11388131bce36b411c85ad1b323a74416882514e601a45388a6d0ef60e8c10681a301d61f445ff82e10afe029c00588cf19be193c428865d0cd212b468887c3108212744688a77123213f409b8423144632546738e251826157c2f3865312d229ac6418e7b12de26044bd893b0352117c0de89ab0c06) (ReplayFast.packedGroup 6 0x37344084515908a1452301c8451b75167e420851485c7341c171457f9a0e180a21ec43d19b9157e21e8cde801710f400540a7814e33722abc0a719bd1556053800a8887110c2aa45518886155a28cc44319b50b861708550838f0b842bf408181021542057c33b015d023e0478a70804f009c536412d825a071a0aec12102b9105e343841688fb23bc35241af835e29ba156c78b0b3d099e1338a7482d705ac53841718ae611f208dc82502e1028e05182ac8207046c08142b5902a146205cc0f7056902ce05c855e813f02cc04f43718efa0dc2070c0d501c11c2e3bc880a8e0f333c397462b8c9e18aa37fc77b107919460fb8650856f1f0c15b462b8c560ada37dc9bb0a791bde48088e70b05042e0858a6c8de302042bf4689851e128c2a5462986ee112a06cc0d900fe032a079c40f01e5040e08186288bf722c42708a128be729bc29688ae81e336b46da8802811303b4078407b80f6022416a81930be5097e23d825e88d32484399416b94da08340ca81370d1101565368431020e11a410d805502d50e261c485fa8ddf139407c85a08daf0a3c1f5467f995232ac00c859d14d619fc0d48a6c8dab0eac1ae42bd802600341d282bc88d329b402a843108d11b26124823d07e51b061f987828d7729cc40987648d6b29dc128891e84e3089401a8270888f22c4223430b86160c1448446ad84ea12541fb46a584a60414112469d8ed616a2344ca6d14e229dc211808e89430bc4250825a81c30384425467781ee108c3b04667902614ba332c16b02d1135e53984d70021198e2cd8a0489af092426b465b824225e420188e714e90ea621f83a8814b0cfc13680a48cb3239c2a54651825612da31fc46b0ab518ae42887c281f729b408e80fa888b10fc22289e68c3b04d430545e98d7629b22eec8b90e61107e5388a7706ee023a15ac4fd056a0ffa209c413083e2a022ecca7506ca133223ec82f08f90a4e124829282db05b42ab45bf81f629b22bdc6f10dee2a0a1f9c87114e9068e0d18020811f29b453b82ef07e6023c013419d833a383a28ac6650cce23dc6dc435f85c20d7a285c1070a2912fe3bd8392894b1dec3ac446994da041c449425d84ba180a13dc4470fe6139413d4455993a1f02164c2c914e910461b3890a8697081c1088a8086870d0c4ca41e394e6203c25f41df99e634220edc7090e3a2a0a0e8c785111107166d685ad1071042e4dd810a82a703440a94175937229ba0a9c0d502a503f637784a481f703ec0bb806480db1e1c3db405d809a05ec0ba402794e2041c51188691396017407e4005817623440138a7511ce294c53885dd14ee041c0e281e303be076c0e8834b000a01b41a580bb11a2009c53a8a530bba29dc0ef81db03a215ec4158829055210442a2845508d21c4c5358545000a23444738a71020e142c07b89a7063220242ec86a903360174434826a8a17239c3854469905220ac1548a53106629ba036c5eb0a8a115423487a100ba01b4535850b0d521b9425e84fd0899142e07b870a88d3279c28589f28823294c4e5853314dd0d2e05d802714ea294c53885dd14ee11a40ef81db03a216fc1a585050dca1c0c389861d11a2239c52981070a8a273c27e831909e217a41fa899304561f5c4ce899908d6104230ec9cb0a6629ba2f5ca71020e272c0d5843f13cd17a608384fd06320fd43b045dd94da02dc53745d184121202003ce0f1c220c2400388828a2b145453645c9875a37ba28ac43102d111a62348027136229d2274c5b70f6511a653b846914da009c53a81db03a2294c45b8a6f13fe14cc2a486d710d111a60138a750c0e29ba0e2c1c514dd08063c1820087c3295c4ce86f7114e27e42e0431d8f1e145218cc4fd01ee198c0b442c98bba2c2c2f541c7999e0b220e2c02714a602f405f8a750a661aac53b419d91063842013c0bd004e02fc3628a76810f10fc043418b93ee285c3b8410b838a29b203ac5270b55009e5298a77004e19243294027831629cc0858319063a02f43bf81df03a2071c0ce8a6b01de2ad453787dd0d3e02dc245800100ea17d41548063004e255c295419d94de062c539810b06320c7405e877f03be076c0e881c7016e122c53685f508d217243ee869f00ea255c0318a6b004e13a20c5c0b102161dfc0ef857b038e025c53785d10ad602dc296848b13460f84536860108d22632013ca6d02f6056c01384bc822f1924329410b8bd202ec05f818b14e6076c2bd863f0986042c2e48469074a194c2bd81db031618fc2f481e303be07442e487dd14e61abc3af800114a617d426182a90c3a1bb453887030e2629bc535811711a21dec4d38a770e46119c3f7862a822f171c22f8a7682171dec53681170e1e190408789bb09f60674085463f891629ba315c59504d518763798a6e8c2b20ac37f45c98b9229aa300c8ff051e110437f45f588ca29bc245828e88d3076c1548a6b000217243ee446588d2118c135430f94e6119418782f68bd329ac53b818b14e6077c0ed8a71020a1a043ee45cb94da05ec51345c9929229c22d3c40100220fda0c5c18b0162078c0ed857b14e229bc379852d013222bc53b847503fe204c45884168317062c05b8a6e831702c404b8a5303be076c53685a70fba00044098a6f0ad6062a2dcc4e10c21169e3568a70894b1c0c15d447394e2041c2cc418b85ca))))) (q (q (q (ReplayFast.packedGroup 6 0x3a542aa46358cda044c304c63705d617c634987910bdf112c74a858785e215562be83f886b70d6c34a452386b63a1228cc8d90d29142e46c8e848a13382470f44e79c0e19ea253ce071c3d11de2aa864e88973b2431a44439d9211da1fccec9094d020e0418a7687cb1ddc539439f90ba29b2182c43f12e5003600685ee860321d433942f795e61df2079c11d01e50a1640a8a7284cf142c53641e188060fe20bbc7db14d905a63048a7282ab27fc13340e7903a148a051c063088501de3c980a280c70b8428c404f94e6018c03d879e802b29c453b8015009e02dc42e8a6a809f29dc00a843114e21a8452987df14ea0834245804f0cce204c1f288e5087e1894116847304a2094a027c0b714a629c4106801514ee041c3ef8a7514e60cec34080050c32013c0328a6b01f6039c245828f02fa05e4083843114ea1a042fa847d05aa01ec273822909c609ac12782450872280423d846f00c21cc418083051411013e09a81e105aa1cc200ac6a1002a204c183811711c9005653580150fbe29d408e81f70035005653587df14ea29cc3bd8de7035223446d68a7114ee041c1e586a114a63b247128e6902aa36642d6820d016e122c08b811d192a130c2fa80151d3a161c0058c83052205dc44780210e7a37ec32e8669095a19b431b839f11b20bac70e8e0707ea0b8c4d98c13050a01dc027816901ee10d42e38647055211043aa860d0f4a1c8a142cce709aa0f9c38389c6802b0dac1b2849d0a120054225415594d629c453b86a10916130c46886f30fbe29d40838a730ef600ec2078a53041a04740aa836b000a055c123833b04d6119414289fb13ee0d9403e86cd0446003408f82770be21da44a684fd139e1fd4019872310ca281a142ca7314ea091c23287c110c21b0c21f84e3050a017c17b486184d61b0c1cc47c1923a1f0203eca7312021b1423282d500f901de48083a90d8a281c03b47c194e629d412384650d86018c035451d86ca108c28e476f937624e2225c4030d3e112a11fc245047d1a8653586a114e1014602887c08d6b1c6c3b7437d94ee0df435a47b7881e1eda3efc76714d61a8453843879b320e1a3acc1510eb10ffe46883fe8d6f1d7c35b419994e2041c0cc46b18e8e37c22c3c2a5097a03dc27e898b0fbe1d54154436b83220dac4a443a986d21b1412983a88447294c0db82230dca171a195c26d0655039e379809f0632039a2b3c5670b0d020e5388475020e1ac44e5808f004e1aac01f80828e8f32543a382c119f633f407084250db6171242ec431023a0e3a3f3c80d09921db2204c1bd0fce1d7c234425988120962426ca010a511e1e3b4869c8a13127422f828b0a110f1e1e382288a3b100428e400b8016193c667843c8deb1bd454143f59b3236b42d6895e870f36840e2438589fa13ec1fa423f870e0e1411f46a58d0e1e1c35244479162111c0e647618c8226ec3b0484586be1bc223fc64108fd012e02584bc8cb336b433a8658903f126440f48418376026241ccda31b6a200a079c1f7007603ca2d8c5ad0b61038667e80e119f520be53983af102919662d6893e8b0b36643d385850d4911b6529865888b3108c1bb882e81d311b422c40e781d2039c376483386ce07fa40ac525102a0d1a0d0c57503fa0682417c1210d59178e20d80708337178c2f2819b1405111e223873910fd207e1b3881e905728044098848904f130404847c9914617723b3ca530a65168e3df85a28cbf065432f46f199ce1f2236ec6f10e7a0b8c0d48a6a8307060c36e822a8cbf083400281f085c71c1417145a394e61ef419b82471432168a18cc6e5063113267458e8d120625643b343b985020ee218cca6b0632048427e865f0426132218cca6b023a294c53b8213091629c426181070632171a40fc2d308c6242a00bc017002a20fc41848118492091c240480f8e861a922b7c56f101d1ece53988130f65203e52b87d68eef018c29542e399ce33bc3bb82e29017383c1888e10900f368438647c98e0a1f223edc10708621992386c6030e191dde66786a28ed71ddc3b547d7904a1c2a1fcc9a307f11f3e4d184030a191f2e399862397fe188a255c4ab1cd91f2667780908f8b203c25a47b7848e0a523d9c9d114e51ec634f845e8e17228c38547998bce1542375c61705da1bac2d543c188460f023b5c73b0d31182645886088c47304c311876a8f1b3a2c4ac8e8c8d5b101c356466b93821e1c335478b99060b82399cc930e651e261af85808e1b24fc386878791ee36d23beca6f14e614b450084e503b11de627082da83cb084c38781e48ed7320c28c4497892e0db41fb43eb832a0fac537402994da04dc404802912311cd6147883c85c30b843e08735122a0d7a1cbc0bb042a0792121c397048519963328a6c8123333c04847658d462692048c57f19ce1a8a041c091010610e20c3c945030e1a8a17dc2fb15ba0bda255c4ab0136386225dcc130bce12ea3a6c8bd113622623a5c6a30fee15422feca73141e17f20d3c1a7150519ce43c86730cf91cf62ab88508e6f0d7c35145238ad2148a16dc2db14e5020604087c10e6a24544d947338de2327439a8c831365145e28b8a728c97320c28c45178e8a283c28b80c48c57192c31542b78aaa155c3278851056d11ce2398a7680a31bc4028470d9b9e1d2a352cdcf102119ae6e7866a8d0f) (ReplayFast.packedGroup 6 0x5fe0bf85e109e20afa195c3a506550e365388107041a11d44d74231817e1f741d9823086f30a0424e84b08077128c528803a86b700042a043318e2a08aa190c35506550c7e053847686030c0430d431181760d54258430f9bce0302184c6a50607139c304801b09d2044a165c34f064d0a9e0ad862e82db2ffc0b6415b97fe304c0ad429397fe12ea148c641133626a44364165990605920b6cc130bce05b2125ce25106218246f28686848718cc33d423f845628b429c8565121e113203fce6d0a4601fc22582f110320fe20dfce7b0c11059e53a8e690796102a0b2cbff0f31056e2f3832082af22340794101911a03cc4618e6700b6142a079ce6d0a4601fc1e9858681bb0e1c060cdef003502b67078e1106120c4420940a186b6193a04acdad0b6102164b58a6c80ff1a5c73d407d8bbe16aa033c3510a01016e1e58a76805739a453a8a771cf60f2c015403d9bce006c6f785ad0e8500ee7128608806f19bc4468637086500ae6f384a6803737ec2738e030a12182200cc55f10a100563e0801514ea239c4ff802b04d5005600a8a71041a29ac0fb811d10be064c3e0802b14ee0064218833104a61b14340825114e61894500881313d900665388a6b002a333c641888f014e1f0401585331cd237ec6d68a77079639ec0608e9d1a2216b400c8a731bca280440985b70ea609ac67382e50eb218ac66c88510cd233bc3e184ad0cda006c1f389310cb2044c1a086930896096c1fc857d1d2a1e4417587291c49006e00c8a730b6e37ec6f285ad1b5a29c45358015023a333c641888f014e34443e0802b140209ac3ac862b0cd212b433688510f86240453b88130bee07dc00d85331cd20f2c0838e7b041a217c0c9819101823a7427182a7007604740fb801b01e620141218037071a02144a6403b87ea0b2a00cc77b14e229dc0838015041a29ac0fb811d10be06443e0802b06760064500881304d61dc42fb8a171442019c03f810100b60cb429688b1122e0f6c01d803d00620a4c39683a512ca0c0c32985f480cf1f0400c881314d628043b88a21142e00ac135890114ee29c42fb811d03ee006c08384e3077a0a9c07b875f14021dec296832d07b61fa200cc5ad14e229ac00a811d199e320c44780a70f8200ac2998e691bf636b453b83cb020e39ec10681f710be06440608e9d1102124c2448d111bce006447d80670eb218ac42886690f8612b4336807d00fe0cec0fb811d0076091c0ad8917061e0374484407d87ea044c1a086930896096c1fc857d1d2a1e4442e82ea80cf01fc19d81f708ca019c41683a5088a00c42dd40199bce1dec2d68a7114d6005408e8ccf1906223c053847703ee006c3e0802b0a6639a46fd8dad14ee0f2c73d80c11d3a22042498489041a217c68880951b320d2433484ad00321d6466c88510f860fd42738ce719de01f408781a3037e044c498840080fb1dec1658e0f1c220084445824b0b260de200ccde70b5a36b45388a6b002a04746678c83111e029c23b8d11041a07dc42f88810912124c04a8d99069219a4256877b00361f04015853314ee119400c87cf02ae14ac01b807d047e00c40ad830b02ce22ec18d80ac803300545358a71041a07dc08e885f1102122424980951bce333c641888f014e1f0401585331cd237ec53b83cb1cf606440608e9d1a2232541488165063e0e9418d8e2501421a3c00c45bb80b6245a033c1f71076013c0338031122d164e07b83528597044c1a086930896096c1fc857d1d2a1e441758e25104a164a0b2c465023a07dc00d86731346055c295803700fa231c018879e812b29dc08e81f70036138c19d8107032602c401d813f01e6056c3db8037010a0b2c484846f012a282c0b285ba90bb131c7124673823a10d423288090ce61aa2015c01514e2083453584a3005501f6539823f00f9012e0bd82150095207624e845e8eb30a442f8c48b036a0a3a2d9ce7b14ee29d473483cb0be10d4e468875884bf0d4c249825e895719d4255440b9cda3a54205844307160fe425045558cde1d0c31b86931bde112c2d985548d4329dc083820d0862186451186a08013288400444a79b5a37ec2534401870e100240ac1910c151fde528882513cd129e6d086591b6a129c6f785ad0e851e563ca82fe86c3380c2d98361068217c22aac25b05d615523efc8c306c6142a2c0c1ad0b01028e051893088ab115417047db9d3a15f23e0c01514e208340ca849911be0474535438984a20e223cfc30b02b50bbe07b89bb011d01be53b810708ea0bbc471806e8d0f1964089462d8b5a1a1a255c5ad13810f4e73d8a771d2a3a5c7458e8d04ae39fc1e984aa830f379c539888d1436383c70888fb0c5a0c340c382c68efb285c333424394ea103c121423f847e29aa339c30b118d00562b7801488030d046f786931c06112c1b08672873310041cc47779bf6129a33dc66f0b660d0433d464f8896193a2f7c66f0b66182222ac7f708a9020604087f700a1142e34b85ee886739b41ad850b0866161e22585868aab1e442aa470787f20bc2361ce951cda142a350c25308e506066d685ad0cd1007e7078e1100420c441848180803336644288cd90f860fd427384a70c6e37bc34981c50896368412d882707f2006400f86958afa008446d44a789ce380c31b84a70cf71a4c175844b0ce71e44327c25b0aab)) (q (ReplayFast.packedGroup 6 0x29bc09b89d513c229c40148045008e207c53b4047805203545378137093629c44f18a7305b21ce402380751035011e53681b509160d32022c0db01aa29d4303899f008e0682014ca6b01d229c409b8a6f0052126c4ea89e3008a207c53b402982d229c409b849b128203a44c2823f00510116201812b14e60b6439f88b10a5a0bdc2828331008a03d40a0416994ea03a4538813714de05a4528841306ea29b2014c13714de29d40b480e914e2126c5368835029a00a453b40e994d603a45378a71026e126c52489e313aa065c091881f14ed048e08e8a6d02460cb4539820306da14b445884e509de15941a3842909be1be410988e10601065e0748a6f14e204dc4f189d5032e15941b6881f14ed065e53881370936250453780e9032e278c0f28371103e29da1b8c20305ee035a1b6c36f0661065e536807314ed03a65388137093625044ea8a6f14ea267c0cb813714ea03a408e89e114da048c37d41978ef6234411f8a6d023a182c106881b0aca02fc05e86fd12a212043a08a770dd61c8c35585270ebe11a41a940e994de04dc0748a7513c2278c37d848b14ea1ba414340e994de04dc538849b14a229d40b48a6d0c16206c05f80bd14ee07e4536820d0862097c16981070d560194074819686bb0a1c37d434b8a5a0ebc1a5433194e60b6429688b10e7e0cc217bca73116214b42b28b0703ce0bdc2d0407d8a4e01f219cca750d7e08ac3a085d0841329d44cf85b5074507664a28427058104e653a899f141e04e20b9c33903f21032051c827084e320c05141598afa102c361413991621d143088717087618e424084e1041205ca09bca6f026e056409c8a7714e226c423a8a7506ce080424a81ff14e62804294413994ee05645378137027226c453a81d884030dc437986ff065a1dec32089d7051e21f423f86ed103e0a144cd858914e507663bd810f0406207c538415994ee05641bb816a82b312640ac80d514de04dc5368a7714e2080453a836708ea1bcc0ff8a730a5a22c44098a0103b105665368a7714e212645378137027211d40ac8201106629d2100c77b12ae1dac47386490c8e0aa443f84410a4208342a285ea82b31dec3798a7302d2080c29688b11026280453a87f3088e02241b3840911fe0802071c0e30b5504de5358137027229bc12a8158864b0b1c205425589161dec0da89890eaa0d320d0ca75059a06820acc137027229c40ac877b093208fa102c0d1040908fe46884fb05f2043c102c0df047d080e53988b10f6504de24c813914de29b4538813704aa20d40a6820300e629da101ca7502d200a453b413794da0c940398a7680eb1bf4539852d1162204c50081d880e7126440f8a730a5a22c44098a6b10361bf417b842880b31fb41eb850500e9015e53681a917fe071c64a845518260a4c2f3864b19de1d2c2bf83871b5a36646f88c830e8d00a616980bf017a10145368137041a12642118485123200a4233807300ae118402c82050406052c0a18629076e154a192c77b14da083424c8a75133e239c4ab895514ee1ee429a80bf017a1aac177416994e614b40b443158ac223ca189cccf0981012e08e804a82e71d1450786050c0e1b54115413994d605cc537813914e20c4c53b836708ea22c440f86bb062a02dc536811d0d410c4e53781391162204c2968a75062605cc3798a750e8a22c429681fb0dde0eba0b9c17314d508061a3885313e505ce1ae813914de28044098a71116214b424c84c70402100c1b6812b0502125c20a8933064a135c0b982e701d1080624c8813116229dc40f86bb05b20c5439c8201091606d44dd87fa840329b408e820086bb04e45378813091605be53a874511ce267c36088b114ea283c3a2899f0e3205bc1ae86b486971cfc41543258256100c0088496862f04941dd40f98e8a283c458852d133e03e40b784d30e3618141d787831092184427083aa859333bc12e40f989ca03e434e4173825605cc14082d3092a136c164838115020ff418b841e8593136c192833906962004540413994e204e4164841314e50e0614082d3092a136c1c08432882729bc05b8a6b092a04ac499817305020b4c26384db082629da071c0e30a8110ce095817305020b4c24a80e907fa10545408339083f07e4494441386ee1f5407483fc86eb1254095893302e60b4c0a680bd017e101407483d2859304e45388a6d041a29b409b842b083d03a622e80e884030dd4224413994e604e453a8a71103e29da09cc8e7133e152c1648a6f14e208045368a73027229da100c63d0916080209cc81f09320b4c473899f027214d41068431017a02fc209885f04be1aac24584c708ce0804230845d101229ac0cbc2d31212050c26d819705e9104e11a83f30fba092418a43058d02040c3ee42c994de0b2405b8a6c859329cc2098a6f14e60b241828a708827104c3bd8956882729d423182d3093229c42088a76860b29d440f8a76859329ac09186490c8e1104320899f11ce22a421f8a7114ee10c4083838f09160834154808f004e26bc39d8367049e0c14164440b8c5e141a200c4ed0a1105ee6fd84e6809b0134536416994e6204c0b4416f916223a447582270f0616e2026c17b009a05ba1e9c28109b60ff41dc43838bce304c5ff8cd901021f2a1c0c38107061f741bc43bd8e1a18d215fc5630fad00de734803714e9) (q (ReplayFast.packedGroup 6 0x6d42458a730a5a22c4500881304d621642ff89eb068e2924064885310b60d343d9836d0a0a048c277856503ca174a015ca6b02ba013401480570b5a34446cc8bff038e29b464a84550aae11dc1a48dad0cd2333c42887c31046270466c81a9039a209c24e8e9d094638946cc802b102624120e6cc9517fe073207dce7b1cd200ac2db867a809b29ac0ae802914da015c02c811d14e2083442f85e714ee34446cc8bff038e29b464a84550aae11dc1a48ccf10a21f0c2cf81f3041a03ec0d4811d093a3a742498489094639a41e58055020e10c46098293009a01440108da11906180c33585ed075a1614536811d1c4a39ec03d824282bb29ac6888d9917fe071c5368c9508aa155c23b834903a216b46d6866914e2083402b8e691c4a016401481a91282137c6098293199e02f42f3805110a236841c387c30c0619ac3168a7703ce057474e41e794ee39ec1e5830f0bce29b40d48d9917fe16dc2f78ce719061ac20e8ca6b14da29c410680590052137c53b80bd017e10c4182847d0d8a29cc1288625106d0736641835e830f29dc73d83cb0d26059a02bc02900ae27fc251826a80af015c5358a7103fa061c02c8057091629dc53589e501f1061e12a8370820b17140d38743128637bc4a28401084a0bac20587de80af00a44ff8057094609aa03dca6d041a03ec53b81070d021864404847d02fa01ec11484e3049e0914185826908720b0c262405794da06945388bff038e325422a85570052016402d8e251a2236641cb860b18260a4c05e85e70c9616bc3e1805714da0694538860b00b2073202bcdad14d6208c0d48051199e0e1c3168a771cf604146fd87b11d3a339c28b8d9917fe071c5368c9508aa155c2f382931826192c2d787c31b5a208c23b83490b3e16b44e0817b00ae100470182eb06c604042858e0f1c2216dc4618885061a06b40c341a78b8a026c3a181a6839b02f405f851714ee05fc53541a79bde044c70182eb06c604020aec15d103905fe340847c819b29440e8405980b200a453a8a51104a1c2c2b685690ab1016653a802900b2128c299405994ee29c40fe8059019a04e653a8a6b0916239c0a68370819b29d402c8a6b14e2122c28b80cd13fe04e4095899f11ce06d40bf820302a505fe0148a7513fe033402c8a6b027204ac4738a7103fa07d4245814d05021f5449984210a2e137c1bc81e703ca08441a7817f07fa1f24198858b08de20b458380e309061cec3ad83cf117d054e05f83a50fba00040a1827e827304e402c41438d92089a09cca75091603e2079c2eb01e503e6473876b06b901660148a7514e207f424585e71826033471289ff1cce34446cc8bff038e29b464a820d034a0204305829310be155c2b2864b0dfa11dc07c85af065a239c53581430692379c3e181a91d3a167c02884ad100e016453a8a7111ce04e40e64059870e37bc13d877b11a201f453a878d1206095c406816900b20d4c27285e109e2054c4568513136e069a13dc01b1cf5080e11a887301ea1e6a0a1ca6d041a06943058835090a29ac211814b02860fdc2288552834b047453541a1927e1552066c029019a128c4808a7513fe09aa066c0cd120204e20a6ca7513fe267c0da87b5069904e653a89ff0c0e15d40d280d5133e0682028c0510e0a344404883e3190204de0d48312819b03341ef83ef14e207f4535814d019a04dc4438a76826f240453a80cd14e207f41ef83ef02720fc409b837903ce07940bf8331160e162c3b580e2829b1dec11f8a6d029a28a453b41f5930a09aa0bfc1fd04f614e4246413994da05345148a76819b00a453a8a7103fa122c0bf8ce7120229ac2f38c131d3a267c7128e671a2236645ff81c7027222c40a08de7019a292473d830119261e2c311829300320adc677825d0f863684403859f0c0619ac0fa8a750b1e2c1c2c5876b01c507d610180d103ea035c38487e7003637bc3d38c830581080e53a89ff0672177c29c88d1093d04e63bd802914ea29c40fe848b02fe39ec7128e67120204e46f38d1117fe071c101878b056e366464980190f86167c256829314d6339c3118cef04ba201c0bd86371b42179c6098e9d04f603442e68c831bf6044c1758609020219fc17b8e0286e31dec11f433189160504535813714ea267c4ff84df0f92084c16882d501ae23bc19c81e700f90c0653a89ff041a206c26f86fd0aca01f419c80d70caa19844c842f78582172213dca75133e1c9a101ca6b14ea27fc106881b09be1bf42b2816882ff00a44808a7514e207f42458a6b0bce304c74e899f1c4a27fc7338d111b322ffc0e38a6d192a083422a855708ee0d24149864b0b5e06a408e881b09be1f0c37e8ccf0aca167c41380f902d236846f38af30282180c335880702fe29c448081cc82ff0e1c02c8def0f8e29dc73d87410036141474585ab073a149c404817f067107f64a08a6a839b29b41068a75133e27fc2458a6b023a206c26f86fd0aca05a40a08197832e122c53a89ff02d205045798a6d14d617842d581cd0f4629dc083826700ca13f44e241cd94ea267c27b419780fa0ce20b4ca75133e16f445983a304561e0c30281fc828329d44cf879d0d8104de53a89ff14e6031429688b10876208430287830ef21842014c02914a604da074ca73040614b445881cc80eb034406f894e808f09ec2e6402994d6) (ReplayFast.packedGroup 6 0x179c6098a751b322ffc3b68c8305821e9c6f7840105d6035c06d80df01360634153815681af399c53a880d037d0276537807514e9011e023801f032a29c2023ca6b008e29d44f28a76808f011c537807594a214ca023ca6f0ece29dc537849d050229cc188848b013a29b453589e51cce04ac210899f1bce36645ff81c7199e0c7c053878b10a2197468887c30b3e12b42f38c930526304c66c8e2513fe007c473832d036a14cc0a681f51cf629244ba898714e2339c563819104be028c0b681531b42201c1bc81e902f637ec1a786fd03f207cc31b85370d2601d45838047115a17742c582d701c609844f5873b142e22fc240821915061c2436887630671011e5378ce71cf6239c4ff81f50bce29ac6f38d9917fe320c0ec83ad1bde100470182eb0f223a5422184a107f20e2c7488e7f1cda011c446407594de122c0a6832d02d201d457988ad0bba0ce416b84ef0bc2035c4f58709142e107414c8816813b29bc3b38a7714de12741408a73091629ac32d842b034a267c00f809d036a29c4083819102a612dc0968001028603ea04eca6f13fe007c140849d14d6196c53981a5013a29c20aec107025a12da099cac70c32094a096c19303222b1c5088252813b0a0440e849d08562b1c404821d0322064c30c813302f2143c1d2825101f60f4c26d8249013a11bc45f83cd078103363c482c6810f239c066404f97fe304c2f38550805306a439b401f803e15bc537801f016e29b4537801f14a6021c71286f3005221f4027801f14de021c712802911fa122c154404f8dda0c6404f848b051d00a66d685ad1b322ffc0e38a6d192a11542ab8477003219743348ce714de00a4027801f0ece29d45298a77079639ec3bd8e69065a1bcc74e826b0d9a28044fb8a6b1906379c0d4835f095a0b8c38283f519de1ddc6f7838704460c543458ccf19fa1d92043c01f14de02dc538808714d6015453b408794e229b4537801f09160834535812d051e29dc043809e825b37ec53b8d9917fe071c5368c9508aa155c23b80190cba29bc1498c130bce1b742cf8029003e013c529826b1402379c2568a71041a29ac08e85bf03521d9c7348a75073e0f2c0108c831c4a19b431b8a531d3a3664096880702260bac28c844b04b60fe42be8e950f2239ea0acca5314e62804296856b0cce204c1358347051e21f442d8520810f13f40bb40618cda0d82027c04f14de02dc00f404f803e294c535815914de007c014815d051629dc5388a6d041a04842458a7508460d94081810703820e142428a23013e0a3c2cc826b087e11ec2378087140224745398061009e13520aeca6d02b229d424e845f14ed056e6fd81c506110566014801f0ece29ba01ecde71bf600f47458e8d04ae024c3fc8237034d007e00f8a6e81f70b4413f40f38802380c07940a185d60d8c461850b0946028200fc01f01f6158c00f40fb94a21f5a03dc7a508e1016624e8940809b0d7c413402b869608aa00fc01f0be229ac5368a71041a0164014801f14ee0f2c6888d9917fe071c64a84550aae11dc1a4804d1b5a16b43348e25023a06a442f8ccf10a233643e18823138236646d6882311fa23fc59e88e71a222ffc2458541051e320c329835f1302209c74e8da1070e1a9407d8def0056379a026c01f00b223f447f848b0a820a3c0ac8489092629c45358a6d041a29dc218811d071e0a9442f817900f601320acc01f00b229b447f848b051e23f42a08a7714e229ac106881b09be0c14026ca73005714b42fd401f80560134251849d003e01764dd877b091626243aa87e480af339c5ff82e1182602a403182c8803f29ac014802b009a128c24e81231bce29cc02c80571cd229c474e8493091238946888d9917fe29dc73d83cb1bf6017400f8c930f16056202ecdfb00b229dc1e58e7b005200ac02684a3093a339c0918de70bce015c7348e9d1c4a34446cc8bff038e304c0ad805914ee00a4015804d09461274538811d041a10c4083885f00ba1bf40ae8a77020e10c40da848b065a18f432b86550c9a11043c189e70a1a10fc5108a170f42266c23981ab0ed22b8c2a285d308722304127841d0376184a0aec9bb0b8d056e649878b0f96006414982b719de1f0c12e859f1b42201c256817b0eee18dc6f78693075a112c12d83f90afa3a543c882eb0226383c70888fb11161a0c64182c082b3071c15b8d9900321f0c2cf84ad19ce320c667835f19b233bc12e8da1100e05ec3bb86371bde1a4c1d6844b04b60fe42be8e950f220bac0898e0f1c2223ec4458885058a1a0c2c0401f841e0f2c6738e251a22071c08e8431020e333c247805d063e05f400f834919060b8439e8cd90f8633bc2cf84ad0cda18dc349844b04b60fe42be8e950f220bac089880712620f9c29d81b909c6093c122830b058609a2091ca0104d50136535804d0ef600ac538894104aa08fa026ca6b00b201344f28a76809b29dc02c8029005629c44a0804d00ae3894688875d0d021f746fd84df041a333c6cc8bff038e1e2c2ab84770c4616bc32e87c30b3e179c6098c930526028c6d086030cd60f2c7348ce702ca048c73d40379cd205ec31b8c1302ca179c6cc8bff03b21e9c6f784011c060bac28c80370896383c70888fb05e20b14442888b0d060fe40d6815b02b1048e6cc8da10c063a742f38bff06120eb464181d8809b)))) (q (q (ReplayFast.packedGroup 6 0x18dc6fd8c8302260d7c05c40c79d3a01ec7128609018e020203dc9bb0ef623144488a510fae15a44c7828f0ff61d5403d8780818f00dc3bd810f01b617346fd811281730bac4138791070e03940c340a194ea224452887d70ad20a3c1a6846500021d54063839104a602e40a788dc80eb29d41b2819103261a7c293805b0166094c1d2823d07421aba030ca6f00360184537801f006e29c4563812b0145018624580f8803729dc00f8a71199e29b45ff81c7192a115466c8ce719de01440258a6f006e379c68880a710a21f0c1fa85ad1b5a366418f83490cd212b40bd80eb1d3a39ec00d80d501c2068c49883871bde100407d83cb00c200dc6f38d1117fe071c66780a714da325422a88510f860fd466c8cef01c224c41c38def08023a742d68dad1b320c7c1a48669095a05ec0d48a6f00ea3894050840b19060332030ce691bf6018200dce7b003e29c46678a6d17fe071c64a845519b2339c6778051009629bc01b8de71a22029c42887c307ea03ac74e8ac70176183c0d4801b1cf6379c01b85ad1b5a36645ff81c7199e0c7c1a48669095a05ec53780d101be06340d18931070e37bc20080fb079604b473485ef098e389200dc0f30796006c5388c9514da06a400f8ccf17fe071c22a8cd9006e379c68880a710a21f0c1fa8a6f00a216b46d68d99063e0d2433484ad02f603ac74e804b19ce33bc07983cb00ea38946fd8c8306be209c3518da11b6a041200dc01b1bde0e1c0488c8306bd006e7348e7b1d3a00dc6f385ad1b5a34446cc8bff038e333c18f83490cd212b40538a6d192a115442887c307ea006c2638e2481e700dc1eb877b14de0cb46f385ad1b5a34446cc8bff038e333c18f83490cd212b453a8e6713fe01d429988e70412389452488ad1bf603cc6f78387126208844d3835281e705ec31b801b01e6380c04988fb111904b6293877b065a14cc4cf884f04c229244888543090103ee53a8e670a66167401d40eb817629b408e84b7158e064c0c8869f14ee0376536811d02761214211850f029612ca040c9bb0ef609541a9405b846e149c1e3405194d603ac2638e251d3a179c6f38d11006e16b46d68a6f1b322ffc0e3805b14ea39a466780a7063e0e0c1a485af0cd21f0c25683f500a229dc1e58e7b1906015c06e4051806e379c6888bff038e03ac74e805b199e029c1c185af0f860fd42d68dad1b320c7c1a48669095a39a453a84c71c4a179c6098a6f14da32540d4829300a20e1c0f3405b81d6131c71280371d3a29bc24585e71826379c68885ad1b5a36645ff81c701f229b464a808103520a4c2ab864b08ee16bc1a487c30cd20fd4256817b00a20e1c6f7840101f6016c73d80a1008e0c9207dc0371bce34445ff81c71826179c0758a6f091603e453680810aae192c2d787c307ea10042d68dad1b3211dc1a48669095a05ec2638e2505d60d8c74e8e6700fe102c02382c681d729ac01b801f14e229bc095819103261a7c56380a314ea29dc073c77b065a04ac468881d070a29b44dd87490fc6095400483930fda150c28285270a72156c2e9870908d5028e3bd832d09162344299876b13fe239c524898712ea194c0a882270c0a215405187ed0a860b340c140a3837a0e1453b404794d629b40d48c950bce304c6418d1117fe333c2f6403794d600dc00f819514e100de01b881314de011c2b5852d0e3e21f43004047803e29c40ca803714de28044098771142e288419680470a5a22c40da848b01ce34446cc8bff038e007c5388ccf063e0d24053803714de320c17088510f86167c0ca8813091605bc5008a77008e17c44f28e9d079624142f380a31c4a39ec673819303220bd4563852d116205fc34083111bf602fc30f80fb1826013c02b8429033e324c0ec8da109ca0ebc3d386030cd613d4734830881cf17fc16c85f90e720d341d7850509ca13bc2d086f90cfa03aa051c1951402204c3b88a77032614b41f5878514a201d447e88ff14ea25fc437885310c6251c073817f045a1b5a023c03714de007c5368a71032a28044098771087e29dc0998431020e09441da848b06d205ba01bc0370946011c53780a3091617c43bd88ed0a1a20a4071c755112e1dba051c01f14e200dc56484a314e629bc2998a7501ae29da04eca771cf60f2c3bb4037806e027405b8a6e813b027400f819514e1027601b8a6f14e21d9c53a8a73003e035c53b4037803e00dc0ca8a70806f007c5388a730322064c01b84c705ea0c4201bca6b14ee379c6888d9917fe071c00f8a71199e0c7c1a480a7070616bc3e1859f095a06440c98047098e0bd47128a6f01c6179c609809d1d3a29cc1e586811bf61f7407d8c93052600dc537848b01f100de0518da1100e320c01b8ce681f7064c477843102b9038e00f8a7114e6027453b80d78d0204ca04eca6b008e02745378a75091603e204ec01f013a0a0c13e825314e1027600f809d14e629c456380d70aca29dc099817705a2099206bc09d1c4a399c6f38d111b322ffc0e38a6d192a11542ab8477069206a4539831105261c142d787c30b3e12b42f38c1314e20144403817b1b42047400f8ac70b7e0644537848b008e29d42998a4911ce3a7467380d7028237ec07186f90c1e320c26480bf05820e943d3893d060639e4159817681c729bc53a89ff11ce267c3a8819681af399c31b8ccf14de) (q (ReplayFast.packedGroup 6 0x7ec45889b509e90086537801314a20084535848b14e603e401bc01b006e29da007c26d00a20cdc0bf800f025202fc01a800d09620a743db40218036004c2518a5104da29cc0288dfb1bce34445ff81c71826179c3c5873d0f860adc7128ce714e239ec53b8a6d192a10c410682930c32192c6778a6b1906011c08e81a90b9607040bf8ccf0122008473385151b4612b4386866d022600f474e850f080e0ee201ec03d0c120a341f3809280a302f415e401394de29ac009881305ca014402c88fd09160a3c27088b1065a280429688130a821a3439585a90bca10743b8405980262804135405180a217c4091801280a3004c53b8a71140229b4106817704d6240453b84311402204c157862513d9004e00d8a7714e6017c0308a7514de014402c890106ca29ac538801300b9016602c80510be229ba02cc01b14ee29cc02f806114ea29bc0288a6b14e2004c033877b003629d420784d1137629bc05d8825118a01ec24e8275025601641fb84b701421bf403a839280cf017405d8337093a09d410f8067025605cc10582b1073209aa009c77b137602ec1aa868113ca00b42e3850d08fa190c31e87bb002608bc156832a80a329c453b806114ea0f2c734805f1bce29cc6888e7b00362ffc0e38a6d192a147422a8e9d0e7a0adc3e1806b14d6320c207804b00aa06a41af81810de212b432c8dfb02f601a448088fd11fe1344010811306821a4c225825b07f215f474a879105d60144712406994ea29b4539811f020e083c4f383a90d7201a2035cd1114da2ffc0e38c9508aa1cf43e182b719ce018453a8a770036147474e8a71079639a402f80bb1bce29cc73d882d104a0c847128dad030212b45358c83009606a41af8ccf0de21a8c32c8dfb02f61ddc31b8def0d2620e4225894504b6250c34a83f880d329b45398a75048e0cdc207804b023e0dac1d283e480c314cc537405f94de006c245805f00c22ffc641805f19ce29ac6098a7314ee006c2998ccf02ca29d42078247079639a46f38d110bce1e2c0e3873d0f860adc02b8515095a37ec73d851d0bb227946498dad0cb2076441c817b1bde100470183410d26131c71282eb0f22059c4468255013501863bd85f11376263c476875510521eec30640378256101c13a849d0fa60dec4438379006e0e9a02fcbff0bce304c6418063015229ac688878b038e1cf43e182b719ce29c46f38a731cf629dc00d8a6d008e083400f811d1b46145466786030cd61c342998a751cd20f2c28e8e9d057e38943bb8def01e2017c06b830503dd017e64a8a6d0352041c2f38c1300360cdc5ff80f1100609b4218838f02ee019414682a102960524120853a80b7006c3dd82d880573a2c746867f07a200aa024c26f13e100de159812e8057256c0d68094803f06a4688801e805336b4255402394da012c08c401f826e024200dc01f00360774538801f032a00ac06d8a6f006e020400d802b14de008c6f38a010a51008e0118e7b14de006c3b38a7511f229ac0144023803629bc05b8a6d14e2006c53b8a6b14de1d9c53a845f0512007c2118107041a19940118252805729c400f8195005629bc00d80b7009100ae00d8a530ef629bc37988b10a5a15ac4098a0113d22394172887d088e0ad4015404994d601246f3801b14de29dc3b38a75079639ec014c0370b5a36b46cc8bff038e29b464a84550aae11dc00c865d0cd212b467381a91d3a006c2b78e2514de1d9c7348a53065a1dec3798c8306be1c141718cef07ea1ddc6f78387199e00a424584c3134a09ac366822319fa14443458314809329ac53b8a6d084629bc00d876714ea0d946f38bff038e325422a855708ee29c43798a53041a041c1e580370ade389473481590ef639ec2d68dad1b32100c0d48121090e1994511809b09fa016c1eb81bd12c625c4408846500d60f9c6678cd910a2320c32e835f0cd2130425689c71046339c01489a51b4236d40d0806913ce10fc02f804905f501363bd87f1134e06f200dc01b003e0654538402994da3254014401b8036128c537804d11622804409875304d60b943b88a21142e29bc19680370916150414784e10d1a1e1a026cd11199e006c251849d009901464bf87d6809b00dc537804d0be20172026c4c71c4a00dc2d68dad1b322ffc0e3831f069219a46f384ad014e29bc2998e6914ea3a745368c9508aa214466c87c307ea02746f7838714d6320c0d4804c803700dc537801b0a5a28040288813065a1dec4dd87711442285c1ed84fb037901465358a6d0352006c40980370b5a36b46888d9917fe071c64a84550aae11dc1a4866914de280429688b1003e0cb43b88a710032333c5108a170322064c3e18cd907b629dc4118263138229d464187b106be3a744138da1102629bc500877114ee00dc458832d144214b450b83db04c629d41e58e691cf614c4712815a803729ac53b8bff038e333c0538de71a2200dc00d83f50f861e2c428401b9cf6018453a83cb1cd2006c6f380370b5a36b46888d9917fe071c667831f069219a42568a6f02f6031c539806114ea05cc01b801b0ef6043c4dd801f14e2333c0c9819100a202ec5378bff02561a7c3d8840306ca12dc105863b19261e2c1fb84d10dfa33640568075094a1e5c05c8825014102e653a8de70b5a36b46888d99038e0c7c1a48669095a05ec7348e7b1c4a) (ReplayFast.packedGroup 6 0x1ea430640178dda0c64009c0070de6158452986ed0e261c0c245801b09860134135854b0b2a1efc3de85e50b49001e0038a6e801b22ac20e400794d6007c003800d0026128c6888e7b14ee006c5ff81c7167a2944712801719261e2c2ab8023079629c44a08191027e333c315885119b21f0c0c0802914e637942db8813140220dc2568ce719de37ec336802b001a004c251800714e2006c00f8a51004625040c8813f0052145a015ce69005629cc4a0801b027e103c4c2812b06ca169c1fb82490d0a215c42984fb0d9500ae74e86090226196412e8c8306bd00a64dd8337106213ec01a877b037a1fd43db402394ea145c00984a3000e006c05d8a711282294409f8191106212c4094803501a6237200bc0070176004c52884a314ee006c10a811d023e07a426f860f041607e4011840f14e2281409f801704760da40618a730386204c29685f70a2e0e5401482b08047004c251800714a229d4011851680530d6410b40238176006c08f8017140a29c200fcbff038e29b464a84550aae06a408e8007042a29dc025800d0026128c6888e7b00362cf452880bb072e047c66781e90c1e18ac0c0801f0b6e17cc04c883714e203d421f8a05020e20540c9813f002e030c06e8de51bf63a74256866d059e00a420783a90476138c4de839b0e4a132c2178071049a008a014cbff038e155c42887c30036399c0498c83108a092a00fca6d000e004c25180bb0036047c5288a73002e2814538400794de003453b8013000e29ac01b8e9d00560f2c6888bff038e304c2f3878b0aae320c03185af0f8636b400f80570cea11dc1ab81810052339c24585b71cf6333c0278dfb0cda03e4734803b022618b441c894519f633f436d8080806f00ac0068a77002629ac00f801b0a3a00da015c013000e2cf453a81cf00a1007e00385b71a222ffc0e38c130bce1e2c2ab8c8300c616bc3e1800d08ee0d5c0c080a914d629dc00984a3102629b400f8029008e368c6d6867510721a943378ccf035232546738a511c4a29245208e7b00563a7402c83cb1bf60c240898e6905d60d8c0808e031be2025467e80e11162267c3bd84f50a8601541d740598026001c59e8a75039e014202ac4e50f99014653a8745133e00f41f98540805729dc00d851d00a229d2003ca6f17fe071c60985e70f16155c64180630b5e11dc68887c306ae00340c08de7095a29ac6d68013094639ec53b8a511c4a001c02b8ce70cb200ac53a8e690796333c0b2805514ee00ac53a83cb1cd22ffc0e38c130bce1e2c2ab8c8300c616bc23b8d110f860d5c00681811bce12b40038a6b00ae19640bd8013003639ec28e8e9d007637ec0898e0f1c22222c0404055992600dc0ec8e9d10720302015c00d000e29ac0098a77091600ac02a801b0056001c53b848b0a3a03e202ac0f9006f006c53884fb137623444c3898504ea23d4518815f0426039a015c007091603e40098a6b14a238945ff81c71826179c3c585571906018c2d784771a221f0c1ab800d0302379c256800700ae19640bd8e670c6e39ec6d6802b1926339c667816503b220e46f7840105d61e4434b84fb1376292452088d10946261c4c2898911ea1d3c2a3815f0e1200dc74a844305e20fe41c58e911cfe39b420580950f2e176c3a485430a0a149c29c863e806f1e3421b402b800e122c02880f8800f004c53b801b14d629447128bff038e304c2f3878b0aae320c03185af08ee34443e18357001a06046f384ad015236b42518a6d008e007c41c86591bde05ec20082eb06c600dc6888bff038e304c2f3878b0aae320c03185af0f8600346f380a914d629b400f865914e6006c6d68047107237bc200847706ae0604256817b002629dc5288e2505d60d8c08e8a491482128c73d802b0546147474e8a71041a37ec70181011c1e384447d880b061a1aa440484bd085e106c27e804d000d00ae6888bff038e304c2f3878b0aae320c03185af0f8600346f380a914d629b400f86591b5a011c41c8def080211dc1ab8181095a05ec0098a7714a238941758363192a128c73d8e67199e014474e803b00fe102c0158ce6806f29d401b85b280a329ac08e800d14e2083405140378a3a3a72006c013094629dc00d8a7114de2944136800d0a060c8c18888b9105a29cc497852d14020d1c53580550ee2215c3bd87a9137624e2006c01314ee003453a8b3d14de122c01b881300a229ac4f2805900b61d4c4dd82870ff901660288de51a222ffc0e3878b0e7a1f0c15b8ce7199e33646778c83009e15fc28a84ad001a29d40098a7714d6279474e80370b6e294471283cb1cd2128c73d80471b4637ec1de4051801a006c0098a7714ea294453884a3001e29aa01bc00d0036004c53b8a7514a229c42518a73001e29aa006ca6b14de003428b402184da0ccc165400d80ba00dc010855d0aca006c0098a5104da128c53b833700a212c433882d105ce23bc07c826d080e012402c837b006a003414e829480bb00dc010801314e2128c53b8a6b14da08342b284df14de04cc30781ed06b500de535801314a229cc00d826d00420cdc33882d10aca128c028855d14e20174536803701f10176477881504e1008600984a314a2006c13680210622145c537402194d6004c528802114de006c53b8013094629c40078516804329bc01e802080b3143c024403d9026))) (q (ReplayFast.packedGroup 6 0x6c1bb8023002229cc409824905b100165378a77000e29c4002801d003e29d440f8a731402190c31e852d09160b6a00ec007093229ac53b8007001a29c40028a6f003e29d440f8a73032a234427d801b016e14c400e8021000a0204537402194ee005c207836708ea00bc118802709be00841068207021604342a683c3078a0ac44a98028804f084c38784de803f0014537848b01f1007606d8204800b0014537801f0de629d400e856114e600cc074401f94da29dc0038a71000a29d4537819500e500760038a77103e29c2002ca6d004e29bc0028a73141e14b4379800714e2065453b820d139615140838475036600342b08a53102613ac34888430c0a181c28281750c42212c07684dd139e007c42985c2800b131c0038499004e0014169801b066e0bcc13982770efe00341948a7714e20654473881f14de29b410689cb0a8a158452980350db229ac08e801d14a6158421a8677133a192432386e50882066c2eb401d807a0072013c0270a2e29ba013c00714e2065453b8a6d041a272c08384750932006c40f88e705a600e44ea8a6f006e159402180bf091627744f186ab004e234401d8a6b023a206c17786fd00fa01141a9403b8a8a1dfc27f82350fba1adc43340398ef629b453b800714e2083423a8107032a12644738037008602fc3558a6b023a0bbc3ec402794e229b4106819514ee10c41be89db026a009a01bc4df14d500d638981b680672134537402f885a084412f402d9d2a1f6a015ce9d089500760418a6c802f06443ae400991aa0022009c62b03010036003800d005629dc1bb8a7108ea00cc0098a75032a07fa009c00714e200cc0ca8a6b1282001c006801b0056007453b837702d6158c5288a6f11ce1e3c1f086410de612a44be89990e221c04412802f0026005a015c00714ee29c4006803714e200cc00680070036239c015802d11ce065418e8034805b21dc3bf87ab107a00d2015c007001a0b4c538803314ee006c53681990436065405d8869005a29ac0198a6d017629c410d8a77000e1dec5288a6f0c1e27fc01588e70db220940ca8869003623441c68199009604744b0811f0ac6122c45486ab113201bc177889d086a233420e86990da624342a4402d90ee00b42c8827306fe04c41ac83510c3a242c04785e30cbd00de40f8a74806b250453540338932001a017c9f5142e27ca016c83f10ed00ae453899d0b8100a619e84ae804704ac356400d800e12645388007001a06544a08a6a801b0034537401f875621fc483400d94e2001c0ca800714ee29c4006821b10d229cc4e585450ace007c53981cf141e1bcc40988431392089c03b884b0131007e0038a7714ea0d9c538800d020e11d410d89af0332006c535811f02060dcc2078225107e08ec11984cd0452012c00d8a6b14ee003453a8a71000e11645298200801b29c4003819514d629bc3798a73005a00340038a7714e211d453a83671402026400d802304ea103c04b8583000a204c107812b0056169c11d801e804729b45378a730a5a1904016800d000e29dc538847514ea0d9c5008a530036103c04b85830de6001440989bb0be602641078029016a032447f816304f200ac00f82dd0046075437383b10112133a015ca730a5a29c404682df036207540dd8003076100a6538800d14ea29dc3ae8a730a9e006c003820f14de1bcc04c884d06ce103c04b858314da001423a802d1402204c0148a530c8229c40038a77003608bc04682df09fe16340d885910e6a277c36d88d300ee1c82014c01f107e000416e8028803f29c4002847d11de09dc01781bb114a1a9c07f808a801b007c53981cf14de283c53686410de6204c529846d09d61d844ce89990f262724113887f0a421bb442d8701001a136200fc02d14ee29cc00383771026006c203801f04ea29bc5368a73039e283c320852d0de6294c275812b07ee004426b8249116a17f44e4884d10fe00ac376402d8932001a015c3af0b12214c42b87e0805321fc011c6f314e614b430b82ed035e124420b401f94d6007c0038a7714e229cc00d826d004629d4537802d032a1d745008813076606bc19140238a2e29ba00fc499000d005e320857b07b9001e0038a6e80270f5444e8898800f001c05b8a6b14da007c53a80170946001c53b801b081e004c53988130cce025c38f86f70045004e003848b098629b400f8a770036004c0038275002e1bcc0e9831b066e122c2b08a75048e103c251826b08ca28040aa83d901de20fc020803f0bd620a415485a3022e1a22009ca6d0036007c53a840f002e128c0038a77002629cc4098667012e1c7c37b80238de629c4106801b023a00e40ee88410f41004e00386f3002e128c536848b0ac200a437683190026027c147401394da007c53a8a770036001c00b84a30ac21bcc014851d081e04740e486b30dda0c64538820d04d6119450081550046004a014c01b000e005c2518a6d023a122c00f8a75048e29c41068a77081e191c32482a9051e17d4220871f04d60f240aa802311a213fc3aa87230f521832011c0ef066e091c536810704ce014c03283a5028a00cc3db401f8ece001a00bc007016e001c00b8a730ac21bcc42680e8802f29ac003876714ea29dc00d84c714da14742b08a7114a6083424586f3001e005c468811d14e2191c32482a9088213fc14787550e46) (q (ReplayFast.packedGroup 6 0x545368001094612742f889bb0b8d000600a8a6d016e000c000801314e10006003800114d600545368a73001229c2001ca710162000408d800714d607dc006801514da06542cd865103d61b84108800914e628040088003002e002c398800e802f0004058801514da29d44cf88e70e8a021c1f980af0e61004e058800714d607dc0068001002a29b40ca859b001207ac370821103f6004c00a8a6d1402294444f82ff0aee15cc1a680c90a5a2162009c731066a044453b800f08220d0c22d89530832062412c400f866a04440ca80b114ee11d41b383430a3e106400d83bf00f2094423e400b81620654367811b14a223240a385770ae629dc147847508220d9c2e380f7003601e411c838908f900260588651023626fc5288785010e005c53a40078ef6005453680b1000e29c4000811b001229cc16c848b036a1ce41a640078ef629c40048a73000202c408d800714a60fa4172801e800f004c712800914e628040588001023600540078d9914d629b4328801d14ea39a400383550cc609f43b88345096a14b41a3885710a626ec4b640079bf6324c5398d1114020dbc2db8de514da304c399800b069200643e1859f14ee39ec1e580071376201c64189b309f623441eb86f10fd61d3c2ed401f94e6280400a8a6d003e0ebc2968346803f23f43208847057214fa00eca6b002a00a45364013801229cc0008a510162046c172879514e6227c500810911fa1ce43fb885703c500260008a6b03ee02c400a8a6d067600740098a750162000408d8a6b002a29b45288a7713ca005c148818b0011007639882d105aa23bc05b84b68013190452880090e1e03f42bc82bb0e9a1bd200bca77002e0cec058859b074a0ca44954013800229ac0588767002622042cd812512ed003e0078a73140200041368813067e02c42968347002a29b400e800f14e6204c062401d803a0294193801f14a60fa4297870f108e1dca00fca73002a2804000881314d614b41a383af14da13bc4698a75003e2204092859b0162009c129819304760a7c4a6401f94e628041a3844d10b61dc200ec00f14e614b4500881314a218c417287390f29003e0008a6b03ee02c400e82d105aa23bc25b876714ea29dc2b7800e803b02c4000811b04da0cfc398832f14a2234c495401394d602c400a8a6d0ece19440434001802a29b400f86411376249c00a801f002602c453581f700021dec539801d14e229b432089bb032a165c0f8821309f617a44688989060e189c04281150eaa049c371857102c6280434d401d802602c43bd801514da007c0008a6b025604a44dd883d11fa0072009c77b002a007c0008a6b03ee234401080130b2e29c2009ca6d0c8226ec2b080128043000400a8a6d003e29ac0958a710c8226ec01088e70a79008653a881f14ed007e00f8a70801b115c006401f8162000453581950ef600545368961004e1b3c32889bb1386058453684fb11a21b1c29c813d10d5000600a8a6d0002007c37f86410e1e00b200fc01514da02c45358a7100021904011802b0322064c34f81d714a600844dd801f0ef61a7c53686411376294c0f080b10ac218ec53b8365002615bc268833b03ee02c43e88757096200c43ba80b3019e036449a82e90195007e539801f1402204c333871f12ce0094529877d10262804055877b0c8226ec36f87010dce067c29288e50d7a13e414d84370f5a244a012c18509f22394142852510b6067c3718296802729b438780848003005453689bb09f629ac53888810c8a004c0c280b1004200ac0c988ef004639a4328877b08f216b4000859b1a22333c21e81910016339c6d683ff021e23440de802f14ee39ec0e585cd08a60aac3d783cb0d8a06343d9834903be0e9433487c31bf6208c0198e25004a204c6f3893f000d00ce528817100da1fea009c013004229ac5388881002a29b432289bb016219443bd84791342266c0118e690b5a3444667843d0016339c6d687090e3a173c33c815111ea072c3f782ab086e06341a481df0cd21f0c41185ad031629dc73d88130796379c49f80328027344400a8c9318261ccc00c87c31b5a29ac53880b10ca20084440877b14da26ec64189b319ce333c397825d0cea10f400984fb0c8a11e44d0899b004639a42d683ff11a206f453b8e7b03961fbc15583cb07f6203c0af803380121c240ed819d031620944098e251bce37ec003402f8ef629b44dd818505f100b6529887d031d00ae058801514da1b3c53889bb14d607dc27d88d1004e061425f877b07fe06f43aa802d14a600ac2ea812b0dfe11fc47f88470f5e12e430a83ec805b005453689bb09f602c43678a6b004e061446884bf12820812015c8d1002a29b44dd877b0ac20212014c0b11362008c32288808047239c4dd89b10ca214f2010ca7511ce29c453580b1002a29b43b386511102191437d400793b2001a00fc77b002a29b408789bb016229cc3d98a0110260d141b788d309490076539881314020dbc1eb8393037a13cc27c87b3105e089c28d82fc802300442ee87b280230044539401b91e21ffa008c89f0f89003618b844e800f18dc089869305d600ac3c8802d0e0d00160028007092a00140038a7706ee05ac53780b714ee001c0028377003600340248a6a801b29dc0038a71002229bc006881f032a04e2008ca6b14de29dc002800714e6) (ReplayFast.packedGroup 1 0x53780050002005453684a3093a000c321863d08822c4c24585f10f061fec071850c8007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808400080a00000441000a000000000000000084000000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808400080a00000441000a000000000000000084000000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808400080a00000441000a000000000000000084000000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 86, 91, 157, 159, 172, 178, 182, 205, 207, 215, 230, 235, 243] 0x808400080a00000441000a000000000000000084000000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
