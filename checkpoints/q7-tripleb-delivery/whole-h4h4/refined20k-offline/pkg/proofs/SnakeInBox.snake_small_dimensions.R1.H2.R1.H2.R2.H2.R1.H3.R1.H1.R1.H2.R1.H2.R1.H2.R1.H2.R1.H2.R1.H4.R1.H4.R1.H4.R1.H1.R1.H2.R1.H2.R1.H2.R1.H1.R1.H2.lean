import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x165ec4298)) (leaf 0x1822c456891)) (.fork (leaf 0xb615c2a853) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23646a859)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x17e2844f88f) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1762cc5583b)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1d6394718a3)) (.fork (leaf 0x1a224447889) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf61dc3a873) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ea3545a875)) (.fork (leaf 0x15e2b45582b) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1538f6)) (leaf 0x1ea2f45a835)) (.fork (leaf 0xee17c2b817) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1922a444809) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x19a32c6284d)) (.fork (leaf 0xda1ac3284d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1de39c6786f)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x18e31461883)) (.fork (leaf 0xfe17c2b81f) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1e635c698c3)) (.fork (leaf 0xea1cc32855) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x87)) (.fork (leaf 0x1de2c45782f) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 51 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1706d929e)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xba15429845) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x2022043f879) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x19e3346588b)) (.fork (leaf 0xf61b43584b) (leaf 0xced96242))) (.fork (.fork (leaf 0x10a13f) (leaf 0x10e1ed)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1822fc5789f)) (.fork (leaf 0xc21742681d) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1d239462865)) (.fork (leaf 0x1a626c49883) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1a233464851)) (.fork (leaf 0x1e61cc31853) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023e47a8e9)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x15787e)) (leaf 0x1722dc5a839)) (.fork (leaf 0xc21642b849) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1be33c4f85f)) (.fork (leaf 0x15e2444788b) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe21bc2782f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1e634c59873)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ca31461845)) (.fork (leaf 0xd219431845) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1d239c64869)) (.fork (leaf 0x1b22844c889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ee3646b857)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x14620c11803)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 54 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x14e8ec)) (leaf 0x1762d4598a3)) (.fork (leaf 0xb615c29843) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1be3746d85b)) (.fork (leaf 0x102a03) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d232462889)) (.fork (leaf 0xf21a432849) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x17e27c4d81f) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xba16c2a84d) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e639c718a3)) (.fork (leaf 0x12e25449883) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1a233c64851)) (.fork (leaf 0xf61dc39863) (leaf 0x1288a0))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1762bc5588b) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1558fa)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x19626c45883) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1da374668c5)) (.fork (leaf 0xfa1b43284d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ee3d479873)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c634c61883)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1d239c728a9)) (.fork (leaf 0x13225c4a889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ea1d432835) (leaf 0x12c828))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x2102202402803004)) (.fork (leaf 0x1de2fc5782f) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x176ee65ca)) (leaf 0x1ea2d459835)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x14624c41803) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d636c678cb)) (.fork (leaf 0x1d61ac3184b) (leaf 0xd259d338))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1de3ac738cf)) (.fork (leaf 0x14227c4c821) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xc217c2b84f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b6354698c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x2b9)) (leaf 0x1f22e45b839)) (.fork (leaf 0xc21642a849) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023846e8d1)) (.fork (leaf 0x15e27c4780f) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1be3446784f)) (.fork (leaf 0x10c16f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1722c454889) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x19e324638c3)) (.fork (leaf 0xd219422825) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1d638c6586b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021e42c839) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xc214426849) (leaf 0xda1341680d)) (.fork (leaf 0x1622bc54831) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(prev h 56 6 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(start h 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x168eca29a)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x1a615c2a853) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23646a859)) (.fork (leaf 0xf61cc3585b) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b232463889)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x120810))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1d639c718c3)) (.fork (leaf 0x16228448889) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1a233c66891)) (.fork (leaf 0xf61d439853) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1d62ec568ab) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1548f8)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x13623c45883) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ba3446688d)) (.fork (leaf 0xda1ac2682d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1a631c61883)) (.fork (leaf 0x10aa13) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1b2354698c5)) (.fork (leaf 0xf21d432855) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x5b036)) (.fork (leaf 0x1de2fc578ab) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 52 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(pinD h 59 1 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1736df2a0)) (leaf 0x1e62ec59893)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x2022043c841) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b63346588b)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1e23bc758cf)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x17e2ec5789f)) (.fork (leaf 0xfa1742a81d) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1aa2644a893) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x10ea1b)) (.fork (leaf 0x1da2c45682d) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x18ff1862e)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1b21642b849) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1181df)) (.fork (leaf 0x15e27c4788b) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1de1bc3584f) (leaf 0x12689c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1622a453889) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ca19431825) (leaf 0x11e80c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1b627c4d893) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1be35c4b857)) (.fork (leaf 0x1021e43a869) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x15222414809)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 55 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(prev h 63 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x14f86e)) (leaf 0x1e62d4598a3)) (.fork (leaf 0xe615c29813) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d21a432829) (leaf 0x121892))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17e27c4b81f) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xfa1742d81d) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ca38c62865)) (.fork (leaf 0x13625c49883) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e234467851)) (.fork (leaf 0x1e61dc39833) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x15687c)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xb215c2a849) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1be36c6789f)) (.fork (leaf 0x19a2344580d) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1da3746684d)) (.fork (leaf 0xfa1b42682d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1aa334628c3)) (.fork (leaf 0xe619431843) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e23a473869)) (.fork (leaf 0x1422644a889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1dc39857) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1528f4)) (leaf 0x1722d452835)) (.fork (leaf 0xee1642b817) (leaf 0x20230440841))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x15224444809) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1d636c6588b)) (.fork (leaf 0xe21b435865) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1de3ac678af)) (.fork (leaf 0x16629c51883) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xbe16c2781f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1ee39c718c7)) (.fork (leaf 0x16e27c4c897) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21d439835) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x2023f470881)) (.fork (leaf 0x1622bc558a7) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x63e)) (leaf 0x1722d44c839)) (.fork (leaf 0x1b617c2e85b) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ce394718c3)) (.fork (leaf 0x11318f) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1021c437831) (leaf 0x12781e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ca1d432825) (leaf 0x11f80e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x14227c4d897) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1ec3983b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x420740c815)) (.fork (leaf 0x1622bc48831) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(finish h)⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x14d86a)) (leaf 0x3603c0600b11582a048030)) (.fork (leaf 0xe615c2a853) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b235464859)) (.fork (leaf 0xfe1ec3583b) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x19231c62889)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1b616c2984b) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1e6394718a3)) (.fork (leaf 0x16224446889) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c2344678cd)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x10e1f5)) (.fork (leaf 0x1d62b4558a3) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17e6f52a6)) (leaf 0x17e2dc4b837)) (.fork (leaf 0xee15c23817) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x13623445883) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1da344668c5)) (.fork (leaf 0xfa1b43584d) (leaf 0x124818))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x114a27)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1a631461883)) (.fork (leaf 0xfe17c2781f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1e636c698c3)) (.fork (leaf 0x1ea1d439865) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x4f01e)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 52 0 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 58 7 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1508f0)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1aa1642a845) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x2022043c871) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d61b43582b) (leaf 0x122814))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1161ed)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xba1542681d) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x102139) (leaf 0x1ea3b472865)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e234466891)) (.fork (leaf 0x1e61cc29833) (leaf 0x129822))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x2023e4748b9)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x18bf102ae)) (leaf 0x1822e45b899)) (.fork (leaf 0x1b21842c857) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1141df)) (.fork (leaf 0x19e27c4888f) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfe1bc3582f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ca334648c5)) (.fork (leaf 0xda19431825) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1de3b47586b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1be35c63857)) (.fork (leaf 0x1021e43b869) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12222408809)) (.fork (leaf 0x1822c4578ad) (leaf 0x14b866)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 62 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x16c6d129c)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xb615c29813) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1d234464889)) (.fork (leaf 0x1d21e434865) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1da3ac6686d)) (.fork (leaf 0x13e25c4781f) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1822f45a8ad)) (.fork (leaf 0xfa1742d84d) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1e63ac718a3)) (.fork (leaf 0x16625449883) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c234467851)) (.fork (leaf 0x1e61ec3b873) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14585a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1857032aa)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19a2444688b) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1da3346284d)) (.fork (leaf 0xda1942682d) (leaf 0x12589a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ea3cc59873)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x19a324628c3)) (.fork (leaf 0xd619431843) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1722644b889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21dc39837) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x2402803004003004)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 53 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 60 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1776e75cc)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xbe1642b853) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1c23746d8cd)) (.fork (leaf 0x18628c41803) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d61ec3584b) (leaf 0x123816))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1de3ac7386f)) (.fork (leaf 0x14e29451883) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xbe16c2b84f) (leaf 0x11a804))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x16e2644b893) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b635469893)) (.fork (leaf 0xf21d439865) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x2023fc7e881)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x2bd)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xf21642a849) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1d639c728e3)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021c437869) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1d22e454889) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ae33c648c7)) (.fork (leaf 0xea19422825) (leaf 0xc4581300))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1ec3986b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1822c457831) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 56 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(start h 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1696cb594)) (leaf 0x16e2d459893)) (.fork (leaf 0xe615429843) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1be3746d8d3)) (.fork (leaf 0xf61cc2d83b) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1a232462889)) (.fork (leaf 0xe21a432829) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13e26c4b81f) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d639c71863)) (.fork (leaf 0x1a22c448889) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c2344678c9)) (.fork (leaf 0xea1cc29833) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1762bc558a3) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x181efc2a8)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1c237c6d89f)) (.fork (leaf 0x19623c45883) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1da3446684d)) (.fork (leaf 0xe21b43282d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1a632c61883)) (.fork (leaf 0x1021842e851) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x114197) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xfa1d432855) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x6704e)) (.fork (leaf 0x17e2bc5382f) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 52 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 59 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1518f2)) (leaf 0x16a2cc52835)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x760d419823) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x14622c41803) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d61bc3582b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1e23bc738af)) (.fork (leaf 0x1822844f899) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xfa1742681d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1d239c718c7)) (.fork (leaf 0x16a25449815) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023f4768dd)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x2b5)) (leaf 0x1f22e45b899)) (.fork (leaf 0x1b21e42c857) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x2023846f8d9)) (.fork (leaf 0x19e2bc4788b) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1be344678c7)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1622a452889) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0xda1a432825) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1021e434859) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1822c4578a9) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(start h 2 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x16f6d729e)) (leaf 0x1762dc598a3)) (.fork (leaf 0xe616c29843) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1b634c6589b)) (.fork (leaf 0x1021fc2f83f) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1b633c668cb)) (.fork (leaf 0xda1ac3182b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x10113f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1be27c4781f) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1822fc5d89f)) (.fork (leaf 0xc21742a84d) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da3a472865)) (.fork (leaf 0x1a625c49883) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c2344668c9)) (.fork (leaf 0x1e61ec39863) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1887092ac)) (leaf 0x1722dc5a899)) (.fork (leaf 0xb215c2a819) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1be35c6789f)) (.fork (leaf 0x19a2b44680d) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1da3344684d)) (.fork (leaf 0xe21bc3584f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1e638c69873)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x19a31461845)) (.fork (leaf 0xe61ac31843) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b22644a889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1be3646b857)) (.fork (leaf 0xee1cc2b837) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11620c05803)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 54 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 0 (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 61 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17aeee2a4)) (leaf 0x17a2d452835)) (.fork (leaf 0x1ae1642b817) (leaf 0xda19426845))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x15226444809) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1a2334658c5)) (.fork (leaf 0xe21b43582d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fe3bc738af)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2023045c8b1)) (.fork (leaf 0xbe15c2781f) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfa1d439855) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x85)) (.fork (leaf 0x17e2c45782f) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1b61742d81b) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e63ac728e3)) (.fork (leaf 0x14224447889) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021c434831) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15e2b45588b) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ce33c638c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc658523e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x14227c4b88f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1f23646b899)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xba1540e815)) (.fork (leaf 0x1822c4568a9) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 57 7 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x165ec4586)) (leaf 0x1622b448831)) (.fork (leaf 0xae15429843) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfe1ec3983b) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ce33c63847)) (.fork (leaf 0x390360680ca18822024) (leaf 0xc758730c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x14227c4781f) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1b617c2d81b) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1e6394718c3)) (.fork (leaf 0x14224446889) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1a233c668c9)) (.fork (leaf 0xee1d439863) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x1762b4558a3) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17def42a6)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1ae1dc2f857) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba3546685d)) (.fork (leaf 0x11e23445883) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ba344668c5)) (.fork (leaf 0xda1ac3282d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x19631461883)) (.fork (leaf 0x1be17c2b81f) (leaf 0x11b806))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1e635c69893)) (.fork (leaf 0xea1cc32835) (leaf 0x12b826))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x4e01c)) (.fork (leaf 0x17e2bc558a7) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 51 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 58 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x150870)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xba1642a845) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1b632c4d85b)) (.fork (leaf 0x2022043e879) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b6334658c3)) (.fork (leaf 0x1d61b43584b) (leaf 0xcf597242))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1121ed)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xfa1742a84d) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1a62cc49883) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c234466891)) (.fork (leaf 0x1e61cc31833) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1da2c4568a5) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1578fe)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xc21642b819) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x15e27c4888f) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfe1bc3584f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1aa334648c5)) (.fork (leaf 0xda19431845) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1d239c54869)) (.fork (leaf 0x1b22e44c889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1b235c4b857)) (.fork (leaf 0x106a0b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x18620c21803)) (.fork (leaf 0x1622bc568a9) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(pinD h 62 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x16bed029c)) (leaf 0x1762d459893)) (.fork (leaf 0xe616c2b853) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1ba36c6989b)) (.fork (leaf 0x104a07) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b234464889)) (.fork (leaf 0xf21a432829) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xba16c2a81d) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e63ac718c3)) (.fork (leaf 0x13625449883) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c234467891)) (.fork (leaf 0xf61dc39853) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1d62ec578ab) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x184f022aa)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x20238440861))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1da3346288d)) (.fork (leaf 0xfa1b43282d) (leaf 0x12581a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1111a5) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe61ac32863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1d239c72869)) (.fork (leaf 0x1422644b889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf21dc39857) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x610a212422843084)) (.fork (leaf 0x1de2bc4782f) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 53 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 60 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1776e72a2)) (leaf 0x17a2e45a895)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1c23746d8d5)) (.fork (leaf 0x18624c41803) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d61ac3182b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1de3ac738af)) (.fork (leaf 0x14227c48821) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x17e2dc5783f)) (.fork (leaf 0xc217c2b81f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13e2644b893) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12a824))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x2bb)) (leaf 0x1822e45a839)) (.fork (leaf 0xc21642a819) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19e2bc4780f) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be33c6388f)) (.fork (leaf 0x1021c43786d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1d22c454889) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1ce324638c3)) (.fork (leaf 0xea1b432845) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1d632c5586b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1822c457891) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 56 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(start h 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1696cb29a)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xe616c2a853) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1b23544c859)) (.fork (leaf 0xf61cc3583b) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1d232463889)) (.fork (leaf 0xe21a432849) (leaf 0x120890))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1da3ac728cd)) (.fork (leaf 0x17e27c4d897) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1b616c2581b) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1d639c718a3)) (.fork (leaf 0x1a228448889) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1a233c66851)) (.fork (leaf 0x1e61ec3a873) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1d62b45588b) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1816fb2a8)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x15623c45883) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1ba3446684d)) (.fork (leaf 0xe21b43284d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x2023c4768d1)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1c631c61883)) (.fork (leaf 0x1021842f821) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x10d197) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xf21d432835) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x6604c)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 52 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 59 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x173ee02a0)) (leaf 0x1722d459895)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x12622c41803) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d63346588b)) (.fork (leaf 0x1d61bc3584b) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1e23bc758af)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1ba1742a81d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ae354698c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1da2b44682d) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2b3)) (leaf 0x1722dc54839)) (.fork (leaf 0xf21642b819) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x2023846f8dd)) (.fork (leaf 0x19e27c4788b) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1a233c6588f)) (.fork (leaf 0xfe1bc2782f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1d22a453889) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1aa33462845)) (.fork (leaf 0xda1a432845) (leaf 0x11e88c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1de3ac718cb)) (.fork (leaf 0x17627c4d88b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1021e43a839) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x19222424809)) (.fork (leaf 0x1622bc56831) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 55 7 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(start h 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x14f8ee)) (leaf 0x1e62d459893)) (.fork (leaf 0x1a61cc2b853) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021fc3783f) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x19e334658c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0xcd593242))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1da394668ad)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1da3a4728c5)) (.fork (leaf 0x16625c49883) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1a233c48851)) (.fork (leaf 0xf61cc31853) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1568fc)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xf21642b855) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x19a2b44888d) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba3344684d)) (.fork (leaf 0x1da1b42682d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ca334628c3)) (.fork (leaf 0xe619431823) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1722644a889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1dc39837) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17a6ed2a4)) (leaf 0x1ea2e45a835)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xba15426845))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x19224444809) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1d636c6584b)) (.fork (leaf 0xe21b43584d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1662ac51883) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x118a2f)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb5563234))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1d439865) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x5)) (.fork (leaf 0x17e2c4578ab) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1b61742d84b) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ce394718a3)) (.fork (leaf 0x12223c46889) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021c436869) (leaf 0x12789e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1762bc568ab) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ca19422825) (leaf 0x11f88e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x17e2844f89b) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1c23646b899)) (.fork (leaf 0xfa1ec3583b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe214426811) (leaf 0x7a0d40e815)) (.fork (leaf 0x1e22c457831) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 57 6 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1686c929a)) (leaf 0x10e1b1)) (.fork (leaf 0xae15429813) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1a232463889)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc8589310))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1be2844f81f) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b61ec2d853) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1a224446889) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e2344678cd)) (.fork (leaf 0xf61d439863) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1762b45588b) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x154878)) (leaf 0x16e29c4b837)) (.fork (leaf 0x1ae1dc2b817) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1151dd)) (.fork (leaf 0x15623445883) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1da374688cd)) (.fork (leaf 0xfa1b43582d) (leaf 0x124898))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x19631c61883)) (.fork (leaf 0x1be17c2781f) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x16e27c4b817) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1e636c69893)) (.fork (leaf 0xea1cc2a835) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x5602c)) (.fork (leaf 0x15e2ac5382f) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 52 5 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x172ede2a0)) (leaf 0x1e62ec598a3)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x2022043c861) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d636c668cb)) (.fork (leaf 0x1d61bc35863) (leaf 0x122894))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x104139) (leaf 0x1da39462865)) (.fork (leaf 0x16a2644a893) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1a233448851)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1da2c45688d) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x18c7112ae)) (leaf 0x1822e45b839)) (.fork (leaf 0xf21642b849) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x116a2b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xde1ac2782f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ca354648c5)) (.fork (leaf 0xca18c22825) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1da3ac718cb)) (.fork (leaf 0x17627c4d893) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1021e43b839) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1322240c809)) (.fork (leaf 0x1622bc56891) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 55 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 62 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x16ced229c)) (leaf 0x1762d459833)) (.fork (leaf 0xe615c29843) (leaf 0xda19416825))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1be36c698cb)) (.fork (leaf 0x1021fc3d86f) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1d236464889)) (.fork (leaf 0x1d21a432849) (leaf 0x121812))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1be2fc4f897) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xba16c2681d) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1da39471865)) (.fork (leaf 0x1a625449883) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e234467891)) (.fork (leaf 0x1e61dc39863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x15e2ac4582b) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x185703604)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xc21642b855) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19a2b44688b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1da3746688d)) (.fork (leaf 0x1da1b43284d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1aa324628c3)) (.fork (leaf 0xd619431823) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1b22644b889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21dc2b837) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x640a813024043084)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 53 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 85 [87, 69, 21] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(prev h 60 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x152874)) (leaf 0x17a2e45a835)) (.fork (leaf 0xb215c29817) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x13224444809) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1d636c658c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x123896))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1fe3bc758af)) (.fork (leaf 0x16629451883) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xbe16c2b81f) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1ae2644b893) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b635469853)) (.fork (leaf 0xf21d439855) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xde14427847) (leaf 0x2023fc60881)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2bf)) (leaf 0x1722d454839)) (.fork (leaf 0xf21642a819) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e639c728e3)) (.fork (leaf 0x10d18f) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021c437851) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ca1d432845) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1ec3985b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xc214426811) (leaf 0xde13c1780f)) (.fork (leaf 0x1e22c457891) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(start h 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x14e86c)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xe615429813) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1be3746d8cb)) (.fork (leaf 0xf61ac2d83b) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b232462889)) (.fork (leaf 0x1d21c434865) (leaf 0xca58d240))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x13e26c4781f) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xc21742d81d) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e639c718c3)) (.fork (leaf 0x340580a012223846010) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e2344678c9)) (.fork (leaf 0x1e61d439853) (leaf 0x128820))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x15587a)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1c237c6789f)) (.fork (leaf 0x15626c45883) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1a23344684d)) (.fork (leaf 0xe21b42682d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1c632c61883)) (.fork (leaf 0x1021842c821) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1d239c728c9)) (.fork (leaf 0x117197) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba35462895)) (.fork (leaf 0xea1942a835) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x6a054)) (.fork (leaf 0x15e29c4782f) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 60 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x176ee62a2)) (leaf 0x16a2cc4a835)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x760d419813) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x18622c41803) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d61ec35863) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1c22844f899) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x17e2dc5789f)) (.fork (leaf 0xc217c2d857) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1d239c718a7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ae35469893)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2b7)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1b21642b819) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x2023846f8d1)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1be3446788f)) (.fork (leaf 0x10616f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1722a452889) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1151c5)) (.fork (leaf 0xea1a432825) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021e434839) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xba1340e80d)) (.fork (leaf 0x1e22c4578a9) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 56 6 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(start h 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x16fed829e)) (leaf 0x1762dc59893)) (.fork (leaf 0xe616c29813) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1b634c6585b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d633c668cb)) (.fork (leaf 0x1d61b435863) (leaf 0xce595242))) (.fork (.fork (leaf 0x10613f) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1822fc5b8af)) (.fork (leaf 0xc21742a81d) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea3a472865)) (.fork (leaf 0x16626c49883) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e2344668c9)) (.fork (leaf 0x1e61ec39853) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x112a23)) (.fork (leaf 0x1da2f4568ab) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x188f0a2ac)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1b21642b855) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13e2444788b) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21bc3582f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1e638c59873)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ca354628c3)) (.fork (leaf 0xe61ac31823) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f23a473869)) (.fork (leaf 0x1722844c889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1b235c63857)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12d82a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12620c09803)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 54 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(inc h 61 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x153876)) (leaf 0x17a2d44a835)) (.fork (leaf 0x1ae15c29817) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ba36c6685d)) (.fork (leaf 0x19226444809) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x19a32c6288d)) (.fork (leaf 0xfa1b435865) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1de39c678af)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1be17c2b84f) (leaf 0xb6565234))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16e27c4b893) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1d439835) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x7)) (.fork (leaf 0x1622bc4782f) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1b617c2d84b) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1d6394718c3)) (.fork (leaf 0x16224447889) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1d62bc568ab) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1be2844f897) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c23646a899)) (.fork (leaf 0xfe1ec3986b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xea1541a815)) (.fork (leaf 0x1622b454831) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf565c488f915b62afa1e9c9f7051d0f4657287d8879f0e1413243cd8ec22a4439e43c98fbe31d43ec43c7826204cc14443c3979217740528270877f0ed42d943bd8bba169a1dcc9ab135e09b21dbc5a7076b106420b8264841f2f3c4e9820f13ad0e965e184a5010a04221d1cbc3094a024c08443a1881e1034132432793520c9a1cfc3dd07c60a221cad06920f10b261648ec886f30b24763437785923b121bac2c91d85047e08f8ddc86e7047c6ed4371823e37621b7c11f1bad0db608f8dd485770aec6e7436b857637321b4c2bb1b950d9e15d8dc886cb0aec6e342bd857a36c21b1c2bd1b5d0d6e15e8dac86b30af46d5434b857a36a21a1c3011a9d0d061808d4c86770c046a543398602352219bc2c71a590b7e16f8d1c866b0b7c68d42e985d2343a18bc2e91a190b0e67f8317058633c2199c31719d90cc65de88ec808f2eec023432f944e325c515432d978a029c195c4bd02450ca64de832794a22892192c7df18ce1f72191c75b0fb90c7e003889510e622fa03ec07d04c90c0e14a86ab136a1a92176c12717890b2e76d8edd12050b2675e80011d7d00be5e28123005e04a2162c08500fd0afe5498a9504d9014e5e583a900a60ec2055c6c701562f2215ecda50532369a15dcdc30ece371215ccdb3183236d20d4cddf1bc205fe0d48781178d047e6e882a91ba5045e6bc81171af5002e0058d8b1af235ec0bf800b05e60c046c5811f1a7e353c6b0800b1b1a35a46b9417f9aa6303c6aa411f9af635e469a8c051a6d002e18f811f060235441798d4305da34cc16f8d2302fe0aec15e82bf058a0ae4005907720ea32ca005c00b19810ae615c8cce858b0b2466c42bf858a339a15ec2bf19ed0aee15d8d0682ff0b2c68a411f86020bcc16382df05d235946b38d531aaa353c69f8d411a6a34dc6978d1d1a1e047c16182bd19de33c46758cdf02fe337208fccff19f233ec08f8302863f35a46bb4317862e336c1498cdc862f0af466f43038e122f12180cd45053a351a179c2c705da34c2163c2f306020b1c16182bd1a02340c67d8cef19e233ac66f817d19b90c061748d1085e70b7c68f42ed85da0ba41658d1285db0b7c69042e99a12000c68542df9a2e0a5468c42cb85760b1c68242bb857e0aec67a42bf858a0afc67242c585920b1466b42c985920b2c83a907319610b2e0058cbe85930ae466642c785760b0c67942bb857e0aec67142bf858a0afc66a42c5858a0b1c8399071195d0b1e0058cbc858b0ae466542c385760af467042bb857e0aec66942bf857e0b0c838906f19590b0e0058cba857f0ae466442bd8576334415e82bf20da41ac65442bf801632da15ec2b919890aee15d82bd20de41b465542bd801632e215dccc705732efc661400b977632d2004c00918be002a15bc00918ba002a15ac00918b6002a159c00918b2002a158c00918a6002a003c0091872002a002c00517d6001a154c00517d2001a14ec00517ce001a001c00517ca001a000c00117c6000a14cc00117c2000a14ac00117be000a149c00117ba000a147cbc1177a2f5a144cbbf17762f52136cbbd17822f4a132cbbb177e2f42131cbad0015095e5d5800a84ab2e94005424b9742002a11fcb4d001508ae5a5800a84432d24005421d968e002a10dca710015086648b8006842b245400342139226001a108c911000d083e4878006841b2434003420b9216001a0ffc909000d07f6483800683f7241400341f99196000a0fbc8c5000507d6461800283e722f400541ef8eea001a0f6c773000d07ae3b8800683d31dac00341e78ed2001a0f2c7370005078e39a800283c31b8c00341df8dc2001a0eec6df000d076e36d800683b31b6400341c98dae001a0e2c6d5000d070e3698006833f1b4400341958d42000a0c9c69d0005064634c8002831f1a44001418d8d1a001a0c5c68b000d06263448006830f1a0400341858cfe001a0c1c67d000d060633d800682ff1914001417d8c86000a0bdc0070c8200120bbc0070c7e00120aec0070c7a00120acc0070c7600120abc0070c7200120aac0070c6e00120a9c0030c6a00020a8c0030c6600020a7c0030c6200020a4c0030c5e00020a3c0030c5a00020a1c0030c56000209fc0090c52002a09ec0090c4e002a09dc61d001104862f58008823b179c00441198aee0022082c4cf00110406265800881fb0ddc00240f986ea0012079c373000903ae1b8800481d30dbc00240db86da001206cc36b0009035e1b48004817f0d9c00240bd86ca001205dc33b000102e61938008816f065400240b583260012059c18f000902c60c68004815f062c00240ad8312001204bc187000902560c18004810f0564000407d82ae000203dc155000101de0a9800080eb05440004073829e0002038c0bf000901be05e800480db02ec002406b81720012034c0b70009019e05a800480cb02c40024063815a0012030c0770009017e03a800480b701cc002405380e20012025c06f0009010e0368004806701ac002402f80ce0012016c065000900ae0178000805300ac000402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x992302c0090c0a187a094c129178919865e180c9026e042a191c7e30645197e1e481e70fce0a3a32ec05f051118863108cfc86770cec6c145c58b8a40f232dc5c52075196619d8d848bf717ec69445f18be234e232bcb2715f919565e5803f00c20eaa1c5c38707162ce457a46539792029c18a82708ca3097460d82608c9f406459a901a8c9b05b405b825e8c97399c4308e688c933e044fc8f828c8f399c4338e6881b72f2c1d480db07551916751830b1d41190e73a8e771cce39a472d8c351ca519065008bda8c7f212c5e443ad875a2f2a083cbc302123024083463d979618ee1d88bef075918e61a98bce8c6f2c342eb463594962892319c0e10c1a0b72318cb7116e62f3c1a984fe8c5f0f64515462d967215fc57a462b86a6173c27f462993ea27c45ed4627978604445f7810c8c4b0d4c2e084fe86271e143c5826c86170c2c1898bc9116e2f12311c2e705a50d06123824504c90cde362872086031d943ea42f3834e0b4a163c17104b50af65e3817105e2073215dc79b0f3a09b215cc4d30a8213fa096c2930ca5047e3ca878f04d9021e04380bb04c9045e4da89b104d904565e282ed180604b2073ca2919362892005c2b90c46047c15d82df1b820af41a0833700160b1c17983011b42363c6d18d531ad204546a98d8f1a4a039c5e141159a5a350408b8d551aa636446c78d351a6e045437c8bc4822f353c69e8d4d1ac635cc08b8d86866f0cdc6ae8d691ae10d066b483411ae636240058da28c4706a46f542b99bfe37f43118ded057237ba311c2df1b7a0dac1b98363835237a216fc3630c460cec6c482df068235d2311cd9f0676360c6bc8d7b1b3a36446098d8e86770b7c6b48d7085d30b0c6ac42df85860cdc6af42c38676188c31282df05d2188416146258bf634aa311c5f11a75188667c867319f5001e75780071d61187677480051dd5186e77b893b1df1186630c8bc51f66130c7d846199f6229847d94617a01e152c80845c5a072171481b4601a0b20adc82d4343a0c200248314341866e358c1a185f105e634fa19bc3410c0217ec19b46018be234f22fdcd2517860244693427184e22f222f9cbc90eca228c42942a19cce0a8473445f19a6a02a469b443f97921d94451843e8bdf0a3c2f6c29d051117ae1b08393067917a63ad87da8bb700041c185da8bcf265c5ed45e592ea25fc33285cd051e263c5ed45e3842a0a3a2e6c98d0b99176e1a3833c8baf2bf464c8af68b9b264c14745cb961a2bea2e4c7670152211c13843fd87fa2f2a2decbc9178a1ae439181dd10a116de3ec81e7031a0a3a0efcbc50392077c39145a193a22f3a0f3c7d503ce1f62145c3ff07ea0a22143cbc904ee09c404f828905160a1c5ec456f979215bc04f82888b3b3e047c1845f14122f3a13cc2791791166657b8c7d15fd165e5e286ef11521c822cac44901ae113a2c8cbc7034e15240e7458f94fe2a04136458d844a089c132458b97960ec4029850709fe03e405982888b0f14ec2a28bd88b0b2f1c0ce8bc702d208040e94583878e0a2401e81128b03089c03f457f925e24d4136457d819a0344132457b89be13741324579978a1c940e187208aef0e7c1d5457585a60b7461b88868ae7274c5e745718b82134c2d9456f84e209d404b856d85020a222b5cb1706a60ea22b4c08f0211158659f87d48abb3fd45698ff68ab32814505828e8aaf2a3457a425b84b62fec12f454b8aae2f2a2a3c30d0a7f0664206453d8b1a1624168449d880a127229cca4b14ae2f6a236c5dd08d910f64e3843c8a6340fc2f090408a4b1f7463187da8a472b5456d8bda8a432a2c544826c8a3f386471745159cce0a14734441b8ef2106a095c12b1789078e0f18bc88a1f2f2445786bf104a118a284cac1191a2b1227cd0230566409227acc2f05a511160e4844489e7134c2d8445f9f02117c7c144ed9fea3fdc5708ae3051d13ae5e28315025913a60968bc488ab22bc45982ec815702ac5e44127978a300409340ab8eca1152054c0a901562f12270cf551ed10ac67de82b11f7d134659c8b00898b410c26244cf8b8616aa266c8551791132e26985a8898f23dc147446b88d64132262c46b2095125624a8bce886f1de43b08436897f2e345c38bda896316c461685a689572e443ae8abc89532e344568bb2894723dc1088abf194e2b0a24fc78915f9118e2318bc8893b17042d5449b90221cf224ac42d187e10ba242cb3915f111ee3bd889b08ef1f943ee44738fca1fa45ed446d845216ca235d047056a4122233c76515791196414882704d9118e5c8876510950796412882304d9078e0f281e310a9118611e82d088b71dfc58044578faa31e43eb445597922e4459f884b104a208c1f4826d08a723f455e445191f625d2221c2290885111610c828e8887170c2d744418f3e1e94192443f979220845c8884a887b2714136443b861a0b6a21cc38106f60992049c0930d622f3a1e7c38d079d10de14c88190e8a1cf2212c76304d9108e3fe880107a51086172823105ad106e3b087d4882b0a643a287850e79104611182da881b0b6c61982d48803117422c8288879b1de41e643ef80122cec5c68bb287db25e4646897c87d72f0c04782e502190fa65478a9104d90f9e305824503720b421edca4914a62f6a1e9c9f307a50f6651c8a3317b50f5e20e841f04c9)) (q (ReplayFast.packedGroup 6 0xa3a338c6b30d4900fe5e38205007e073a13ccbc904ee301c13c45698f122c3458044d591be1b5a264c4d50ce10d565e182f10ad10cc65e78bcb06aa2c7c19884c916491dc61a2833c8edf00d4069819b0d251db6443823d114a2f223b5c5dd0b4e1da6121824104c91d5e5e580390e711d4e100820508011d461a3826502ca136c120874382f21a7239fcbc70aaa05bc0e5c1cb183e073239ec201040a0a2239dc08f08511ce65e583530aaa0ea239bc30505ce066416e438f814a020c1c746378f1218da39acbc705e2058c0e6472f806e06dc349472d8dce1a02395ca83150a09b2394c8fb0d591c9e49c8a24894f2f2c51d84a7179d0d5e1ab8bca8e4b2f0c0888bfd0d291c8e7ae8f768e433d747b8471f9e6e3d3238ecf0b1e410ce67858f2685930ce4164471b9cda3a0230dce6d1d0d185e27c8e568c27390472b46119c8239721b6c36d1c5d06a60d48e0a8c0337cc70545fb835238122f8cdf31c0917be2f3861b1d05179e2e286171cdd171627c86011cb113e627c85fb1c8513e61b685f11c610db61b2836d1c350d960d483651c0d0b1614a801307420b120d4c34b035237d2018c00f001a0a4c02b8439006101fe14a80cd010a08ec03f43f587fe26444cd83f50bdd126e3c68a7b05321d843a4849a8993299c477433394ce291a0a6c4c9029901262648048854f184c15342a58c220a92161c2c31afe0ccc2f38d9686970b0c1a584f91b010de61bc85c48c3318642e247159fe2400a387cff320011c367f890008e133f4c7f147079fa63f82382cfa106e91c067be8f928dff3dfc7c846f99efa3e42372cf551ed51b8e7968f428dc33cbc7a146df9e5a3d1236ecf2f1e891b6e1658f16800f3a3400346d99d1e001a32dce651cf119167318e7886e7399473d400b8016389a1b5c00b1c490b0e1b582c31ab50dae6ab8d6e868741441a14363a0a2415216fc2df1c1d0cd616f8e0c80170b7c0058e1085d30cd46fb42df8c8a0d8c1b9836b05d20b7c6df4645866a37ea310c3351bf10d0e829834288d7411423545c5a066171230ed02f0cb50de680683788c33402c1bc4377a0120dda1bacfaf06e90dc67d6837085633eac15886191f6d0ac61588fc285973b64165436f9dae0dba1b4ced506d10b2676882c8800f3a7c00343679d3a0d9a1acce9b06b10ce674b83388c3739ac30bce550c0338fc2fdce2d0be3385c1b6ce0306cb06a46f8434b9b2a0cca0d4c5e703520db41b28db71b260d2a0d4c1a91bc5179e6be84f99aae35aa18bcceb062d0e56674831686870e541a1860120bd0d0e1a19066872b0e5427c860120b913e61a1906486f30de48108617202d0de627c902a86ef0ddc80f861720290dde27c902886eb0dd430c8fba86eb0ac47e3437186e218647dc437185623f12165c37106ea0b2c77343758c3a3bd21b8c61b1e050dbe1b7837105963b921b8c61d1de50dbe30d8f0086d30da41b782cb1dc50dbe30e8ef086d3186c77f42c985920da41658ee086d3187477742c98c363bf2003c2c9000e19147564007800e3aea1b3c37906ce19147554367800e3ae21acc37706b219147544359800e3ada19cc375067219147534339800e3ad219ac33506e20ba46dd8368866b06a46f3433386660dbc1b383591b710cce0d48de4862f0ce42f885fb066a0c5c19986208bcb01145e145cd950a1d2440c868889873e9c7d284c31f4a129c7d344c394762f3a1d3ca6109862f12085c85910ba217c42d85e511ee0a3c33289790b9a179a084cbcb178601040858109074e2fe414543b78bba0eda0adc299035e05e40ad46419f023e0c2ce86408daf000449688fd11a51aa60d386228d4b0a5435486a48bd31f8c2f44639852a020c03f463196de2dcc5b886390a0d17ae00085ea81430a5406180a100fd16065b786308ac30154339856089e7170427944a9852a029403f438f852a160202cc05500b22ce43ea4009801212a2194c387071e0ca218dc30b06351b561728410879b0a641e646d38de6204c18146d1944e31bc51741d185a6308c16b41cf978e073c60a81d08d9f16bc62885aa8d9b16c461985aa824f049c0954437952210da060c29d01811b2e4298bc88d93213c5e446c790a22f22358c84d179110a62148bce8d5b000446942b385662d3a30ac00512310ade15b8614821b04345e146a3853a1b92350c9d5179d0fbe52b83ee867b000419e469f93ae2f3a347c0030d1d1a7614c815a884f109c5e7442b88562f3a216c42d179d10c62188bce885f10bc5e7469b85521dda34cc29500fd04460888bc28d2f04245e1469582162f0a087c10f17850ea61d48bca8d270a4c0184691874e2f2a0eac1d5178d1a360e78bc680f3000c03c41cb83962f1a345c1d1178d074e0e98bc68d130a6439e427384e62f2213ac275179109de13b8bc887630ec45e543af875e2f2a1d5c3ab17951a1e3d98bc68d0b0adc5d7468380122eca092c1251789048e0918bc48d030a54352467f8e562f1233ec721178919ee3948bc48c3f1c8c5e2435b8e4a2f1219dc0090c3d01160228bca85d30d6c19d8d991b3636446c78d69178604e45e28d791afe35b417486599aa61bc46aa433b867635e432c8bc31ad235b41748d530196355233cc22307330c1c16e41cd839a2f1a1c9c3930732099233bcbc5062a015409146759c261fac70a467189ae) (q (ReplayFast.packedGroup 6 0x2dc45b1495f90422e445b1495d800611a4144495b808207322bbcbcb06fe15da4acc15f04fe096a4abc03d11ad255605480a7087d254e0b3825892a3000c147463b81d203cc31d494f97960d4c2c5494d91fe1ab237bcb6f16c5043e37b8559021d09de5e48277180209ca4a5c16312930bc412c4947979612943e4494582ce13fa087cbc3007a12940874943887a2d8a4a0c30b0d9524fe3bd8686927b29dc5c78b628ab31bbc2ac8bc28de324ac01785950511032e06586f1178924d678d8f3d1e0e1c72495cbc502620274094421f8d2e019c34a42179c26385410b821f051124a60e680af0d1919ee5e2835b18d619ea058c25901620972493c66f06b504d609a813717b1249607e8288924722a43e14921926217ea265c5c1099523365e3816f007206940e6434b85860d2c45e8d78884f2f3c466842691db2f3c04788ed0b9e2336626842891972f3c20287058b8e10a22fdca590dde28921b6c4a7074e11e451742a985520a3a18bc8cd1c022f0c18b8d690bf6147c462836c8987130c38242b189860ac2310c8cd0c410b2642582c886d3212c1b445e7919a232c2f38e8686df212c1b746db90961b6a19ac8cd06690ba646682e88353232c46681a885bf233416f4617919a232c30b45c5919a232c2e2491f919623342fd45ef919a232c2f748cf919623342f38e808c9f2334465836c86cb2334465836486972334465834a8587233446582c289f3233446584f91cb91866327861886f3193c1bc43778c9e0dda384c8cf0e111c1e467870686e3130c1b8437589863e8c1ba491d919e3f3a48dc8cf1fa11b5618386d492331ba44e38a248097073402581d2922f06b40d88264922b06e40dd826492271e6431648798a2a39d243bc87910ee0a3a488c28f0ee623dc56142ed978a12f409482ed0146015c132490f978e0b9c0d381cc921b22a43c988869217043c5f6810c8e7f2f1c02082f10e7d242679883f51e65241e5e18497120b00dc34b48fb979600dc3cb48f58cde2cfc4ba48f19cce0a7c73443af97960f8c01e83ae91df0e0c1c4826491db2f3c04785cf084d074617281d091d7068431148e997922e443b286ca84c305c43a7826091cb06cc18282d891c70c1c06382d691c3232c46683650cea147a46ec2e7034e0b6a46dc3ab11b30f7c1f08bd891af2f0c34a8bfb021d23560b788d486ab2f0c02084a506a92356020855503ad234e2e1823104b523263588c7f0c7d0dae06a82e50c1a0742005c8cd06d6234c70088d11192002a469c335001523464338dec919f3f245468fca919b36cc0b88db491970c5c5e144c389862f2a464c2e905bd231e37486bf0d01227652c889c918b19d46f74035978e00d42a185bd82de07320cac7590fe21f720c9c195032619f2257c4af091910965e28bc90d7216f431f866b084920ae063882a8f6b21a43da828891872e445438b62918309b408f88bf8dda19a409648bd9b2204e46c7420b84162b1245dc493091922de37486ed04d9105613685210ec6105245ac057114d22ce53e8b62914f00d4349480197921ae4400421384260834350489d967219bc08f85b683df2f245438b9116621d740f78ac48eab2ce433789748e8309b408f87550e8102663f1875b0fad020604c80808417082c55e41df8b6a16ca0ecc1d903bd02d605a8288912b1f8c3ac8324912302140504835860a20d20f7c1ef0d95220e3f1828e90fb0e241c1822e8c3f235c356433386662c920ecc1d9033e187a43ace6710d639a21cacf751f110b0e6b482c2862f0e54022831690e73c3c792486d9c261ffc70a4043821a010c34b4869979e022c22e849490cf384c1048e1490cb3e042378f8290c72f1c144873d00761ee23a0c2bf0e8107b63ad8ac503da1f7242fcfd91fd121665e280a70245215e437828e90830c043b2884090ab384c3fc8e1490a738f4722485196ae2bd20f5cbc90eb21b2c0f587dc909f170c2d9455982662f121cbce6710de39a21c8cf810ab23e0a11dc16f0a0908e61cb839104c908be11c823b04c908b6116822f04c9213604d80c090973b2c1ab8ecc90930bac1708bd8908f1d945998301108306143ee483b90b220ea3e3c66f1789077e0ef869e828b2f2442d87c68127024c34b41419b22363c0a08145051120f6344826c8e8309b43a086889077217c5ed48379ef23e32040c0810d3120d60d982d088c30c1c2304833960e2c445ed483196660c02417c901166225fa416cb370d0520ae173854690532174147430f861e2f62403c307178920167228e5a9003217436347fd978a29745e286c50cde19f23efc2d118420b5a3e9cbc90eb2216c36541e983de07a436547d18462171c2d447cf8efe1e643118bc68f9b0b8417d82d68f0326644ca8bda81a71e045e440cf819e034c13247cb91c21b5a3e4cbcb0a9201041d447c78eba1b2a3e2c23d0ee9087610e822b15f11f0e44687bb8ef6221a3dccbc70d1a305c0ea47b5979e0d4422c84308f672f1c06d873d0d191ec659f83008f5f1e443c6826c8347068c13247ad8152029c33e47a3896e032424647a1860a0b722dbc97512f207f42db44bf87921fa43f284be8f3f1e4c59c8af48f2f0eac61e83ae8f172f24140809f04e51e1e53c8a7b04d91e164468789110d1e0635c885d0eef133463b86c689ab29e426a477581aa1cda3b9cacf15a2) (ReplayFast.packedGroup 6 0x8ae59c8a930b322a0c0a8815312262f0c5e382e70a9608ac0b781cc86630354535422b97862f1c0208bca841b08ac106833085530aa41444a95829e2a544d24b138f2622a43ec4139978a031c09c812886bb0d7419e4b0f894e24c43688bc313662c2e2528bce960b2cc457f4b0381aa2f0a06fc0df00aa1a4a57dca590b6d2bce11882e514312bbe305883495db0ed42d549c1978a029c4e04725978600ec39249a596722692204c409136e2f3a4bbc9bd12ed2bae17187a094d3054c0a7866f14d12b96540874895bb08dc20c80a30c712a5e3248f6c90a739d4321864b10a5250616a84f5128128462a58a97151a13fa472c667142120d64728c0b1069200e70988031c29079e33788a903cd266e798899b1e652b6e28a8e708ffb1ff44578bc48b7f16fc15b4ad5926619b44ba4ad3957a328455f49519fea3fdc5718950959b2db449e48939116224c5ed4acb8cce1f9c3ec47e5894e1f221edc7e50fd20f6a560c8151245279e03389e695770224089409797920c1c13a809704e12ae60638bc4956f0ae42a0884d8166141a3bcc08910991d1e3348a4c8e570c1c1384283828e053c3bc87470ebe1caa13ec28304fa2f62559c09b13e52a7e49c8a9e8607206c18146b78d6e1a9240cc819103609b2557c74b10b61f8c34d4aab8616228c2104aa797860b94552cbc30262279a551c7630d112a8640788c2953f1bb4524456f92620c9a13cc27904fe15ba54ec0a7096e1122425ce9305ee3a4216fc84b05be2a6c70442df85be388254dce131c2a30a47004a999e923d1c20489b7179d25467fa89511fed1cae395883c80db22bc03647318e621ccc1474a85978612940208106858b26241624465840e080c5ec40c194fa11945b1406d81c22f12031c06700da018c0604a8395fe31ec57a4a738c1e06cc16e48679bde18045e38e1d1c3e219c70085f094e3035417384f589ea0b5234fcbcf14761a7a537c8b114ae2e5c3414a6d9722203c5b788b294d7032c21e8a2494d3047c3ea4a678cde29323d0c2230f4129963b28b331579298e047825894c310244d98bce949f0b9406a82d2949b22bc1804a49937a29545124a479cce0a6c7344a43979e10bc5ff843094330b4c60682d88cb7170c2d743738cb60dcc7338e691cbe394c61a8e509237182c2bd85a691b727f42e086cc8e130b9411882dc8dd708f4471441b967e106a32cc6e70dd60afa2c3cbc51af2196416143759796161c46d436986ea1c221acc35906d10cd619a8e2090970b7c711470992361c221b7c91b1fbd0b2e1b7884b05963c6240bc36f1e290dc61b78f1281cb3e7c1b840e381c603923f9c45f179e0e443fb87f30c810bde17b8bc28edb205c3c4888d0ed9163e2c78a1893bb05444ee4a418292050c49c89a6947f054c549857f06ae1ab2509c9b312c11cee0a88a128b9f2f3c2e7873a91ab0bc446a48b5818a22d23e7c7930f9d1f2e53c87ca8baf15042aa854b178e1e242eb47c58c1a1f12396c8130d561cb2397c38d0e5d0fae5e1849307d50b1600682c4882b054c20a463b8c762f2a51ec9910516266c15449518a3225423a2c8110e8a1e0c34447978f2e2f2a26ac9b109a918063108600946f2f1404d812890e320344384a3586160c1c464c8c9179128b649c893704d9046608c8bd894433e741b84a1d8cde1f5250dca8d150e16a250cc26d023e1d7c405874881cb039413247498e921a2250bc20b051d284e0a489ab11fe2772508c7e70fb51a165be8684941b23e4423828e940f0c2c4234a03901e25da4ffc41504d927f626c84db04c921c63558870897312e424649fb80822f0a20ac14f028e202c20a40cb81962f0a383cbc502522fcc09544c389861c1a13bc7670ada09da4edc9db07fa2f624fcc3650c9e147c4338e0093e72f140948bf509d1018e031806504b9279e5e180890c4d279653a8b310ad124767c482b1923a3e6415849e386fe2f2a036c06b00e20972033c06700da0972441c7e71105278640f881d04d92136010801f003215b442649df9262296451243fd9e620ff479949dd8b1e237c35649db9e663cc41fc8bca93b33cc46258f3293ab26dc4ea49d781ce27562028bce8b5f16a462785ae93a729644e8c66f12f1272637a86f30a4119f65e28a590cf927163cd8a8b15e907565e381d517e2074a364c6c718e61b224e1c99d04da24dc51249c1978a0c1c09449bb83420694132490b92162f0a4d3cb33134b047c57a425f81e60a22034c25900d2097a4d1cbc91ca2192c4d0ce5b1ce10d2e5e18d690695267e1a7873c909b0f1c426456d84fe15b24cec9bb137e09b2438c9bf0d861a02323ce671cd2191c4388bda82372f0c063811b0e49264e0dd800d071a00dc4c94999806e0ea24cbc0ff0206036c1e346439cee190c7288e5a8ae310142ee8570932b0b6460582d0932709942be8692872f21d41cb828e859f0b3c73e498f9cce21dc734498d978e0b9c3464577979615042bb498b8a822f2a34cc0a30d31262606180c504c9254628b828915c2254232ac0db0caa0a224c3c91b1fb9261661d842c93071bd4379826c92fb2f3c1a88970824b048c604812492ef2e4c5b14973889e31042264971979e10c45fe842a92db229431f4969958e31d45604967814e113a093c051024d25960538bc4812302445e14963978e15244ad4961902a)))) (q (q (ReplayFast.packedGroup 6 0x17745ad80c116422ebc5d180370d2517ae4a28baf0bd6264a5d7c945175b0ed44274af195e2272451345bf94a224c451742f585ea12b42df4bab818e0b9433c4ba98ec21d124a2c5c312891cb613686c18d821cb2572ca87171e2582554c71d0e3d283606a80c70196277c5e248d98d7a2e6c5068a649187202c406826c8233236408c46719796125c1d443cd84622ea2130c77f150e2c345b688b31602230c5e4856d04c20f34516867106622b94473c8e715512ea65e18ba90a5a14a41728af305a62f1406589de975314b41794ba797862f2c31e862701f20f1a5d2c12517892e8e5d0865100a607ca5d0c0f101da0ea25cfcbc31796125c4f3858a96f315fc5bc4b89881616b2148ce67052239a25c2c8ab0d05106e337841a9707059c34e47258e4a2f223c0cf310f023cca479c8f30c3d1e8e20984970f45197e3af868886630c8c14786630cbd0306543856916da0cc449c80c0877b104c1de42a98eb62b8c1544b739146221a595c89f116220ca2b4ca750ad12b8609a81148c2b2b8430a4a9998ee2a62572cab50ee6198c3ea40f3817e03ca56fc78f0ebe2b9256cc90116e504b6336812c8e53237c394446990ca0a247c084691f052b364d68acc94bf297c3414a9982b205dc0c4495d9f023e0c432895d072103ce079844a93bb237c47e86ac8537399c14d8e688fb327744f041898ee62b1c28488f70eba0a3a0c1c18303121f624fcc29d051d17563d48b4a83bf17540ef497b95b22b7c5ed491f92f631944bf461d93220a3a262c61d0989236659988d907f224c44e948d98ac623622dac5b50b762f623d6cb2b0f5a27e218bc7ad16560c5a470cb2b0f5a238238fca990e3d179e3d68b2b0bcd1b9654c86e489c32a6427041a98f5a06a230bc7ad1656185a2e2c7ad16561712467c7ad123d17be3d68b2b0bdd193e3d68b2b119d14c63d68b2b0c9d0d963d6836485871eb4161451f9656147a27ccb2b0f5a13e2005cb2b001638e4727446b8a6211aa262c53109892e0654c8f5096ff2cac71a4b7d965638ca5bdca991ea5277647e89dc80a70ec402980f90ad92de652e866b12e916c62d88c310b5120a642d8828807300e40184b7582ca1a725b9cb9b14c92dae01c80de96d305bc2e184fe96cf29743aa417582ea1a725b2cbcb092e1f225b0c5151ca12d7e33187f916252d767398e3d0c25256e5e5854b161a256c5e34b578cde15e42db4b5594b22d3e4988a28852f0a5c5ec4b4d8902248a5a5c66f16721f6230dc61b06b12d1e5e38041168d2d266218690968f2f1c0b2842f8aaa0732204c409136610ba5a2cbc514b2249a5a1c8a510121e1225dc06f00be097a19dc4bb06752d062bc8afa90c32f2c2aa86908c873c6c4ec45318a6240fc5ce90408a6314c45e4429f9cc2190a148c86105222f2214dc29f05360a2259dcb9d14c92cd6118865a965b05943a14b2b9c5208cc71548799792394c72f8878964f104c2ee8486964b182420584ca964708c432d4487890e169a590c5071836140a02dc05b05112c762ee85469637261c7f64b19925a24cc1364b1789a61272502c17702b21dcc5708541140912762ee849c962b17941d44a95894a26624b4c4a512d106ae1a982b8834706ac0d14a6f8e360b22527cbcb051200f42bb440786a6293a03fc0a5080e01fa527c5c10a0d17ae2698417068e17aa254c2650afa0ed42544a3186a60ec24b4c03d076508560fe821512d128162e0835309a6141a4fdc401080a10ca146ce67051a39a211dc307034e0b9c063860b05b9086626985c3047507fe0ff821912d1237618380c711b9095e252825692f305ac34548ed84da2674356415b82ce056a46dca2d15e90d2e1a587ad9aa6032c6aa42119c8e396c56d41fb83f608444b4472b8bba101446d4725814e1caa31ac3711e5116b62e084d3099630c42d8423b8a8608ea2d0c0a50891151e26986090826213a243cc550b591206408881304d911f6269865a88232f3c2d08c9b0d410eee0d987a08757024404786a0866324dc2b442f38c1a293a154cac3191e2b12019c2e304620bca016c033005a0eb212bcbcf06a623b2125c469140a0aa211ccbc302661c92115cf3105163cca110c3591ce23a120c6cf31147a3cca055c22b152a26944e380ab04422f0a055cb3915062bd43ca822b066226943cc8bc70f3e06340c88bc305ce02aa110c0d5018e0eaa0f9c0cb094e11f419741ef8b4a167c16940ab81560c2c206418d96722bd43ca822b06622f240f289a5138e0a543cc8a83178e1e7c2cc854b17860b9c489850f11862e4447b8a6f0eca2f1412b8509081a151c110824b061602ac0f788e90d6a0a3c33387d703e606343fc8bdb0a72074c31a8a3112f20594209860d094e08e425c43ab95262f12198c22b134a271c59c8af50f322a0c5e3879f0b322a5458a8bc5116e2a4c1d5822b162a2f1452c8a9516722bd43ca833117850eae4e38bc514b228c4253866f0a960b8c20884f50616121c24484810f5a177422489030eaa0eec1d589fb17952c5658a80c717852c563cf830716722bd43cc8a8308222f1a549c8b713bd04265e18bc717961294020835312520422208c2e30821212e0b284fe80d710a403584308fe31fc43eb435990960d62164c84b05910d9e42583668db3212c36c40079096001a489cb9114c915ce5e78b710ae5) (q (ReplayFast.packedGroup 6 0x20c05041419b22363c5b2814092f725ec7fb496d97921b144b64bd18b8616a25b5c38916d52bae0cc8aea832f066c0cb82648c9f193c1644b6b83362daa3a6c74d1fe92f364988af4972f228c4048886970b2e545c245e79ce2186a108cb9704210fc61f8856c86b3179c1ac4633847a0c1c3194bc18b8627f42d44bbf94a220ba5bcc90116f12ef631489ee8b5f17042d74bbb85c608c416c45cd8ec217325dcc51f0c212ede183823d0fbd1c6e30b85150e352d9e33487d4919324c4464473b926e1cea532cb9b11fe2a2453248c992022d9a1cacbc917361b144578765119103961ca80e48d17074c5f6868a90cf219c5be4b819e7a2e025dacbc300820b9c34a44b58c1a12d21dbc1a5076d2ece5e382e703422d1a5d8c6f314592dce3c98b72972f2e5c738475594b21d523afc8af0ebd2ebe15f80aa974f0e7c31e458f927224dc2c746678cce1f6a5d1c507182e140201cc0dd0071154e5198a4b145d0be62a985bb05f1126618682dc85f3126417c82b69743034c0a2828e973f104c2434b978c96394a2f6c66d0a41140e28182c88a333fd47fb84ed0a32145c2f64b65800a1cc25aec995081a03441a0405980b22f123b5c9bb05a50af60cb82bc810f104c593876b0486021a5a2c23d0c1a121a092c0a7062a0492488c17b02b205dc4884adb95b62f22177c9311345080e10182ee86df0dbc7f644b5896a0df405f4b2d8a22141a281c6130e3512c640584b089fb140c62a84fc8bb727f42ed461d9e623ccc4cd861c9647047c578c8fd11e92b862e985aa93b315f431149359702276449a4ad18bd614547384a6995c22f123afc75f14d110be5e38041085d2a8e2a58b20944f3a241b3425f97960104338406180c2097a50bce1d16f9268e57c8ca315e92636183840c8b4310642d049598d561d72489cf3b17011ad6020898c8d4b1ad435243f187e209f2466c5f10a3d073611a823704c9070e5e38bc305e22ccc5e5804102de15540e68799038624c23aec80d118d1b5606386d48ca705e4329474d81823fda34dc75d15a21d3442d869a905b147c72347e594222be2309c51f0c251f6625b8a671789092e7c08f8310ca092a3ebc5dd09411c7e38e818d0e3d1d267888f248497282c125472f9e762e047b046938cc61f5a0f6c84103d907565e382e30332075214dc29b0c7700141cb45eb9c8e17aa2f7cbc705c623322f5ce511346396c5ae45b79eea24722cbce8506b1161628f8e471cb514b61b084488a57029c04b45298a962bf2143cbc90bba0a1a267ca8d150e133a055c9310155149e1b0833c8a37038c16e44a193fa213a1e6c5c302de15544fe84fe84c317bc16441ed83da285a0f9c55516d1070e57a8af90aae29d42a58b6882332e5c41640c18a2e14641444053930615ba016c02d079a15945e185270a3614ac29685291796014c5e481f3178a0efc08c85290a562f0c5e581f3178a1e8c01683bf00a62f2428d8931079a149c599856904c20e9c59983cd005a24c42b487890a5214ac5e18bcb03e62f143d183bf00a62f2428d863d0a4e030459089450b8603e427f8ab702e20f1c0e180c71789070e56e870704ca0274000858b094e2bc40e18a2684c3039c4e480cb0f1203044a285c315ba098427f4119978e1f2402084a1095a0462177c2ef0d1912c63b1874882332f1c5b481cf0e6a046423283b50ba612c225dc09d0e0d07ce0298bc912620f345e185270a3614ac59986ef12422d945e38569168608c42e182e501aa2e7a029cbc30a3614ac31e8bcb005a24c41e685270a522ccc11485dd00a608a458e40538bf62f140538315077e2ebc2b48bc70f921f9417881f3145e161402943bf80aa0314397411994ea046215ec241165909de5b88aa0805b08c428d8bc317960f340168bc911461e4c418852b0a4e14b413b83cd005a2f244518b330f261d943ee85270a52030432d8a87087e23a448981c511ee220a13bcbc716ca1f940208b6915e20af4498866d065e27743ec81c284c305c41328aa30002260a0e1caa3130500c601b803082332db44af40c190422c8a05fc413092e0354246402d847a14ac5e183cd005a2d94490823b178901660538124805b00b45e34053978a0e9c5288129078e12ec029402d805a17745e583cd1786149c28d852b0a522ccc11489310ad22c845d78b1d0b8600dc2fd8ab709fe0ea41728bc504a607cc5d3402d8bba2f0c28d852b0c7a2f2c1e685270a5a2ccc0168b650f921f945b4804105e224c449081f30b7e15a41b68bc5039e24a40538aa500c20a2431d8053817e112a016c2290bba2f0c28d852b0c7a0f34293852916662f1c016830b114622a45e280a704ea09fc498856916422ebc07c8053018a0f1c08c402d978e08a42ee8bc30a3614ac31e8bcb079a1e4c293852d0a522ccc06080cb0dde2f14498856916422ebc07c80370d2619cc01680590f6209da060c5290a5a2f0c5d583cd0f262ccc5e280c10cde2d144988a590b2e070c2db411986da04a2060cbc70a5208a429381190a5214ac28d852717862f1c1e682e50c7a2f2c1e08b33045214b4060865a8233196c5e1851b0a5618f41e082290bba2f2c29385290bd62f0c28d852b0c7a0f045e583dd07c6158c172852905ea08a42ee85270a5a2ccc130808917420e7c38482fb023216e42368959077e105c4c940c18452) (ReplayFast.packedGroup 6 0x19d443345a389ba137c2d189d8919b38045e38ded0cea2332463c2e50b8e08c453147838462171c05844b394ea261209bc825118d04a65e28137096604a2344c7830d112b4e59f8ad28def08442cb42b982e20d1c15c445194a21142158cf8b05611ab647f86ac87f7205437b43f3894e0cba140c353156d09fe5e2898904ca015408a427d84fe0a0413e83f307f60a22605c2f114c530263398974980f1bd437986d787d209b421e86d6980b022c4854c03887a29b2600c543109502765e2813101390b1605182c497ff01ac2c54bfd96de26f449e4bfb86162fba455c89b115618a25fcc76110792fde1a689fa950b0bdc4468a85178d2bde6528af697eb0d1421c852697e72f0c252821e930b2ccc57e453f85ce14fa405ca8d16662a0a32fc80b0cbd10ae5e7898508552fc672288791cc2214a411c2e710452fbe3b3876504e1264e59f899297572944498890112e92d861a9843286b32f1c5e18bcb0082087c3d94211869618847048a171c8e13e410883588407080c5e344bb978a04c425d497b92f63fd2345c68b178d13f604184fc96a32f146bd88bd119d1636264858c96872d0c0cc8bc6842f085c33a8bc68e3302a438c812292f31ee4494805a91c710044b8420b84162f1a01acbc705e200d23a9cbc708021d4c4bc450996a22d4c284461185ca088c47145c59786023c1788a848a3f0cbc517892d13050fc66b48bc3178a35ec45e83f086b30d2c3108e09142e17c428f86111c7a17141ac8b610c3526de48a8baa8acf159c1bf8bca8223020c088498b906615fc5988b009293266c03144fd82de2522056c9b7136616aa04ac0ad012a13f2426c84d09fd210e23a84328e971d2c42145678c16159a344ca910d11159e2698567036614dc4c54bed8dde2d0a5f5cbc305e22b724b3c9b312cd17d627086f88a7714ec1f0863c85eb17d417a4849911a1d3c343430f85fa0c3a2b4c84905b90cee5168568844b177c19d40638ada018c144415b844a056a2c6c2650b1a056a307c1b30c1e14da5f4ca591632039a566c815159921c637988708e5b2c6419341b787721cb20d7c1b7035d17965e2805d062a28da023c5e5008d08de11b863893cb1b141e988f9173627ba031c08900c5268649889e48bb317645ec45ab845217742d545459c8a26842cb42f58a8a0bd25f3c6010cea285a19bc8a5066d2bb62ee8aec9323182c063899095672f140988ab2933709fc4cd4a37978a12f402c41af835e09924cdc16d04b526460d9830d0e111b7e5e28131146d0e5e78d86e30dbe3cc4799899b1e5226441b8839717cb39c41b34ae1951a2bd22dcc5b915c125b65e48b9b12d92f8e15d84b104d922164428af4936326c44da8b9985760bba3bbc7771791218e00d8019003a218a562c3f10c2e192c5374855978e150c5e382e310a91ad635a8bc68fcb1f9457a4463950e118a508cbc705e2258a2f6c9310bda2692487cbc90eca21040f4c63f03d21b2a231cbc917221d9423188e9108207a60e281e890ab05bc0e947f780ee28422c7c58f13451fbe1c387a28f8f2f1c2a1816f121d1a0e0aa83908687214c1a18855142d01b6185806d0fbd18ee2e182310b510d0e73a863b068519f61e987f70c5116f65298b9911621a0a105c2f10b7907a6562820b03d20a3a1b1c7c70cf90d0e73a885311e21fba095c3630685027604e812a97c317741da85b297bf0d0424c4bdd87d2257a1cdc39b09160d04539448f891e12ba5ebc2f70471194e209865297ab240452e88f4977719bc2bc4b679206240454e4653896e194a24cc0c709311f4620287d096832f144548a59168112e606484b895a322a45b34243902e3ca2050c24301411a6626f857b076a1a620e1c1a705e500b601681c2907b1ebc41e496796da2b42236c5c7080a11b2329c5dd12cd00ce0d38033181a2eea120cbc90bba09043294b9d8f5e09b433688a306012e4e37a86f313061e1c46f894c90872024414884296ff2db44af4b7d8eca082a4c9c76513252a6654c891096f71d6c55f47ef842e285a2d0c5dd0b41060e0c1828e8fdb1fb43f78bda963b19cc3ed476b8d5e1af4351472994fe1ca224cc2e70332126220fc2c30be1107679f8a9481c7107420f80e30ed52b7e45b87fc95bb010424b869684bb171c047825c81fb03f41af844a95a329dc4af499397362404569498d80a201e2308ce3d1c8a1844568464f9ef63e321fbc0a70e0d0fc671e85c514de2d84327427d84fa0fdc1f842979cce39a41508296916726345e448239376103236ccb9311650b16009801505890bce11882f28507054c4118282801f0044007899285971b641654007800e0b2a36dc6d90db511ae00386da86c711ac1b146e596f61b92560cb7b1ecd2a565bd8f64866b0cd45bf42df85be2dfa1b3ce8b06cd29ee70f8b7c8bc32e742f08bc88faf08a43eb44a9845e12a213cc2791791230651688c08e8320643a04a798f3a2f5208cc8b10231277653c89dc8e5326ac3944a3f952a2f2a11dc23d047525661148b1c8e371bbc56045f782a228fa2f5c9b512b10af626d82bc85f317dc17c44b194f612c2062c80b15bd00c606280308187030c56e4211842217aa01cc1a50071144e01d8133040a013c03c42c98e360b22288c5110a260f1a5eac66d114620c2093cbc50266049a4b6c76312d92f4e041825896cb))) (q (ReplayFast.packedGroup 6 0x12e624b84b8853718ac401829a8d7f2f3c252897088c72ccc231452d897a14b21b1cbc50dd21afc1b1451b802a004c306851a8b9700541a383cc88eb29d42e5447188ea11c42324c4b870e182429b49059786023c25282e5120931265658c7311c921ae4358285179128067c08a011f05169e4d185a715e9311e1a78288988b170c2d54b0592622c12097c13300a204ba2d3ca8d0b4d30fe4578c3e807700ec0894c41951a2f4261fc66f0f6118e611686388877066421d4abb82622aea61dc795127222fa61cc1a709e90d061a0860b0d511d56498875483fb24c40fe401d803a2fda61bce010cea113261ac0870f4519e6171867897b30e9c52c8ba48d03271c340408d880202341444adb89021f0a032cbc9013e019413a4ad58f262ccc58048ed91fe23b218bcd7b178a2f0c45e83168dc3240459f8ad487f729dc1fd45a98b522a342698b3c8dbb1b7437086431e51249e4938bc48be72e2c2f94a6794b223f458c89748a5b09941da852c88932cfc5334361897a029c1b084488be30d2c2f8452996661e4c29449d395b6165a0fec755167207f44e9444d9c12285a05ec0bd089914ae2958bc896cf28b42908b40867b0e1419e43bd8c120ef2450c8a108ed1eee45187ba871b2f2c1c68a3e8cbb1a5406d865c935b104c5b34309971e26b45b142fb85f60c245ec4c31844630be17282d692f31a5410f897897b721fc5124aaf967224c457c42ef96720bba45cce5f1ce9113e45088b917b501c63ac8aae80cb0194038844e9133226444342179006085a215cbcf080a171c2154c2d979603342be83cf0f930d143e44c2b947228cc2394c29894a2f3c25389b314551c965e485dd0e492e56598893115fd127e586849e8ee30d843b84b2f981a152c5978bca9693061c4bf4b2f96922cba3ffc9e116e5082610487ff178d0756011801f178e05a439e81d4965f152c60683a889e32f3c04785c709e1297e498879e8f6f1d3c3db461b8c2e145430d44b18f3612c2456cb95115a2cbc52f4b5b96622f32569c93116b510be5e3816f085d1dae3b5875b15a6141a5a0c79316662bd2518c66f16810e2e5e58353076228c41c54c278a96150457e4c1f9786307c12b8bca98472f2c25280410e7130862e084050bba16ca60fcc1f1785012e034804a983f03540638bc502e9079e51d83a882eb24c4609416182c205d20c1c1e70305307605480a7178a22a437783628f6b17043da435b8af20d6c0c5828e94df0c340d980c705230bac16e428d94de0a441464c1b8192032c512425784ae2f3a602c8a90616228c1968bc896f727f413283b50a4f0d1c293448b89162f1a019c60b00652b8e36581c50c7d263e5e286ef14b215e2291c4cd0a461ac2146c64b131e2f24001828d05110f2633187e707911dae5718b7a8d5f20a41e9876b051d1a8e35786a2908f0c2c186884693ef1af44fb89ee97f31dfc4334be79736240455f4b93911a27245b949f98f122bda436ca89126e2bfa10bc86d13f2085a1b5c23106d52e163bf8b3315f9197610f865d0f2d14462888134856f0bac15b46b5978e066435a4b7f96722b2a226c45908992dd6183805885ab0c2c45182d4917709145ba4783811e1e0a307c4930d65013e02781148c0b0e1c30744c1898218122e9c55f0ba50e6e18684050c1612dc1cd88ba840308040b581d696071fac19243eb96060faa268c93109a12de659983228c4726ec3114b658a96150457b4b5b950e2cf65988af4963f0c2c18687b091c3088c4cd46d58c22309436a47ad8e62052a394c92f0e5112ce5128a2f0196129c35940f58efe12ca076c0ed01ea10a23abc4d30c162cd2359cbc3078e301414445d997960e343ab45d38ba61762353cbc702d6080434546818d4e1acc34041e191c21eb45e341c983c20724358469f8d3e0d5c1d44b1597960dfc58a48078ce619bc4038122866b0cd470982df05d237bc6f68c271c2906f60bf81bc948b2f3c5e18bcb094a2912572c54b163d2a760a38bf8873b26a45c9439b873a0e6a298ca9d1785084629882108def14c437b4add93662dfa071cc5101c51b664de86d8817f183405f482782862de2344c8270d1114ee1bf853a866f0cdc5e24a5b95ba2f0a521cb3d170921f64d68ae48d931b245e440a1881e028209bc9c7026d1c66185871882b7135c0ad4227844e2d92360c9af0d811cd65f38866811b0234215462b803a006410b448b80821cd21fbcbcf069a1164521400994b62cbc004438b8a962bda0e9c3f7178902ee39e868a8097141402581d2810f2f2c1c183890912021c5e58a8710fa1224245838b0f9e2f0a03ec0bb005601f22d3c16f0aaa18aa0e5c1cb178d13c62788bce8a4708cc2f08b5b0b4d0d761a7858a867f0cfc1ae40b58a460a3a025c04b016925c65e783530b9d13c61a2842889df13c40b584ef12e201ac49242d1979e124c0428428845f0c1c11782d096f32cc45bc4c19979e171c2058428982f2cc453a8a82982b2a1c4ec4c138dde304652c80e6981f2cc44e48bcc95ef2bdc57c4c0d961a2f1c0208bca968b2f1c2a486b4953b033c483826480c301ac0308430814302140504a31979615045184a6388262d124eccb3112622a0a224c01700220ed42ee84488ca7088c0d681670e85025e5e280e1096e104c5e48307153a194c053802f01ae025c1444985942e) (q (ReplayFast.packedGroup 6 0x22e47258561044e24c43c485870586188439a8c371bda2ce455782ef101606642d3854b16d22f3c60f88d5069e05d439e8aa717890506724837308d61b6c5f881410685037e01b81b10712037a0a0c34b0c421cd44c28c371bda035424b804105ce296c0cc8d690696188434488b90f8a394472f8e751cce21d41508a47049e09240a081a91af2126433085fd0c0e0a5c232854f03ad0d0e45c8e7d0b26089c7288e5f1cea163c16186210e6a0d0c6f68bc502ea2f3c60f83548b2724c473e87891172164c4988789081e0d2c3108735186e37b455782ef101606642a58b690ada1d8a2c9ce511cbe39d4478858f0586188439a8c371bda2abc177880b0332152c3b18b688b1f291c47889311cfa0b946bd8d7902ea1bbc52c8b55018e2f3c4eb84a7011e171c4208582844f09ec1134589858618822c3c9311af605d43778a5913ae1afa2b0c2230c1a0d2c3ba440f8696223431086c7130909ee0d982e50c16307c3d0425197da2f146bd894b04760b0c72588cd0ac1089e61b894b0b0e18820bcce4b0ac1015671e843b08d639f4128843b08d639f43c486db1c7a01543c48e3d111a103c4aa8b39172e392c14f8e47062e1d7c32c86e70c59015613d865717da35ec2c7822708d639f40bc805513aa24c418380a717b2303c51241798b26166c2c482cd060e088c053817915d9089e11385ab0cae24c4183878900aa029c5ec8257181e039a2d5c5c313fa16aa2c7c2c3018e22f45758ded0e6a392c14f8e471ad2078213dcbed128a392c2c7425197da2f120bcc1790e86094413d4657818e088c172860d0c6624d40d883d7044e2f022c7c3170ac3391c14f440f818e0b9471e840f16e226cc550440f8d7e2f3c2cf8417081e245c3d0443b85ca38f43bc856104461a2c4a6858f018e1dfc4aa843b1bda0d2c39a458f929a088c1728bc51af20b0c310873517f230dc6f688af16720c140cc82db01a203341b1858f0cad255661b8b3905d218846f682c31af622bc5a587a912622be24a6c2230daa35e4161862115de30da4a5c991047630dc6f682e88eeb188439a8c370eea37b2345c64b17da35ec1618621130a0b7c00583730c8a39247298e3d114620246b4868b0f85251661b834b0c4122e65e48e530a2a22e249ac1ad0f41214e5e48e510c9622e2089c1310116044a420c34d08510d0e4c88e01186e38245e383430476394472f483d911a202402c87ba90070d3c31e478d9ca62f2400585150c891de60058e4b06e508062aa82008ee3392c72f88528ec7267c46a46c790122dcc6b4868b8dde1a265e28d7b117a06a232bc7510799100e20187708b1b20444098b668ac339445e4800b0c8a0dcc3258e3d1c91147e413857f1662148457a4517950e29021d6ca2d160103ce5e5834f01e60eb2284c28b10c1116659f88e488a724bc4a6444b8a86068c29b44358de6260c516894c885708a44cd42c7967e2b2c191828e846b023c2e3823485732f2c5e7835308162ffa11ac23512950a6626d894484b72f2c1a98a3e83db005400681cd09f900ee60582f102d20a241e3803a83d72c1c32b405980b21bbc5e241cb80b21bbc5e241c5950e17442e0895f13722f3a0d7c1650d1502de05b825a821f043c5e7405980b22a1c52f419f833e076c363415f8d4e0f1a02cc0591785043e22c897c80b32f2c02c81c5077e2f3c25284050186023c27881cd035e0994087842b02be10020e2c4d308961d944518059179e1bcc37a83e91042072c3c981ed15c62cfc4518821038a07ac4208a05051d07b602c8bcf0c1611b202cc44b1042072c02c8bc303da2f2c22580c313660efc4b386f30dea2f742bd85d10a821cfc16382990ec61a2415c826483db1bcc37a83e911461d9457188a30f262ccc3b281ec858f260c603800106ae2514132426b967e2e7202cc059151e2a444c14059936601642258821039617445b1405989a6112c30582290bba16cc20b84190dde2b745e1858d0396284c5e58b3f08961d94451860b04522f0c37a86f30dde20840e580cb00b22f0c30582290bba16cc20c8413082e10d43bc8541178608a44cd895f0eca09ac1a785070a2e1422135c76511460e9c5e18821078e0a2401e88d7094e0db428f892d05322a743c68265058e1584135811480b3200c339805904d60b1c229883c90071f3c3ea458d926a1632225cbc90bba112c5e182290186255420b880292e303e431e49558c16170c26985b288972a1c52f41cb83962f0a1afc35f01d2112a419c7dd0fb619cc602479b97922f1405383070a561bc2268c419076a0f3c4cc41cb83961bcc37a8b670dde2f145c88bc90396260c00080c31005072e3cd8c0f0dde072c5e38ca716b21e6c14c8b8d170e182c269895512e2104c1da89350ec22cfc23d893109a2154c419497197222f242f0884e92ab134c3058b91179211b45e74935978a0efc5e5484f8452213a0e5cb910dde2f245e2823b0f36303a0b5c65d02d6072a471cbc9060e255413a456d80420064172856d0112088c328469d978a031c1838ab282e719b458f8bc3018e30ba093cbc5018e049a0afc15f02e6137c34e4899979e101447148899012222444c48e9969225d22b8cbc91012229406944c7926a244a21fc60b0ae1071659f8bc9087e23a45c88765108207140f584c71591200e30589b68e3b244c5c086430e39) (ReplayFast.packedGroup 6 0x134672984d117911c164408af48db30e9c52c88588daf12443258be48d6f2f1c3df893e8bff2a2424045a792622cc456985570939005e202801709b2169a248c82d0d6d08962ff822488e32f3c2488470892b244c340406f80de12522cac3870b291a265b786d88cf30d4c2e0806a8c8b2f3c25280850119072e78781ca8c8719ac0db46019356114a238cbcf06a617040ea806b08e1134641684d08bef20b45dc45df936609da0e5c657039517665948b0715f116c659889c4886301045e1403597960d4c2ec8034885325ac4b78a2887ef136c42541d5979e0d4c2e08430811b2f3c1a985c1085100fe5e7803f07ee07542e3808c8b2b24ec5988af489d32f1404d813109d1141e4fe85068a672a343cc853315e905a653b81688aeb26cc5b145039792394c28a85028ae718245c445618b8625222a2c5150a89134672d84c98a2a08821d9c353076512ae047870488ff2f1c2a186a688f72cc45d54461874e296452889650b290fe64908bc486731bbc24984a716a90ae649d83a708fe2892148cf0f0c8907d62e085b0839b19cc3ba4147829e051c3c38560838b17e4148415b978e2f3c2a186a70f69025e5e4823d178a025c18384b700c9054e47e81f502b6054c19c892f1662247c23d88fd1796134c1c38541057226cc2fb8a8f1662182c00081b318962f0c2af8565095619c431e803707ea0fe40e68ab7038a11842da447b92b22f22230c2fd13290ae65e58bcf0b82124415c433997962f140ad860b070e1e8c5e141f79e220ce20a9c15b02a6052421e84d50f962f2c5e784911832023c5e1415b8c1607d40ad81b303ee0c1411e89951785056e0fb814902a2054c36b8357087a07d43058059065e129c2ee84d317961504427815b09a22f0a0fbcbc9151e23f42338b3083eb15cc26488fd151e2cfc2338bc909a62f0c11d8bc7018e07dc0fa823d0c162f2c39285dd102e09443b38bcf157a154c4278b8d170e2cfc547860b000205440a98419122a11843bd847b131515ce0a4815102a61b5a26bc54316d1119e5c8846689932cfc0a88bc50cde16aa16bc2db184a0b5a188c5df0621060e5e2866f0306249a115c22b1795112e1a58c371bdd0e7e24b8778849b380430041cb883a1a243218f24824f1bbc5244063978a029c01740098c16002201ac26509923002004c23d001100b65e28057065900264f180630e7a205460f8035024e004c00b84d70372194c5c1876716661e4c41988170bba072c004888d0e3620f42ba8bc5049a238a004c815179e26cc3c98c1f178e215454382e30cf2112c3fd87f512c215d45e28009005a2e1c41f835707b215ca01ac03500c61cf41cf8bc2806b06ec01a8bc2873f004400689b70e362f12031cbc300c6095c5e5412789a617745d6406397862f2c1bf854100c62f2c2a0837f12b21cf44d98bc30ada1bbc2e188e1073e18f41a78a4f094e0cba031cbc5097a049c2e1806290072f2c1ee880280c72f2c2b682e504462384031839f100519e60d38678878323ec1e0800e904f0c2c198481d8bba298a40bc23d087d1fbe30584d30a6d1eb651d84970da104465e182e502211cf6114847c809f2f14099804e86970d2c50b8a7b153617c2238c4710e791e861ab86908f3f17845634773851e1dcc4734779807a1e5a159c7e90ef20aca3c8c5150dc91e3650b88d105851de65588ab50fb902be5a280af12c505a65b689b312bd041e4c1832f094e2f2c5e18549142201043468169020e022432a477580ba1f5233ec9f50fda19f23b8c79115a11d0e4248bc686570174195473594a226fc4f746e794a226fc51246e59ca2184a36ecbc9114618fa09fcb3f1202260209ecbc5027e04f43d646db8a0a30f428046c7880e213449246b79792394c28a8e5b17c9181e2e180ac85432f1437782a085870b0c50b8a7b1536107a300c5891c1229ec61b8def083d089e300860706e6214c113468b8c02181c1b98879044d13462688bca835316240d446899e822a52340cf41158119867a086e48cb3205c36e4657902e3caa1b8c3710db919161b88f2a86cf39cc1b345979ce6165a310ce5f1ced0cd619a8e488c370cd4725400b866a002a16fc2df1c91181e16f8e4a8c030b7c00541e183c2391a1a5c34b0c0117f61a5862085870b0c300408d811a2f3a108c2110c35172e4048b928b57054c53345a7802a2fd22c9c5dd1359163e40f881d1739161e21c8b7a8ac3054c54e455b8ef6226c445888688a72a24229451b848e146a2a7c9b304ed12e61be84b88a771ba4340452786f6149a260c4971851127e53e849e86230c44260446b89b622ea21dcb751789103e4d786b6871300442e54343828e209a18bc53b1795060e2bc8182854328c45e2429780aa3c1a128c6090fdd049625b8124849f0b9c61c4227944e001a0bcc4bd0f35015602a8179178e01043e34179844e11ac73e81790f262b4a0bcc055044e11ac36d824f1cfa24c41188def05d20b7c5e38b390f262be41a585a704a2156c4338bcf02f217bc39f8bb307ae05d418b425198821e7a127cbc705ce39f4166842e84931e4c177422780aa37bc17482df0ef20d2c433405580aa0b7c1a5862082832f2472985150c8901560058141044e38f421d846b0db639f41248e3d087611ac73e80550db609ec12842499ca2103c3b8422797921e3423586db1cfa))))) (q (q (q (ReplayFast.packedGroup 6 0x6dc47488f31741059e1c483cd032e1d8a06fc5c301920c3406f82310e1216a40d683d6826b142c09a414197960d4c2e08c230aaa050205dc351017505061fb88ee821f06a450b406582ce05043e2806482172f2c15e861d019d01960328bc9096200d4085816914ea2d02085c871145901965e484b102ce05045e7820500ca287c51682e717961d7402080d5074501961028141179e183401a816900ca2f2440486c5114a1ddc085814114aa07d4087410b915a29d45988a5d15fe2c24085420582822f3c0b38bc501920d545e541f589722f2a0e9c4e10dfd07162aa83b2835f2f2c5e7840b184615543228471070623bc0cb81ae82cf059c0b4c14112b205043048035179205a45e28a5d00ca043a0b4c14104a22f2a0a0c1410491059e3c98bc7161a1d0c3e087bd15fa268c53f8a8112722ec456d415b8dea267421a41419796056c1bf803502ce0674020854902d207145e484b103a607d45e788710281074e01a815b02ce07145e484b102d208145e583bf06fe251c1a281d2840b2f3c4388a2d073a12620fac88d05ee2f2c2528a8501161eca0e9c60b17bd07160b3823b02d300d45e28a5502d2182c0b3819d05b905a65e4810f0c1601920b3cbc7111a1d3c58687890d0e29d424d8b330f7a2b5419d8bb110261f0a0adc03513262f2c0ad8bcf13422f1c5e48167077e09042184167893600d45e289310bf60d0c4ce415f93b60ad43c0415b806a135424d805282832c641ce872c821f2f143778336811b102c0fa403f97960d4c1c64035806a134c01f4035807e00d413d8bc2806b00fc01a808d179e2f240b48756811b00fc40b8035021e2f245e18967080a2f2c252808c821f00d40878bc71341043e01f8bc3021e16bc122824702b50236047808c821f182c01f4035806a01640874035807e059c4988bc3006a057c52c810f060a307c0d98bcb0a8213040a0803f102e00d20a0cbcf1826021c2098605047a12bc0ef855f0aca07140a041678c1600fa0afc03f041224c401a8205179e2f140af8305014e307c5e18129036608f41cc8a6f05c22f2c61a8541077e039c1d381d301f609fc2af85b50a222f840b3850484ff00fc1df8541006a043c0d985370bbe0e1412084a88413182c01f4205807e205c01a415f8aca0c420adc409179500d601a810f107a2f2201ac03f03662f0c23f815b179e2f1c17388630802043c5e48b911796308c01a8bb3094a0d4c10483ce82b72f242ef810e82830c3c2b4410f8eae00fa076c00b028102165e38bc5057a02840764035979e129402083fb06a6170439c8427070a021401a40ed978a0c5407640f7978e0674431815a81db2f3c2028bc5178e06742a1847f0b82043c0af827f069222644318205009e03dc0764431814212941e787c904c910261e78c2286570cac5e240bb89ce138c05d437d96662df2103cbc3178e2f2c020855508120df424b80da8407008400f80191786032430742018b3a2804331403f8a12117401f820117862f14063845d014e00fc3c48b310a1208f42ee8a631262155c5e68c0f0b4e2f3c07383a70cee194c1da84ce84031e2411e85dd14c605d42d38bce807f2f0c284845d0bba298c01f81750c862f2a01fc45d047a10c422e8bc5014e2f1c0cc803f183e142411e8737060a07142ee8a63057a2cc45e58c1f02522f143018931178e06642aa820100821ad4101820708ca16d435b8bc70aaa1a6c2cd834f16591ade37886cd074e2a3444280e688632f3c3c985a6807f2f1c22e8bc30f8a2f2c5e3803f08622f3a31bca750c6d12163c984848d3727544908bc7082e10645e1819702be09fa331c7ed0fe5172e1c1861c88bb11745e489311662172c5414643978e06641738184807f2f1c5e181990aaa12942028431007d11765e5873f178510c64988b3102ea2f140cc8a7513622e54442832f1786129c1728431018e1a5c129895a813f027c22e89728c3b01042aa83470ce114264988a87168106065e38bcb094a0602263c9310aa512663c98b9689073c4479284c684030b9c020820082d72f1c5e18bcb092e0104043816a88132f1c5e18497008215545a380cf12f10f664d980ef14550d6614a8a2c82af008c010822a82ab05540ab861c82ef05dc0bd861c8037006400d822a81df2dc42ba8b8707b103b621380ed01de1ee212fcf07039508260428408833736444674185979e101425280410aaa075443187528303010435383530a11019611880648063066c0184065830a2f0c0328499178901965e18bcb00820604339820902ea19ac59884d51342125c20985550c862f242ee80870ede097c3318b99033a0b9c18283590f66120c0324663852a06643a846438bd62f8a104c181159a05d43948b270c8506165e3888d0e9e2c3435b4181841206040c2869b0cc62f145e585c5179d1a6e5e38b0d0f0d198e331820984122f1c3a7888d0d351e8e03f800f12351a6e5e38b0d0d6d08261048bc3183e1cda346cbcb008212941a98c2318862182104cbcf17961a6c5e48a7517862f2c02086ef0ae22fb45a182e716622a642aa828f04121a3234dc5c517890826104869a8973102c25c4643979220244b686428f1b1bcc3734787911a1e243db45238d72148a3a5c15702f61d2a092c12517890b7618282e7183e08f416e47798e3a3d823bace090f1905165e48b9b0289) (ReplayFast.packedGroup 6 0x2f242a7875702162f2403285eb082a28b40a28a8916662a0a0a2c10b179201942f58415145a0c4c4ff8af7115e1d9459988bf0cd205063d387e0824f29544d489e480bb2e6c02e4125951222da07acb0d01e9042e12b8bca81ef2aa439140dfa00a0dda05dcbc717962ecc5e580410175033e4988b3c8177155405d40c18dda1c9a05dcbcb019603342be8a2b08720d1c0f340a3953e0afa050c6e90dcd026e24b88ef091902360d682451329022e51c88970d0901ae5b88a8710320c22032cbcb00622f1418680c700ca0b94206406580622f1418680c7009e019430589310bf2180c619882b178e06d40d681b1055e0ed406189171662305460b8b6515c216e42e183470fca141c4268253154a189c09a828880cb00c45e2830d018e108202ec90114a227da029c77f05dd00c6018805300ba01ac03280530dde017401a810b0add01ae2b381690069019602e805302ea014c01a803109a6017403286ef10fa1db41de406597da2f22029c08d178a01ac18a8031006a01744d48a5112622404598856f0b7e306c0b589c9179628ec2eb809b00622f1402e808d006a2f2c1df89a90ade27245288931183601ac18a8901166205ac03284d30ace022c23d867300a61d843a24053806a2f2c2b789c90bae2cc44808bc5062a014c0ad800106ae1da42ee80a704e213ac3b3855915860304590409b978e067402086a70aee2efc1458513188e2182046c03100d600d42b3847b0ce60492035c06b00ba00c45e4808b0e7e2f2a045c035173626a42b3808b082a2efc23d805314a224042df81870c022a2430f89f7139a273c13f828e80d72f140188251179500c602e803102ea01ac3e28bcb096a2f1c3c4805d006a00c436089310b62147a035c05d006a00c45e586ef17922fb45a18bc705ce172c10381688063307c01884bb178a12f45e28031026200d402e89a914a224c460d806b011a01ac5e28931006a01744d48a51183600c409880a101361c1c23c8089121502860358bc5126200d402e89a914a2306c0188131003e2f24404847b177e19cc08a80a117960c2c0a283f4811b16fc5e58a3b0082235a035cbc70f12303c0358bca80df17045b04031806a017401885e508f624c42d88673024a15bc3c686f516cd00c60378bc5011a00c460f830d065500c60378bc5011a2f2c03280310146059a046c03517922e6c02e89a914a224c448085b1177e27dc5e58555008228f404680a1979601042e58b6b092e1e5c2448bde811b16fc0298a3b0f421802045c939126e21c44ff40858b82253a037cbc70f12303c5e5806b80ba00d44988789178a0c9c43e860d01bd017604284d300d62f1c5e7868d01160174032808509b613640358bc7179e028419c840b019e01ba045c035179e02140358bc70d1a2a345e3808b16622e545df85330a96060202ec06500d602140468bc50176136426d898900ba02740358065178a023425e80bb978e2f3c10180a0811b02340358bc7179e019434680a1835600d2046c08500ca2f3c2e0806b178e102c04680a105a20502050c0bb178d02360358199178d02160358bc7179e0214346408b9276308a042c03500d62f1c49880850116049c3e28184811700d404286ef126229440358bc7179e01940c2808b00d62f1c5e7808d0912308a045c1ab13ae16b429a8c22810b01ac01a8bc7179e01940458085178a2f3c0508140810b02140d5408b80d600d40328bc901ee2f14045806b178e2f3c032819905ce146c0a040f7835603dc4e48ad881ef2f1c498890114a22cc44bf847b0852275c25382e701ed06ae480893114a22cc44bf847b035e06aa0c2c6ef00d62f1c5e482e7168606145e541af92621e3459889c5120229444bf879d057626744368453145e152c131820c8357303c57b821d0852098c10d8a4506662b92045c06b178e0be418c81ae80df2f3c045806f1215032600f8021040612ca035c06b006a01945e785c117960d4c2528c1509a6150402c8329129e022c21340778a8218c2035c0c900d601dc3058bcf080a16b203bcbed179101ae5e78405178a0c34064860b006a2f14035805d01922f3c2798bc5097a111c5d2406b979e1014064860b006a294403280c9179e17042658931179612941a9806b179e17040d5807709a62f3c2e084a50a820d4c0ea8645079e1b1c41783ff12d10ab617b812a81931e240648035055a1afc5e542ad9262294460789d682ab3dd40aa872e821f0b0c468810e81932f3c06482ad0ae62fb45e442ad979e102c24980650b821e245e58353057a19141bc837a81932f140648bcf07062c94156839a87071e245e7840b092601942e08bcb06a60af4322837906f72f2c598893116ca2b844a74379927612242ca88ef15ee1fdc50d43739fca1c521a2cfd906890d4678383708697261c3874345930e3fba1a1cf7b1f1d0cee7bc8700866f3de47c7400b80160dca188d02d0c310c3e816837885ef40b42624107820e2f1a0b9c77d02e505ae559816a85c323b413642dd93e219f215ec679179d09fe446874a84f7203c34442258ac60892120c4ab179d08261cf8bca840b05442d541f5832e13e20f0c81b0a7506de1bd8402835306842354197869607820b5c6df09d20e9c604410b97962f1c043855502160b9c0b5416997922e6c404896d114a1b041a18a5d166224042bf85210772)) (q (ReplayFast.packedGroup 6 0x180c70081690c3619d473e84491ad22d4414f8a2706a2006a0fccbc5115e1d7c3aa81fd14b219bc1de89d106b622dc0fc8a82856b26a452881c51672022c3bf8a650eca2e6c370890113fe0ecc3618bbc84a72ce43af85eb0eaa07e40bb424b8c2201c210ac2070efe16741c88b2b1129057e7b68f57179e20dc19b8215049501c63ab8931101639f43ab80310efe11246bd8589049a089c700832910a6289c1a88b390eca0ecc08c8e51117a24c45e7808b0c962cd430185f913b217647838d69078a088400d8b9b14a21b84480856f0c52094c290401b80621dfc59c87650766046422482071e362f3c0458f6d00e224c40188b390efe11d47ea8f951eae17d426180c7179e022c12f8873106e288406f891d1eea1cbc1fe801b0f02057c28c82b505fe29a433985e91fca0552117cbc90bba08f426e84df0afa182c5e2822f0dd60c1c295851d132e0bb21a0c03d07c6263216ac541007e308c1c2834084032f146bd88bd0c2d01c603882008227069c2a4804105ce129430580c71432044c122824703af0f3c32a41a99792182c01882e7034e0b545038b5c82cb06a40b2876703ae05ee3f587dc82f32f1406381791789027604e8bc482ab3d5c0e58155062a05ea0aacf57039621cc7ab8bcf106e0cdc0aa8390832f05a470088cf032d0f2e40c8942840b0c2c16d41ab978a296459c80cb14d61e540d540d397922f14069844914b2203459140d396722f245e288af01a619bc102836311390f166bd824d1c022d440cbc197118a16121dfc0c70c161f4404782310d310e4e5e28a5917750b565e48765051e20a416a8ab907262f221d8cbc90eb21f4c1d888af15710ef6457889487771dfc599828c84a7064439a40fb978a00b406383070dd60d841f382ed01f612a2100c2010cce0e4204ec09d04a624aa1dcc5eb0e8e14821c9c8af0a450b565e4885d0eca069c17386a905aa08cc1238245099a2b8c0698393015217845e288b50a5901c603882ba8767227c23b43b190b60b944a043a39eda117c2db42118e5e08441b3422f978a031c016822e873f09347008bc71bda19d420f8584842f031c0658c11178903ae075851082ef22dc5f441578dc60dc40ab8177042e12421c6c91509e90c4e78d82430625083645883ee82bb3d5c1068f7502b90a6e110829b071908764f0821d04d90e764988a5701cd002e19a800a8737186c00543298652186a1c6c5f709921b942cb40e381c607ba1c1c78f0afe2c8a1bdcf57041a3dd41a1815d055b2884156415d9eae05721bcca5314850d66570835913f90da62ff8704855b0da4156402d860e00b2189cf1b06263c1c43942f99e361d2417c43778a2e03121b9c4ed00910aa615481fb051d0d164988b3106962a0a072cfd508be3db4072834486972a34543823d09390ab6156834a86df2a1c055436783ee1de21a5cfd501bd0cb626c84170a4d0c661818a9706310cae5e280a706562c7419643459eea247406f41879eae08347ba83371442037c0aec34b02ba061a06fc34506e60c4406f812a86cb19b4461415992a20562106cf1b0419046652b811886973d5c5e7891d0d06061e78d818686772bf457c89390a410ce632f88da81bf0bdc06f8fe510bd0c8e53a862d0afe277408f428d8bd2318c191421182ae05dc146403586ca394c5e4810f09a2084473e80351c010cce45484810f090c3e18588a90fbd0be678382f881933c1c064421b8bee086a0bdc4c3144205ea156c36f0e2a0c4409582f70aba01220bdcb1b06960c3c02482ac82b3012417b40bb81aa02ea093c15902f6049a0ccc011002a176a0a4c14902a20662194c24d0b121dd206fcfff01bd0c3e7fe830e80933ff406f40478092011a193cf110cad0c4680283108633198419d431589c20cea189c6610df10c0e33086fe853f20b414f42f98e3a1a02064c71d1ec5006600c80c883ff07fc527406d914601b2045cb1101150b462e58bca85870b2c1a841c5966e16f2030c06103890afe34f86a0821f043c0b442bd91be0792016c02d17890aee1008641113e1f72062c0c518050ade7b6845f106d0ac6385833080e32b5c0384197832e396a157c78f0b9909fe3b28b3f0fc109c65e486bd10ba1b22072cf6d08be0392071c1a101c507ce60f83ba81bb21ac42b406982de170c03480dd03e50866211862881d7153427f850501d6143414442159eea006c39740dd988e05b432686da805b037401641ff979615041bf834f07ba0ec20fdc1ff03f60852025c4d3178e135c10c80eb0a8605bc2e18231034e0b8c025412387960f1409142638ff21a4a10ac8f9042a1852129c30b0399087608b86a484372f943c88366841b120c7b0420796721dfc6244203967e1d9422b4099967e02620f3c75b0fe107565e4850f03aa05240cc41d597921124287811e836b2ce453e8931035f2c3422d41ab96ae2f120cec82503ca066647e83e9167e119a0c3c91d0562219438f8720830b1d9459f866f115e115a0c0c3e903d105a62fe844a82cf29dc09241458c3621e2092cb71101e2e442ba410b916e292202ec9a900b900c65e580310e7d02365d9858680cb16ec15b4031926201940858031028a08f4577808d0c1a04920adc6e9060504965988a591506039c5458124811b00c40a2823d15de0c144ca81b1182a177411e8305011a0ed424341458216) (q (ReplayFast.packedGroup 6 0x46424284991112039c11f888f149614e441d85f280a717044a7825b13f9006e1d4869100fa213414540078eae006c003806f17922f2c03f84a50e560d2c01b805307021a345e3856b1709014e03f872b01a200441a5875514b219bc02989d9019e23f45e3878f07062a4c411830b032501be5e48bc500a703ac1a28bc680a3091c1624007979600c4028801b000e2f1c029806f013a0344066808c813b22bc1b1816e80df001c5e38bcb06aa006a029c04105ce031c08d840d0f3230fa028cbcb0036001c5e385c51789001e3ab80f5000d005e5e3855500820b9c5d985c106a6129420280170c8a26ec21c87b912520182003c00704ae2f2a003c03101422f1c3ab80071796006c04585c106a61dfc599876507662e6c4d481c512623124263890100ba2f9c4058b650ed602d2003c0a1178e1d5c018805300621d5c050801b1cfa2f2c7008ded178e35ec5e280c7117a1d94599877f000e12f404e8bc7097a1d94202877f0b820d4c252893100a2202c5b286c7011e01ba003c67505d2113430d841f053e289c1cd80071e0e0dc422f8f6d0efe17041a98fd51f2a3c6c49883450c6a202c5b28e511ad2213437b8ac510e60c4c17c84c3056e03940648aa9154e08aa050c0a1003600c407b85eb02de1a3207bcbcb02222f12075c0c7080a08f44488307093a136441140a1803617043ab80310efe2ccc5e5855500820b9c1a984a500a62f140638c2310c224ec5708ba3109a08e407c86b28037006c5e780a10eae24c452c82ef01ce1e543c786e9022e0c8a00dc01b01421d5c5e280df01ea2f1a06fcbc9060e031c173840d0f320bba050c01b17922f2c0508bc717660b9c2aa8389085e17bc4dd8083095102863ab8031179e006c73e80a101d6028400d8e7d006235ec0cd81e28143061c3ab8bcf01be29544d480c10efe24c459c80a10a422bd206fc01b179217745e28307047a029c29580c71cfa07e46f682e9006230dc3458e010c3621e433a81870eae2f3c2f88e530b0a1b5c32c877f1faa3d5c06f89f3078e2abc091854b1005037e5e288bd1af619247ca8e011e36097c4988b3903a63c1c6b484c310e6080416482110c9e288448080df02d6247411580f683f3061c3ab819b0efe24c459c80a103f1066e173801b17921d5c5e280c7060e10340d081a5076a24c44058c4481d719d4700893114b205a40738d6909a217c46f680eb0e221bec6bc819a830f0b945e78187040f24c410b41f995ea2be43d58c3b0a41061e0c38a590eae2ce44988bcf01ce1bb437481f9030e2f3c52c87571262039c37486ed00622ce45e5801b179208f410387990a422bd2103c2db061603ac21741f9978e148454141f5847a1f3c16988eb15c20eda0f1ce5317920e7c2644187806235ec5e288bd0036394c73e8d69032e274c1728e7d006235ec126801b0b121a2c700832910f2289c32c8d69179208f45e28725060e031c45e8f6d1faa394c7ab875717963e54206807b02f6097c18a84c3030e006c5e4823d178a1c940638307081a01ec0d283b512622ce42998c4482f32f242ee823d178a14ac05383070e4a031c25e817913e605ec1e384db00f601cc07e853d0db5061e7ea8e01178e37b433a82c91e0e061a0bdcbc51792177411e802d076a05e20acc419071d049e063830706c2208a00dc12700362f1c1738757179610bc3cc82ee824f2f3c09385eb006222bc00d8bc7179615545d982e70eae2ccc0b7832d0afa10bc2f7879913760ed41dc8159010608dc19c84a9015220e40f1416f889229641c1412780362f145e58111978e0b9c21780c3071226ea00dc03100362f3c5e2875700a503ae3bf80ea80a71dfc20a815880371d5c07a801a807304cc1a0401b80622f3c0298127166600e40e2801b01161dfc088412796661dfc4578127077629341e487030d5d0446018876507662e6c18389a9018e12f451b80a70656073409c87e70fc60b7442286af11f20f541ed89ee807339f401880391bda0ba461b82271c02186c728867500a61d5c5e785f10b0a188436b864b044219647ea8649117a3d5c1ca8d7b1e0e35a40e58ac503a63f940fa40eb8baa2aba03ccf95064e10740e984c30e1a0c4409582f700922c6c510864f06ce3c1a01ccbcb0aaa006c01c804102f617e430180c70eae00c43bf8b330eca10541ac85c302de0e24553850500f2044409980ea83eb3e542618f07179e19247ab83670c9e288458d8715062204ac103805d06e60bda0bdc053173600c43b280c70efe08c4210865b061628d45468b7911b1056659985eb0772236a03cc82313760c2c0bd88d480e33dd47ab8bcf1f2a0c541a184c314420ab458d891d0e2a3e047c188650622282c0ac812a80a72f2c3ab80311e0e01540298fd50efe24c459c85d9155e081c00d84bd1eda031c45e8bcf011619d43258f571cfa3e547008fe50eca112408c8051057635ec28c824d065235a45a8829f144e0dc42fa84c30e1a0c4409582f700922c6c51088370396088437b83c51bda39443d483070655014601e83e300a204cc03c84551605006e3ab80310efe24c459c81f900621d5c3bf8931179e006c2ec82b4803701c418380c7117a00c43ab877f167224c433a864b179e39f47008ae115ea006c11082531af631140618417104637b46b481f480372f2c3ab803104963c1c02a877f0bf2) (ReplayFast.packedGroup 6 0xb65e784a506a617042028bfe803f01345998bcb000e2a1c5e3877f184e10dc5c7801f17920e5440781250eca25dc5e28bcf0ba212941a9802d127608c4516825b052a1b0c4fe8a350b022ffc2cf83a100ea2652016c007178e2f2c543801f179204945e78353094a0e545e280c7101e25dc2e88b8f04e201440268b330efe309c541837f09a601dc01f82a917fe211c1f383a0803f001c5c78051009a2ccc5e58a87178e1dfc6138437005a24ec49c8937145a01ac1e58295179e1744252835300a60ebc00f8898805b001c4de8bcb00a200c45e38b33150e10dc541837f00b62dc413b8309103600b45c789bd0efe2ccc5438a55153e292408586d105c223fc47989cb13de1aec158402d978a00b4017405b809a001c5438bc700622ccc54184d3179601441bf8b8f0efe309c5e784a506a6101c042838b162a07ec14e869d07ca220c19882a91492318c02d4051809a00c45998bcb000e2a1c5e3877f184e24c456984d300a22f1c3bf800715a624c440b8bcf00de1b545e240519792034c40781251722031c5e7890f094a0d4c20285c100a20c2c434858b07ce0f3a026c00717962dbc15780a3016a2f1c0508099127624e451680c5087a0a545e485dd024e2f1406086ab02b602a45e3808d034a2f1c02082e70aaa1a34046880312520afc06888a7009a07bc144846f12e503065e580a3016a005a04cc0b5178e0b9c0518007055e2a1c0608a4106ee166406f843d178a1b4425380988183028405a8bc70146001c5438bcb0c16069c2d180c1016a2f1c5e5860b0146093c06680d1011903065e4880f14da059c5c880c506fa29845e783b10f2a06dc0d440a1816a2f1c0518007055e2dbc5438bcb137a2ff4501823310362f2451680bb148216644d382e10e760d5c05040bb8c1608ec3548bc50196292205ac0a30062001c1578b6f16662a1c3bf80f50e9e2c340d7860b075a24e449b8231138e206c06283cb127a2f242f080fb051a078421f8bcf02b61dcc05487e707922fec29240a38062001c1578a87126206d45e382e7014602ac30581a7016a001c54380a301562f2c0da8bc705ce069c05780410b2208ec5e4816702262f3a05ac0d3047a093c16c830b0355028e00381b5178e0b9c5b78a87137a23245fe8a03141a2f141198bc911ba02d2049c0071366295405d8a9f178e1a345b88bcb0aaa010417387ad12321974049821f0146310c4308357069e1a84144800307a61ab43a04017802e2f3a05ac2ef04f61e6445940a196162cba04ccb2f09f62ccc4ad8799134501fe56f8bc480c729643378af111ea23dc031407d94b219bc0a98063916e018a037ca59123210dc578817680c70fb404c835a80b71bec3474035882e0d1c19e402f8c162f1437582eb018e08f43e6830707ce12f405385dd044a0ed411789c1025209d42d9810301fe04841ba400f8c162bcc0618914800f016c0038063005e00d45e3868d00622ccc003879300c622a437781fd001e29640c1403597da00d45e4829300fe1caa02dcbcb000e307c031802f094a00c402d8bed04622c5c5e4405b978e0b9c02081a7015e164440b8b3316be1e4c4548bc90ae206541478bb517e6001402d4063978a003e003802f001e018c1a58a5e801f00bc2028007179600c43c98b3f12622d9406384a5179201bc01880071792228c3c987b10ce600bc5e5800f077d01be03782ef181e2b8405084070c4a2e5c5e38bd709dd018e0178051080a182c0638bcb047a17743d1891b004e0b941cc40578fba1f6c43f86730db2039a01ac6ef1666248c199893706d100be01a84d3000e2f2c03e802f178e0b9c5d9842f047a0b341db403580fa001c0188bcb179e00bc014cbc700822ccc3c9823d040e05d44988c0f01ca2f145b280e7060e0e9c36c8bb30bba029c031892b0ce62fbc3ea88a30a561e6c14483b5005203ca017cb33000e1e4c5e78bcb011600bc60f8035151a2ea426980a115c214a452081eb127624dc5d88a2d0666045c26d835909021b4c0c78bc502f600dc02b87c30ab60de438c88ab074e0afc5bb862e806b001c446803116661e4c05a80c1016a001c017807d006a01ca060cbc50dde2434408881306762d9c61d86690f4e2c4a01ac007006201f411e888d005e307c0508307179e26a401a869d0f26030443f887b06f2022c59985dd097a029c2958a3700c62fbc13a8139051219cc19580050bd21f9c3f48219051e21dc351840f13d227b44f5833b17b62b9c55e40c196661e4c06040e5981e15ba060c5dd014e28dc5f781cc80e70c1c01880f501422234599823d0bba029c5f780730dde24343b8858c80e70c1c60f84bd014e04bc2ee823d0a561c9434e817b051201cc1af80fd0b86140205ac02f000e002403e40358dde243452a86c1102203044e1402f800e01f411e8bcf17960a5c0188f1b040e05d45e28307005e01f4305873c805f38045e781751af60ca45e288bd13423f5449881690cea2ccc7f287931f2a02842428c0f1ca621e4783856f01ce35a47b683a70db2065c5a885dd183a00bc49586730dae055c5f7874d0bd21f6c0aa87a91bda00d2032c4ad0aa217e403240a1914620243c286f30dea10545b3407d8eae01f45e7409d83420592037cb390f262f24451876500de1f7203ec031000e1e4c5e488a30eca2ccc3ee806f8f262f244048c0f1262)))) (q (q (ReplayFast.packedGroup 6 0x52c1518101010e1232023cbc3000e183406a842106d60bcc032823105ca016c5e2840b0b8e231c249825d011e1e0c03a80b907d61a5c0218067004a071c14481bd000a07040df814d008e0a9c1a684331086041406b814b03321ccc2988063046e099c151406588262f0c11884d30c1a2f44035806500b62f144ac8bc9029219bc5e4850f040611245e387af038501ae5e5860d178603542098387091e0bd4172823114e60bf40d985470a82174c3f740659786035402d8bc50c1a0c2c454842080c70a1406e8bc880b72f0c02d8251179501865e5800705ca2f1c5d9842f09fa0694168826480b718341188b330b86104c50d80e1046218343e7893115e9005e00b816d0db5016658c806280af2f1c2a4848a80a7001c5e14051845a254c132404d85ca2f1c4dd842e808b095c5e5403f920a010c11689e7051100c62528bca805f38f42c482df049a2fc47008bc71bda19d420f821a805b03241d14029811204c4086401f978e0bc45e580410a92122c49481d7039d006e1728bcb178e2d1405789630082058c2a481d68033170c0f64017816602da004ca3b092e0cba003c0070c1a001c00484b51795002600384130062005c3c9800712622ce4150800905ce00643198bc91146006c570880908c618ea00dc757000e005c018879312622ce4150800905ce00643198bc91146202423140198012069c0d08019002e00c4003893116721e4c15084b7010e02fc5e540198062005c5e488a314be001c3c9893116720a8425b8bcb017e23bc14a8301151217b200bc007002e1e641794017800e104c1188031002e2f240038019001201b431d8a8d17922ce45cf85e1167620c448788fd06c9006600380d500361f3c122800905ce007c1238019096e026c5e5401b95a6006401980088033001c00b8bc90062006c0168795003200a2016c01b0062005c5e2866f179222bc4078b39126221444008afa80532f144578363175d007e2d280e2803700240e18006802f2ce400482e7000e0354127893103ea001c06a8009047a24c40188bb7178a0c3c3e7824f167229c42998af518422d4c009cbc5179e26cc52c866f167224c400b8afa8013002400384b5179500261188bc7002600c45e38007126200240c28bc504a22f2a009c9310026006c546865a80371dfc59c8af480272ce43bf8a8715e900265e48223000e2f2400d84130bba00a400d800708262f242ee8097178e29645e48007103a00c421b80071672007c2c988f700fa004c185800880530dbc243401f91ea25d45e28673096e10ea00dc007179203545ea8bc5096e029c403847a80332ce45e2875f178a1ff403f866f1446114200bcbc50cde0e4c50a81d880271dec5e282a10dde24cc4968b4c8013001c06a8c30800f001c0068013001220f42a78bc7179e1a32004cbcb001a005c5e78031001200645e48028803300340038009002e2f3c5e4887d00261c6c5e2817b09b601ca004c00d179200240094017802600640068007150e005c5a0893b0a5229045e584a51792004c599871b086e127c34e8b67052a014a00cc68d178d005e5e4801300120032009c007001a1e4c5698013006200343c98b3312620a84063800715a62a1c5e48307002e26cc4b082230aa60164053832f047617845c38b8d17de28e45e3847300ad005e5e78bc9001a1e4c003881715a5004e5e58007001a20f45e380410f8d0036498800d000e2a1c00989b304ee2f2400c8bcb002e2ecc0038013136609dc5e4823d16e200342aa804105ce2ccc54383090176206c57a89a70f32000447f89290afa0b6c1838bc501261d5200cc0ab040e182c1274017800e004c4d98277179208f45e5800d0aaa0104173803116662a1c3bf8a830c16069c11d824f132a2f1406680d1061601bc04e8586802701345e5800d0aaa01041738007150e2f3c25285c106a60fdc009801f1796001c026800d179e15541a985c107ee004c00b89bd06a612942aa804105ce2f545df8a51141a2f1400c83a50036042200fc4050c8a02ac1e784d3050201842c8401396662a1c54184a5185a0b52006c04d00622ccc0038a8717962f1c3bf8437184e014400f800d127624e449b8231145a10f440c829500262dc413b808b0d5615d45e481790bc22e1c5c681e102b602a40178031000e2f1c21b800d145a2f2c599804d0efe2a1c613801f1276004c0288939087a09dc0bc815b0152078449b88b710322dc42ba8b8d170e17845e486ab01160a54118832d0c162ba448a8817132a0c2c198820f0426283c51982b3005a0f62017c1eb005e00fc1078a3301de113c016403f91060cc4292830b0b9100be2528405013e014a016c473097e228437e8767063e09ca009cbcf005a096c2698358801b007c028804d00622ccc5e58007150e2f1c3bf8c27086e019422d8a83160e2c441bf84d3100600b45b889b304ee2f240bc823d0da21eb4519800d11e622dc51280130286056c1e587170e2612fa009cbc906fe1dfc460826d008a05f43d3879707a214941f083e307be0c2c3b38225050d00365e488170bba08f40bc832d005e003400980cd0832020405284a912e607fc048803f06ae1a845058a09089e0cc201fc4d3179208f4305841903be0dfc03283170c7a02541ef82fb078500be11e84d306fe182c1968915132a1fbc1858331053a07fc0b083c10b0d) (q (ReplayFast.packedGroup 6 0xc1429f4005979600145698bc305ca003a00acbcb05ca2f1c2178bb3001a00642aa81a508720182007cbc30f321dfc217400d807a2f1a002c60b001a00145e181b3183e1c2401f8bca800b003c5e28015000a296200ac00d00a62f0c00a84050462171c30581d101a2033404782e500a20d2401885ce802b003c5e28bcf14b200164d9860b001a08c45e1800f178a0014031893114490046020842c801f00344c88bc2801b00445e48b910c1600545e18033000a003411882e500961d9401a8aab0036010c0078045138e209431f8ae30d9606440c7889508b22cfc1068325058e07a447b84a316a62afc197844504aa129c1d5841118560d244654045806600545e1804300220014006804b0462182c01a82e500362f245558bc90eca2e440b98459167e06740c04043806608c4305801517860b9401a82d3037606e4002800d0096006c210801117922aac5e2850f00b22f2c1da85c309a6161c599806e806b005401985c317860014006804b05ca08c426980111792031c06880cd178a22bc2878059006a02240788bcb002e07fa01ac5c300a20cb45e540338f2600445e488a31042118a00acbc3002a010c5e54015802a2f0c022401597962f0c00a82e514ee08c40088bc905062e4430584d316661dfc5be8467120600d4007806d178a209c5e48bc5115e0b943b2807304622db44d98b91039200cc02b88b710de076c46f825d0d4100ce5e48bc5115e0b943b2823116da2e44571805703921ae40ed886f03ba097433f84110cd20af200ac01112ce2f22008cbc30c162f2c00884dd09be15f403a891500ce00fc384401180d601dc5e780330c16005400884170fad00ce03a860b122a00cc03340778c1611b2035c60b08da031c0354075819a0562039c007178501865e585c3000e01842b6842b174d00ce019870880df08c400a8bc5061618e42d9826f17921d9450e4059978a106c02c406b804a2f3c4d98bc50196277a021c2e5178e069c217403f85562f0c0038033179e1294035808f0f06171c160803f00862fda019c025178626cc185860b124200cc5e283070f262f24410846280db0b5c4ca81b90af901ae20b84f080cf0b941c640658266255a030c2e509ee13ec1a3822d17a6099202fca010429016e36e82050c7d013615b815e80032f0c000403d80320182000c05b0cea2f1c1718bcb00020a54030803d085d00065e5805b126208c40038675178e0b8c315805f000200640264061978e0e24026405f9672269408f8a8d134601a202dcbcb0cea2f1c0d382e3085d015e5e48765115e1ae4358404181d2090201dca59116e039a019ca0d046226441fc81d0803705fc3bd82d280072f0c02d8757036a001c17282310006031c02d8bc70036171c0478235179601042a484a5079e036c55d803a8037016c0018991178e08ec5e48033034e0b940128bcf1796284402b8171079e135459f858f028e09ac4da810680072f0c172823100be2f1452c805b0c16054c00d81b300c22f245c880650006019c33581e500d5000e02d860b178608c400d80611792017c53b8b9100062cc40c4406b884a067c09b4065861622944ca401b80be016c5e18231178a182c3378b3f00ca01ac0da801b03ce215200dc05b0c162f0c11882e5178a19bc032806b00ce000c147805b00be054c0328bc5178608c40da8b3f14ee296454c88f7159e24443cf87670ec22f2c3c588b70982006a033cbc514b2263c2bc80cb05a5019602d805f034e06d45e3400380b62f0c1188bc50006019459f8bcb00ce2f242ee806d034e06e40dd817f122a2f1c1e783b50af623941e4833f0ece0c2c13c406d80ca2f145e1805b00be08c4305806b036a2cfc5e2802517962d140338bc90bba08c413187670f162c3c00d406b861622a44ca4067967e11240c28765115e1e641318b4480cb2f0c1188bc500b6182c0308bc900c62f143328a590cf6062c5e28a5912620fb2031c0cb0dde0742030c2e503e620d202fc75700b7011c4988a750b31011e5e1854b161a3034105803d8f320bba012cbc3046200942e18060804b00143c4860d00ca104c11885c314362d6a002c413000a2f2a009c00709fa26ea002c60d178600f4002800705e608c402f88d3004a18345e180d5008e0194118836b0f9e1084185805b002612d45e14013802624c459c8b5315e9009631d8bc109ca139c012867080bf2f0c002800704620b940418650807b00145e1800704620b9401e8bc3000e0bcc03a88d2807b23bc0418650800b2f0c003806504620b9406a805b0c1a019c04180050c460b42002c60d1786035424b800700b60b94118806500ce020c0358005007a1a5402f8208800b2f0c003860d01aa125c02d82e504620194033808300d612342e1836b0f9e01b45e1849701aa18340028023178e001c02d82e50462019403380830b86279c1b58bc500c62f1c5e180d5046218341b587cf08420c2c5bf40638776018a036c94917922ccc3ec406b97860354118860d06d61084179805b178a00ac2508bc104d20752031c421091a04ec05c836b0f9e0bcc031806b04d224c42678b3315e901ae18d8321063a053415282a3023a04f4250802511ad019e2e189e7084202e424b836b0f9e0c2c1798bc504b202c4021810d17d6241c03a8289178e06f400281c1037e05341538b4b0fc61f9c398813d00c6) (ReplayFast.packedGroup 5 0x260c4518a7908821ffa000c01f178e00944988b33000e08c457c805f1622170c5e58017089235ec0178e3d1c020cd41268bf100160b2c7838371000237b420f85f70eca0ecc08c8bc3018e3f947ea82e5053600b44da84c707e22a944bd822b00ae3d5c04784a5003a160a016c007089235ec0178231004a2f1c7838e3d049a00047008ded083e17dc14d829112622ccc57a8a89003e2be402f85c31796005c19a8bf100160b2c1b88c491786031c7f28f950eca3f5417285ed0fb617a41f88aa50fd624240fb84950606130c016876514a201745f385e3027d00b60268a2100962c6c016804500721d32009c0070b8608c41728389001a004c46a87eb0fba0c2c451840c80532f0c01b89d917962a344e4860700120fcc0308062800b00dc4da86f307e62f0c5e58005001201840314005808605440a78143179624c4598878915f2176437980e713b22a341ce8637006e2f0c0ba8f07136a0cbc5198a3907e62f24728881f00ca0b943238005005238043dd88a30eca0c3444987a5183e08c41668b8b04fe01b402d40299e36001c71e8d690bfa0b7c5e188bd1af6043c5f8880517ca18d402a839705ca170c2b78f6d1f2a2d4403e88730462005c0008c1f00c600a4144846900d206341a783131bda3f9424a826100a2023c4fd403782ea2f12016cf1b10e63db401640238a5e2b82010cbc91ca6151200fcbc304ae2f2a00dcb3108e9000e03a800280232f2c3c4893113422d94033834f12e22c82004c06f004600445e58037003600dc49885c309a6181c2a0800900420ae41b6835d17950026004806a80232f3c2e3801100e2177460e8899080a02f2008cbcf011e171c20584930021006e4988229003e006c073401f8bba008423089d50832105c00489a1003e2f1a035c54109a60d3c59080d90b860a64010858b070e0f3c03585a0806f2ce43c98931045209242428ae10a96170c3038bcb069e002403b829901f21a4401b803e80fb179c000861280f327e42a58b0d069e0a6203bcaf913462b845514071926229442b78b4f13ae2f3c25385c7011e0042037c07305ca08a42b0402d955200b40ae406d8ce602a45ec406b94a224c42b789d70d7d019e269880a803f068c00f401d80460072032c9830439005e00b8bc280c701945e1402980522f0a030c0d5040d01661188724800b001459a4049800e15b2022c70d008a012402c812a800f001c5e14059800a0bda00dc0050035015e002807880a700140384051800a0dea025c005055901160028310808700143ab4041800a16e201fc00515d900f6002849c806b001432d4033800a1b3a018c0050885006e304847c8033))) (q (ReplayFast.packedGroup 4 0x394c5e48b33003e1e4c1248fd5000e03940ba8073181e24c40048fe51eda35ec71e8ae102d218ac2ee85150452170c0568031028a201401e83f317ca3d5c6b48bcb1e0e0b2c1b888cf00c601f416781cb0a060d9c029400b85ca009418380c70dd610342fc860312621e640678ae115162a243038a931796170c0638bc9060e08c42ee80a700b209d403d827d007e00ac01388fb06da2162003c79300022f24599893115c208a42e185dd006500160028bcb00022f241148bc30b861cfc0008bc9003e00a4498880b0bba00ca002c001179208a400f8bc305ca0c140308019081a24c45e381ad0362202c2e1803e8003001c00589d91512009400f8931151600ec5e28001061a01cc3bf801b0b862ccc01182311796005c57c854b1786018430185f905ca1d94061804f000a2f14061830d0462170c0d8891703e206b41da8347022a01042838135078d001620688a3181e039c1d3892b0512004403c8439000a14842f681410259000600389d91512009400f8931151600ec5e28bcb178601843bf801b0eca2ccc0098000801708c4003877f1262006c3b28b3317862f2c01a8a8d09b6136452f857d03a2004c22480011789001e0038a75160a011a003cbc300e600345e5400192622ccc5708bc712621d945998af915ea2a2c54480011cfa) (q (ReplayFast.packedGroup 2 0x10ac024822b1192000c7ea82e51eda1d5407682c31f2a3f945998bcb1e0e00340078873051a125418c895d106e130c5108b1b008a3fdc55680ce801324c4003800117922f0c00a8025178a2ccc00f8a8315162a2401d400380022f240018bc2800f2f0c0008bc91666007c0058bc3117a00040028e0101da) (ReplayFast.packedGroup 1 0x4300e600045e48515000a38040038d79049a05147298e3d100a2f940048f1b178a009400f81751cfa00841218bc30b86))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088008009000000080001000000000080060008000000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088008009000000080001000000000080060008000000820000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088008009000000080001000000000080060008000000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 87, 101, 102, 115, 156, 175, 204, 207, 219, 231, 235, 250] 0x400088008009000000080001000000000080060008000000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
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
    exact (j8.mp hpred)
