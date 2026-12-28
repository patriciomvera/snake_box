import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a233c66891)) (.fork (leaf 0x1021c436831) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1d62b45588b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1762cc5583b) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x14622c41803) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xb615429843) (leaf 0x13a2340e80d)) (.fork (leaf 0x1e62d4598a3) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1822844f89d) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xc658523e)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfe1dc33857) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1de2bc4782f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1ba2744d895) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xb5d64234)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e6394718c3)) (.fork (leaf 0x19e2bc4888f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xb215c2a853)) (.fork (leaf 0x17e2dc53837) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f63dc79873)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xd55a3246)) (leaf 0x1da3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 6 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 1 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 10 5 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e635469893)) (.fork (leaf 0xea1cc32855) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1161f7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1e23a472869)) (.fork (leaf 0x1422644a889) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1d239c728e3)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xda19416825)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1de33c5786f)) (.fork (leaf 0x15629451883) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xcdd94242)) (leaf 0x1ba334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf61cc3585b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x73066)) (.fork (leaf 0x1822c457831) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x17e2844f88f) (leaf 0x128649276))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x11d88a)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x340580a012223846010) (leaf 0x10de14266))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1722dc5a839) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1d22a453889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0xdc5b1360)) (leaf 0x1be33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 8 4 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(prev h 12 5 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1c2344668c9)) (.fork (leaf 0x1e61ec39833) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1622b45582d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d239c728a9)) (.fork (leaf 0x16e27c4b893) (leaf 0x115623444))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1de39c678c7)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ba3546685d)) (.fork (leaf 0x15226444809) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xba16c0e81b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1c22844e899) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xc9d8c240)) (leaf 0x1d633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1be35c69857)) (.fork (leaf 0x1021e434839) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x85)) (.fork (leaf 0x1822c4578ad) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f63ac6586b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x124e42274))) (.fork (.fork (leaf 0xea19431825) (leaf 0xb9d6c236)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e63ac718a3)) (.fork (leaf 0x16224447889) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x2023c440871)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0x1e638c69873)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0xd8daa248)) (leaf 0x1be344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 7 3 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 2 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 11 5 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ba35462855)) (.fork (leaf 0xf21dc33837) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1622bc4782f) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f63b4758cb)) (.fork (leaf 0x17627c4e89b) (leaf 0x138840))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xb1d5c2b6)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1d639c728e3)) (.fork (leaf 0x19a2744888d) (leaf 0x105603262))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17e2e45b837) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xd1d9c244)) (leaf 0x1ba3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1f23646b8c9)) (.fork (leaf 0x104a07) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12620c09803)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xc2d7e23c)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ee3a473867)) (.fork (leaf 0x13a2644a893) (leaf 0x110619430))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x144e82502))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xdf5b736c)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 0 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 9 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 5 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 13 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1a233c64851)) (.fork (leaf 0x1e61d439863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1d62bc5588b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ae2644b893) (leaf 0x114621440))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1ba354668c5)) (.fork (leaf 0x1822f45d89d) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b23544c859)) (.fork (leaf 0x18628c41803) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x13a2540e815)) (.fork (leaf 0x1762dc59893) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e23bc678af)) (.fork (leaf 0x1c22844f899) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc7d8830e)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1ee3646b857)) (.fork (leaf 0x1ee1dc33857) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x2023fc778df)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1ba2f45089d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xb7d68236)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1d639c718a3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x20238440861)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13d673282))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x124818)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 6 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 2 2 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1b2354698c5)) (.fork (leaf 0xf21dc39867) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023e4748d9)) (.fork (leaf 0x1622bc5582f) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1d239464869)) (.fork (leaf 0x1b22e44c889) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x1ee3cc738e3)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x2023846f8d1)) (.fork (leaf 0x19a2744688b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xee19c1b827)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x2023c4768d1)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x122814)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b235c6a899)) (.fork (leaf 0xf61ac2d83b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x640a813024043084)) (.fork (leaf 0x1622b454831) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xc0d7a2f2)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1a625c49883) (leaf 0x134838))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1be35c4f897)) (.fork (leaf 0x1f22e45b899) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1722c454889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xdd5b3364)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 4 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 12 7 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21d439865) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13225c4a889) (leaf 0x11762726c))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13623445883) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16a2cc52895) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x14227448821) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xcbd9031e)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1be35c63857)) (.fork (leaf 0xfe1ec3985b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x5702e)) (.fork (leaf 0x1822c4578a9) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x14227c4d897) (leaf 0x126645274))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xbcd722e2)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d239462865)) (.fork (leaf 0x1a224446889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1822e45b8b5) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ce2dc53827) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0xdb5af24a)) (leaf 0x1be3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 7 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 3 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 12 3 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1dc39837) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da3ac5586b)) (.fork (leaf 0x17627c4d893) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd619431843) (leaf 0x11a804)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e63ac728e3)) (.fork (leaf 0x13e2444788b) (leaf 0x106e06262))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xea1942a845)) (.fork (leaf 0x1ee2e45b897) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1f63d479873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x123816)) (leaf 0x1ba3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021fc3783f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1322240c809)) (.fork (leaf 0x16e2d459833) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1e23b4728cd)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13d84a))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xc4581300)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1aa2744a893) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1622bc568ab)) (.fork (leaf 0x1f22e45a839) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15e2b45582b) (leaf 0x145e84506))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xe05b9370)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 5 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 13 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c2344678c9)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1762bc5588b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16a2744a815) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1f23646a899)) (.fork (leaf 0x14624c41803) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xb615429813) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e62d459893) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1e23bc758af)) (.fork (leaf 0x14227c4e821) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xc758723e)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1be3646b857)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12b826))) (.fork (.fork (leaf 0x10114b) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1ba2844e895) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xb6d66234)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e63ac738e3)) (.fork (leaf 0x19e27c4788b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ee2dc53897) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x141852))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xd5da4346)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 6 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 1 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 10 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e635c69893)) (.fork (leaf 0xf21d432855) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1622bc558a7) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1722844c889) (leaf 0x1378be))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1ea3cc728e3)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1be33c4f85f)) (.fork (leaf 0x19a2444688b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x7e0dc17827)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023c4778b1)) (.fork (leaf 0x16629c51883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xced96242)) (leaf 0x1ba3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf61cc2d83b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x610a212422843084)) (.fork (leaf 0x1622bc48831) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xbfd782ee)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1a625449883) (leaf 0x10e615266))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1ba3544e895)) (.fork (leaf 0x1822e45b899) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1722a452889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0xdcdb2362)) (leaf 0x1de33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 8 6 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 4 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(prev h 12 6 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1c234466891)) (.fork (leaf 0x1e61cc29833) (leaf 0x1288a0))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1da2b44682d) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1368bc))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1a233c668cb)) (.fork (leaf 0x1822f45689d) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1fa3746689d)) (.fork (leaf 0x1922a444809) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1722d459895) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1822844e891) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xcad8e240)) (leaf 0x19e3346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ae34c63857)) (.fork (leaf 0xfa1ec3983b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x87)) (.fork (leaf 0x1e22c4578ad) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1d632c5586b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x125643484))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xbbd702de)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x14224446889) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x2023f44087d)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16e2bc53827) (leaf 0x142854))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xd9dac248)) (leaf 0x1a233c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 7 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 3 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 11 7 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1dc39867) (leaf 0x12a824))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x15e2ac5382f) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f63b47586b)) (.fork (leaf 0x1762744d893) (leaf 0x11de34270))) (.fork (.fork (leaf 0xce19431823) (leaf 0xb2d5e2ba)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ce394718c3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xd259d338)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f23646b899)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x18620c21803)) (.fork (leaf 0x16e2d459893) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xc357f2fc)) (leaf 0x38c3986b0c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1d239c53867)) (.fork (leaf 0x1aa2644a893) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1de39c578a7)) (.fork (leaf 0x1f22e45a899) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15e2b45588b) (leaf 0x145683504))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0xdfdb836e)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 0 6 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 9 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 5 4 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(prev h 13 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e234467891)) (.fork (leaf 0x1e61dc39863) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x114e22442))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1c23746689d)) (.fork (leaf 0x15224444809) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1c22844f891) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x120810)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1be35c698c7)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x2023fc60881)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d638c5586b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13a844))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xb8d6a236)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e639c718a3)) (.fork (leaf 0x12223c46889) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xde1ac33863)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f63cc69873)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xd7da8248)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 2 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 11 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ba35469855)) (.fork (leaf 0xf21dc39837) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1622bc5382f) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1de3b47586b)) (.fork (leaf 0x13e2744d893) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xb0d5a2b2)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x2023846c8d1)) (.fork (leaf 0x19a2b44688b) (leaf 0x131832))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1622b41882d)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023c4748b1)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xd0d9a244)) (leaf 0x1a23346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1c23646b899)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1e22c456891) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd219c31847) (leaf 0x11e80c)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1a626c49883) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1822e45a899) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d22e454889) (leaf 0x144681286))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0xdedb624c)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 0 2 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 9 3 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 13 3 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1d439865) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1722644b889) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1ea3cc6a8d3)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x15623c45883) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1422741081d)) (.fork (leaf 0x1722d452895) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1de39c6786f)) (.fork (leaf 0x1c22844e821) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x121892)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ee35c63857)) (.fork (leaf 0xfe1ec3583b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x6a054)) (.fork (leaf 0x1622bc54831) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x17e2844f897) (leaf 0x13b846))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xbdd742e6)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1a228448889) (leaf 0x10d613266))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1da3345688d)) (.fork (leaf 0x1722dc5a899) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1622a453889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xdbdb035e)) (leaf 0x1be33c658c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 3 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 12 4 (by decide))⟩,(up h 103 [101, 99, 111] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xee1cc33837) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f63cc7587b)) (.fork (leaf 0x15e29c4782f) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f63bc758cb)) (.fork (leaf 0x17627c4d81b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe619431843) (leaf 0xb4d62234)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d6394718a3)) (.fork (leaf 0x15e27c4888f) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xee19c2b847)) (.fork (leaf 0x1ee2e45b837) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0xd45a1246)) (leaf 0x19a3144684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c23646a899)) (.fork (leaf 0x2022043e879) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x19222424809)) (.fork (leaf 0x1762d459893) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c4e899) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x11f80e)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16a2744c895) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea3945a875)) (.fork (leaf 0x1762b45588b) (leaf 0x146685508))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0xe0dba372)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 1 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 10 3 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(prev h 13 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1a233c66851)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1d62bc558a3) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1aa2d44e895) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1762ac4d83b) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b235464859)) (.fork (leaf 0x18622c41803) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xda1341680d)) (.fork (leaf 0x16a2cc51833) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1c22844f89d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xc6d8623e)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b235c69857)) (.fork (leaf 0xfe1dc33837) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x2023fc7d8df)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x12163b272))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xb6565234)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e6394718a3)) (.fork (leaf 0x15e27c4788b) (leaf 0x10960b264))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xbe16c2b853)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xd5da4246)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 6 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 1 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 10 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ea1d439855) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1722644a889) (leaf 0x13783e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1da3ac728e3)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fe37c6789f)) (.fork (leaf 0x13a2444688b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x15a29416825)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x2023c4778d1)) (.fork (leaf 0x15629c51883) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xce595242)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf61cc3583b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2102202402803004)) (.fork (leaf 0x1e22c457891) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1be2fc5089f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xbf57723a)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x12e25449883) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x17a2d44e895)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1622a452889) (leaf 0x14267d284))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0xdcdb224a)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 8 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 4 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 12 6 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e2344668c9)) (.fork (leaf 0x1e61cc31833) (leaf 0x128820))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x15a2944682d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d239c72869)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13683c))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1822f45a89d) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19226444809) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e62ec59893) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1422744c821) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xca58d240)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ae34c63897)) (.fork (leaf 0x1021e42c839) (leaf 0x12c828))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x7)) (.fork (leaf 0x1622bc56891) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f63ac5586b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x125643274))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xba56d236)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e63ac71863)) (.fork (leaf 0x1a224447889) (leaf 0x133836))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x2023e440879)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1e634c59873)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13f677282))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xd95ab248)) (leaf 0x1de344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 7 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 2 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 11 6 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1ea3746a855)) (.fork (leaf 0xf21dc2b837) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1de2c45782f) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f63b4758ab)) (.fork (leaf 0x13e2744d81b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xce19431843) (leaf 0xb255d2b8)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e639c728e3)) (.fork (leaf 0x19a2b44888d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf61cc1d833)) (.fork (leaf 0x1722dc53897) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xd1d9c336)) (leaf 0x1da3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b235c64859)) (.fork (leaf 0x1021f43a83d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x14620c11803)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xde19c31847) (leaf 0xc357f23c)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1d239c63867)) (.fork (leaf 0x16a2644a893) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1722d454839) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1762bc568ab) (leaf 0x145683286))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xdfdb824c)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 0 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(prev h 9 5 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 5 4 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 13 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c234467891)) (.fork (leaf 0x1e61d439833) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1d62bc5582b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16e27c4c897) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1da394668c5)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1c23746a89d)) (.fork (leaf 0x13224444809) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe615429813) (leaf 0xbe15c0f817)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1822844f891) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xc8589310)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b235c4b857)) (.fork (leaf 0x1ee1dc33837) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1d638c6586b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12363f272))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xb8569236)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e639c718c3)) (.fork (leaf 0x19e27c4780f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xd219c32863)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13de74282))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x124898)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 6 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 2 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b235469855)) (.fork (leaf 0xf21dc39857) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023e4748b9)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1d239454869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x1f63cc758e3)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x2023846e8d9)) (.fork (leaf 0x13a2344580d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x620bc1682b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x2023c4748d1)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x122894)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1b235c6a859)) (.fork (leaf 0x1f61ec3583b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822c456891) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13c848))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xc157b2f4)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x16626c49883) (leaf 0x1348b8))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1d22c454889) (leaf 0x1438d6))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x12681c)) (leaf 0x1de33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 4 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21d439855) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1422644b889) (leaf 0x11762744c))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x17a2d44e83d) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1c237c6789f)) (.fork (leaf 0x15623445883) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf616c1d81b)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1de39c678af)) (.fork (leaf 0x1822844e821) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x121812)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ee35c63897)) (.fork (leaf 0xfe1ec3585b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x5b036)) (.fork (leaf 0x1e22c4578a9) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x14227c4b88f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xbd5732e4)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ca31452865)) (.fork (leaf 0x16228448889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15229c52889) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xdbdb024a)) (leaf 0x1de3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(prev h 3 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 12 4 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xee1cc33857) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de3ac7186b)) (.fork (leaf 0x17627c4d88b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd619431823) (leaf 0xb4561234)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d6394718c3)) (.fork (leaf 0x19e2444788b) (leaf 0x107607262))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xbe15c27847)) (.fork (leaf 0x1722dc4b837) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x10213d) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x123896)) (leaf 0x1da3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xae15429843) (leaf 0x15222414809)) (.fork (leaf 0x1762d4598a3) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xc4d82302)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee39c63867)) (.fork (leaf 0x1aa2d44a893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1da3ac568ab)) (.fork (leaf 0x17a2ec5583b) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1d62b4558a3) (leaf 0x146685286))) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0xe0dba24c)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 1 2 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 29 0 0 (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 5 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 13 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e2344678c9)) (.fork (leaf 0x1e61ec3a873) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1d62ec578ab) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13e2644b893) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f23646a859)) (.fork (leaf 0x18624c41803) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xde13c1780f)) (.fork (leaf 0x1762dc598a3) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23bc738af)) (.fork (leaf 0x1822844f899) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc758730c)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1b235c63857)) (.fork (leaf 0xee19c2b837) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1de3ac5586b)) (.fork (leaf 0x17a2844e88d) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x11b806)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d639c718c3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x1b23542c855)) (.fork (leaf 0x1ee2dc53837) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1418d2))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xd65a5348)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 6 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 10 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xfa1d432855) (leaf 0x129822))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x17e2c4578ab) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1f23a472869)) (.fork (leaf 0x1b22844c889) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1de3ac738e3)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x116a2b)) (.fork (leaf 0x15a2744688b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xde19c17827)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x2023c4768e9)) (.fork (leaf 0x1662ac51883) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xcf597242)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1f61ec3985b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x2402803004003004)) (.fork (leaf 0x1e22c457831) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e23b4758cd)) (.fork (leaf 0x17e27c4d88f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xc05792f0)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16625c49883) (leaf 0x10e615428))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1d22a452889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0xdd5b324a)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 8 7 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 4 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 12 7 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e234466891)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e23a4738a9)) (.fork (leaf 0x16e27c4b817) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1da3ac668cb)) (.fork (leaf 0x17a2d45689d) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x11e23445883) (leaf 0x130830))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17a2d4598a5) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1de3ac678af)) (.fork (leaf 0x1c22844e891) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xcb58f240)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ae34c4b857)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x5602c)) (.fork (leaf 0x1622bc56831) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xbc5712e0)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d2394628a5)) (.fork (leaf 0x16224446889) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x2023fc4087f)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1428d4))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x12589a)) (leaf 0x1de37c688cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 7 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 3 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1dc39857) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x17e2bc5582f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1762744d88b) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xb355f2bc)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ce394718a3)) (.fork (leaf 0x19a2744680d) (leaf 0x106605262))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x20230440841)) (.fork (leaf 0x1722dc53837) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f63d4798d3)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xd2d9e33a)) (leaf 0x1a23344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f23646b859)) (.fork (leaf 0x1021fc3785f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x12222408809)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xc3d802fe)) (leaf 0x1151c7)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1de39c53867)) (.fork (leaf 0x16a2744a893) (leaf 0x11161b268))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1722d44c839) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1d62bc568ab) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0xe05b924c)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 0 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 9 7 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(prev h 5 5 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 13 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a233c48851)) (.fork (leaf 0x1e61dc39833) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11562326a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1be35c678c7)) (.fork (leaf 0x17a2ec5689d) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ba3546689d)) (.fork (leaf 0x19224444809) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xee15c1b817)) (.fork (leaf 0x1e62dc59893) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1de3ac738af)) (.fork (leaf 0x1822844e899) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x120890)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1021e43a839) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xda17426845) (leaf 0x5)) (.fork (leaf 0x1622bc568a9) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f63ac658ab)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xb956b236)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1e63ac718c3)) (.fork (leaf 0x14224447889) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xee1cc33863)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13e675282))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xd85a9248)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 2 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 11 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1aa34c62855)) (.fork (leaf 0xf21dc33857) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd613425843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17e2c45782f) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1da3ac7186b)) (.fork (leaf 0x13e2744d88b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xb155b2b4)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15a2744888d) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2023c4688b1)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x140850))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0xd159b244)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1c23646b859)) (.fork (leaf 0x102a03) (leaf 0x12e82c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11620c05803)) (.fork (leaf 0x1622b448831) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd219c31827) (leaf 0x11e88c)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x110619268))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1822e45a839) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x18a15422843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x144e82286))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xdf5b724c)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 0 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 9 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 13 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1d439855) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1b22644b889) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1be35c6789f)) (.fork (leaf 0x15626c45883) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x14227c1081f)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1fe3bc678af)) (.fork (leaf 0x14e29451883) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xcd593242)) (leaf 0x1a2334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ae31c4b857)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x6d05a)) (.fork (leaf 0x1822c457891) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1be2844f897) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x11d80a)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1a22c448889) (leaf 0x10d613424))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1722a453889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xdc5b124a)) (leaf 0x19e32c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 8 3 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 12 5 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xee1cc2b837) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1de2fc5782f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1422744d895) (leaf 0x139842))) (.fork (.fork (leaf 0xe619431823) (leaf 0xb5563234)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1d639471863)) (.fork (leaf 0x19e27c4888f) (leaf 0x132834))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2dc598a7) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1ca2d452825) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd4da2246)) (leaf 0x1da3746684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1c23646a859)) (.fork (leaf 0x12622c41803) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xae15429813) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1da3945686d)) (.fork (leaf 0x14227c4e891) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x11f88e)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1aa2744c895) (leaf 0x1358ba))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x1de3ac578ab)) (.fork (leaf 0x17e2ec5583b) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1d62ec568ab) (leaf 0x144858))) (.fork (.fork (leaf 0x108a0f) (leaf 0x12781e)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 1 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 10 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(pinD h 14 0 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x258a231c1570c3111664118214826b04d452c44538daa2c1c3664451826e05fc10c444f8c862be4322444d8ffa1ffc536444b8a9a2bac2a5443394ae186457c861688471fbc58a87ec881b1d644f688de880f0e2c55e838c8807066410a440194b2032c1f5812a87db0fac1f6864287cb285436543d1843e1a042d885a88783032c1c243bb843e16c42fd85a887730b8416e8216825f04bc52c43ad8dd60ea640087fb04310e9e1988416873b219443482188707206440e8214852b0a5c14a821283a3297441b81d110750a1621186a084e30a14140821284df09bc138821687033c2c78d42bb8576352a1bfc2bb1a910df615d8d4686f70aec6a243798576350a129c25318bd0dde1298c5c86eb094c62d437184a631621b1c25318ad097e12f8c5086b3097c627435784be31321a7c25f18950cb612f8c4884cf099c619432b84ce30c2177c267185d0bae1338c2c85cf099c61542e58016308a165c28b17a50b261458bd0858f0a2c5e742c585162f32161c0c3176109d613a8ba0858309d45cf427784ee2e4a14dc277172109765c1829b04ba2dd215fc29b16e1018e5278062808b294c02242918522084a15ec58b0b1a29b215dcd3f00023502157c6d90db61b7436f8219102a205c536412b82562962154c8cf11a20852144ca570c3e2b6430e4269975214145d54267984e087c614425f988a311c067c5d514b2033c530425b986a2a8c61b425998c2318c07ac0f50202295c2fc8a5884a7314c1128c54819b30546098a9d17d5025e04b8bfe8017002c6078bff04a2002c131828b181e03345e18bd317c6002c14580c3181e03346088bf717f22fac5ef8bd105522f02128ca9917ad03365ff8bb9151a2eea005c2af019a0a2c5ea8263178e0a245db8275174e0964129825b04be099c128800b1e323c5c59b400b80162d12128c25116a5099e1338b5c84bf097c5b5425b84b62dea129c253171509661348b98819b0a2c13180c304ea09dc5f38be917ae2f4c5e18bc517762ecc5d08b930576097412c8b7316ea2dbc5b180cd16c10aee5c1856516fd0abe145826301862fec5fe8beb05462f8c5e98bc505532ec45d48a8917550a8e5f58a9317ad0a6e14d8b5f04362d8214dc25916c50a2e5e482211795098e06182891769030e145829b04c6097412c8b85170e2dfc5b98b7516de2d8c0618b60853709dc5ca428b84ea2e8a144c28904ee09a45cb428984ea2e9213bcb8d00062e3a13acb9b043a2e72134c25304c62e22129c25b04a62de212dc25f04b62da212fc26704be2d6a133c26704d23c5c78a8b3484d3002c5a1426784a22d42131c25304ba2dda129c25b04a62d9a12dc25f04b62d6212fc25f04c63c547898b3284c7002c5a0425f84a22d3a12ec25304b22d92129c25b04a62d5a12dc25b04ba3c4c7888b3084bb002c59f425b84a22d3212cc25316aa096412d8f0f1e1a2cb212dc00b167509661288b4884a7094c12c8f111e1e2cba12cc00b1679094e5a5825194a62d1a005ca4f167100260048ad70015093e0048ad5001509160048ad30015090e0048ad1001508ae0048ac90015001e0048ab7001500160028a7d000d08960028a7b000d08860028a79000d000e0028a77000d00060008a750005087e0008a73000508760008a710005086e0008a6f0005086652a8a5114d1085e5298a4f14cd08565288a5514c9084e5278a5314c50846521800a841728ac00542079452002a0ffca27001507e6512800a83df288c00541e5935a002a0f0c9ab0015077e4d4800a83bb268c00541db915a002a0ecc78b000d075e3c4800683ab1e1c00341d38f0a001a0e8c783000d073e3c0800683971dfc00341c58efa001a0cec77b000d066e3bc800683331d0400141978e7e000a0cac73d0005064e39d800283231cdc005418f8e6a002a0c6c7330015062e2f68006831317ac00341878bd2001a0c0c5e7000d05fe2f2800682e7178c00341718bc2001a0b7c5df000d05a62ee800682cb176c003415d8b46000a0acc5a10005055e2cf800282ab14a400341378a4a001a094c523000d049e29080068247147400341218a36001a08fc4ed000504762748002821f1394001410b89be001a082c4dd000d038626d800681bf136400340dd89ae001a06dc4d5000d0366269800681af133c00340d5899a001a069c49d0005034624d8002819b126400140c3892e000a05dc007092a0012059c00709260012056c00709220012055c007091e0012054c007091a0012053c00709160012052c00309120002051c003090e0002050c003090a000204fc0030906000204ac00309020002049c00308fe0002042c00908fa002a041c401001101f6110800480f7086400240798422001203bc1e1000101d60ef800080e70774000407183b60002037c1d70001017e0ea800080bb0744004405b81b2001202cc0d70009015e069800480ab02b4000405381520002028c0a70001013e0528000809b028c000404b80f60012024c0770009010e0398004807f017c000403780b2000201ac051000900a60278004804f012c0024025804e0002011c023000100860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e0028017000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1abe0f48a5d0ebe27b441c44cf843e133a23fc21f01f2031c0574009801211fa354c21d091d1a7660a8585182511ee1698abd05a9116e1f780090646116c23d469985ae2a2c16843998a9e2b942aa40e3844a0e6406081390172038a295c50104421bd4442852a88c7118c52b46478c8e29621c2c38514c10ab61568a5c8d2f00043a24695848626c2349c245145d11d61278474860b0c1452f4691844214aa341c83914b9078e00081e28cdb20ec52e44e180061382115c22b115d192e10f80ae85570aac52e42b18562297215ac2b514b90ace1598a5c8bdf08942f7413182622962111c00504450e1e1c38a60871f0e3c530438d871a29821c5c38b14c104b60968a588237046c52b4115822a295a088c11114ad045e08b8a568233046452b45a9843e16a230bc61714ad187e30f8a568c33186452b44ef849e28fa177c00914950b1e10e84ee8067002423d40238046009c01942778db6114a128c21f0d0616a42e6408185de020460e8c130b0a3052040c64b058e2ffc12882c717fe192c040827717e22f6416285df04d20b0414d85fd057e2db45408b6e84a32fac5f7825104ed02060408bd689cb37fc2728e008227044c52b423d846e08f4109466b94c2111c53080cb04cd199e38685030aa1195e64b865719310cee19d821288bb002422e847a8cab21f44428a6c8bfb17f45c042c7858e301a2f5c5eb1dbd19462f58edc8c970b1c604426984d22eb22efc5df177919260a0866714b119163228a588c871b7435241df930625840ef87f28c7f25944b5847687c30fd41f08a6a84e736bc1398db08c7b33a43708cea8c731b6c2db86a88c6f37fc4358e008c6b19940ad8219000a085a318cd250e5e348a317ccf719d233ac55a462b9b5e200c6d8462790fe29b2310ca5f15220c1230ec20d071d186e065838c8c2b25bc2e7461194ba0ee4302ca5d04f20c2c15a45d78752175c10c4133826629622adc9eb13ce29b22acc9970a4e255a18cca5f060e0c6418244a18a2a0f921c4c3f301d20efa193c5fb0c020852192c16d02d6084a17cc325064e0b9628a856e8593036c08287c285870be44358a5c85471834307821485170e24530426787f2156a131c21b0941097e30486030429096e3c8896d0f99094e3548af10d49030e4f785b50d41025e16f82db14d5002e12d860504a6097c13a8c4304ce0b24161800b0186098c1458c2318263094151809717ae305429f8baa812f2ec45e2809717ae30542ac8bba812f2f4c5e08bd117ca2fdc04b8c0a85870b0c5ef82e5019a2fca164c2e5019a0b245fb8c0d00163092302c25918d9096e6408c7f0c0a31bc12d8c708c0b09d461f835906ee0cae12c8c6a84eb0cac30282c7181a09d41648bf88c0b30841638c0717fe307c60a8a9f18250b1e13a8bf517e60a8c13bc25d17b509d612e82c317c1097616386050c2209d413b85fd04b918461348bae8c0b177c5df45fd96fa132c5bf40079a62001c69945f99ad600146b645f59af21e546bd45f39c72229471d45ed9d6225dc75945eb9db627f476c45e99df6093c77e42cb9e06002478242c985862f9416585df04c62f0a161c2c90bd209a416145e98bbe2f022f3cd5f14c2083c6ae45e593de16f435045e3818204e409945e194b204f401d812e8bbf2ee428b8bba8bbb36a46de8dbf1b5e36c46d18abf1b3500ce25b8a4f0065176e4f7867713b91766101823703c5175e3a987cc8bab1b7436d83a883d7000411681ea8ba7075c10c45d1930625a44ae41eb83d6078a2e7c95f163225622e5c4fd0d5517262de86a68b8b22e42dcc96f12b9164e52e85011112164a2d3c1d7039e23822d2c52f094e12822d1c82109f213ba2d0c52d0a5e08522cfc7910b3b25b44ae459b93e21a8a2ccce8f073e3a422cbc1c50336164a0b2c16f02ca1a8a0b9c10b043205cc0c386a28b2b29643238169021608622c9ca5d0b162c7441e458f91c62c34472458d8ada1bb4226458b906a29720b4ca590a3205a4323456d8de21bd41d4456b94b21cac2e685188ad301a410b45659bfe3804257888714b915864ea8b1d13b90a4614682908abb256457f89608ab708341c24557917622f410a45358ae60484294c57f0431149e3cd879d042914961cb8399042d148e1a6834b042514861e283cd14d504862b981210add147e41b8a5c866f108419b84168a3b220c44482188a37220c43f88890432197c53645198c86296227aca6104020e5c276c38f154e0e22275c20105da0b3a274c59b0b3a29b2273c66d0cd629b2272c87910e60862271caa50261137e3cb87c489bb327465944db8a161b4226ccae10af1135e2818a5c89ab20fc52e4477940611da269ca59026a2a9c09744d1889a1f1a231c15d08c5133e2d985a8899b15042a2857289673b141218ec6895f37fc1718e00894b280c507844c893f374c6f3449d8bee265c3c884888937391c1158e488933265c4b144979dca125a240c4811ddd125e2408eec8917122c52e44958a8215142498adf0aed12362468a56892715042a2857489232294264847c891f14b4277448d8312060430b448b85622ae4159448992ba2cac4ad44879d1e0e6c74844858f8a2c543e1448390ea29b2240cee9048a3baa22cc82508b111fe51a8a4a88fb15bc575857088f3114c36581ff08ef283c53644738d1e1a3410a44718bee) (ReplayFast.packedGroup 6 0x2114587884b8982265c3f948498f8e2c243e448458982265c3f8483f8dba1b4241ec3a904321d5412d483b87260f8c1c648398dba143c3684837913e1454264856e901312c43e38809020a2b8c2a948358eaa204c3e4483389ee0b1a418c08714bd20be46f818111cd20b636d86d29057062c0b886d2905315e45748572904f25b440ec7590f8a037c3e64819896215fc2a948178afa14342ba481594ba1d644fd851e901f12d44be87c48a27144c16343dd87ba0efa405c88f096a202a406c57f08a1202e28187170a99202608280df0a9d200e35081290d4d1ffe2be84fd0aa11fe61e78a570b7a25fc47247ef930625944b047e9887611244ea47e79306259c4b046e794ae0454550811a83e729740f982dd05691b8e1d486e70dc515ee285857d0af51f8e25482628fbb03bc109474b8e961d8434b45958fda1fc40ce85948f870cd419982128f83031c32547bf8c0e265c4ab47bd94c2032c223866b0fea1fc410783fb070904de09181370ae91ee627f857d0aa11ede47388e50eaa16ec10c41d391ca074c46f47b58b761a8a3d9c74f0d2d1c2e38587b18bfe1c1a0a4ca5d0a021a940aa866c8287050c0a483b88f5b27bc4eb44e394b2138c097433b86720cea3d5c1e903c51e9e10481e28f4b02e408c479f83da078a3c6c139027a0ee23c5c0c50c951e261a48347042504460888aab02251e1e09c813d042d0cfe19f87858842105a3c1c7b90f7e237a276c4ed14c118562ff86148f0327b445c89d68eff14e4163477d847e0904109477b9182230c10a46e3889a1b8c1d4477991821dac34b47779c1a383c2578df30eeb37546ef472394c2111c06483848df33a4c2ef46f79cd239fa1bdce5b1c5e0dea37ace051c311bce6ed8df48de3376c6f746ef9b6a372a376c0071b3d1bae6c58d9e8beb362c6d2437986f217d2374ccef1a051b966778d088d8711bc66c46c19986336235fccc319bd0d8e1b18cb284b3096464746bb98ea323a31ac259191118c663a8c888bf317cc74a86f91cf917ce2f686f91d0117b62f985ed0dee39722f9c5f31cd517b62f5837b0dea38c22f5c5eb0de6386a2f5c5e70de2381a2f3c5e70dde37c22f3c5e70dda37722f3c34f0dd637321a7c2c10c6236da160c0070bf23682003c5e705820d3c0038d548bcf179c6c642c18bd20b043748d1a8bd317a43728d048bd3123c3618cf0891f11bc3608cda88df11bc35f8cc488df0d8c35d8cb486c70cb41b18c9e865b09641968c8a84b30b9c12c8c7687ff19740a98634843b209427b821d0d0a144c247403987fe00e20ddc46f0375097612e872285370974601829b0bda306a173c25d05ce17a460244b3896617aa382c4b30e091c0638087048ee73a3475047719d163a823b7ce8d1d3d1db67458e9e8ed3398c73b47679cc639d23b1ce2506fd1d7e6fe8e128e9337ec70947479bfa38423a2cdfb1c211d0e6e98de88e8336ac6e0473f9b5a370239ecdad1b851cee1ba8d968577343c15d47399a220aea39bcce719f51cd66728cfa8e67339c67e47319976333a005c00b19551ca60058ca88e47300c173425d8e4609745ee472397b22fc2165cef305950dde77882ca86b33bcc77b432b9de23bda040c08119250afe0408c90801702040058c9484eb0afc63c40818e460cac1bb8359010209d46204723857e31f2384c2bf18f50b2e77a82ca89033b9c24045eb9dae17aa382ced50bd5194676986508e073b4432844b39d5e12ca380cead096517f675585fc8dfb3aa42fe45df9d4e177a37dcea50bbd1be673385f38dee39621bfce3706fd0df671a837c893738cc24d85f31c81126e24d8e4e8def1bd437b8e2d0be638f237bc49b1c951bd670b86f39c061bc66f686ef9bb21bb66e486eb9b6618c66ce85f98bce36221bacd5b06e90dc66ac837086af355c1ab45f59aa60d3a2f3c0070bea17e46a885e71ac117e62fc8d6e8beb17d46be42bb9a420aea175cd1f05d50b1668e82c486f3346416040078dd20de40038d170c62349a003c0071a691ba668086e599da1b0e66b86c199821afe65886bb99360d8e643832d84b231ca173cc19053509662f6825906c60cb461c8c1705cd096612c8c648bdb30042f4cbd917d909a65b7826887032db413442cb87020b2c2f48f0085970b2c7844381870217b42f48efe8bdb0b2c78344b389663b0c2f68eb8896712cc76645fd8bfa3b042f68eb68bfb12cc76545df8bbe3afc2f68eb48bbf12cc764437f86fe17cc722437f8936394a1bec37d0be6390a1bec49b1ca10dee1bd85f31c7d0dee24d8e4c86eb0dd41bd85e71ad10dee2fc8d7686eb17d46c2437186e20dd42f38d6686eb17e46ba43718bea360a1abc35706e2179c6b243718bf235ca1abc5f51b010d3e1a783570bce358a1abc5f91ae10d3e2fa8d7e85770aec1a786311a5d0d3e0038d3c85d70dfc17586311a590bae0038d3a858b0df416286311a550b160038d3885830dec16086311a510b060038d36857f0afc1ba8081187a0d5a15fc25918d10a6e14d8371069e0bac61d429b84b2319a134c2c50bbe09a4160829b057e17f2313c8c30b6a1a042d445a5864e149c10a84c50b49146e443851a815f087c07d80c5015d15966ff8e010aca189a127c24f146228fa30eca61087618722ecc0010bb11ade10f8335016a02ba2d1c21d0a5a168a359c21b0b49))) (q (q (ReplayFast.packedGroup 6 0x29741558ac10559293e3bd87b2949b223444a8a6c8eb729744f8875a8d07297426a86828ebf0e044ea89db1b7e37446dc875e84eb21746428a5914ae31c44778275191a32822f9c9d513b609a445a885d0be51d8e4ea876286f7276c4ea837a8df30e0437c46fb87021bea2f6c85d13b6275413488b50bda3a1224dc9d509351c2642e870886f322d41bc400790ba22d413480071b490d5e45a835686e322d41b8473b916a1cea15fc85d057d292e42e827484b309a442e82588103217404042c190ba22d413482c08ddb09a442e88b50dd91b0e42e82690d85123e42e8269091d179e13488b510ba179a1a7c26910ba22d41a78dca8c6b09a442e86348bd3217413485e886c721741348362865b2174134832c85cf217413482e6819b217413480cc88df2174134846f19bd1cc600587308e030e0438044b3870212ca382c3810e0917f61c085fc8dfb0e0437e476993b61da23b3c9db0ecd0df64ea837c86ff2754713837e9493276c72f4a4793b63982277c89509dd2916064864a945f084c1488209059903f63868a2e806b044c01a811881f303e407e821294872a6c0d846098a5e18241314a4194ba0854516874d0a3d28de29786090fc512ae52b83d5022600bc018844a894f129c2558a57079228da4b5c96512d629b251fc0ab097a14d251ec6dd04a528de0798112945f1c9c3038706841f083c530466d8d062c243364a2d903e208410a4a2b87d6031c0954a2994ba09e41dc848a944f08b41198212944b1fa434547bf94761efa2c2cc150b0a304a511c53317ad288652e8dd7095e23f250fc77b0e52085250ec0ff143707040d84a179d3a39ec7414a1394ae129c508c7170c31283674789ad1d21282e134885d065a13741b186571909281e52c81c1140b032c0994a0184e6368c6c38d8e8d9b1204381849713951a263668b030d950976392868904b927fe3c78793042927de36e850b0d9d27d61d28a6093e70c7413c82cc938b25b44b0472993da1d4446f400b90ba1ca44f98c8313ce271400549f3857e002a4f3c8ef18dd276e72a88d31cad217661a85bf186d0e065308ebd10ba24ca134c269096e0e024eace2b112e38a24e5cef90595271613a8080938703cc4dfc3e9077d26ee32b8c70936f298410683e9070926c60438a5e935f047c08e856e84cf099c53049ad925624a410c49ab81fe04044ac47a582721e924d4c5170a2a0b421fdc3fb07d625824d3c20105ba1a62128c2150b6a097c10a855704a126962dd89a38e9e237a4cfc20d063a0b5a4cec57501ae15ba4cdc2190f6e1d540eb87cc9333285442d49958a0a140c15949918b761a8c0c588e0931f285422482d6931b15fc258881913172b8c2a7483f8a1620fa4c4c5111065261e2c0858314d926162be850b0af11d6e52e875b0a06147a26acae509a926062828503091525fe0ea81cf0d0525e64988ae30f6925ce10c84bf0a6925a652c89970992097c2ca49678afa142c2ba495f87d60efa4a2c7cb0f9a12dc4bb81128d531444354494391a225b44138912927f1c5c25a844a8013283c004493b863a265c4554933932e29623dac6db0f6924c636d85bb0d4d10ce52b897d0b7a10ca497c91914b2032c3fa87f709960fec095492d8e261c64226424f92e2093a48dc1ed122924664cb84c90fd9245e3e381cf0f89221e52c804114b20fe406580fd0255170610a825f0b82221a0bfc6a102fe1a9248ac20503c520b625f858882cb059441645898a2a11f2227c44f14b105be0b786448b0f16242c38a6c8c430c74310486b875221ac10c475f9b9e37946fb875e92270ea410c87550f9922b645687cc922310f420b490f941a0022327c64f04310ae615c82b709d9243674d8e9d090e39e4741490b846608b446249098a1611f2483ce831d2d241664b814f1931240e32b8c850c612406213847491ff142c22948fd9bbe23ee6f98e0889b71a8c57786a485370ea42ea84da84bb144436540cd84ba033414d48f980c21e1a334cc970cd2326247bc511042909de0b2827691eb254c4a689d691e73a3c4958e9091e3297403082e1091523be64b8141193123b66ff82f31c0100ae52b82170f0e00ac373484590022112443c2a9110d04a652e81290a02166a475c32b06ed236664b86651931233e224843b10b516ae19385aa8a3b233c46441559bfe1474700412982aa04a433648d58da205bc365400993260022468c8b90eb225b441748cd84120e12465c5c704ed23263a68696872b0fec52c428b94c210bc1ca828a918f08ec11a8212918b057c0b0821291871fc458787f2917f12fc3f8449d92ea127245bcc970cba326245acd4d0eba353a459c8b912da16ec20645ab8b5616a2458ca150a2a12840b786d090b7276c59589d88ebf1d7c3bb87631c421d9c1be885a915f145c16648798db221e2449c89314c122b656e87ca9157229426487f091531d6412d48a78b520852449c20909d922460c086a6911307241fb8032910f08542d685a890ff08641ce887b8eca218243cc6df14d921d66fb8e0c90e70ea410c87650fed21ae3aa87c890cf16d410a48638c32037430f485f819e1b2a42dc76d1cc2216c7388e871d350b0e161821690bb3aec1fd8ebc90b71c0437e84810e060cac24b837690b31b7410c48578dba1a4241dc83b14c1214e0e48a6a909b08ec11a8324908b) (ReplayFast.packedGroup 6 0xb3233ec96d11cd0a8615082d68cf719ec33e821496f7297c2308b3485cf16141734b7994be2a6c1824a7994c21e241068a7896ef1e2423f45a98c1a16a2018c5530aa2194c018871b02250bce03382f296eb033c5974b7393e219dc4674b7185c2019c23d4b6f858a33cc68342f385e611ea560c27b04250b3e1668ac1059d2db65108ad2934f0ee44d382d300ce085a598c64316612dae156804b05692da652e850316d1032606486b6858b1da416243758ed20dd21bcc76906f10bae3b482ea8e731da439c42bb8ed20aea160c76905811bb63b486ec869f1da41a74b6994ba27c428f49e393c6261a5b3ca5d042e0ee40f882b296cb16ec2944b63888e01a41684b61841e1fda5afca31146a261a584c503161120de0458533106d23e615a82b103e223e25aec41b083e04fa02cca61041a187402c838488eb107c23a4b5b841229825acc5cd0c4d2aee4cb8aba872314ec0e9818b043100fe0658390806f00dc01f82cc8987132c261812a80930b5c02482cc96af10ec22489dc96ab0a44109877d0f4d2d4e44784b50a992d464f8881b13b12d3e298870d0e0d2d3605280a114b213245974ae5917a2b925a5c63d19ed2b1654689f5042d29f664b866f1931218e4fa8a7c8c3f218c562861e906f1cac41b4a958e362a5253eca8d14f92d2602c838e968f1c6c5a2c72f03612bf638d86a090cb29744328afc8be3025405085f10b6617344534a9194c2032c5484b0b872a2c2a5a1c6810d0a08525a0ca59038203fc2004b3f8dbe1b3a3b4cd150e36344a040c76901022abc646408181023292557cc97193232145578c82967b371c5838dc4872b0e545304b3b93de1a8229bc5370fc5229e3bd88a6967319fc4f885030b7e1c34350440593fa10144ee4b37804e046a0fdc1fb03c52c2e530843d078114ee4708b0b11c914e629c853b042904fe09f813b14d52b2e530826707f208345658386961327c438b868116112cd652f8279063a2bda599cc710d76295c6508ca311de320c3184af794be089c57b4b3182fe0862597ca5904be1462596c7250a6215d2594c72f03821b423d8ca3b0e4a14c43d84b2794760a8c39285310e0d18de7048e0b0c6e37ac3784471932e11c2241c86d09052c3639085810af12c1e1498a5e95fb1d5c34146b3813e1aca57bc30b06092bd6516869695cf13fc2be85528b130d0c1a289a0829b227c2c44145828a05341dc46b3864e1aca55ac3b908f52a5654a81b08e6f27b44ef47338e6e1ccc6748ceb19c22ad46694a9d93de237a093c54f024e1532523c00f002a0a44101831d0599277e4eb8b0713bd1d9e5ff8a23019917ae08280d90aed0dfe1bf85ea86af0dfc3b342c5858a0d5a15fc2bf19491da60408ca68bd7291c3b4449b948e39ca1bdc49b1c0a387a1bac37b116a09a442e85ea86e30dc445a83751b31293e1b88d9494930dc46c9449b893629221bece2306f926860468ae6872b26841ca4a3f8aae2bda51bc01315e91a5e05186969457028c52740fd8a6203f248dc2350502246a455c88f161903be05880ee8f4b1e9452b429f815228fa037c0fb1455017e037805f053e0b5a28ec7970a391fe618e88aa8e3f14c438f85810ae51dfe1e387f88ef3208c3bc44fb8cfa13ec3bf490f866608243cf461b94c210f430d4237846e2bf23d5c799146d08be11783430f5522767478e910b322a723e0c3450f8119b63368a5c89ab227448741cf839e29740ea84d512fd07ae199828d041207aa031c50500c51aee38486ba964b09e44cf4b2192ea245a58ac75912da1f12589c08b14bd2c461a1834504252c3e33f89d6961b140c3ac89fb10812c262d886a0960b0d045304b038a062bfe38b85e495fb0d0c48a4afb9c420df257cc4c90a312bde10a825f0b9a19cc5724af58f122452579c81b13e22bbe33b899895cf023c1094ae58b6a16a251bc4c3146d2b7e26187e28c13130c3044add82c62442544c67715112b663c2833f067a084a34fc69f0d41294e52b8ab914a618042ab480f8eb2203a3b1c7630ecd2b5e196836309ba23bc6414ad59c122b4e5248e1d09352b464908e909593325c0a88c988ca7154456c85528c9f194c3274ac5831208624e5ce651cda3a243b987010902272c24b8703142f285c37e46978aae1d4434b4abf9b5e2afc6d846f58dea0dea3f8c4c90fe1119e2338a5e9507295c08d8a8302312b0e3688af30d9d2af607680f104252aee12f8956957316f44b788de8d3f2c0c34f4ab799a618f466e8cf29423295c25a8a10955329841f5838b157a0e32552c08d0ef9178e2f18a588c731c5c31c462f99f218bc6698cdc954709f421f83369543080c13d879e953f0d0c3d34a9d874229aa54cca57036a045254bc03d042d2a4e5238e70952329841f58384871b29841f5838c951b0e8c53047c181f61f0246ec5bf11b92a2e3458a89942a2782542c2d315760b42540c7250d9529f64d68003042d29ee00182ed042d29e6063838494ef27c43504a7593de2782539ca5902622a140994a7192ea258a537c96d1335268e10a877b134502de05b89ef0d4129a62df811681df02f4077864a94cf18ac6dc4a65911e225c52e82790609056e64b8c9902a6056c10b45298afa14a2531c57315ce15da52dc4c90ae51eae13d82090f55295603e821694a7295c2de896f0c31294629985508557)) (q (ReplayFast.packedGroup 6 0x25ca06ec6351781035e2638262809b140c40a4035911e1d643e24031806219dc29984a707560edc45c89ed160e022c01a8a5916060a3c3c088f510ba24d456f8a61173e087c26480d7033e013408c872b130a262406e8b9a81af2964264821f0a660ec41db872b13120fb406b8a1e81bb08543a5865c81af033c2df864a806b0ec41d583b5076e0ecc4af8a60806332fc39884a70cee2c0c6388a4b01022ed46658733117227ec28185331cca0ec41d583b5076e0ecc1ca8585178e29645308e7b07d2366c2648087011602340478beb17fe1d9c3af8b331766331c317873902de06ac0cf8cff1a160bac1b88031076a2a7c462403199a62adc395863d0f6a20dc4c286c11a0e1ba46f582c506f21e9c5aa8a4f1b220c9410f804d1b4e17747678031006a046439e8bb11c2a02ac3ab8743141a055406b87450a322e6c3b1866102a619241ff876d01ba37541dc81cb0a0627ec45c85830e521b7c35a8b5f0ac11ca6129871908ee15844ec895115be28b20e5ca6300ce072a0b7c5330cee2f1c52c808f011a022c0438a6107d2132425388b913f6140c1d883b707660e540b7872b16aa087c018875701ae1464067864b0b7e2ba449b81d28397229423d40d792aa24e447381d7039500c652c84c9130a0eac1da83b707660e542948973043215e44528511060a149c44b894301ae00c42df87288397072c3f9416f93f6140c2dd817f0b361c6c3868b4502dd2f1e1d883ab076a0edc1d9895f14c122d6259865111692f1647682171bfe0bb47004bc392da1e444b14bc189ba26ec3af42ef91420bba5dfc88f075222a24b9c96712e52ef6055897281bb366c6c885dd1b462ec45338de301b92eee110878694f737fc70088ed14f6055227cc4f90d512ee63ac851e972f1c6c0d84ae98b7e27b445c87570b4e237456bc1cb0fed1ca645c89390e52097a32ec65d0cca0862424c0b3015a14a42bc8ae112cd1c0e294829f097a191e574857881bb37dc5db8e0d1bbe1c0a06bc0d70aa6035406e864681af035c07086468bb3149c2ec44a7894e297a2ebc8490962175a4a5c221043121764a5895113ad061e4478503089612c40bf8145172a1d4c3fb81c5108105be0c3816e894f2984253881f1042023c046853307620fac5aa8a59043e097c51685271395129e28189f1011614cc42e83ab076e0e5456b8679033e216c47a8a6107d20fac52c84c9094e25445188b9f0e5626141f685950c8e1ad4362889b09b62c3423b8649016a0462253ca6113e2217456b867911ea067c281853313ae2e5c4a580b5094e19d41544b9f811e02341d88b5495af27c442e8a6107d629643958ad6972f023c04683b116a92e463d58a40967b223c52044a7898a129c1314ad787d6296426483b715ae1adc06783ed12a625344ef4ad7811e02341d88b548ca7194c2a984b70225217642e8a5e94471314531485d90ba2982340c6810d0a290242eca2302d6105442e4a23851e0fac52c87ab011e023444783b1076627c42818b9f16aa087c5208a2d0ce906ce0d981bd03611bb637686ee941716fc08c47f78fe62b843fb49db93f625e242ec85d134127560d981bf0361272e26287e28ceb19d435448eb895e3752403c6dd0db621e44038218916b120424b88ea90bb0ed41d887a714c1176626387e2852b0a542ec47039be62bec7048a9315a63a1c7368e9b1d061c1474b84810bfa23ac20ec703092d106620c841d14d51da6281880b175e044a01bc1e3006e084a3afcb9114462b5a1bacb3d14462e441ba45f9972e272a2f9cb3d172e1d7a2efcb911446282a1c0cb9114462cf43b485f284d32cf45c88a230ed20e0442e89db13aa22d413485f90bbd17b659e8b9114461da42f646ef967a1bba003cb9114461da40034743967a1d0a24fcb3d093d096651182588ddb288c5c886ec8d87288c5c886c2891f288c5c8848e8bcf2cf45c88a230ed2179a31aca230c6917a65118b910bd10d8e5118b9106c50cb6511832c819b288c06644dd97221372237cb91144611ba398cb910e61002e5c8800b19763342240cb970901125e5cb8496976f2cf46e74bb5972232e25d9cb91196d2ec659e8dd08933181c4b68a3b11721e4424c4baf911e12dc2a64815911e20525d6c4d90ae92eae1d488c28b1b227c26287ec875b16341d6844c90b31b6c42c4817816a192a1a7c531113e205c4b942c197222cf451182c10dde2afc1a746cd972e1c143664ba9958a08844d64ba7810e297a46ec5bf11c22c8c46e4ba5888e2a425d1c5b515392e8626481210b292e7e21d8784973b2e44511863509ba279c1b14b9b94b213244cb86468dcb1b941624b0f93de2c3a5ccc3d5022525664b688b912b10d8610482d086530ca4019435f86be0d8415640bd91722712058c0bd0162192a55fcabf1b352e5e5308ee108923b8a317cce30c5d2e563fd880107522e4e27e814588a222420a1c143028a025a448c55115b61552164c18b1121019e28b80670af104161648105162e1f2a075c60b01d62962228c6a108a21a923c5c0b50f152e466568679195d2e3e0438a5e888b111401947dd95263a1a07bc0f70fb92e36374837897171bc437a4a8f85aa2a3c16b4b898172045a5c3c89706092e165118bff0b0a0cb2173ca2305cd2e0e5248da69703297444785030b151e5e3cb879904292dfe1098b7d80da) (ReplayFast.packedGroup 6 0x286417749158bea18ac5cf44979d2e125a366ce8f10c63a422fcc49b0bf23a1c2438e9b0ee61b3214cc299122923e652e831511f10046008800d14f11aa605180930d51272e0b5801116ed1c3e04f80a515e9129e38784a68f27299452f47398f2614bc4e545f1814a1a342f843718e720dc215dc2bb06e11cee39c873a946f0aec39d435989020d62195c48106551d0e5d8874294572ec46f249c59762378a15fc2bf176902060408bb485d73434175481599462eca224c44914c1136e26d88148b832d0c2e049a994aa29724b8cba514c11ace04986b28d2f027c34b491b801e28da487c09f145519d619780e90792257a0dcc71b037105be339816e820b13dc33a404d809a297206dc0db0209101e199891a868b101c53040ef868a03ba037c06f14b1147640f851c84f709ec48740458996011231bc63714412486409881110f107de28a8a8083c707dc0f1434f8e4a0d3a47dccf30dc91c0e0558702916b25b43ac88de910b034c10a487d8a1a1a42323c5290c8e14d226ec4dd0d7d219e37e86fb1169046647d837c822f046453f811684eb09d45d9478596662eca08dc5cd02351a062df86a2876718f4679414983a21a040bf814884ef296464288ef058107160e287f68237297c08d8279009905ce1788b908237046c13b8a61072a05ca126ca3112e21c64277417393e219dc52f888f0a06216c5078a0316e6295c4b687590e6e22e456388ab12f228c44cf87910b3e0eb407587cf17a212c425b87f7041e071416b8219166205cc43e871b0e2613b45ec84770282248434a42238a5216842a941878a220eca08dca5f023609e4026411b84ee19dc46989f113ae297c5188a6106d20dcc42d8a0f14062dcc1ca85030236297c563899e82371e441d6811b14be29643fc8ac705ad046e52b80e70f22223c28188d313e2021c046808f0a661f0c40c81870fee22cc38d896d0eb22b1c12d88ab081a1f3c0e285bf096e0864089811b04420934111878682e72964264872b05e2140c27c84910a4e0ecc28586c50ff21d2c0b9427794c20e5452f82770f0a0d1c1a489a08f0b295c2328163051e223c281879113e2219c3c289430eb222e445589c504b622145188a3513511e1621d8785009926a64e783ac90cf02345e38bcd148a03242df896d1172103220cc885075909de5308a5f14ae2f7c5f085030f220e5433a82770cf205ac0b68419041e08243fb82130baa086c28e88670b35106652b8a6114be2f7c5f0827702d60a3c21d89a103c60c0456382d684ef140c33a8465051e10ec1ca841713e229041f18aa707ee119421d828f0a0619d420b89f11482039c0438677111e1e44299808b011a023c0c3871b14861cbc13b820f04121fdc4d085d517c62dda13bc46501ce275421d828f13e2105c5748277114a0c5c4b38419128509de33b8503059a0b5c28b82a7135209dc26c4be38b7e166a520c88f14b21cac26487ab05e20854520851d054e083c34c42f194b21cac1784be1868e0d244d04bb98e561242574c43b09da039c21d828f0cee27c42818bc70a6602340478bb901622ddc35b85bf15d202dc2cd871b12f2216452180030e5e054c4b449a9839e220c3fb819b0d051a6634c82d71352229423e4bdf851e10ec4cf8ac7809a2b1c45546519172271224bc4b30df612043288359092e0b2a5eec31714d51e2e072878a89f7144427d47cb8ea61fec3e548c98c1a0a8c3cb88c8875b0eb449686a497b7261c4484bd993f62f5e373811b0b7e237a5eac71b14a105ce0b9864491fb23f45694bd389363a1a5e8c08b14bd2ede25f8a6294cf299c5db4b4d9b462e7a2e6ca3b072a22e43c889c485e317345a642e99bfe380417482f114d517ce6cd862b0be52e6652b802f17312f3e13c809705ad2b5e0eb8ad6979b03c4076829117822af25e5cd0b05d52f1e0478291178d2f267478ac51d2113664b9852909b12c8e6508bb292b7256c5918956978f02344d08bc1944e1e9a5dcc79b0f3a1e543d38473134213e410f852696ff03b40644b7d85222dfa39bc8b90e6d0a5e14b8b7c973f36e45db4a99805e2a625cdc63109b9188652f828f0c42297a580cddf1be5175e44785d692c32574580896096bf13746644b5597fe16142374b4589ba1b022b4c279077215a2424c50b10912c0e328849695cb09e45bc4adf8a2e15e2538ca47134129564f68bb8943f1d6433e45f39b4617ca505ce831bbe39b44f2cdf315a915a616b82d303fa15a24c4c9ed13c10b1668382c492d30b5c0248a5492732fac5ff85850d851b3637e86cc8ed3080c0f145e98e1a1da21bcc5e906f124de10782cc8baf0ea42eb48eb89621f1a42ece8f17523a4231bcde11be618dc4758e08902b1a94351871b14151bbe3ac896d0ddd15b62b683ac852b0a5410947b18eb225b44fd88de8f0316d43cb46ef8b7623a2375c6eb0ddd1d9e434866c8e5333a43708cea806314cc018414982920862374c2a90ac11aa623986a88cc3227c28a85748cbb24ec0ce89188bbb279442d403194be00c452b808710150ffe1ff8214898f1e4453844a78d161ec21ffc21b0b490fb63ac858a876f16f434f40318062297a06ecc8301ba29621d9c8a514b2097c264872b092215ac285852712d10ec648c819d0a690eae28180c28397065c48c416f8c061734572415587521f3a0a9c8a50642)))) (q (q (ReplayFast.packedGroup 6 0xfac0978a0709961b3c0c588e30eba08dc44f87ec826f04dc44b81fb0b6a1e1c1108ea307d6100423486430bdd04de503814d1d460c2c44b858907d610044bb808b012203fc44f892b0afa04dc60f8576829b2ca4610408394ae0c9c6128a57096a07ec75183eb080225dc28a80ff0776133c06786ad08c6063c0a68a57096a25dc231871d02ae3a8c07f80830cde284c0e48a6b048a1354268414d8262132c0a643bb94ae07ec75180ff07d62ca4611866f077530962e185aa8cdf295c25a8ea307d6033c0ab8aab051219bc0a38217044208643c889169847281c610c5090d9d307e39784cb025d24ae1d4879111d620f22f7c98d04310e3636785ef02fa05e4495838c8fc702b4054818b0722238c4fe875d16d507ee0f381fa8c8725dc75186430fc60c9c52b4c1d95b61f2259bc787042e2cdc0974a138276052c14447e39422190e33a87551539025652f808b0129163627e86428a6f1e641518536898729343e3409594be3a8c04a8795047216344a38738812b297c7518a611036297458f8b07104602547518c1f128e1ce204acb79112e0c2c3cc8c270f32297c75184a90b121eac52c83eb080225dc3e2875d01fe02542d082371342031c26187ab14b2031c75180ff07d61e6410d872f184204cc3f186b3129a254c52b81091845130e60e84cb01a6130c09881a30f8216fc0848a12983b268475185890f5629641f5840112ee12a43cc80950b42086c23487e30d6630744a6895314ae30940e086771161309e2c689470e71309652c80c701fe0fac09981091847272c2ed4c2189961cbc03789a0983f307c18e8a5e983f1e742c6490589de241260ec64705f22e1c48b43e58e5e07041f24c1b89fa1a42602c4e3026600f46024aab826600a4095412d8c76026e555812c813307dc04c809b019e04aa5a5cb4b0f0930662de89ef03a52bfe159850515fd305e2de89ef11c90e661cc85550a9e141444b82ac982b022c52f4b9b92da15725a4cc8314b2295c6378657173521de5a48384831306240c0828890df21bc43b8a6c884f2974189842703ea0ad2609c46114bd1be637b86f888df11bc1624a758cfe29d2539ca590f0e085c0608a7298071e1c09948f98b7a2a72409c78d11f12046107876b059d0b2640182c904310abe4098811055d248635289211661153638d81b50a99012e025804305a5214e52c80e710a52d2e3848a59190a323460143b7998e338c5a542a18e2e0eda14ec29d05413046281888f1081303e18e820d009125c64b488b916ad11be1738709191a2c8c664846f07650d0e5308209068625c2206c9770819303625a897d0c452dce4478b729713261c5964905930e153a08bc11714ad17ce6f585f28dd7361c3754509819e04ca22dc509058d056e64b8c9902b6295c32b8a59120a116a4b1c32712c5240628385768e23295c1dc878d1711093e38889e9049d0f4e1e98900981727bc35145f99cf617e45304c09879e270a52ac3c913851a5e3cb86970429040e2fe810314aa3a62603c0f7079e0efa409c87910260aba2a5c88f096a152a020c31d007a010414889688ef727b43bd89d688730c8c21c845c89a31e44268463b8e5e18ea5ecc28d17b1301605f821690a704fc09941bf837e214a576c8790da5203e447880e8c3f187c4724907888e241a2b8c57715da15c2483c20d007d100607f890681f703ec10980410801241e23483be88b7051c10b439f92de22e446f426f87420e7c53541cd8886073422d426d842e09bc01e826c8207298473d8487120d03ee08180fa8c77033c31d812a9807240c4f38b2280b3298421d805895a32b447474437886e29aa4dbca61087626da600c3cf0711240e35d8b2312062052172c72505c90046530843b002103ee07d8212951722e45454bfd99e60baa5e0cbc104252fee36e85ca954f292455348a78b8616bc4534af5815216ec57a4bf992da1e444b04bf790422c9a5fac4b10afe153a5f9c5150da12e06392897292af27444e68956803300645f94b1b96362e025f9c017003600aa5f8cdbd0e8519464e6865097df24e45f34bed8f2219420aac8b9103e2c7446888b50eb2223c0ac8a2d0b420344573815497d314cc4244be78c7a2e325f2c6c30c7a2e3257ec13915052a6654c8a5694d31b9c5348afc97c714cc26c4be188d2297a5efc7590f9d2f6611a87688dd7366c31586ea900f0da47474805900a201a242c88f0952121255bccc7156d0bc63d582f104292f363c885d68b3b1e5c2ce4299846a0a625b4c88f16d11b8628586d486b30d6416546738dc2136a2d6c6db0ce616b435144c1875213025dac5110add211e107884705ad230e41c88c28ecf14043b34bb38116297a381c0a90e050df6704837c976314a44484ba58c6e0df25c8ca4f1b4d130626087f296ef140c386817e852b148c14a48c3875221cc26088c289d330542748c1296e713fc434884085ab145c16a4b338a061c3434f4af58ce22164355432b86560dda14bc43f052d196e55b82c48cb3196432d8a6c95d314042878690958f03343184aa79b4e29966de89c4943739bc7418e9d0dfa12cc1958a6506ed1a1e0738a1a8b5322f434385af0b8616a2540c671169d29fe264872b029929e67378e831d3a1bf425983590596299658186fb1d2e3a642438a559cca1bda520cd87122928666fc8e0c85df) (q (ReplayFast.packedGroup 6 0x2ce430987530ff611ba011c817008606ac0d7851914be0c0c0118a61089217a42ed402394be146417f8303035a069429e81a10b5e19fc52c84f503e6297c0438a610b5e296427a867f0e1a14641808303011a06b40d2853d0342141402588910ac61c2c52b80630f0e019437384d30072092c01141f38e4a122c1708a5914c22d3c385894514ae1e1c269802714520d7c3d2404394be022c28c82ff06020c0c0d681a50a7a06842d7879514c2010c392868b0a6e006c010800503e60b743568201145227f423d898f0a0a05943934537894e295c39285ff0f0e14da2ffca570f0e134c2ff84cb042e15bc3d285e30a2225dc30348178b5e2962393c5170a5215d229bc09f09a6132c29b4043802e00741708a29008611ea303c2a907f517fe373802709a517a621083a68a33297c2f48a5d0356146430385ff14b2295c5e089a104f6298228cca5f0bd229740d681ab14c209ec4d08bdd1782205c52c80cf0e4e1462602c60f0e71144e412851298032f045ee4bf7835617fc1518a5700022f044d0405b884209f402d4bdd94ae129a02dc43f082d015e02d805702692f5e52c813d07192f0605a847f14c12ebe0f68bd897570c743c941f394ba09e40f94619896a186243ec57d10d221f2309c44b0c2612aa2f4cba7175606b459c888f0a7a06844f885e90cfe1c345bb89770f722f325a9cbaf16a6044a5ddc4a916292eae59c8a5f175628ec3f14bab8356181c52c8bab134207ac5304bab88fe298228cc4c90a3129462818a50973b321452c8beb0b0a2e722fccafb15a60dfc2fc4b7d896212dc10c8bbb17ad2da61068a609027204c08a48118ee62042466c8cd14c107763f681dd0fe92d262238a2e967729643c68134958b298410b84f504020e3c4f688b9158a287a59bc89f05c92c9e53083e9068218721d3c43b074d0f064cb8a6114b208241e04b1f8f22203a57ac0870122202a574c0c706892ade2a5808714bd152e40587170a062bac2a5443994ae12d421943ef83860fbc21c4a8790b20e745748218826b29640998a870269252e334894b02b52ab619284169533058c65f8ab694ab22e452a488194ae039c54c469393f61b7c44089230d251396272800305852a5e4f885030d492a0610082dd05a1187e52b85bd12de27a4193861e93f313f4277497b84fa275a3bdc81f0ef513be129856d13f225ec2774a5593de1eca120c241047e29543be4a799306264c43c4a55818e27aa502c231180d23e6118840087e325f447c43df87be0fc453549eb84260cec40b451994b2265c28c48bf900222fa4f4c5bd12de074a25dc9fd13da24441418a5c84c712ec1314885910a295a4f1c72f0a2a15ba4e5cad3095e38224d8c43709fa0ea22edc8b90bb5262650a881b11722622365c0cf01961b2a4a2ca5701d6181c373878d14b11f362238b7c8ebf13dc44844f394b20fac5024437983a1f32215c31f0065045e21584368173295c05c8139022d0b1e2798507058d177e074895e81bb0b9c06e44238bbe1d7c52b426b914a09ac21142bf857e325c0408a4b18e231bc5568c98920f2cdc52b41558f2205522ecc0930bb1240e3458bf691db301452c40fb81f62962456c29117811a363458b2688df22b44a243e58d1a0f921b1c36308dd130605484c0918302ec57a46ef93f61bba2d7c67f0b5d063e052818e8a6f024c29b440d87921032127c895049d229e1fc8906910b08a460047678ece2972419cb6914b9204653c8a608fc71c9454041678692059c52247b393ba2c7c4eb424d93d60932177c72d05dd0a661a38298801b00344e542c3858637fa38ec9030f0919ee5ee8bce850b183c151867b09ee0a12383c01b002e056a2dcc5f70b71194e52c80e7140d15462a8871b0ca50f061ca8a61088e0f02356ca61088e13d2337c3b9151d190e46088110f65157e5a1883309ee157c448463b92ea17dc24445ef91722e6a278c8b9161d116e278845a8223044452b4445888a025a2e1c5bd16861c5c59d45b193d2278a06ec0dd1691131e4cb84c68b5f28ec07e418f94ae0c9c4ba818e8b572b8c605454f9002138229fc15d11090c1e1868307027d0b0e70088ed0585143629482190a1a15da26ac67f13de2772268c0ff08d216244af44cf93de25e2231c2150f2e168425489170a52153a1f2c9ef0c4e16d435686a687771c34383853f01850e3601e812e85fb29640e385e0810721540414225833606743e441fb954a023404789a106761e7a0c7c5b1142105364128823114e1162041c08314b220dc52f4137865e11a411c8a54812b265c5d5408394be3a8c041809508b2087c5524083904a02544118a3f103629745838a5f1d4626c404a8459043e2094154882308e6298458f808b0b1226840418a5d1d46297c2c4821f134207ec1f5840112ee145407f82a908e611a445282fd026e08942e183e50b56295c33a88a70b5e25544a382a3029a04340a0878703621f8c1c6414d825e281c26586cf0fda1f8c54b4137914a3a8c52f83eb0116145404880ff026e297c75183eb0b12100423485b50c8504de29485750aee132c5a0863b0d9e12fc42c408396f20c3444b83070616020c28a821f13423a8c2c4809101fe0fac1548473026e3a8c234867507d610044bb80ff055211cc2e188a70b5e0f944aa894705460534086814103621b6c1c6414d81fe) (ReplayFast.packedGroup 6 0x14c269831b13420a4451780270d1600045bc8517022a1b5444b89770b9e0a8c2d18a5d06161b6c495447781322984469800914be1624011808d011e1e2451d81a5035a226c57088a50a7a11dc5838b0e88ef298451d861514ae178c52c82cd05ae01244b485170772085c1c38a5d0636001406780cb0af2114c2c08529101a1a2c0c588d50c7e163a228c98308ed0c0e4698a610f2a0c0c01287bf00a6178c5558969070d0ece4698a610a7a297c04585891476212418dc6ff12da173a175c5e314ae129a125c2fd14e500262d7800883bf265c032418186360b6c547411194fa252a084c2790cdd00e605384508013297c29e800914b20444530858901161c944b3808d011e0fac0d781ad035606940c08a5d04f2077c0848a59022214f4530858901161c944b3845103be1a2c01181ab034a1e541188aa508fe00e438680b7099e133430c89ef14dd04262ef88b9147625dc1e787910212084c0008a9f0eba10dc3e987d51786092c2b74109821229620efc4a714ad06061758023035606bc2c489ed03022a940ef847e8303177c45c8977079e10345e68181143d0bae2538a5683bf16fc599411194c2297c04580090222065c51d81ad034a17340ef87250d1622e452c8511135e2cb426587df0fca16042c1812b12c218fc36541df85461f8a088c1110012083c52c8a61147622e45128a5f011a023c0ef8a3b072a1e444ad82eb0d16022c004853d0ec2133c5c042eb820a0a8a0efc385018e084c000810505461f8a088ca3b11a62984004853d14be023c046808b0f121c943c880bd12b218343078111042a065c58741118a221f942b74009813229845d38beb05ce1c2404085af1696333452f808b17fe2e74664862f022216242538c71190a296452b88ef16aa0ecc17581df1492002c39983710046023c04687891cf639940d781ad034a14f470a8a59094e295c4778c7104ae28ec7678ea30e4a259c5ff8585190a234c12785cd0f2202f44ac860d0c1e002422887ef0c56283439f84ab0bc60c745eb87eb093215ba255cd9b1b4e36f43a185f31b1e18f42ed86e514061b0c5c486c919a5126628b851108f608541dc870f14b9077e3c8853d004629840888a5f0b1225b41278d8714761c9404589670b5e296446981af035a069405e89590c1a183c0ef8a3b0e4a1a2c2888b2d0ade16042c184ab019e032c3f7847883bf0854000870f0e9e268452e8053166a12ac0ef85730fea00241d485b1105d11460548bbc877714a41dd425d84722eaa12ac9ed143d044608885af14b1044652f80990222095c2538a57035a069412a8a5d04ba126453083f9133e178c5eb83b884bb1a2c51d88b913de2d5c5304255804614f4045872512ce09544b689ed11a22f3212bc279051e0a4c12b8a5c84ab095412e828f0526095a12ec11101320954113831d117228ec4f6868b14c208341fc8b5710ee0b5c024807d09d9095e51d873680fb01f41364255822206bc18e8a5d04f22bda0f8c0bf027204d2088c4a7004614f40d58a5f011622e451d81ad034a044412b839513062c644c984ab14c21fd412a867f0e4a07c212ac9a1119a1a2c12a8b5684af1e445308111035a069448c87ed099604ac1f585cc84ab16c453141f18c9616fc26789ef0b4e25ca08ec0050042006c52e8279061607c45b386110a0a27f4386817f0a522242088c0231172033c52f808b14ae02340478099035a06940d08a610196030406389a10522047445681e914ba27b412b8255022222d208ec725001214f44b38a610412000434588b9147612ec392896712da1e44602845112da1c9445c80a9017616a410a825d023a26cc2298b2d101a0e42228c3a908a112ee4b68791180a093c24c87e9112612ec39286e30752114c2d488f689771fd421b84cb0eba134c3d3813d060225a2088c5bf022107a60f488ac88a315a44b94109818e04cc084864a805b00b409e811487771c34031434f83ae10da0fbc5ff14b1026652f853d0ce228542288a6101160d3c0d281ad106e227c04c8b370996134c39284bb0cc213140fb8a3b104a208c22c853f077512ee39286610b02145428c889f0eca218443881d503b2002425384bb12d61a543248a568c3325244a687e28ad31d5421b42e58c32295a04cca5903ee033c29e83950956026417244bb8b62199a228ca61035606bc228867114be28ec25d8a54869f15a4045834e897712ec386821d0d1a1ab6411866794762a2a320c70d0d19184e265860794b2031c2ffc3f9025515d652b84b50c2d15a633f84ce8ac728ec4ac41e78cfe1a9a0f1c1e703c513fe0a08a06851313fc43e4151942604fc5358151051114de3cb85ee8a33160c44c857488a319fc22844ab89960e54320812a88df239c57888e288a3297c51d808d011e29543c48a60880b04fc541435f90de3802011ca5f011e008c04687c314c1092e28882a283e70c742b4407588921012012c075004a084a037ca5707aa295c3d2878d077200b4373406595f22962031c4fd1121010e4be85bd142100e626584c900dd008e51d8a5f004614640468795035616bc10e8a5917ee30043be895880471c340118a5d14be021c29e888f0f7206b40d08af50cfe140c4f88b3909562d4c4bb8b771799008e52f80870a321e540d6853d0342008c4478af50e1a19fc281866713e2263452b8a7708a2))) (q (q (ReplayFast.packedGroup 6 0x293c2694623949e36a2310ca4909a518665248da8857f0afc665400b857e002a040c081199518560408ccc8c230204005442388461afa2ffc4230d8117a62118cc885cf0b9c35d45d985ce1c22066c0cd0d7507a605685d88027004c0f4424181d209022efc81f1205154e55e855280af015c52c422b911a08aa1f6c3ed14b9137e11c84de8b2309f42f444f981461dea248c321092113060e389e2847f029c26040e581ca08fa1ebc7950b210ef628783bc8627208427c409d8e5e145c04e857884d70c4c1eb418f872a09aa050c0a1031d176632785b70c4516962368a5e89e328ec278428d8e660a322cfc5bf153915ae3c887be851b0a3415d454d932e167a151c79d0545077e0ef8a58881b033438443ab947622e430a42a3898a1aca144c3410bbd086e0658aca82b3334c31e824e82ab1b7414440af815e207c41082a313a627343928b4e815f05540ac80af0a06223c12687910435055652f881b176617fc0aa80e7015e087c2d289d113a62c74583850314c210ec048808d011e26843c481eb04122f1c449875d0b6a0eac4c88ba311c21c6c4bb83a5125200b44b48529175222945db421b93a62c742da865111521a8c4c9856c82b302bc10f8a5f154a17fc057815514be086c23289d10a9a10340ab81590c4d15362ef8a608437087c1a589a082ab02bc410881f14b2265c264825f0ad502be5308a2d1042149c2a6881f139a27442ff8a2d015e20842938abb14b2297c073821b02aa07ac192823f134105565168b8f0e7225b40aa454d911e12a458a423f818e1ada057c0af145a17fc4e389d3163a208440f8a6114be15341a080f304361194397872b14b2168428185d9047e0c940688a428bb3257c1e789770c21153652f84650c322ecc26285a1130a153433a87ab14b115362d0834108ca15341e785df14b2097c2ec454d93fe153230cc7950462021c44784a90f96140c0b282228a9b223c4a140d1911e12a42a640af945a17fc4e98b1d01a2297c3d580ae81a3058c516821b14be11942ff89d113a6273458e8821103e16842938abb14b2039c343871b011a140c35085bf14c21e240b389a10782255c068888f0a9902be0b1821b08ca2964343871b011a148c28186a10b7e02bc4d083428c231d6424245a5961228b4410881f043616922ffca571612208440f8a2d0436169452b448f891e2f9a2e4cd9b1b46299a2c8c395076a1222115c7fd0b2208aa096ca590e5e033c096458b92da2a721c0c5ed07023a6207bc0f713d5157e37c8b028887157c10a4033888600ca280cb0b12650fb64fd83ec8807162c44b8304874f0a3c1d3410f821e100a1dec5010dba21a434841119d1e3a444948a8d192e3264383811110ba295c33283af91de2962089cc13154502d62e4871b13f608c41d783bd047e252449a8951101e00d452b84b7022616fc45a80b5134117ce1c18b728bbb28e4519856c8b9308c43ac893512a210dc51a8a310ada2a5c33b45b1889210ec4ec459398260d0420b40938126297a1fac3f5006510465b482cc8127164c04980a10822105420784130f2a05ac2e48825145a297418e83050b6226822e4c1050b2516c602f87688b5b12cc19545a38eba07b45d145938822105420784130f2a05ac60a831d0c4214cc18289a1112e080c3b4875d0b261e543b4875d11722a8458b85a88b2729742d1850313e229c416b858b0a2e164c44187970b5a14a410c87e10b2916a65d187968b47297440d875a8b2b14fc06a857689f31a3c27c458f92fa21aa2c0c23108c20efa2bdc8a516f1098e25182628adf033c58289b68ad308fc13d4553918a0324109453f9316154a29cc5810e262942235c32b08d60d620e1c3b9042e070c16b45198e2e1722095c30b14bd026e04d812a89bf1e545cd445594ba1154018407f80fe1c5c638407f8e3a03345ff82e717d601fc52f44d5942a2fca22ac75d0a3d0f6e50185dc85d72964641865707650a361db8bca83e3296407381f084db25b43a784de84b70f6c1f38a6a81bb0374360405794ae015c57e41af83e2296203bc20300ee2a3a016c02d14ad06b6254822280f3298451d80790b5e009c52c88b9035a099c06389a114bd06b6224843b09a901e652f8099001222940d681a5035e08d41468305112e009c5ec85af14b201e4224843b0bb501e61fc875d041a2294024807905d609b43ec825a86bf0d7c6ff43d7836e11541eb847489a71cf439f8abf1b4d13362668bff019a1e140d5807a899b022c52f44bb85ce18c2255ca5909921cac2bd8594858b1b6c2ea82c489331e4443944778642297a228c3a9058b23ac489407b99fe2a64162407980f201ec16b43b3991a2c8a18dc539176a08520e1c20114c106f60de81c314d50c0e25a8b20802329841fc801084af1cac28a8688849f338467b4115923e24945364073935e0412027cd9b0c562d32013c0270116297a013ca61004e2b342e6402794c2234c52f808f011a1e2451d802708921352013c09914c2234c0048a5f0b12023404787891476185452b889b15c222940d681a50a7a068401380730402268410f804f0b5e29642f1890704ae1a2c4f789d713ba1f8c3078a2d14ba0b841698517161a093c2288bf8804f16bc0d281ad013200244528a5f011a29842c4808f11a628ec30a8a5706060ecc0d08a5908ee2aac09e80cf0196) (ReplayFast.packedGroup 6 0x28b4026402794c20cd4574400980f2002200fc28712f500261d588b914ae298451d806f14ba00243c887e70ad6009c0048e1514be16140378a5d095e37ac6eb8d9b0c5618f46698c711496184439a8d870ad609d430a81590e761d0424f8745190a295c4778a611d46007c5ff8ac716be33745fe8b8314ca37dc7068afb06fe2ffc2328a611c2a29743158d87095e375c73d8d9b0c7a334c6f5883117d624e447d8d8f1b462e7c5108ad309363a1c3b98a1b0dea1bc43758cbf06f1009e39285310f22093438687bf1476176c4b68bed003e280c50789870ae62eb43eb8511086e1d3c346401f94be09e40738477038e2dc42e682fd061d006638486f4801301bc52e84af1bae18f46698c711496184439a8a5711de366c51d8ea31bd616bc2c28c8504ea18540ac80091d9e00640da8beb197e12ec66384dd168a2ff447d837109a62e44383849f1bee1d147068bd117fe0de41358a211c2a17e200cc009147619fc3928b4f14be183c306853100de297409587bf0032007c4f784f10bb6009c452871f063615cc0cc8195032e160c3fa863f11ce20bc0eb8152804f19fc0378a5d0256297c52b8a6104f21c340738b79045a069401389a1035600ac063864b016e0b8412389948057295c530830f049200b200fca5d04f219fc52b80e707aa007c478802f00ea00aa00cc08b14bd00260d08a6100de295c52e8a3b0cfe1c9452f85af17a238546388a4b04ea18540ac863d19a6184439a88ef190a2ffc5638b5f19ba2ff41b88531109210ec13c812b01ce16142578dd71cf6366c7518deb003239944f78009114a00e4506806117d624e447d84d317221c1c24f8df70e8a38343b18afb0eda2a4c7438e9b0dfa12cc1ac8b030df63a5c7418e6d15a628841358cbf06f100264f78725147619fc5a78a5f08ca14c4095870d14c22de41168009004e26840d588a31136105c00685bf099e079c14286df0db225ac46f81d3032a136435c8a748033295c0738019003d01be3868a610f7e19fc51d89f114be2d5c1a88725169e177c189860d0c1e1a3403788c90e9a3044171820f0d31101645784d886a30a3c14989de861f1e4433f8a3b13de22e42f785cd16ae178c0e1426b9b22368c53340b98c561bb2037ca5d13e2140c51684fb0cc1012e13c8321134d007e52e81f514ae0f5413c85310e1a19fc00f806f005a1e944c084270916181410b89fd084a01d4350804b0b7e0c7c18b840480c30c5c18f88b914ba0c3c13c8a5704d6133c0a9800500c22a0c44085bf017100be52e8a57005e204a05cc97703a500ae52b83d5017200ac5cc835109e90e5e5308201072e0e1a1e0c33307811c1e3158a648c6f19fc3ce45f59b0e29042fa8648862b1bac37842fb8c6e2b4a158ca5d1bae12bc5c5406194ba04fc5ae878700c20bec158401994ba09f418a802f07aa1cf400c87108b0f3a3c7488ad1141a249c2c346e18dba1b82216cc710e0d0366216841681ab036406a47d9935a1eda3eac53b03a60b22074c0e90b011f2e1b6867a8ecb13dc2ce433186621d923dfcae100111ee626e869484bb097452f47a795b621aa3ceca3b14a90eee05983ba8f0b087c46345cb90b2172a3bdce8f1d222b444938a4c871308e41c44779912e0ab2277c70d0ada13bc35384fd0b760ea22b1c7910ac51d96141842115b91d863ae81f5086d08ae10c886d0455172e2e582188ebf22343fe87c68c9f2e4432747439b1e1d0a10dca61088e086a04dc0cb07f2026a2eec33d175d13be38682530bba13ba3a1c6230d850b9652b85bd05c91cfe2de8c0c87bf10941ef473d94ba07d421082b48dab29740fa84210559079e4f781e68d671e3c36a440d9906296420686350d651cde20687368ac3158405789e08e6f320c52c8bff17d6161431a869c89cb1394736464f94ca28043274435886a10a45354287850e297a16cc3b904f20b6226bc70d0ebd028e0518c1314c210ec14783410002023c55640a58efa19d2051c09f014602944fe842109ae1982398c6590c891c9e07f895e8a3f225c185851e81ab03543e4471d972e1632385c3b913291c26378870797ca1baa37fc49b1d0e204237cc92d13f10e2e5308387159e0e2a13fc27f15811b9e2c285fe8dcb1a94350880d11211b8e1f5803e8dab1d3c3bc46d1911e26a2096c6d1158604b4367469d97fe1a7435946cb9d1e249c7484581879e160231bcdeb0c6d18c65f886c10c610bae17382eb18e11036641840c8d87299432786c1957e368a35fca5d0a0627c425884a902911aee2548660880308e41f984008227058c08946b396be26ec2f4402994b203fc503802916810b9652b897d05c90b562bc882905a90b9e1738b23102a2abc25d409b8136296234acb6f0c791a3e52b83d514d1139656984e51c1107f65ff85850c69006e18e801b03fa0422345c79516f119c65a289e70bfd07ce09e813903e506360c68a6c88731c5c21c466f900a216201dca59026604bc060803b0771199e28189fb0541199666e8bfc8437086c5304661967a2972066c0cd164620545578ac6881b1034646881505d631c456345578cc22972256c4ad0aad0ebe2f48b5f18e2195c1d78c6e8cc31d644fd8b1b00990a36398828c823b2df452b401f803e0472162c6dd0589096620682588c9f36fc4e246499b7e28aa318cdbf0e85189e6de8a2a89a7)) (q (ReplayFast.packedGroup 6 0x223c45d88bd042a193e3cb8bba826304f401e8130897302a4055899d0c8e229406a84b9170e1d3c3c28214871308e418c8521071111ce2c28bff17d6331c0668736869b0d2c1a689a088b711cc22c845a8c933a3c74886cb15a223cc494848109b118fe5f58bff03fa19c230cc6190d850e7e3ee839e8ae7364413585728b0f11cc25285868c23101c4d0460f8e5e2fa2306c1410c0b15fc2a745f98afe2eda2a7c4bf0a9d13e673d84d78b4a135a15bc2b709f117a618e85df86162b922e6c819043117260f9813486bf0d7c1fe45ad81020b2a27ccd8f10ea368c57d8b9f160213e218dc06f05ea1dd418d438d9d2e0e32121c24310e903765f580dc8a63320c52c8beb18e212ec29842c197d62ffc16044f98e8e2b543b184f883fb2fac0fe437586ea1bfa2c3c3130dd115c673d85708a3b1eac28e82148ae70bdc2b84531968a26ec29840dd97fe161406e45719bd602dc19883ba8ad714cc28641e7863e079a27cce6d09f1158e736835d09e20afc1958a1703d1156e0f585528a7b39ec1dd453197d61b9a160c5850581040e73d87711d063a741348359020607a2284cb45137617fa27dce6f06ba13ba213cad5072e2f4c73284e307550e5e736835d09e2109c1cb44f986ba0f1e1bb83c6830f29644cb8187177113be2778a608173366c05c44f597422962278c7711cf513be73d849689cb15f4448429384d23a5c14944e3890e298226bce150775108e257842285d7176417544c7942a2d421b0c96f12c509fe109827f06c100be530802f04250e1e74183591d3a0e1a025c0e7038e178c02544a788d219d217acdeb095e0bd2191ce831d39092644f824880670c8c22f8032848b2e44122446b9d1e129c5e443e78c7a334c663865b003a21d457d87dd0ee20eac15f811106562d140f48b8d0dfa36442e48a0b1d390a4e2fe81e908d5068653082930522233c0d0439f9d3639b41348e8306563a5c2fe81e8868b1d740fa85bd13de0e7a17ac74507cd030653080c1074a0d120a5cc9719322b240ad814b05e9125e3b88a1a87fb1f7474d86fd0e8e2b543b18e6d06ee3a0c24b43818702002a174c3fd05d112b615e8b6e871b17f42af85ac8653050c1c683b885d30724194424385d2090c2b244a786d22aaa1d9c3b305cd126e024886289171d543e744818e421cb4536438b819e0e2a23dca57157212b4529447795a21b2c0da8a6d0e422eb222ecb290a11063e5a2818e82e305c4367444d841e246217bc62b0c4d09163158bf081bf037c12242f585ea0bdc53544279cf6298474d8e9d1d1e3a444798e83074a13921f3c76307cd10961718860878f0afc1e344238e8e28641dd43b393ce0eca066c0cd13ce09621d5c77107550e5e15f839687471d8c0d2876d10ea0afc57d87dd07450f9e43a83e6883b366c315874086370cc46f9876306360f9e3b68afb057e1f741e3c3591d360e1a1ddc76315f61db43ee83ab857e0e8e74d839786560e1e37e81e886f738241bd43798dee3a621bbc49b0edd0d7624d8e8886a32a4c3b743359bf2383a198cdf70e910c6e6fb8e0e862b184439a42cb8c221cca15fcecf0e0109a6767870483d33b3c20e400b84d20afc5258c8d09762054663862f17962e0c5328df71c1a2bec5498e8719ba2dbc6c78da3173e377c6f98e0915a639b47418e9d0bfa2c0c00587330e76188424f87450ec61dc425981e909023be20f4c2cb06ee11b452f411d896a0472097c4e3025d02ee56d86be802b02ec0f44013802a004a0f3c3e703cd0c3e0458a5e860f1c5c39f42fd8bee131a04dc09b14b100863688a5c8037008400d42bd850e108a04fc09f09f10ade327801c850f0b9c2f441d7865e0fac0eb425984b22c8a142c82f1335013e6c3804e849322fc439412f826204bc067872f0d11091e5048b3e848b042c30b417f82be0cd43c5412b82d60392011ccd30c7a1992002c023000a29842c48a5e8047129c0028a5714c20fac01183cf11f2297a011cba7000a01e44b689ef0a7a008c095870d117228ec3c8817f0fc61a344a384f709ae23042bf852915ae1eda013ca61004e0d7423f404b85fa012a110ca5d03da1e7c15b82b483cf110422e41dd864a16420ebc3c711f1070e2df8166836b2b4436582bd0b0d06966c38d9b0c562a9a0d0c0c704cd063e0c786f4809f363c02741958f521ebc237418f971a0c520bfc74f134a1e3c1d48436825714c405683ba816f37ac3bb806f1bed01d66f587490e8a37dc2578dd50e8501be31386c10c91019e56886cb14d901861a480b0805b3a3c7488ad111e61b345068929124e261c17084bf02a6019c23d402b9b3618ac376401d9b362e44383401780d20b84542400580f20012004c465066100161d5879100560024530844701961efc33f8a3b14ae16bc52f824d01ce070413c800500561e4452f82790012070452b867f0e1a039c12685af14c2111c06587bf005a005c00e822100d20b845b1804b08f6083c452831f031e1c7c3f681dd0fea04cc4c987fd075211342ad824500c205fa016c009038216bc52b80e714c2111c06585cd005900164f788b912da17345f681331556178c4c9878d009600140348b6308f6083c45284ef0fe9001653081c30f0e2294002820115020e1c28b83a30ae22d944724061860e2602017c7c3119900b61cb8c028057158c52e860d0c1e) (ReplayFast.packedGroup 6 0x140c44780af0a96295c343871b0176112a022c7fb075214a403140298506023c046852314b203fc0e0846507d613cc5a0802912220174022841f008e06ec0dc810d020e0a243e08aa483a32974281888f015e27c42a581d114ae14a45ea868686f71e4452c81c108ca27bc4b688b9017a0ba453089ab072a0a0c21e8a070362023c04682a50e361e240a0861b0cee16343ec84b10c090d5e33b84ce866b227c1d48451086e2b6c3aa886b0a5212fc299857681a739b437a835d09dd008606980208483129c04682408143295c05083fe8043298401084650b220ba2010ca590042022c00880ff0f2219dc4f7896d11720cd4544889f10aa091c1d484510fea2b6c25f886a866b361c67f8a5917d6176464283b30042022c5ff858503fa0ebc32d8d8f0022366c30a815917962e0c027806f0c560b2c51b874117e20ba41be8e65016e0d5c2578deb050625b44f780ff0f2219dc31e8cd3197e18fc5c686eb1bc22e946f9815d1bae1bc41bd8e6d048e0ea422884371c2a225c3ae86f5066a39ea1a6cd8719fe29645f585d9190a0ecc5ff858503fa0ebc32d8d8f009e366c30a815917962e0c05b8dd71bbe0464037862b059628dc3a08bf106fa0d5c2578deb12da27bc3c886770c7a334c65f82470c7e0ea42288b8d086e385444b86eb0eba0bec3788e6d0dea0cd66eb84af0b0a2ffc5f587dd09e23a0c74e83790bfa12cc1ac855f02221b341c082e115fe31c2123c58d0e36183c521415d917227bc3c88677111e250c2b088a90afa142c2958a0f0df1008601080d38cee133a010c02114ba034c232859114c100860698a610a0611942c8802081a73a8c0088791049a18ac6cd8cff1b0e2fac2ec8a59190a0ecc30a82cb146e1d040ac8bcb17062fc46698e6512da22e44ac80bd1cf61f9c4c9808b17fe07f42c283af0cb6363c027806f05d20574254852f098a0a8c01a875f14ae31c46eb88ef17de377c37585d30de6091c28a8e15161a11dc0694247802229640458cd319fe32145f786eb1bae361c5f585d907662ffc2c281fd075e196c6c78d9b0c2a05645e58b83009e01bc31582cb146e1d045f882e906fa39ec31e8deb095e0cd20aec96d0f22264c732867702ba22e44b6888f0eb222a4057831317461f4c34b415d869a285410e86b30a2a08540ae84a113ee091a1a6c01119fe29645f585d9190a0ecc0458bff0b0a07f41d7865b009e375c6ef82e91b0e363c73d862b1b3618541658a370e8205645e58b8317e218f466984651bd601d405b8357095e04646f987dd197e18fc5c686eb0de20dec2778e150de90cd665f8334848f091c3908a4d08a10ba652e850300410a9e65f84dc823337ac2578118850b1d644fd85b50b7617cc10c40db8eb222e44b685a9111e27ec3ac896d104e19945b982848023004406d86771311036e0088a61087602bc52f828f08ca267c046808f0f12105c153804c80f31d644fd888f0a0625b403c866511be20bc2da839d0f2e210458a84a9070500460088a5e80f312c406d853e80230ba400880790b5e2974230803301e606cc06cc2390506118418c834d01b10f762d7803308c203cc0d9823905060c641a680d881872d0c06185a081b303cc1f782390506118406c852107ba29ac18681b708e90d7e23080f303660fbc141808d011e148c06c838880f3004403c8a5c81b3106c06c42e9802229741748a5d00f20042174c6770e5615bc370846104ba14cc4c68461117227bc4b68a61164e16443ec407988c2097452c8079022f295c346804280f30a0c18e823916f20c341a6840108c20c6403c80ff13aa0f1408b82e9082e106c1c442e594ae0c9c02140338872295a008ca5f063a11940198a57096a1c5c52e827d08660b9452c868d170e02344638010854b119452b8975096a1c5c05082e50b7a22e44f786010a6602340478ad9182e268c60c848d09ee2ec2019c03312da22e43c8855c853310fc18e846504fa08343c4829d15b900ce5308a5f14ba00cc21d8b2508ca29641fc843b01ce09f4046808f0f12105c1528299134202c40638131077109d636e8c1a827f086427e844a81a72bec1af403394be09d403c8a5d01a604fc52c803314c109d63c88958827f180c10e853680670024232828313de22e44b6810103820fe4046808f0d72290c01987890e3608744888537083e106c503813f14ae11ec3a78326827f0a0c09f81070632059c46340d394c214cc73d8e1514ba375c6c3807919fe2fac2ec89ef11722a24411882504be0c9c13a861502b22f2c52b8a5911de321463884bb16be196c3a18cd30202022c5f78d8f1482377c2e98afb0c7a0c5451b8621093e0a0c4b68ea3011a1a8473286b908b2034c3cb89ef11722a2422c84a914b2022c28a8a150cee334c126896d08c61cbc59484c11162191c41486df114220d44c3446394b20fe404585150b0a2ffc4f788b9151220944118e150cee18f4232824d12da33fc6c38beb14862f5c2f1871b197e133c161858d04ee118c379888d07fa1b2c5688a0d090212e235cc21f174626843ae82988d43101c07289a08087010c52b468d896a24fc13684f7064d1a262718e648ceb1bcc4e545d3895e28621bec4af0e8d0dd6447875912da209c2e9843681ab03542bf8578826304c452c402194ba02bc01043359bbe37cc19a837d06fe1bc41bd83748ccb))))) (q (q (q (ReplayFast.packedGroup 6 0x26e4301825f134600042df8a6102ce268205fc05d087e297c047808d14c2032c3c48266802f297c02e843f051e0a240088a5f00ba273c4e68467002e0a3c21f81d114b2265c05f805b067e0cf44d040bf94ba20cc299888f0e9a0594163825b15cd005e00889c9002e039c075854d14b1005e00b879105d20174008846714be022c147843f1392273c4e68121002e1e443158d9b05d212bc4b68e6500ba00442338a5f011616145ff828f1bd6385475189c9139e26e467f8d8717d6176447781c10d0e0334299871b197e18540228473051a0edc21b874117961d743aa87590e9e2e0c29486e51bae2fc427e84f714ca1d1410c892b10ea1d8c00184b1097e181444b8afb073205044ca840907721ef405f857b01e20352090ca590f5615342648603044a1c6c0d885330e5e0a5c2be82c70242027410a88a50c850a5e26489970f2225b449583a90a9224ec3fb809d126d0a2615282e884b7097c3d187bb09110746147843f03a2023c0468ad8844b00444e6822509fa15f42998890844b265c3d5879112da0ea421b87f10e9e14cc221419389921eac3c8896d0e56041451f874f121e10dc3e88909075103c612f854c81ab375c4b6858517fe37ac5f58c85026607f41eb87b9064e013c6388b6d091e39b4375835d0de21bd4277401785d2017400b80f101da298452f831d051e08343e68297046a0a645bc401780ba00442338a5f05d227244e789cd1372005c18e82e9011610fc5b482cf030606c4299871b0f560c744b6872b020a16340b78b69147e1e5c167874f053a145c06a4017887e0a3c00b801b14b207040f988ed07f2298202ec05d06ad049e52b853b12fa123203fc1271012086202ec01114be2734082807f13920cdc0088a5f051e01fc4a0895112a624d44e681051382273c4dc846701e60a2402e889715b609741d48739086e1fdc11281930432085445f821f154a15ea02ec01108ce26e44e789c100fe03cc4e6825b00ba298219bc3030146028203fc07f14ae00444e489cd08ce04142a58a5d06061644530430394ae0fc417ec74f05c9059652e88330a06223c3a985cc80bb0a242c88a5d1066140c44787530a66206402e821903621cbc0b2407f85d2004403f84670b222982144c83f0e5e1c7203fca5f011601fc4b68011146a09344e089cf139a041428a828901ce03ac52c8b590f562b0c51f879703710a26144807e85b713f4272429d8f6e08643aa834e8513145400889c1139e26e4233879105121c6c0d8872f116220e40dd42898f221454267858d037725b419a407f94be022c00889c900fe039c075854d14b101fe5308e650022385412d888f1bae33fc6c3863d17d617646698315146e0a7403f861502b22f2c310849f05d212bc5ff85850e2e31c4143865b0e861d1c3b18a350e261dec6f5887515f60d446c789cf1382119c38d81b10e5e20fc4dc824d12da297c3c881bb05063a8c65f85ff171a29045b68e6d06ba0a2214eca6104b6223400889cd020a25b451a824d1392273c4dc84cf0b1a0a7463883f1183214643a782190dbe0c9c2738306853b004470a82e9095e37ac67f8beb0bb2119c65f808102b22f2c6c3825b111e375c239865b0e8621d457d8e650c7a334c18a8a370c42363c31186310e8e1d8c4dc89cf0b1a297c141824d146a25b43c881bb0b0a2ffc75185ff171a29045b68e6d06ba13c4144ccff17fe16145f584af1bd639ec2778e830dea3a74378886704ee3a5c395802c84b700444b689c11392273c4dc84670a66263412d871b03621cbc41f87b7105620f212dc98d00222734082896d1392273c4dc87ff099e1f543c0899a83772bac2a0854300421a940dcc74f055e10da09fc4b50e2e0c0c09f40fd861a06dc1e940c38f72195c3948c710959004652f8011018619fc07e40c3818600420b9c88f015e22ac40e839c8187296404c8004802300445304021912214bc06140118042004401940478dd619d2008c173051e011c0108011087a11941748593066e27f44cb85bb015a02a44b688b917861eac3018391134a268c5a184f7181505ce3c885ef004105262d587d480230084008808b02921e4404a41498f220a3c0108011008e022c264843d08ca17bc079859313fa0ba419b80bb09fa15f4299808f011a224438d8a430e5e02742bc81210a0e2294517821f02ce16fc4b687ab1345034605380d0812b227c2648095108a0346059856a81770a3c232843d0b26107c05d80f303660d0426483a9132e1fcc3fc820f151e0a7416d830504b62a943914047808e2982031c50f0dba2b0a023c02100c6011c2328591074e27f44cb8a5d0a062974447831302e5018e33b84cf1cf60084395867700221e444cb8063142a227c46140638022008445c82fd18e2011c70a896d0f2216141748063006603cc4f78e6517d60bac641867719a633fc6f584af197e05746638dd70cb6013c5b68e6d011632fc31e8cff0c56366c6c38beb17fe091c1c0845111b21e9a05dc41b0852164a031c0210f2217ba023c021008e27bc04583570e5603fc33b879112da091c1d48451086e225456d888d0eaa1d3c43585290a9e197c314862d0cc61ce45ac88f708f1011e3c885ee804311940088a590042011c0458a1d05d200a4530404794b20dec0238a6080bb1c6c52e8503111e02bc4f880d10291011e232800914ba) (q (ReplayFast.packedGroup 6 0x13f4503860d0539089652c81c112da27bc10e83030d0e07c438d853303a204a4112821d13de0744094889700b6297c001857f112208fc3ae81e4847f25b44d8422585b60a720f2c2790e1507464b687ff17ea29bc10c87970b6a074a00bc01717ea253c53741c3804a00244f78aef104620940e187ab147d070e00488d3004a27bc57788250606285433b896d14be2964073808b0a2a1e4444f833501a3034441c8567032f13f42be8839168e2242094c96d0f4216a206cc00900b62bcc6eb8cff1b0e18f45f585d919a60c5451b8a59190a0ecc30a815913de2bbc412830311de297c04581fd16be008c310849f0cb61d0c1be8d8f0cee295406c89151bbe174c0918a6081b307f431e8cff171a32fc5a240259d46234c52f80d9004a00cc094808b032e29840948ea301b200943c88a5f11a6016c106844713e6145c13c899f05c625b44f7853303860a7405984fd0afa1a4442c41978a9a03ac3018a61088e064e02d89ef0e5619dc0c9824709921e444cb896d053a0ea411f857f1276083c0cb82cf0b422b7a0e1c20d088e27cc28b808b0afe12f42bc872a82cf016c2578d870d361ec46eb8b6d197e13ec1608b8a82cb14cc4c6414589fa15f442b41299d46036401288d30a9a042e01980eb0f2219dc3958a3512da09344f7810b15b622341878193137a20fc14e86050c4a198c576410b92da24ac2998849152a1ffa03fc4b1131a09b42d040538cee13f42be850b0dba20fc34882e3131d009651a896d11a6297c4f7802500a62964469805b04f225b44f780e70d0e275438d81b70a6629842238791008a10dc3ae87550eb21d3c29480210a0a13f414e892b0962181444b81410566281c16f83f707c60dcc33d405394ae0c0c0218717096a16f44f48c170d0a13dc4a7861703ca1aac299820b0322293403f4025946a25b446989ef0cee042c67f8d8717d6176452c8c85076618541658a3702b22f2c31080090cee334c51a88d300b612bc6f5896d049a385452f89ef1cca23bc0458bff03fa16141d7865b1b1e188c31887450ec6044c6eb874310ea2bec530814514be0c7400488d300b612bc6f58cff17d6176452c8c85076618540ac8bcb1b0e039c045858517fe07f41d7865b0226375c3a18875059628dc3108d8f0c4618c43a282791cca08341fc8123170e02340128053026204a426b8e7a828b013c3c881448217295c18180430e2e12d42de89e9182e13dc4a786170b961aac0f281910216082c261414596da39b427d835d0dea13c437882bf0dd60cac5f281e918e21bf438b84b50b7a27a474d875f0b961b2c273860482533a3c748836b074a25a2091c20d14be0c7473280e70012016c13c8533131a048450684f8824319dc27e857d0a161b743ff86910e360b8c0d8898f1651044e33b8a3512da09344f78503111e1ec43ac8255062616d43cb881d086e0dd40f082af0afa142c34886550e26248206ccea301b21e442f740d991a6016c4f780bf1bae03640908a59038233fc6c38beb0bb232141d98615059628dc4b68a5f1cca002447780e70d0e022c4ea81b717fe07f465f8585075e0edc3dc8bcb1b1e1884311863114c229642578deb11a6385452f8d87088e03846cd862b0f220adc1fd8e8f1d22166421581128243295c181871713d213dc2998bb081b325b4469800913de277c33b80d91c2a39946f5800911a6016c25780bf1bae33fc6c38beb0bb2296464283b30c2a0b2c51b81591796188424f87450ec639ec530867714be09e44f788ef01ce022c0fe8b5f0cb61d0c43a82f515f63a3c74887dd06de0e941b6836909e20afc1ac81e90dfa3a747418e6d16da013c18e813112e1036652b83030e2e036208fc7b10b6a28b2089c3a10f95038652c80cb088e172206cc4b50b7a27a427b811f0c2e172c0708890817f00244f787b10b6a02ee44789df062601763278a2c80b727bc52e804d0a06223c3d888210b6a1e5c008c6bb162900260048a3b002100a605380b31725005e4b68bf5133608643db893d03a6247449185b50eca2f6a004c01108ce26e44e789c900ba002452f801705d20a0c21f805b067e0cf44d04017815a02a42dd896d07220522004c0110012005c4a98042802f002402e8011139e27344dc8017022602fa00bca5f0176004404580170012254404a8028817f0f240798a5d10661d4c44785030a6614a40b285510b7e04a205dc00900ba0ba41ee835f14b1005e530800905d200442338a5f00ba022c07981b3002e00a4047808d0a6602ec02e80090022119c07981b305d2005c52f894112a210fc4e789b9143a14cc38d808f011a2e5429187f7041e2a4205dc4c9128225444a989351392273c4dc80bb014e02cc27e857d028a1c6c0d8872f013a13d45d688a502462d240e181488053004452f82e9001201742338a59143a00a4530401781b2297a004c0111392297c00b80bf0242295c02e854b14ba00245304121843a0c0a05fc0bf002e01740088a5f139a26e4090800914c10486299876702c902fe02e801108ce297c0458017139e26e44b680bf0f22227c04a8a5901ce07043438533011e023438d8b95086e1d5453086e5125e1e2427e820f0a02092205fc0170022297c10e89c9017e039c0758a5902ce298205fc011139202fc52c805d002e08743d581210a99059e4b686b9132e1672090ca5f12da) (ReplayFast.packedGroup 6 0x1b400488b914be00ec04580251c2a27bc52c81c10202032c52185330e3602ac7328deb1172016c257862b1b3633fc6c38beb0bb22ffc2c28a59019a18541658a370e8232140fe83af0c5e2f2c5c18bf10e8a1d8c16d810103821e4413c896d13de23bc65f82591b1e013c05b8afb02520ea414e892b0bae10dc258857f097e181444b874f0aaa1ef40a0857b09ee0352055ca57038612d42db812680db22e402d8a5f04f200ec012831d00da08e412e83050632045c18680f3036629840798239063a111c1f489bf164a0f1416f81bd088901b645c805b14be00ec01280ab16d22984019831d04f225b422389f300da265c04780d10c1603b455e895d118e00dc02f868a81a30c7422389f30306061413c8a8f05be06040d98a43036e0f841c240ab8076009452c866a807722e400480ab0cee28544f789d9104a208c01d823e815700ec52f80ab08da11a407a40ab94be00ec068808b0f2200cc39588b902de25b433b89ef0f56036408580f30326112441f829b053a10dc055874f0a6608fc28884d882171cac3d580d9132e22e42a6810b17d9034652f808b0076297c39587ab01b222e45b4831d00b609e44f780d104ba14cc4c6879114c2014c53740d1807622e4068860b0a99052e45c805b12da27bc03f80530539048e5ab838e8243283436681b5097a0b8429982d481a300ec0198a5f0e560c7445c805b16d209e43d580d914c2014c4b6802513de03444b6892a81b322e44b689ef134a170428888ca81a31e445d58533011a0a7446380030afe12f405883b905a902fe3c885ee807722e4004803b14b2040433b8a5f13de1ecc236808b113e145433b8a1513de25b43c8812101a206ea01dc8b914be2a6c70a8e651bd600ec3158cff1b0e18f45f585d919a60c5451b8a59190a0ecc30a8159179618846cd8b8317e2002402d84af0e8a1d8c52f808b17fe07f42c283af0cb6363c02780b715f604a405f8ea31c2a361c67f8a5917d6176464283b314be022c2c28bff03fa0ebc32d8d8f0c2a05645e5803b1b362e0c02780b715f6016c2578deb1cca070c47780d9146a254c0898e6d024639ea06cc00914be2964080808b0076016c13c8e651cf603641a641299bd6399447988b31cf61db45b6839e824700240e188ef0b0a39943158cff1b0e18f45f585d919a60c5451b83b30c2a05645e586211b362e0c5f887450ec61e444b6824d0cee27bc3ee84f11d063a74134832b03d217f474b83791d1e3a4436586f51252048c44788a9125a14cc02241239bae1bc43758be518e21c5c25a85bd060e1d7c27385ca822737ac6698b6d05f62c7c21640d993de1ec42da80ba817f00ec3158d8719fe2fac2ec8a59190a0ecc30a81591796366c5c18a5f011616145ff81fd075e196c02786271b1e18f46698315146e18845f88e151cca002405f88f30ae102fe70a8d8719fe29645f585d9190a0ecc52f808b0b0a2ffc0fe83af0cb6363c30a8159179600ec6cd8b83009e02dc57d8e651bd618ac31e8cd3062a28dc3108bf100b612bc3a28763038623bc05f81131bae2db427d8cbf031d02fe52c8a5f0202022c01d8e6500b609e405f8e7b069900ee33b89ef12da22e401d8a150a2a0484530800914be296445c8677007627bc577882502021ecc236808b0a2a020c5838a1512da03640948533011a065c14e857f097221445d5872f14c6184c4634121815202b436d81710f6d00ee52f8a59004a22e402d896d020227bc13c831d007611a411c83f30802097418c8533131a045c4ea8a61041a04843ec838f085e1104290403b8012297c45c812308da115c22f803a8247298470a800914be296401288b900b612bc6f58beb19fe09b4080808b038623bc5ff85850bb232141d981fd075e196c146887515f639946c3863d19a60c5451b861502b22f2c3108d8f0c4618c41be87631d4609e433b89ef07f2052c0898123112e2eac11a89a10162031c23f8cbf026216fc5a283b90b162e343ae891515fe0794638869f02ce302a0a5c20d1d46297c18e88b900b609e433b8e1513de33fc2ed8b57131e303c4f982dd05c6056c28b8b1304e9040608080e70085050e54d8a5e804b297c54d802481eb1e442f7403b94b2176c53089ef0cee1ecc22489df160e016c4b68ea31c2a297c67f8b25181e0c7410683f902960b8c0a182cf0a2e09d40e385cf01ea00ea13acd870c7a2fac2ec8cd3062a28dc52c8c85076618540ac8bcb0c42176c73d8a0f049a39945ff81fd0b0a2d7c32d8d8f0c4618c414682f50d9a06d413a428d8bb2296464283b30c2a05645e58d871b1e188c66987430bea375c5f28b1f18e10a264f7896d0f5626942e0418b93de16ec29d818b015225b40a4867684b309645af8cff0d2a0d8c12a8c6e804b27bc33b8979004909b64f7867712f1096e2c48a5e84ab23bc153402594be00942c48a60847f1eac51f41c393de295c181871713d213dc2968bb0804b0024012821d03861eac11240958f220252112c9ef15de208c51f41c38012234c0128a5f0386022c10e83030b0a2ffc751805b12da38544f78e6519fe361c5f585d914b232141d98615059628dc0fe83af0c5e23bc073868717961c6c65f85330c421ee403c81d11b1e375c56d81290c4618c43a1823f038600944698224847f013c0228ddf0f92298473d8755084614a4747889106d2))) (q (q (ReplayFast.packedGroup 6 0xd8c6c7874310ea2bec1bf83ab17a62db45208cbf091d01b652f808d011e14cc00c87910022223c52e8adb004e1824019896d04f20094343871b05b601b419d878b134207ec5ad406d80661a1c38d802513de1534314860510d624c45a180010aa6298200cc011111e29741878027099200cc01289970f2225b42c28bff095e375c56d862b1bd6385452f8cff0012361c5f585d919a618f43958315146e14cc047808d109200640048011112e223c52e830f004e00cc52f8adb004a2ffc13c84e31c2a33fc03686a114c101b60688deb14ba12bc6eb8beb0bb21614066861502b22f2c0d288751b0e334c31e8315146e188424f874515f60dfc751849d18e20a1c32d8e7b009e02741d5401999060bac53087370c2a196c66e862f1b1e2ff431186190c422fc41be887515f60dfc00c8033111e297452f827916d22eac26f8235118e2af40364019809e2db405680190ad203dc067844f03be31c44a98be501d50066751849d09f631c400c40ad91b222dc43540278022223c52e830f0b0a2ffc2578dd715b637ac0128e1514be33fc6c38beb0bb229646428101019a07f430a83af059618bc51b8bcb0c42127c3a280f10382290c299871b05b602b452b8c6f01da09643a1887515f60dfc062804f16da03bc7518a6114b2023c046833b07d615a44d0802681e337ac008888f14ba12bc6eb8cff1b0e2fac2ec830f0b0a2ffc52c80cd0c2a0b2c51b8c8503fa0ebc3178bcb0c42127c3a2800913de38540128cd30cb618f46c7874310ea2bec1bf80f114b2004444b888f14ba0c3c52f827915b6009407a80d11d4503d60088deb111e29742578cff061e16145f58bff14b2033464281fd075e176430a862f1796361c6eb865b0e8621d41658a370c42127c3a28e1515f60dfc6c7863d19a6297c0128cbf0c7e2e3448a8b6d09f61bd437886eb0d422982078ca5700861c5c06a891516da03c4751825d12a603aa078c4e306ee297c4478a5d04f212bc6eb8adb1bd6385400484fb057e1bd419586f103d21bac37e8bab046a3a6c299808f011a26845e98e790f8611fc150836506ce15141cc40ef94ba0c3c5ff84af1bae37ac70a8cff09f61bd437886eb197e123a076c79112da19a453e886a815b297c52c808d011e07046f5888f14ba12bc6eb8cff1b0e2fac2ec8897061e16145ff80cd0c2a0b2c51b8c8503fa0ebc3178bcb0c42127c3a2827909c6385400480fd11de275412c874310ea2bec1bf80ed1cf203bc4478a5d04f2225c5d580ad118d03be0278b6d17a60eac75183c906761e2c55289a1170e0efc18b83df044103b607e808d011e296413c84470aa609ec0388301151e22243c6809707c6281a075c6eb0de21bd473d8e6f17a6040a06acb8d197e19c2068c08f011a0cec299867702021e444b689ef048e25e443585f90af60ed4552802680772974516804c8023004452f896d0e5619dc264853301162614267892a8023296408080110a66297c0e08a430e360b6c4c689ef107a24c433b401194b2297c0688cff17d6176452c8c850766185452f808b0b0a2ffc0fe83af0c5e2f2c32d8d87059628dc3108d8f0c4618c403a80091bd600942718e151d46045c477828d002212bc43a8afb06fe298473d86a10756013c0898bd280231e444b6824d0cee27bc52e804d0a061d6445485390626207c00884850b0e16d451a803a81a3009408b824114c1031652c821a815b29640628a5d0f162cec1a98355056902ae20385528023004452e406d946a1eac019896d049a19dc52f831d0d6e01b40678a3f0e9e10dc15784530da6145c22482cc813b2db45e940958f5627bc2818a2d0a3a22ac33085b105c6211a036c6770a22041403689bd10be1ada036ca5f0626184452e403b94ba140c3ac83ed086e23a40ed8207055e078453687130d5500e642e8a0d02622f5c36e80cf0e5e23fa012c14314c2297c045806d0072009410e88b905120252012c0390066297c01d806d043a155c01289ef013a03cc4b688b90f560354054c08f04e2268400080a9046d027604e80388153168c10a409d80da087403cc8b90d6603c201cc00914be00ec045806d043a155c2c28bff004a38544f78e6519fe361c5f585d914b232140e08101019a07f452186150a660ebc38d82cb00f218bc12688b9060602ac51b8dd7179623bc751862104b2127c3a1803900da297c012803b14b204040e08a43043a14cc45c83030e36023406589ef026a062c08381d108fe231c5d54039809e377c04e8791113e0b6c3658ad111e628340e88045049212c42bf84bf007222342708993031902762118e7a80db298406888b912da297c01d802513de02ac03680a9015a16ec14483910d0a0522036c0d114be009401d80ab006603cc045806d09921eac22388b900b625b44f78533011e0234075857d05b61c6c0d8872f013a296c2bc88a50a0e035451740eb80661e444b683a9053a24ac425893b0006083c3c9810901de2a9206ac21f148a16fc4d140ab917227bc52c81c102022874279871b01560fac0868107077e11fc55240d194c23a8c036862b1b36002445c805b095e37ac52f803b011616145ff8e151cca33fc6c38beb0bb2111c06880330a9a1274075860318e20b9c14386150c5e0b2c39d8bcb0e822e0c5f8874501aa23cc4598e7b1bae0e8a06ac8b900da297c045819281a3) (ReplayFast.packedGroup 6 0x2bec021803d0962068c4d08051026a0504302407f9c2a399452e84af1bd6375c67f8d8717d6176452c8c85076618541658a3702b22f2c310849f0e8a1d8c31e8cd314be23bc0198ea301162eac0fe816516be196c6c7874300722bec01e84fd127e31c45f78a4116da13ec0388cbf0581010e65f863d1bd6385452f89ef19fe361c5f584fd054231c425d8b45171a29045b684fb00e2022c160403d9cca283429e4033807a00cc02180ee80c729742038a608087295c4be80430e2e12d4004816b0cf225544a3895314be045c1778895111a14cc4d0800105ca13dc2aa82530c7221e441a8528807b00cc004816b02da08f4559803d010a298201ec0ef0066297401e896d11720024559816b02da08f452f808b0f56298428a82830cf202a4004816b02da08f452f808b0f56058c0b78a6107d20d0433c872b050601fc07a80010ed2081451f85a10eba041423780630892213c4da838f12ce1f62031c06304ae26b41c540f59342297a01ec033001205ac52f803d0696268201ec8b901ee132c019800902d605b411e8a5d156603bc07a821314be0a0c530891b0eba00044b6808b0a2a19e423785a30b422c3401e8895111a2e1c45282f914c61cb42a4857f0afa151408a82530432247443c403d801229740198a5f050605ac0b6823d14b225b407a821314c2246c2d1875d08de03dc01e807f17522c9a054cb870a66229424a8513015103de019800902d605b411e8a5d1566058c07780f50426297c1418a6112361d741028a5908020f141e680f307e625b40458515063219e407d84a90f3214bc3e28437170e22942f580f71172065207dc03314ba03bc45c800902d605b411e80f50426297c1418a61123600044b685a3043a085207bca6114b22854096812f0dba04ec4d6843509d903d60478a5e81df00cc52e827d001205ac0b6823d14be0c7404789a116f20a5402f843b14c100ce0198a5e810b0f2419789c2807337ac2578874806f05f40bd841080672984234823914ba00e452c803313de002433c83e9026e25b401b821d007229643d58224806f096c13c831d041a1e4c5bc808f02ca22e401b84cf02de1cac0a5805312a21f640914039807218dc002403994c211a411c8a5d011625b44f780090cf203bc45c84a701ea087401c87ab044900e64f780090cf208e423480ef11721ecc52e808b094e39944778dd717d6176465f85ad1b0e33fc51b80810b0a2ffc06683b71796188424f8cc707e6040464281fd09ba1a546c78743010a334c31e80eb171a24546ef85d31cf6002433c89ef1332020c28a8a5d06fa28d412684d7007206d418e88510f2614cc2ca40f584b609e418e820d0f262de4299808f131a03c42648037099e05bc395898502961f644a88b5709d900de0af88c5088e017c01b40f188d2068c0f3825b08020f3411c827906320c743c9820d094e22e408083f313de19e404285e30652133c592898f085e2d5c4298951019e27dc53740ab9562221c46240858472129c23483f31562281c0e6815f02c2221c07d813b162209c410280ab07120c643ae8085086219f413786e281df11a411c8bab022d03b65f58bff0b0a17fa075cc8514b2161431f40d19c2a297c52e8071005a0e32064c44702f60b32062c5a508d21e442f740719bd60ac2033cafb06fe206c6eb8cd3001219e403888250f2225b435984b505460c9c3af84591cf616cc1dd86cb15a2019c240871509aa0644606407198e22fbc37580708013002406280050b5e2962062c099001102b657d804906fe138c73280ac805b3a3c74888f3005a24a44518972815b39b41ae84f1057e39ec1c340ab850208da04ec45b042901c633a86f3072d01b61718b2480932bec1bf803f97a60eac2d283c6805f2fac2c280c2801322e40044027997e0e0200dc0fd088e2dfc07389d5011e02344d087c304f608241808889179e0f8c1c9803e803329045c6849d0a6100462c2863d19a637ac6c38beb16da0bec2a58c7104ed002600480110032006a012ca5f080e268200dc9ef02de2bbc3d584588033006454d8a5e8033297c52c810100320704521871b0022155c0128533043a0b6c00d8a590032009410d401b8d66028407e89d504f21e44046808f14c2111c06580c90aa61f0c41d802f03da09ec1e0889307ee0bfc124835b0736025c37782b480330044004867713de28544ec8557095e131c6eb8cff1b0e2fac2ec8a59190a0ecc30a82cb146e05645e58621093e297c3d985a5011616140fe8bff075e196c3a1837d0106334c70a80190012004433b89ef142a2764412882305ca296452f8557004a1a845304019809e377c2e98afb06fe39ec21386f30dd6296431e8cff17d62e3465f86708023004454d8a5e802300946f58011111e29742578dd719fe2fac2ec806d05d618541878bff004e00cc39b862f1796002400c8a5f011e02346418d8705961cec310849f0e8a006c0d288751c2a2bec1bf858503fa012453085690aa501261878bff1bd6138c70a8cff1d461274638809d14be02340478a5d061e2ffc13c8deb1c2a33fc223855304f601c41808a8f00920b740ad8363009e2db4077409d9cf20eac5e98b6d009e32fc061401b8066223c52e830f0b0a2ffc52f8279095e375c6f584e31c2a33fc6c38beb063a02ac12e8bab0036098473c8ea3093a2a3c63882e102b6)) (q (ReplayFast.packedGroup 6 0x1c5c25a89750bee1e4400a803d0f2624ec2998044807b1e444ba84b50f8e200409f403b8a16051201bc011001219e400b402586ee0a4a00bc4b50f2225d43af824d0e2e16f445c89ef0bca24c4401851909ee26c42c786df14f21d3c30288bf09ce08441b040118022005c52b85331015004600881ab0011004600880170a06223c29988188023002400b8011004a140c33c89fb02de1ed41ce88ab0f560e0a012ca6114be005c00880090cf20092019cdeb063500964f8816f0052233c026806d1155006618987ab055205bc04a82790075004600b80090cf22964008816313e2006440d885b0892298405583f9019608141c2821d0666036a00cc0090022298455881f102be296407380ab07f2026c223820d140e297c0f98041114e234c199805a8023297c004801102d600944d085dd05d1004652f8a611cf6022c67f8a5917d6176464283b30c2a05645e58019002e2bcc4778b1f18e212ec5af865b1b0e363c31182cb146e18843188075004a121c70a8cd31d462ffc5f78a41016e012465f8010804b002400b850313f619e401987b512da0092019c96d0eb227ec57988b914be2e8c02d802910b622ac224806d14c100a6447882100b90066004801912da19e400b850313f61ed4012c09305d205cc012401994b2002400c83c914be100402a8339134100665308a5f0032002433c801714b222e4263888f12a2016c41380f08033298452f80090cf2005c00c8a59111e024c1748989104e03c200cc01914c204dc52f40198eb227c445c896d174602ea00bc143002e06ac00440178012005c01480190066058c0b7896d0e5619e4049824d043a135429b823f146a06e2014c009002e009452e401980522964004801702da087452f88b9006e296445c80e7003100de181806301f20066004801714be21340498413082a05ac52e8679175614cc0cf89a1131a17745ec81e300321d744b689ef099e02cc08e87c48053005c0048a5d004b104c207827d02d6297c426831d13422de402f8bd8803325b44f784cf0539005e53080090032057c00b802514b9006652f808b003200a453f401994be022c00c402397d60b9c5c2869c803329742578deb19fe361c6698beb0bb218f418a8a370052005c6eb8e150f2232fc040847302b2196c0118d8f0e86188401c849f0e8a32fc5ff8deb0c7a334c0198ea309c600646f5863d19a63a8c01b85f70c7618cc183403798e203b45c68a4116da012473d401980322db40248e7a805300a452b89750e2e296400b80090cf200dc44b8a5f175604042de82350aea068c4d080510bca04d42828147029e28a201bc11700532964004802914ba297c0af80e7156206bc0bc817b02fa04d409e89a1063a080c16c4029801200cc01e8e1514be27bc52c88ef01ce33fc6c38beb0bb232141d98615059628dc7518dd714ba334c0ac863d15de2f2c41188250c42127c0148235197e331c32d8d8f0e860df458981a3134203ac0288b8d026a290409c813d0282377c16185d315f60dfc01b8c8505821bcc2138e7904ca181a01bcc71064e0c1a014ca5f175633fc52c8beb0bb232141d9861502b22f2c6c38dd7001219e4019803d14be2974045858503fa2ffc1d7865b0e86363c31e88ef19a632fc5a28b8d1482377c2e984cf059628dc310849f06fa27bc5778825104638544b6801709c6039c75188510a66068c4c680431cf2012433a82c1006e31c438b80288087297c308821f0c0e1e5c10a84cb0952245c286403d94be005c2718cff0066002401e823b046a231470a808b00a500f618e8a5901ce005c52e800900862ac40af89a1154201dc59d81750079010e0458a5d095e37ac6eb8cff1b0e2fac2ec8a59190a0ecc30a82cb146e05645e58621093e1d1431e8cd3175623bc0198ea3001219e45ff81fd0b0a0ebc32d8d8f0e8600e465f84cf0c7e2e345208ddf02320dfc021803680a7297452c8beb0bb232141d9861502b22f2c6c38dd7197e331c32d874300720b2c51b8621093e01d46c7863d19a63a8c5ff80eb171a290400880491cf500f60bb8a46806f25b44954017801219e445c80370a66005a01bca5706061c5c27b85e4802f00cc00b803d043a01e200bc03d14be22e467f8a5d001209e418e8017047608d426f88c5197e0c3c03f401794be0c7452e8279007a00243d5803714be2eac4c6831d14ba09e44f78033117225b412680090cf202fc0b7872b14c22da451a805301b2005c14e821915c61e5c0e985110d521a6c4de8ac280ff29742578deb1bae361c5f585d90b5a28dc66980810c7a093c5e58621093e1d140198b69146a39941268ea308e61cac32d8a6100a61d0c090803909ae39ea01eca5914be00f4004823501ce068c4d0805114c209940fb403d8a6633fc5f58a59190a23bc52f808b03fa16145ff825900fe375c6c38beb0bb2296464283b30c2a0b2c51b88ef03fa2d7c3178bcb0c42127c52e874306fa363c65f8bff0066002433c8e1514be3a8c2678bab0a2a27bc577821d0b0a22e45f5898d03a21c5c5718c71091e29046ef85d3007a15f436e88430d2101fe52c80e714be2974004807f15620384530407f9c2a399452e84af1bd6375c67f8d8717d6176452c8c85076618541658a3702b22f2c310849f0e8a1d8c6698a5f11de039c0198ea3001201fc11a8cbf198e196c6c787430072) (ReplayFast.packedGroup 6 0x4440058c85007a009a014cbbf115210644554015801219e40008015005202bc4f88503111e09345f688b9115222ac4c9856103f20eb2014c0151d4639ec5308001001237ac008862b1b3633fc6c38beb0bb232fc2d68a370e82058c040815917962e0c5f8863d19a62acc52e8dd7095e06943a280391c2a2bec1bf80290f2217ba014ca59190a0ecc03d804f16da2f4c24b80710dd62e34075808b14bd00565308009000205ac0b68ab314be00542a5815d0626295c05180a514b2265c1784015801200040b6816b0022297c3be8e7b14c210546f5862b1b3633fc6c38beb0bb232fc2d68a370e82058c040815917962e0c5f8863d19a62acc52e8dd7095e06943a380390052005470a8bb318e2133457d803d01da013c1bf8b8d16da1bac5e980710ee239bc7418e9d004e15a44d0402994ba0024000816b0022297c73d8a611bd6058c31e8cd3197e33fc5f585d914b232141d9807b009e38545d98b6d17fe03ac5c686eb00e239bc0148569134100a652e84af1bae16146f580090002058c31e8cd3197e33fc008862b1b3619e46c38beb1cca0d5c45c8017038631c44778380804f1cac1268e7b14c2399429980d0800300240d48000804b2bec1bf80248003000400489f10a06223c33c824d0f22209c45488b90ff61754598859b0e2616d4252802913b100060008a5e804b158c34480488003022c000821d004a1acc05040258002009470a80110f223a8c10e858517fe375c52e8cff0c56366c6c38beb0bb201e435988b914b2321406688ef03fa18541d782cb0c5e28dc5e58741034a127c1be802f04b2013c6ef85d3006e138c5308e7b004e01240218046806f00446eb8cff17d617645ff8585004a000410e807914b2033430a8c8503fa0ebc3178bcb034a29742e9862b1b36361c1658a370e82127c1be8e1515f60dfc004867914aa28d445c896d13de1acc3c8824d1d4639942b186750dd6010c25a87170b7a0c9c28c8c170ebe1f54183820b09cd00be6eb80110c56366c67f8d8717d617645ff8585004a000410e807914b2033430a82cb146e1d0424f8a5d190a07f41d7862f179606941be88ef001219e452a8a3513de1acc70a824d1d46196c50a851515de013c6ef85d300ce2bec732837f09c600bc52c8101117225b43c8824d096a0a8c193875f042a25742e8830707a221e41ca814108b900be02186eb0cea00fc73d402794b204044b6832712ba0c1c1ca84fe804b0004004867900221e4428a889f14aa27bc4a9894115de1ce445f8843029a051424c40018116009c52e84af1bd600446eb8cff17d6176401b8c7105ce18542c28bff170a0ebc3178bcb034a21d43158d9b1b0e0b2c51b8741093e1d1470a80011d4600942718cbf005e013c5b680491cf5009601380011d4600dc63880448003014444b80110f22009c52e827900120004012815f02c21df42bd844d03f50096020800180a2225c52e84af1bd600446eb8cff17d6176401b8c7105ce18542c28bff170a0ebc3178bcb034a21d43158d9b1b0e0b2c51b8741093e1d14013896d1c2a2bec1bf88b90f561e44264827900123994012815f02c232fc3be802f0f2615ec027893b0a66268409487fb0f520ea400085291746240410a40259c2a093452e82791bd633fc32d872b009e298473d8b6d17a614cc73688491d0600b474e802480a329742578deb0022375c67f8beb0bb200dc63882e70c2a16145ff8b85075e18bc5e581a510ea18ac6cd8d87059628dc3a0849f0e8a009c70a805114ba014c020800902be29842b489a080a700443c88a5d095e37ac6eb8cff17d6176401b8c7105ce18542c28bff170a0ebc3178bcb034a21d43158d9b1b0e0b2c51b8741093e1d14013896d1c2a2bec1bf8cbf005e013c094845100790146751804509c632fc017804f16da012473d404594ba12bc6f580111bae33fc5f585d905ce18542c28bff170a0ebc3178bcb034a21d43158d9b1b0e0b2c51b8741093e1d1470a8afb06fe399465f802f009e2db4736835d09e20afc19581e90dfa39ec1914041806e138c52e84af1bd600446eb8cff17d6176463882e70c2a16145ff8b85075e18bc5e581a510ea18ac6cd8d87059628dc3a0849f0e8a385457d837f19a6196c31e804f1cf62db45e98e9b004a3a0c73780710dd62e3465f80ec807b1cac2998848804f3854008803700861bac0388beb0b0a31c45ff8a5714b223bc67f8c8506c6013c6f58b6d14ba12bc6eb85d905ce18545c283af0c5e2f2c0d288750c56366c6c382cb146e1d0424f87451bbe04641bf84fb1d4600445f58585006e31c45ff8a5714b223bc67f8c8506c6013c6f58e1516da29742578dd70bb20b9c30a8b85075e18bc5e581a510ea18ac6cd8d87059628dc3a0849f0e8a377c08c837f0012009c73284e3007a057c0b08cbf014a123c73c86eb17a601c4020403d91de33fc1b1804f1bd62db452e84af1bae17641738615075e18bc5e581a510ea18ac6cd8d87059628dc3a0849f0e8a377c08c837f19a618f406a86eb00e239bc1ae803c804f00dc6388a5714b223bc6428e150012009c0af89a10685009e0088beb0b0a2ffc67f8363009e37ac5b68a5d095e375c736862b1b36361c669863d1cf6009a021ca5714b223bc642858517fe31c467f8beb197e123a020ce9b1cde3a0c012403d921a009465f85ec802b)))) (q (q (ReplayFast.packedGroup 6 0x2fac2ec8a59190a0ecc30a82cb14be0c2c1878bff03fa16141d7862f17960aec20e849f0e8a366c13c8e151cf6298438b83450b7a2bfc16e82e102b6096400e8039004a2db41358bfb0d9a135c732801b18de32fc247400994ba12bc6f58dd700022cd467f8beb0bb2296464283b30c2a0b2c1878bff03fa16141d7862f17960aec20e849f0e8a366c70a8a5718e2010c477836304d636445c880b7001100d652c81c114ba12bc6f58dd70b4a000459a8cff17d6176464283b30c2a0b2c52f830f17fe07f42c283af0c5e2f2c15d841d093e1d14530815f197e069c04789a1002607ac1048e6502f6296453080cb088e297c13c8e7b15020b44170815b0f72007401c846b09ad00ce00a85a513de2cac52e80271d4612bc6f58dd700022cd467f8beb0bb2296464283b30c2a0b2c1878bff03fa16141d7862f17960aec20e849f0e8a366c70a8e7b19a6196c31e801d007200945b6826b171a32fc075402794be2964530800107d603fc117893512a6009c1188589134213442ef80c707860f2c3bf8317063e2aa41d088d702a206fc099402f827219cc0714029879e1342013ca5f07d608bc0eb8469157202342c48a0514ad005600a86768043095434a4015802a1e446cd824d19fe2fac2ec8a59190a0ecc30a82cb1bd639ec530800113de25b445c810113ba1eb41fd8b57160e008452f88b913de25b43c889dd049a009c05e87e7132600d400a8791004e02f44c988b90fce2564751800114c227bc5ab896d14b20fec3158d9b19fe2fac2ec8c85076618541658deb1cf623bc0258bff03fa16145af862f17960aec20e802903d600bc638804306c636441358b9100de02dc5f883311c2a02b417d8cbf006605fc4d0403594ae12d438b85bd0aea14642f281910ada07fc27b8a4d05fa1f3a010ca5d1baa223c281809f14be2adc4108e1507da0b9463881f911de12ec5af862f17960aec20e849f007e075c75180bd0fce264c2748037130e00d428185650e26008201ac745006900fe52e888f0a060fb43ac88b912da27bc5d188b3143e1aec0ec8222806f296453080890642071c2f082f30bc62b1412587c300d613aa01accff17d6176452c8c850766185463884bb16be18bc5e58deb17fe010c1b18d9104d62e4405b8ddf13ca02b2019ccd30c7a1bb2017c00114c207d467f8beb0bb2296464283b30c2a0b2c47789ef11722d5c02581fd16be18bc5e582bb083a3a8c18584af0f5a2c1c6cd8deb1cf62adc57f8e151bae1e3424f86530e8a334c32d863d003a00e40568b6d04d62e3465f80ea805333fc5f585d914b232141d9861503fa2d7c3178bcb0b0a2ffc45c87ad13de27744b68deb1cca00a445c896d13de000425a87170b7a0fc460b85fb0f061d3c0f785a1120900a6638804306c636441358b9100de02dc5f883311c2a00cc0568e8f1d2223cc5b68929111e140c3ac809f023e2e8c0d64027917225b452c8a610002075c0138a59000208c453083cf09a1009e52b81c3096a1c5c2468c16802b19dc530801514b229840008027000208a42f48a5e804f297455b8be104b6221200ac79114b200044f7896d017a22e40808b570fb61eb458380150022000200aca5d111e140c55b8a5f17be0fb452b899f181e12dc25482ed0f0e1a3c08f401194be002e54d8b3480132db40124001800206ac00440018012000433c84ce8003002c004867912da00043ac8bcd090a27ec28180a701661b7414286a2800300440048001001600542ab84210cf2103c20a8413004e09344b685570f220ea44958761086e225c56d888d16d6236c44f82ad10d629842828003108a14946058a5909da29e45b0402793de1acc27e86dd0d4616d4299809d004e022c52f4027913e15f451140158016002433c879112da00544fd8035179a16342a383bc802f13f451e40158012000433c840b082a005452b80110012000433c840b082a00546388dd7099a013c6ef80090cf2004400081630016005c70a8a5f0aae12bc045801119fe0024000816317d6176465f808102b22f2c0d2800b0aae174c57d862b1b36361c2d68a370e822e0c5f8837d1cca1d8c31e8cd315662ffc53f858514b2321413b88ef0bce19d40694017917227bc3c88ea301062a244a089530d66285410e82490e7213f436e89f7042a055c6054015917227bc4b687910e2e0fc42f285190eba14143bc82c48017002400886790016005c52b400b861e00540058e15146a39ec5308001139a26e40048679004e29740088cff001200040b18beb0bb232fc04081591796375c0d280391bd618ac6cd8d870b5a28dc3a08b8317e212bc3a28afb06fe3a8c31e8cd3156611cc32d804f16da2f4c24b80710dd62e3407580ed093a31c2013c503111e093426780288017000400a89cd1372002433c824d146a0d5c005888f0a0600a2005cd870022366c67f80090002058c5f585d9197e02040ac8bcb170605b40b58015176611cc32d8d8f009e02dc31585ad146e1d045f880751c2a2bec1bf8e7b1bd62db45e9877112a61ce44e6810514be1df4530863d19a619e400b8c7101da2e3437580711cde3a0c74e800b0146129c1288a588017385400880090002058c31e8cff19a62ecc65f8679002e31c40768b8d0dd601c452e84af1bae16145ff8e7b082a37ac559862b1b36361c5f58e6506f217f4259832b0abe) (q (ReplayFast.packedGroup 6 0x641d687f8803f22e404f8aba802b297c0458a61000e002c00a801f00450096462808d1342156c2cf8a448047199c52b872b0cee297c4cb89f1004a03cc00083cf02de0c4c293872b14be08c44cb84c9160e207c516803d04be168413185890045009642d88f50b1203cc00083cf0cee297c118846912be0efc03280310d8a1ad43ad8533175a152454b402394be11a44f8850312be0efc0c3816900622de410c875d112e165c20181d50fed007e0058a610046000452f84690b12007a011cab714ad007e1148c08802b00540458a5e802b001c005872b062619dc000816f14be0044185827908d208c4182857b007a13244cb85270a6624ec14f87ed033a276c10c400b8016022c52f400b801616bc003400b91722fac00a8bff0b0a103467f8c8314ba001c73d8a61000227bc33b801f0b4a2cd452f8e15061609e44cb80231d46009c2dc8a57001608cc014802503fa33fc2c28bff17d632fc0614025804a3994046855a804b000400f8a5f000e297400a8e7b19fe169459a8e15061609e44cb80231d4622e401385b918e212bc6f58dd717d61764175861517fe1614206862f05962f2c1b8841d093e1d146cd8c83003a00e401284d716da04441358cbf091d00a652e84af1bd6375c5f585d905d618545ff8585081a18bc1658bcb06e2107424f87451b3618f4669865b003a00e40128b6d04d62e3465f80dc801700042d28b35004e265c2648a5f04f20c2c51a8a310e5622e42ef8091001615ec0c38bb913b2298c3a58a030d8a160c3988032804f297c00087950f36061c2ef4023800225444a98231012215ec255401f94be29744f786771172007c3d68007002a00040058795046217ba005c00100160c2c2ef857b030e06640e540158002298452e80270b4a001c0148b2b005e295c00a8ea3095e37ac6eb8cff17d617642c28bff019a185463880230c5e2f2c1658371083a127c3a2832d14be38546cd8e7b0c7a008400e8039004a2db41358b8d005a39940f58cbf0a1200d4669402d9bd6009c70a8a5d095e375c67f8beb0bb216145ff80cd0c2a001c2d28029165600bc52b8c71004618bc5e582cb06e2107424f87450002298400a8ea31cf6297c1968021003a00e433b89ef01ce09e4518872b0ec60eec7478e9111e624a401980371216091c299802c806f297467f84af1bae37ac73d8cbf07cd00d60bf89a08067297c00085df0122054a010ccff0041005652f8231002900be4cb84c90e56297453085f70be225bc52f827900020c2c0178a5f04f2000418583eb045e08c40eb8533011a16242bd8c171832301c0c48534805f17143ca85270af601ca014c0270b4a297459a8000804f009c003899717d9009e52f800114c208c40148a6114ba009c003402994ae0f3c268402792de22e4000847105461e6c00d8b430b86087c08787ac800f001c0028a58803708bc4d04015879e1342004cd9b0489001e0048a5f14b22984000866714ae001c00a8e6503d603944d040158036375467f8beb0bb2296464283b30c2a0054004866718e212ec52b88ef16be18bc5e582cb057618f42d280e714be001c0458b5516de134c24f8deb0086364431186c30662275470a8e7b006637ac6ea8d910c461b0c1988a5914be16945308001044e0c740138ea3005e00a4583804c8067366c1358ddf1be600d475180b5006500d62b988f3006900a62d28029060900be0e4844107e900a652f8a35146237ac73d8a6100020c241888897113a14e412184d6800f33fc5f585d914b232141d986150596298400a80090036199c63884bb14ae23bc5af862f17960aec07386770c7a37542818e1514be27bc2d28deb1cf6000401b8e6503ae0f547518cbf099e00bc26e8a7b16de134c24f8745007e297c0008a61197e295c52c820d07f2089c18e808b011e001c02a80c7051606845658305088200a201fcd9b003a21d40128ad51be6377c1358bd1008500de5e88cff17d6176452c8c850766185416580150012006c3338c710976295c4778b5f0c5e2f2c15d86770c7a375470a8a5f0b4a37ac73d804316aa2dbc2698d91093e188c3618331006e006c6ea8a5914c20054004866714ae18f452f867713de169400083f9044e0c740478cbf000e015406381a104ce0c14220842f005100de6cd826b1bbe37cc26780351d4602d401940359b2209ac05b8573004a3a3c7488ad513ea29ea019ca5914be298400083cf09a100a618483110346214a003c00114c2296452b80271d46297c047831d07f208341398cff17d6176464283b30c2a31c425d88ef16be18bc5e582cb05762d545b784d3093e37ac0218d910c461b0c198858517fe039c70a8e7b0522068c0cf80c917ae015c6698bc5000e21d45cf88fd0049009e52f82270051006e00a85a500022cd467f8beb0bb2296464283b30c2a0b2c52f830f17fe07f42c283af0c5e2f2c15d841d13de2cac0138ea31b3609e40048e15146237ac73d8a610c7a19dc3338a5718e2010c47780e706c609ac6c88b91016e01bc3188331004a0bec65f80b919a6006c530844714be296473d816102be05ec04789a10ab609fc0098e650f1a135c403865280371a1c123801b0a661c6c7328a9709ae1ac40164009802a2cac4f785a51cf629740138ea3001219dc00a85a513de2cac52e80271d4600cc01a84af1bd6375c0008b3519fe) (ReplayFast.packedGroup 6 0x297433b800700162f44004872b13da02bc530843b041a14cc147831d13b6267c16680150a2e136200bc8590432171c36b4015802e2972009c5330e05002652f8bd114b200040058a5d000e0024009400b800e298452f800b06920d1c4d0400b94ba001452f800717a20a3c1898465117227b405780010cee002c0b5816d13b6289c00e400b8a6629740028a5f00022f4400380af062627b445c8465002a295c53f828f0cee276c00e822d02de149c2818a6108761cac00f808d1342008452e800514be00045e88007015e0c4c4f688b908ca005452b8a7f051e19dc4ed801d045a1cac281816f0a4e007c4d0884914c210ec00c800b04be039423f820f0ea2237424d84ec80332f4452e8313000a005452b80e714be19dc4ed816f0a4e140c4cb8a7f117227b400380af000215644ae8a3514620f644b28019024a046c26d875b111621e2010cabd0042002c12f820f0e961012010c16f0a4e19dc4cb872b117215644ae84ab03be28d451889651136033c43c86810c95007e49d897f02a5007601e853302de149c52e8503132e1cac00e80010ea21d2c28f81530609007612f8a3f01ae128c3368219039e071200cc503000e2f4453f828f14c210ec4cb84c90e5602bc00080190cee2984063847f070a16fc107859b1232226c43c401993422f1c10488cd0d5e1a64067851b0c99004e1478012802f1d5c4418682802729841fc831d041a10ec30e805907f2089c4cf8c0f00f9003e0078012800b0014014800114be0c2c003828317a2087428a889f142a19dc45c89ef0012006452b8717068a0a8400b8aff0a0a1b5430f88230ed6109200ccbd1000a001c52c8677099e27bc45c800114be227c01380190e2e16f44f485cb0a6617e200ccbeb0bb22f445ff8585003218541658c850c6a0ebc317863d14b200140148cbf003e2ff401180070012375c24f802d14be33fc5b7801d06fa385400080271cca1d8c07388ef1b3639ec638804304d6377c2e98afb0fba1dc40108bd1000a227c01285330bf1009633b8a59000a00a42678bd1108600ec00389cd1c2a00b452f8beb17fe161465f801f0c7a33fc5b7801d0012375c0008d9b008609ac6ef85d315f631c40138e65095e039c47785d9003218541658c850c6a0ebc3178bfd0046127c45c8ea31cf6298410c8a0d07fa1bcc015808d011e25b43aa878900260092010c533117219dc50a89ef13c228d47328bd1005a33fc70a84cf000e297c2328515113e3a8c2c28bff1cf617e40108e9b10ce3a5c7418e6d0cea00ac0b18247043221ec0ec896d0f6d00b64f7821d0d5a1902004c677099e145444f8a15015e0554004887e8053001452e89f1000e02bc5e8889f0cee2194267852900122a1a013ca6103d604ac4d040098a6617e2002ca5f000e0a3c2328a61087629640028677000222e44f78027061600a40048717068a25bc2de82a10a32005c57f850509ee0b8436a82ab13d2305c205841f081221644318003097e13b415c88930772083c44480c1011a0e541f180f9012e275430f80df0f361fca004c0291bae009c5e88a59000a33fc31e8beb17fe161465f801f16de007401c84af1bd6176400c8615190a18d41d7862f17960b2c01180090e8a19dc26789ef1172001c147846514c210ec7518d9b1cf6000452b8c71008623bc073826b1bbe04641bf8533011a023c3c4801303ba26841928e6500c200343ee85bf005a000c2fc83b9114a0b5c1698e1504022db410b84ef00d200ac038402d848e08644b681d28053009c52c88b9000e11945308001011a023c3c4801303ba268400685bf0f61009e1748006803f00646428635075e007c52c401d9b362fac2ec8bff0b0a006430a8c850c6a0ebc3178cff17962e4400e82f71bae09ac333804280470dc420e402195a228344b3803b002e1c8438c8482803f13744f382bc802303cc2c04007800e0264187800715e6297c0038a7f19fe2fac2ec8bff0b0a006430a802918e20a1c3178bcb0022375c5c28a5714b2008400e8a5d0002366c021826b1bbe174c1658371083a127c1be8a611c2a23bc6428e7b003e121c0eb8ea3009219d4015817f0059007e67f8beb0bb22ffc2c280190c2a00a463882870c5e2f2c0088dd7170a295c52c8021003a29746cd804304d6377c2e982cb06e2107424f837d003e28c40038e7b1cca008c75184d70a66009a015ccbf17d6334c31e802a804700a452b802314c100b60f589a08053001c00f86770e2e133c2de89ef0d4e179428a889f146228d4151896f15de11642fd83e5105a124c2e5866f096a1e4424540279d1e3a4449488f30a2a227c2fc822b0c910046003855700220002011c00104620f3c268401f800e19dc52a400794be022c003400b8c06097c293870e800f001c2d7800b018a001a00cc0cd05d500564cb85f70be2149c2e2400b8016005418980071172298433b816f132e149c2dc8a57003e28c451a801900460c4c40f823e804705bc18985270cee27b442d86c90d7a2ee454b8029004d006600a800700160c4c33b816f0a4e007c51a8a310a061cac4f68a610f6a00641ed8a03103e28b441f86930b42097c01140298e36111c343808d011e057c0bd8a2e804f13244cb83130e5622e44f6885b07b61b24363847d165e191444d874b0cb22f8a011c263043100664f686770a0605bc1898527132e))) (q (q (ReplayFast.packedGroup 3 0x22e4395899709920a0c00189970ca1000e0828011011a268455e80b100061d2c00a85bf001a2dd432540039092136410c851700062ad200acad70b4e23840cd87f68027265c26483b10fe1004639588a50cba054a005cbd1000a1cac264800708ca00241418001061615ec182847d0a66054c28885270cb9002652f8a5d0012002c281867714b21cac003828f000208c4530834113da0c4c057816f0a4e14cc33389db14ae007c0088b79112e1152005c00714c200041a083eb01d2199c52b400994be001c0048a61068e0d244d0400994be2f44004872b14ba27b400380af0cee002c28a8a1510ca055400980168017) (ReplayFast.packedGroup 2 0x2f440748a570e4e075c0048283061615ec29985f91172000433b89ef0efe1c5c2de89e90591000e0008009000e000c2328b348007001c530800306920d1c4d04003800a19dc4cb88b902de133c00587950b7214cc0048bd1000a29fc530800708ca0004007816f0cee133c005823303ba295c192879513de)) (q (ReplayFast.packedGroup 1 0xc14452808f0a662f44002872b14c20d0421d8b7b045e006c2488aad043e14444fe867712f2149c009400594b2001c0018c1314c20fac00082310682) (ReplayFast.packedGroup 0 0x2021c52f400194be0024000830b000e0a0c0018c130462))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808600400a00000a00000a000000000000000008000000810000008000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808600400a00000a00000a000000000000000008000000810000008000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808600400a00000a00000a000000000000000008000000810000008000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [27, 52, 59, 87, 157, 159, 181, 183, 205, 207, 218, 229, 230, 235, 243] 0x808600400a00000a00000a000000000000000008000000810000008000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ false
    have hv : Q7.OrbitH7.ext p d 13 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j13.mp hpred)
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
