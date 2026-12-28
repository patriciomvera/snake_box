import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1be33c6388f)) (.fork (leaf 0xc217c2b81f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x15222414809)) (.fork (leaf 0x1762744d893) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1ea3b4728a5)) (.fork (leaf 0xf21d439835) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xc6d8623e)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21b43582d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x17e2ec578ab)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x11e23445883) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xea15422815) (leaf 0x12781e)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1b635c69853)) (.fork (leaf 0x1ce1bc33863) (leaf 0x10960b414))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xba15426845)) (.fork (leaf 0x15629451883) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e23b4758e5)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd5da4246)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1021c43786d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb6565234)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x10ea1b)) (.fork (leaf 0x16625449883) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xee5d53a8)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 6 4 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 10 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a233c64851)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021e434839) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xce595242)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba36c6589b)) (.fork (leaf 0xfe1bc3582f) (leaf 0x13783e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1de3ac678cb)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1f23dc798b7)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14785e))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xe75c738c)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be3646b857)) (.fork (leaf 0x1d61b43584b) (leaf 0x10e615266))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023e440879)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x2022043f861) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe615429843) (leaf 0xdc5b1360)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1e61dc39863) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xbf57723a)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x5d03a)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14c868))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x12d82a)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x7a0d40e815)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ee3a473867)) (.fork (leaf 0xf21dc39857) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xca58d240)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1f23646a899)) (.fork (leaf 0xe21bc3584f) (leaf 0x13683c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3946a8c5)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ea3cc72875)) (.fork (leaf 0x13a2444688b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe45c124e)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1338b6))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e23bc758af)) (.fork (leaf 0x1021fc3d83f) (leaf 0x142854))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xd95ab248)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ba36c6689d)) (.fork (leaf 0xf61d439863) (leaf 0x125643274))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xba56d236)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023e470881)) (.fork (leaf 0x1aa2644a893) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xf25dd256)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x105e04406))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xde1ac1782b)) (.fork (leaf 0x1822844e899) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1de3ac6586b)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xd1d9c336)) (leaf 0x17e2f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b632c4d85b)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x1388c0))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb255d2b8)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14224447889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xeadce252)) (leaf 0x1ce33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1d61ac3184b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x17a2ec4e89b)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x2023c4768e9)) (.fork (leaf 0x18624c41803) (leaf 0x146685508))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xdf5b724c)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023846c8a1)) (.fork (leaf 0x1e61cc29833) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xc357f23c)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722644b889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xfadee25c)) (leaf 0x1be344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 21 3 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1be33c4784f)) (.fork (leaf 0xbe16c2781f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xda1341680d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ea1d439835) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xc8589310)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c23646a899)) (.fork (leaf 0x1da1b43584d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ea3cc5a8b3)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x19623c45883) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe2dbe37a)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e636c69893)) (.fork (leaf 0x1ce1dc37867) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xa213c2684b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1da3ac728ad)) (.fork (leaf 0x104a07) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x124898)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12363f272))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb8569236)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1a62cc49883) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xf05d9256)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 14 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ae354698c3)) (.fork (leaf 0xe619c31843) (leaf 0x131832))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x15a29416825)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1f23a4738a9)) (.fork (leaf 0xfa1ec3985b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x122894)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1be36c6585b)) (.fork (leaf 0xde19c2782f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ee3cc6b8d3)) (leaf 0x1da2f4568a5))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x10d18f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x1298a2)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ae34c63857)) (.fork (leaf 0x1d61ec3786b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ba3344e88d)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1de39c5786f)) (.fork (leaf 0x12622c41803) (leaf 0x145683504))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xdd5b3364)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1141df)) (.fork (leaf 0xf61cc29833) (leaf 0x13c848))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc157b2f4)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2102202402803004)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xf85e925a)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021842e859) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ba2844e895) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13f84e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x121812)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1101d9)) (.fork (leaf 0xde1ac3384f) (leaf 0x11762744c))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1a233c668cb)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xe65c5250)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf61bc3686b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xde1ac33863)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1021fc2f83f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xae15429813) (leaf 0xdb5af24a)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1e61d439833) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd613425843) (leaf 0xbd5732e4)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x87)) (.fork (leaf 0x1aa25449815) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xf45e1258)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e635469893)) (.fork (leaf 0x1ce1bc34867) (leaf 0x10760740c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xea1cc1a833)) (.fork (leaf 0x1c22844e891) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x123896)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x10616f) (leaf 0x11f637270))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xb4561234)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee39c5b877)) (.fork (leaf 0x16228448889) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xecdd2254)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1d61ec3582b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x10613f) (leaf 0x1ee39c5b8a7)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee3cc69873)) (.fork (leaf 0x19224444809) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xb215422815) (leaf 0xe05b924c)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1da3a4728a5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xc4d82302)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x14620c11803)) (.fork (leaf 0x1b22644a889) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xfbdf03de)) (leaf 0x19e32c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 1 2 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 13 6 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 21 5 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x19e31c4784f)) (.fork (leaf 0xbe16c2b84f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762744d88b) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1d439835) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xc758730c)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1f23646b899)) (.fork (leaf 0xfa1b43582d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1722dc5a8b3)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x13623c45883) (leaf 0x14585a))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xe25bd24e)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1e635c69893)) (.fork (leaf 0x1ce19c31847) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xde19c27847)) (.fork (leaf 0x1662ac51883) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x102a03) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc214426849) (leaf 0xd65a5348)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1c23746d89d)) (.fork (leaf 0x1021c437831) (leaf 0x12263d272))) (.fork (.fork (leaf 0xb212423809) (leaf 0x11b806)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x2023f4768dd)) (.fork (leaf 0x1a625c49883) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x12b826)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 6 5 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 14 3 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 10 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1a233c48851)) (.fork (leaf 0xd619c31843) (leaf 0x103e00260))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1422741081d)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1d239c728a9)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xcf597242)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be36c6985b)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ea3cc6a8d3)) (leaf 0x1622b44682d))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x19e2bc4780f) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xe7dc838e)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ee3646b857)) (.fork (leaf 0xf61bc3584b) (leaf 0x134838))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ce2bc53827) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1de39c678af)) (.fork (leaf 0x20220438861) (leaf 0x144e82286))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xdcdb2362)) (leaf 0x3783f0600bd1682b04e03c)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xf61cc31853) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc05792f0)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x6a054)) (.fork (leaf 0x10f195) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xf75e725a)) (leaf 0x1d636c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 12 6 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(filled h 41 (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1be17c2781f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x13a2540e815)) (.fork (leaf 0x1422744d895) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfe1dc39857) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xde14427847) (leaf 0xcb58f240)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1b23544c859)) (.fork (leaf 0xe21bc3384f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1de39c678c7)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23d4728d5)) (.fork (leaf 0x19a2744688b) (leaf 0x14685c))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1288a0)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1d21c434867) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xf61cc2d853)) (.fork (leaf 0x16e2a4538a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1021fc3b83f) (leaf 0x14167b284))) (.fork (.fork (leaf 0xae15429843) (leaf 0x12581a)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1c23746a89d)) (.fork (leaf 0x1e61ec3a873) (leaf 0x125e44274))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xbc5712e0)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x85)) (.fork (leaf 0x1aa2744a893) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12c8a8)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b635469853)) (.fork (leaf 0x105163) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1422744c821) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xd2d9e33a)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x10116f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xb355f2bc)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x14224446889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x12a824)) (leaf 0x1111c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ae31c4b857)) (.fork (leaf 0xf61ac2582b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1da394568a5)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13224444809) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xdfdb824c)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12de54278))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xc3d802fe)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x11620c05803)) (.fork (leaf 0x1422644a889) (leaf 0x168eca592))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xfb5ef3dc)) (leaf 0x1a233c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(bitC h 48 0 2 (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 0 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 17 0 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 21 4 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xbe15c2781f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xde13c1780f)) (.fork (leaf 0x1b62744d81b) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfa1d42a835) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x120890)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfa1b42682d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee3cc5b8b3)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1962ac45883) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe3dc024e)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ea35469895)) (.fork (leaf 0x1ce1bc33827) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xd85a9248)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xee1d439863) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb956b236)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x13a2644a893) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xf15db256)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ae35469893)) (.fork (leaf 0xe61ac31843) (leaf 0x105603262))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1de3b4758cb)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xd159b244)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b634c6585b)) (.fork (leaf 0xfe1bc2782f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xce12423843) (leaf 0xb155b2b4)) (leaf 0x17e2c4578ab))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x11318f) (leaf 0x148860))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe9dcc252)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1be35c63897)) (.fork (leaf 0x1d61bc3582b) (leaf 0x110619430))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ba3544e895)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1de33c5786f)) (.fork (leaf 0x18622c41803) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x12689c)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x2023846f8d9)) (.fork (leaf 0x1e61ec39833) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x11e88c)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x2402803004003004)) (.fork (leaf 0x13225c4a889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xf95eb25a)) (leaf 0x1da3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1a233c66891)) (.fork (leaf 0x1021842c821) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17a2744a81d) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021e43a859) (leaf 0x13666527e))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xcd593242)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1be3746d85b)) (.fork (leaf 0x1de1bc35867) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1da3ac668cb)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3545a875)) (.fork (leaf 0x15e2444788b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xe6dc6250)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf61b43584b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xf61cc35863)) (.fork (leaf 0x16e2bc538a3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fe3bc758af)) (.fork (leaf 0x2022043f87d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xdbdb035e)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61ec3b873) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x11d80a)) (leaf 0x10e1b1))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x4f01e)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xf55e3258)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 4 0 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xee1bc33863) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1822844e821) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xf61cc3583b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd4da2246)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x108a0f) (leaf 0x139842))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xb5563234)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023e4748d9)) (.fork (leaf 0x12e25449883) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xeddd4254)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1358ba))) (.fork (.fork (leaf 0x10ca17) (leaf 0x17a2ec568ab)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19226444809) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xe0dba24c)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xda14426845) (leaf 0x11f88e)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x12222408809)) (.fork (leaf 0x1b22844c889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xfcdf225c)) (leaf 0x1de33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 1 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 13 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1be33c6384f)) (.fork (leaf 0xc217c2781f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x19222424809)) (.fork (leaf 0x1b62744d893) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1da394628a5)) (.fork (leaf 0xfa1d439855) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xc758723e)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c23646b899)) (.fork (leaf 0xfa1b43584d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1de3ac578ab)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13623445883) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x12789e)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xbe15c27847)) (.fork (leaf 0x16629451883) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e23b4758ad)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x141852))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd5da4346)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1021c437851) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb6d66234)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x110a1f)) (.fork (leaf 0x13625c49883) (leaf 0x14a864))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xeedd63aa)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 6 5 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 10 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 17 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e234467891)) (.fork (leaf 0xe61ac33863) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xf616c1d81b)) (.fork (leaf 0x17a2744681d) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021e42c839) (leaf 0x13766727e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xced96242)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be36c698cb)) (.fork (leaf 0xde1ac2782f) (leaf 0x1378be))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ba36c6a8d3)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1478de))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xe7dc8250)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b235c63857)) (.fork (leaf 0x1d61bc35863) (leaf 0x10e615428))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x2023f44087d)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fe3bc738af)) (.fork (leaf 0x2022043f841) (leaf 0x1438d6))) (.fork (.fork (leaf 0xe615429813) (leaf 0xdcdb224a)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1e61dc39853) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xbfd782ee)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x6704e)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x12d8aa)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfe17c2781f) (leaf 0x130830))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xba1540e815)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfe1dc39867) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xcad8e240)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f23646a859)) (.fork (leaf 0xe21bc3582f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1be35c678c7)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15a2744688b) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x128820)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21a433829) (leaf 0x10c611266))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1428d4))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xd9dac248)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf61d439853) (leaf 0x125643484))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xbbd702de)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x5)) (.fork (leaf 0x16a2744a893) (leaf 0x14b866))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x12c828)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 7 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b635469893)) (.fork (leaf 0x103163) (leaf 0x106605262))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1622b41882d)) (.fork (leaf 0x1c22844e899) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d632c5586b)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xd259d338)) (leaf 0x17a2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x11de34270))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xb2d5e2ba)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16224447889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xeb5cf252)) (leaf 0x38c358670c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1d61ac3182b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ba36c4e89b)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x2023c4768b1)) (.fork (leaf 0x18628c41803) (leaf 0x144858))) (.fork (.fork (leaf 0xea15429845) (leaf 0xdf5b736c)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12d653278))) (.fork (.fork (leaf 0xda1742684b) (leaf 0xc357f2fc)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b22644b889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xfb5ef25c)) (leaf 0x1a233c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 0 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 16 7 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 21 4 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1de33c4784f)) (.fork (leaf 0xfe17c2b84f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762744d81b) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xf21d42a835) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x120810)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1c23646a859)) (.fork (leaf 0xe21b42682d) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x17e2ec5b8b3)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15626c45883) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe35bf24e)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b235469855)) (.fork (leaf 0x1ce1bc33847) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xde1ac2784b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1da394668ad)) (.fork (leaf 0x10817b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xc214426811) (leaf 0xd7da8248)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf61dc3a873) (leaf 0x13a844))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb8d6a236)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xf0dda256)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 11 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe619c31823) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x620bc1682b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23a4728c9)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xd0d9a244)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b634c6589b)) (.fork (leaf 0x1de1bc3384f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xae12423843) (leaf 0xb0d5a2b2)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x11218f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xe95cb252)) (leaf 0x19e31c61847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1d61bc3584b) (leaf 0x110619268))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1de33c5788f)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fe3bc678af)) (.fork (leaf 0x14622c41803) (leaf 0x145e84286))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x12681c)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x116a2b)) (.fork (leaf 0x1e61ec39853) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x11e80c)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x610a212422843084)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xf8dea25a)) (leaf 0x1ba3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 0 2 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 20 6 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021842e851) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ba2f44e895) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x106a0b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x121892)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1be3746d8cb)) (.fork (leaf 0xde1ac3382f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ba36c668cb)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x10e18d) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xe65c5388)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d61bc3686b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xee1cc33863)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xdbdb024a)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1ba3544e85d)) (.fork (leaf 0xf61dc39863) (leaf 0x13b846))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xbdd742e6)) (leaf 0x3603c0600b11582a048030))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x4e01c)) (.fork (leaf 0x1aa2744c895) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xf4de2258)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 3 7 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ce1a433847) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xf61cc1d833)) (.fork (leaf 0x14227448821) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xf61cc3585b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xd45a1246)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x10716f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xb4d62234)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x112a23)) (.fork (leaf 0x1a22c448889) (leaf 0x159eac292))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xed5d3254)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1d61ac2582b) (leaf 0x13583a))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1622bc568ab)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e634c59873)) (.fork (leaf 0x15226444809) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xe05b9370)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xba14426845) (leaf 0x11f80e)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x18620c21803)) (.fork (leaf 0x1722844c889) (leaf 0x14e86c))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xfc5f13e0)) (leaf 0x1be33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 1 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 13 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 21 6 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1de37c6784f)) (.fork (leaf 0xbe16c2b81f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xba1340e80d)) (.fork (leaf 0x1b62744d88b) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xea1cc2a835) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xc7d8830e)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c23646a8c9)) (.fork (leaf 0xda1ac2682d) (leaf 0x114621440))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x17a2ec5a8b3)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15623c45883) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe2dbe24e)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e636c698c3)) (.fork (leaf 0xee1bc33847) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xee19c2b847)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1da3ac728cd)) (.fork (leaf 0x10317b) (leaf 0x13de74282))) (.fork (.fork (leaf 0xe214426849) (leaf 0x124818)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1021c428831) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb7d68236)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x2023f4768bd)) (.fork (leaf 0x16626c49883) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x12b8a6)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 6 6 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 14 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xd619c31823) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x7a0d416825)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1d239c72869)) (.fork (leaf 0xfa1ec3986b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x122814)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1be36c6589b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1be36c6b8d3)) (leaf 0x1da2c45682d))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x129822)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ae34c63897)) (.fork (leaf 0xf61bc3582b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622a453889) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1de39c6786f)) (.fork (leaf 0x20220430841) (leaf 0x145683286))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xdd5b324a)) (leaf 0x10e1bd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1e61ec39863) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc0d7a2f2)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x79072)) (.fork (leaf 0x16e2644b893) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xf7de825a)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 12 7 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 20 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021842f851) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xea1541a815)) (.fork (leaf 0x13a26c4a81d) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xee1cc33857) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xcbd9031e)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xe21bc2782f) (leaf 0x11762726c))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ee39c6b8c7)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x19a2344580d) (leaf 0x1468dc))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xe5dc4250)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d21e434867) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x20238440861)) (.fork (leaf 0x16e2bc548a7) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1de3ac738af)) (.fork (leaf 0x1021fc3783f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x12589a)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ba3546689d)) (.fork (leaf 0xea1cc31853) (leaf 0x126645274))) (.fork (.fork (leaf 0xb613425843) (leaf 0xbcd722e2)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xf3de0258)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e6354698c3)) (.fork (leaf 0xde1a433827) (leaf 0x107607262))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1822844e891) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x123816)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x10416f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x11a804)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16224446889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x12a8a4)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d61ec3584b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x10413f) (leaf 0x1de39c578a7)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ea3cc69873)) (.fork (leaf 0x15224444809) (leaf 0x148689288))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xdfdb836e)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1da3a4728c5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13d84a))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xc4581300)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x12620c09803)) (.fork (leaf 0x1722644a889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xfbdf025c)) (leaf 0x19e32c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 21 5 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfe17c2b81f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x420740c815)) (.fork (leaf 0x1b62ec4d893) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1de3a473867)) (.fork (leaf 0xf21dc39867) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xc9d8c240)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1b235464859)) (.fork (leaf 0x1da1b42682d) (leaf 0x115623444))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ba354668c5)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe3dc037e)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ea35469855)) (.fork (leaf 0x1ce1dc33827) (leaf 0x133836))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xb215c2a853)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xd8daa248)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1e61dc3a873) (leaf 0x124e42274))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xb9d6c236)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16a2644a893) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xf1ddc256)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b6354698c3)) (.fork (leaf 0xe61ac31823) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da3ac6586b)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x140850))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xd1d9c244)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b634c4d85b)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x138840))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xb1d5c2b6)) (leaf 0x1622bc5588f))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x11518f) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xea5cd252)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1be35c63857)) (.fork (leaf 0x1d61ec35863) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee35c5b897)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x114a27)) (.fork (leaf 0x14624c41803) (leaf 0x146685286))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xdedb624c)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2023846f8a1)) (.fork (leaf 0x1e61cc31833) (leaf 0x12c651278))) (.fork (.fork (leaf 0xda13425845) (leaf 0xc2d7e23c)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x640a813024043084)) (.fork (leaf 0x1422644b889) (leaf 0x14d86a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12e8ac)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a233c66851)) (.fork (leaf 0x10218428821) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ba2744a81d) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021e434859) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xcdd94242)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1ba36c698cb)) (.fork (leaf 0xfe1bc3584f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1be36c678cb)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23dc798d7)) (.fork (leaf 0x19e2444788b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xe6dc638a)) (leaf 0x19e324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1d61ec3686b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2023c440871)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1de3ac678af)) (.fork (leaf 0x2022043f879) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xb615429813) (leaf 0xdc5b124a)) (leaf 0x17a2ec4e83d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xee1cc31853) (leaf 0x128649276))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x11d88a)) (leaf 0x1161b1))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x5b036)) (.fork (leaf 0x1aa2744a815) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xf5de4258)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 15 5 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 4 1 (by decide))⟩,(bitC h 23 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b635c69893)) (.fork (leaf 0xde19c31847) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x20230440841)) (.fork (leaf 0x1c22844e821) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13be70280))) (.fork (.fork (leaf 0xc214427849) (leaf 0xd55a3246)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x10c16f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xb5d64234)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13625449883) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xee5d5254)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21b43584d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1da3ac568ab)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1922a444809) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xe0dba372)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13065927a))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xc658523e)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1322240c809)) (.fork (leaf 0x1b22e44c889) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xfcdf23e2)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 10 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 1 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 17 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 13 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 21 7 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x278412681dd047d11be32f86b288cf0c9432586830c8d11961218a3b0479117e4c189e688bb18ac4ed445991ba238c4f9444590f6111222bc8c9118227ca22ac36f06e20bc2227c2c310ae111643f82f6888718bc4ed443d8226045417a443b933a264c27d44358f32248c483443389e610c61b6836b05e10b0e4f288530586215a1c4c827071110562048415083f209c45c441d866a0cec17a441b9cae399a1b4c369199110661b48cc6882f0da4662440186d2330a1a7c34f17bd0fee1a78bdc87f30d3c5ed43f7869e2f621fac34f17ad0d561aa8bd087e30d545e743eb86aa2f321f4c35517950f7e1aa8bc886af0d5c5d943dd86ae2ec21ebc357175d0f561ab8bac87870d5c5d543c180162e8a1dfc37516a10ef61ba8b4e87770dd45a643a186ea2d2a1cfc35d165d0d8e1b18b1e873b0d8c58e436586ca2c421bbc365161d0d66580837706b22bca1ccc37715dd0e5e4ec87b2872727642d3439193aa166202cc9d700b10e3e45a8a9f11710e363d7891287171034082438991c222ca1c3c6bd14d61aea1c2c6590d750e0e24c8381857a0c9a1bfc31d0bae20cc2e5437d821227721bdccdb19ba0afa1b4ccbd000232fa1b0c9df04e2198c385435f964e2ca41adc5df13c90d5e5d3832517510d565e28665178d0d4e5da8a29176d05ce5f0817317c50d3e5e9834317a9034e30580d313c106d65ca8b9316d628945b6400b80162e0c5c8400b86f606d41ba8b5306e62d141b48b3506c62c941aa835306ae0d6c1af834f001639947318ab48017002c561434f869e2b421afc35f15b50d6e1ad8ae886af0d5c57c435386a62c221aac361162d06d61ba837306ba0d8c1b28b6716d22d545ab8b5116822d0c59b8b31163e2c441be835906aa2bc45798aed15c206d456f437d96022bec07e89dc86f70dd41b9835d16fa2dfc5b58b6d06f22d8c5a88b43165e2c9c50a8b2886f32db45b58b55143e2d5a1bbc37715ba0be456f437786aa2b821bacb4706822d221b9c35d06d22cca1aec37306ea0d741ac835516062c1457e8af115e62bb457081b115bd0dd61b28b1286e70d8c590436986d20d941b08b1486d30d8c59143659616000c586436396320c7458d436186a60d74583435386ae0d4c57b435786b60d5c573435b86be0d6c56c435f86be0d847318e6115650d860058ac086bf0d3c567435d86a60d6457a435386ae0d4c572435786b60d5c56b435b86b60d747308e5f15610d760058abe86b70d3c566435986a60d54571435386ae0d4c56a435786ae0d6472f8e5d155d0d660058abc86af0d3c565435586a62b4c1aa83571cb63964555435780162ae21aac34f158d0d4e1a983551cba396c556435580162aea1a9cac9069f275c562400b93a62ada004c00914ca002a1a6c00914c6002a1a5c00914c2002a1a3c00914be002a1a2c00914ae002a003c009147e002a002c0051406001a1a1c0051402001a1a0c00513fe001a001c00513fa001a000c00113f6000a192c00113f2000a18ec00113ee000a17cc00113ea000a17bc9d913aa27ba17ac9d713a627b2179c9d513b227aa178c9d313ae27a2177c00b13a20022176c9cd00150bae4e5800a85c7271c00542d792e6002a165c8f100150b26476800a858f1f0400342c58f7e001a161c7bd000d0b063dd800685671ee400342a78f6e001a152c78700050a8e3c2800285431e0c001429b8efe000a14cc77900150a5e33a8006852b19cc00342938ce2001a148c66f000d0a3e3368006851719ac00342898c8a000a143c5ff000d0a162fe8006850717ec00342818bf2001a13fc5f7000d09de2fa800684db17cc00342658be2001a130c5ef000d094e2f68006845b172400142298b8e000a112c5c30005088e2e08002843b16fc00142098b7a000a0fec5b9000d07de2da800683eb16cc00341f18b62001a0f7c58d000507ae2c580028373162400141b58b06000a0d8c5810005069e003857d0009068e003857b0009068600385790009067e00385750009063e001857300010636001857100010606001856f00010586001856d0001057e001856b0001057600185690001056e00485670015056600485630015055e004856100150556004855f0015054e004855d001505462ac80088273155c00441378aa6002209ac54f001104ce291800882631484004412f8a3e0022091c51d0011043e26280088207130c00440ff8982002207cc41b001103de20c800881bf0b2c00240b385920012058c2c7000902be1628004815b0b0c00240ab85820012054c29b0001029e14c8000814b0a5c00040a385260002050c2910001027e1478000813b0a0c004409185020022046c1610009022e0ae80048113056c002408582b20012041c157000901e60aa800480ef054c002407581660012039c0b1000901be057800480db02b4002406b81560012034c0a90009019e053800480cb0294002406381460012030c0a10009017e03c800080bb01dc000405180de0012023c06d0009011603580048087019c002402f80c60012015c061000900a602e8004804f00a40004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x172a2d9c9e5110e16ca03dc31d010201ea2dbc93b0955160600085b68a4b0c9429245678b02279a2b2c91f1242159c2b246c5868a2224479454f93b618042a74491863a124213ac27104e90dfe30786eb06fd0ec60368061076118a60318073076113f61db8a190761110e4ed862914da110a0ccc197144e066227bc9e709fa28ec27b40b5868202d227dc4fb13cd13ce27989e68d871c444ef46c18e1a277a358c70f13bd1abe38589de8d57001c3be46a580021e222a6c0050f850d361a6854c8c4f189c4ed469d8c52276a344c74513c11a163a089e08d0721644f2467d90aa27920a6c66513ae053214ec001053919e642b89e482770c9409d4421868a108233bc3430ced19d618e807a81cf039c4ed40f181e2276a074c0e913b503ae07589da81df03bc4ed467385f200b2166c005059913261a384c880e3000c0384647864a191a146c007051919c61a689c88cdf260c4f3466d8012273a335c97d13cd19a63a389e08ccf26144f3465192fe279a083c10713b9041608289dc89eb13d44f3423f847e2782120c24113c1119623289e08c970c742e546458e9227822adc74313c10f5e39f89e0877700242ad436587ae0eec5ce8b95172619141dd8b9d036a2e7c4ee8b83170e2dc41b28b5501a62d5a322c9db023627721ddcb830775190e4f0874115021d12320c8cb0c120e3a31fc2e505d20bc231ec0cf01960bc231ccc130d923052085c10b13b918de444889113e5011e02382f48c6b255c318c93b153a24d22f2c5e515fd0eee1dd8b8a8b8b1714715462f8b8a38a21afc35f165516f62de8b3a8c5b253449d462b807601441844625894e12544f846239c0a256470346219a5e0cf4698461f98ca1c74633461b9ae622046ba461998ca1c846334615860e02c418446138dae074417b860b800a0bd22ffcca304e232822fec88b13e517ee38489de8bf3276c0748a1b01cd17de1878a07061517d6068853f048917ce3b789de8be30b44204858a8bdf115c45c45ed92be15d449a45e190fa21e44f9459b8bba1784076c9db01e2281c076458f93c205c4125824089df128c0b4847c88df27042cd42718eea278413889dc87832784128852e84772784128823b03d307a40f382f0877b13bc4f3439f8cc61aca1bcc1710a5d0dd64ab846e86e7051412c819486bb1a6434d82f286af0be42c743558d2a1a341794353906620bc179434f916e2a8c45940dd918e233423b856a80170d4c2f6834f06aa0d8c5e18357077a0e7c005835d06e60dd45d18ba506f20f045ab8b55172a2e4c5938b2901ba18544ed43c1965e2d0c1e08b5517262cdc07a89dc87832d4459f8b4f16ca2de45c18b8c873f0e7c5af83c1036a2dd21dec3c1036a0ef45bc8b8f00162e922f6c17317d90d4e5ff8bfd0bda0d4c5f745ed86c62efc1f883fb07bb05cc5f5436387ba17b41dd8b8f06c60ef45bd45ed97420eec5c18b8a87770d8c5bb8b7506f20d961ac8b5a86c70d641cf8b6086b30eec2f685ef06c60d942f283588bdf0d7c59645ed8b7a2cf22f2c9dd15f6015c57e45e3995e001c65845df99d2001467545cd99ee1f9467c45c993ba368c2088da08b8f37ec2478dfc8b8b389c2848e248b87391c1a68e48877f393c0048e50877b0e7c5b283bf0b7a0dcc5a0439f877a170c1af839e8b8716f459f435f964e0d7c4ed808f165105ce5f0817313c21a745f145c1810e279446589da8b7f277c331876f0e210866632821918cd16f659b809b167116ee5c98b950c7618d417b45b985ee0d0417a45b7856a0b9414e45b593ce20c42c045b38f32216a2d8c9491271169e3e48947127116964848a911215166642889e486a3074c4f8434986a20d2417a45979ae635d444989e48b2b279c4be8aa51305163649b8a83127913e627c89e68b17107417a8049090916264f389ab12f902be1d680af0765161e0b88487032d16162068583809e0c9a284c9910a12279a2c0c98d130915fe23f848313e115f61f788cd0af718b44ed457982d215de0a181bb033515d63ec87df05e515ce06080c305e115c6217842d05e115be002813302620b322b6c9e510ae2a4442c456b883a0c222b4c85313c9159e31b863913e515964928921123e248c17b86310c6627ca2b1cde1124e378a2b0c445075e157e447889505ed157620e832e8ab3279417b85d1088a21622abc6d113e508061008a11040915564f0826b02ca11922a9c6a7033228b40c9455191be23944f9454f8baa189a29cc6f30de21f341794537983230ba086c10d13b914c642d89e48a5f08ec4f0452d922a2a5448c45258c9a191a291ce0f068e384224dc26d0935026e04d89dc8a4335346af451f9b5a0d146d745079c62141a084c9dd04d6042228ec42309e5143638989de8a17128c19544e189c238ea283c4e11c71140e490891f13e513be27e8a3909e508f64f0823d146e08e2267c4cf13bd13b632882f689c71ba432344c7936e131a270ce35069638da26cc6ff0dfa0bca267c9ad098f198c38444b1908a12c2262c6fb0df20bca261c6871275130633f893e8963210c17944af83ba08ea148c28305220bda250c6b314f61ad224ec28505ed126e16382f6892708f44f0444f889e279211cc23913c1124642486fb0c06172a242c32f148a0caa121c9e104d6090a240c24313c111ee27b89e688ef0b5416782f088eb) (ReplayFast.packedGroup 6 0x3c61d8862901e122664d68986912f2e5408d8b9285830b0448c40c7818e031445a446785e619842334891809e00c601886728f3b27943ce88858bba15a2441ca6d0a6121c63d7891c90d727840be823d84d608f2433c2b70539217646d89e490b700d4339407d812a01f2160c2c11225124e4f0825102e2124a400c98d13c91e2e6a48d5d1ad620021bbc78b0d490d66632872518cd06d61ac81b506ed00fe20d803f06bd216669b88579a1a348a42acc1303863052429cd7307a635d214ac65912320a5435d48519b8e375240cc39f0cc62062427cc130dae3052425cc3b18850a4e4ef86570d760a4c2864845857e0eda421c9df0cae1b0c14986ba9083099417b4825822a2772411c81f0a192086632872918cd157e6b9855f1ae9207e13682530cf10a06143827f0cf1076e29882810ad104ae095828c83b307640ed82f0903b304c3678c149037198c4ab839f103307d435d48018e4e1dd43998d8d0e6e0fe4400471b8e2a1c6a3e0c9df0e2e1f0240bc64705e520564ee826b02091c6e38d89f29027356c408cd6b1af901f603e8674901f332c3e68ccc85730ae414e480d92ae0e7a400c73f1b7e1fcc3fccdcb0fef37646f347f38bca172427085ff07ba141c1fd47ef8fde27823f8c95d0cd91fbe12885548fd7310c62c47e98bae192a2e9c5d30c9508e64f08239145a08fa3f3c9df0cae1c5c361428b852e0a2c36147d993ca1e6c4cd85688f9f1a5c1e047bd8eb21ef23e6c79d13c91f2e46288d30a051f1e4a7894112791f16243803d060d1f0e179868b06ad146628b85190cd51f0632d86c28f7f1d443dec67b0e951eee1eb8a7d0d111a3e4b2839e8d171a3c34582f28f3f05b4178478d8f1a1e7c35247b9880e02f41f2414b8282052c09d47b78282058c09d47b58d22257c49a47838c7a1e0a340c6810a491ece3a886870e951ac62868a790d611ec6491892505ed0d6e1ad89da8f5706fc3d3c03b03311e5e3438949127d1e463c986dc85770aec14e478f93b6096404080e884c7094413186888f1310ac21482f08f0f064c5158194837706ec0df82f48f0b03443c1c40707c91e063f587ef12091dfe12c814103291df64f3898d0ca105fe019817f0ce5078e0f1814103fd1dee46689e48ef30a8448947759afe359c6a88d568ee7279446385688ed7278433d87510cd11d9e4f0868f0c220f5a3afcd551ad11d6e6aa8d648e9334cc6a347479a12347a1f4cd091a490e761ce83e88dd731ac640461398d6321a2d6c5ad18a9178e61f8c548bbf30fc62d43f587ea30ba0b9c173181517365f98c0a8b8f05cc60245c597e630122e1c5bd0bc6320a2dec5af0bbe31b22d7c5ad0b9a315a2d6c5ad0b8e31022d6c3f50b8630c21fac3df07ea306a1efc17307be301a0b9c3c302e62fd2016c00f001a0be402784770059152620888e68a8b1b3c0e4861289c71a2c192865f0c9e138a291c8eb0b5d146e4b785ac897b26ec3da427d93821d9a13dc27d04f512ee25e84ba829f146c0a744b78a9212da02dc54900b5075e2a281d686b30d64375437786b22e1c1bb85bd17350f0e1ac83c30a462e2220cc4190b8917962f285c48e8b377c6f647439bba37b23a0cddf1bd51cfe6ee8dea8e7737046e847379b82373a399cd9108011c9e6b88d828e4735bc6c147219ae2360238fcd6f1b011c766a68d608e27353c6af47119a5634fa387cd2d1a7d1c366968d408e170dec68a4369991a0da2384cc8f06d11c1e6308c768e0b318c63c46ff986e312a37ecc391899002e0058c268ddf002c61246eb970e0f0a1acc6eb06b22d72375cb5916e50efe71f83be87f738f41df43f19c7e390a1eece3d1c850d8e1b18c0e87330d8c606400b86c6002c608436587322fda1b1c6eb07ba0fec1f8836506c62f02375c39917f518be1cc8bf8877f39041df44e19c6613822e2ce210b8917fe70e862e883337e420c45e59bee106220bcdf5082d17266f984168803367c20043f99b3a0fe228fcd9b0a3e17246d3451f8a3e36ca1bdccd906f50fde66b83f687d733541f543e999a20fa21b4cc9f06d10f5664e83d48743326c1d0439d992e0e722f1cc690bbf314c2e6cc3d0b8f30b42e1cc1707eb300c1efc17317e10f0e5cc837682e716f40b983f507be2ee45cb83c282e705cc5f245bd970a148e5ac8b6e86bf2bb41af441b95d60d7a1dfc41b077e170c72643bf877e395220dc41b0a46170c7254523877e394a20cc4191c1a171c70144198a46385a20bc4171c16171c70044178a463852200c4010b9236aa200c51f1b6d0fe61fc85c91b510fe628f8db486f70fe4200837b19cd10062ef8cf487f3173468143f787ee0fe41bd8ce487f3177c67943f78b9a34021f5c3eb07ee0dec67143f78bbe33c21f5c5cd19fd0fa61f483eb06f633821f5c5df19dd0fa62e68cfc86d30da41f485ff19590fa62f18cba87ab10641ea85ff19550f562f18cb88743105c1d085ff19510e862f18cb6873b10041ce85ff194d0e762f18cb487330e641fc8365177a0faa1ccc17317d10dde1bb83f707d20f545dd437782e62f9a1afc3a10b7a0d7c1ce837707321792374cd971b2a23344f24411882227720c3c1870312022c2b5455790fa21e42ab84448867279c28b84328bfb35cc6ba85970bf91b7600087d70f521e22363c9e102e20f022e5c31d0ba2172a2ecc31d0bb2))) (q (ReplayFast.packedGroup 6 0x1eb45144a5f8f4a206c17b4a5990320a5417b4a5783ba29461268202949f14fc45949ef8b220d5a274c5d713dd119e20483e4883f06040af86e308cd087e465841e81a7032406682f0817f02fc06989da843718bc39b406b94aa288c10f88b50fc2293c52a8a23043e01ac27488b90822134c4ee804f0435293e52689de80d701ac0a08430949b27843b787e30d220422513c0b902ce00c22e0c3df12ce14dc42a8c00843f13a4269806b144e01a43bd85c113f6232c4f2421b949a087c10d8062949b01a40308107044e0432516cdc31ab235b46be8d8d1459291e46588b880c3018403282028fbb276c04380ec8faf1f5c3ee88fe948725543cb49639af2147e4b18d890a3d29063ac8a30945b0fe40bd8dcb0e8a258c28f8a2d1b11042647f83d680eb277402a810880db01b403a820292b3271c4ac406980d201bc1014a3f93b61174533857a947b1a1c3ac874b11ff1bcc37882f2823f2e545c9811f13b91d166e18dc71bb61d142f284e1119e141c2ff88ff0b9128e64cb8670946f278412e8a318ab62a2c3424a2f8fb622ca516cd790ebe3542514c7930d4907be6978a4d1a6101ae26984e903de28b403581ff049609645144a2d840a08041258a2993b618244f04a23906a2792321c34f13c907be27484d303de20d44f241ef83de01ac102824b04ba27843488a2283df13a42698a5503fe09644ef825d13b6092c4f089e5119622d40f789df03fe092c4f0825d0de6190a0f7c64315161bc42ad81ef0fc20bca512c7e106b9288e4f0855b0d0a2a2c4ef4a1f80aa041a50ec9e709ea294c27d4a1b8d3224d250cc19d1412066a50bc9e107ae29c4334460d8d1a255c49d45d38dca17ac2e943c3878618345ab8b8303690f0e4ed8b6d017e2d5c1e1438d92aa0e3250ac16b02de0bc2509c95714230d5449a4a0f93ca20d43204a059ae6214c06fc0df05e9280e0ff806b040928064ef8c4f0c3e316463749ff93b62db41e149fd8e16322438883d50a420fdc38f8d110c5e349c39b8d3b0e7e352c2f28d5b09c235ac4678d7d0a0e36342ff83f90b921fe60bd87f892df18344b748b3917a29cc4594885910a2792201c8f3080527ee4ed803d04b2039a4fcc95112ba1782263c4c713bd27de41d883f05e527d63f0883b116927be41f85eb0c9527566328c670c321cac4f9418383060034170803313a927b663a8c4f18b127ae169838293d31ec448c49e3865a290c19549d99356159a4ebc0cd0ce5275617885730ce5274e1ac882105ed274641889cf919622d24e6c0c91391272e12881968397072c0e789f09393026433a49c787e627c2315c6150c560bd22bfc17b1b9511fe15e84fc884305b44ce40e581ca038c0ff440388fe15fc08b83f3080610824e2c5db05ed270e308860f05e51dce0478772820b041450d810693831bd44dfc9af130d26f615f84fc937717543c982f2908b1eb442249a980aa142a4d3c2bf057a268e48d8a771229268629e89e5106226344f0898513bd267e20e830a86b7279440f85ca811f023c1ad499d890e25f23b3c76713c12646195832f094a0afc4894989920e29d448649858dea26b44c34983912a1ec44c0c003079a0bd24bec03d032915ae169856a92f327943c9898d0a6125de05980df0bed25d63d686a492e701544ee4971828209640ff496f91a222d23abc75713c11d9e3b78766904b26ac4c3476b8c1220944ed47578ede1daa0a3c7510eae065a09fc13f028e04ea031c37d00c6041205fc0bf13b9220e4d6866a82172774089809702151fce074806901d51e2e6098c150392074417a4119832a020c0cb408583fe02141014117822e04644f846e9827e052409d45c7806a05bc0ca43c3836a0f0c44b8b8087b31dec20883d91179106e1a182f687eb2794441867c807f106c60089db007e2db42e38537113a0fd2311c6230dd236e469e8d4b1a6e1e2a399c6230fe518be37487328a3f1ba428f45bd883618ba1cec80f07390fae40783ea86bf106c1af85bd190d0fde40783f68e17203c385439988360e621b2c41b06c905ce1af841b02e50d8e20d83628b5b106c1af85ac8b5f106c1af85ae92db0d7c20d85c68b87106c1af85c292d70d7c20d85bd1901259e20d835f07e90f7e20d835f07bd0f0e20d835f078506d620d835f03691bfe00586fe8dfb002c37e45e58c46179220cc6230831105e31184168b93188c2e4473b9b721cea39bcdb90e6d0fe637483f888031ba46c9840092c736e46de417b9b7236fa021c1950086066a0bbc17702f60bc24b0c941128a27ca4adc2f70f621e8c48b47798de21bcc3b786630ef20bcc34581b9073d2566479842113e1253e1288171032920e633e8a8f0cf120de41b883905e522164658884879f319410b8c66878f0f1c1e789f0929b255c49d494b93ce1bd44d7866a92731464496c6f513bd24a64f0816b078124264ef89ad0cc61b0a47fc5631bcd23ee4658607116923ce19b833913e122fe47088be91e31074158833081df276c0758a1101dd23be3108d3a91db13842ff8507119d23ae3578a850bf5239e1ae893491b7251c49e46ef8f262412005c41b0dde002c42a8c0080170e64005441b976a05145db435f883601041af48cf9c8a0efa461c0bb02de2242457c171113f126423e489d8c722fba3f7c6570d9e1aea314c16f00610ec64f080bb0fdd) (q (ReplayFast.packedGroup 6 0x2cee4ef8e2d137238ba37ec6f7186a1bf210bcc5f13d9084e10b821305e92ce628b89b915692cde4f28827119619e237bcc291856077e0ef89e10dee277a59ac0570b46278a599c03b0ad52cc62bf8dd8965f115c2984b2d8d2218d2595c92312191e7e0ba879e96531bac1ce4b27882222e2592c0410c4d2c8e05f878b023e17024d1c2b3058e268a590c145120d2c7e05f89dd1706225c1ef4b1d881a015458b4b1b85e627dc3524b1789460b4c19340f5817e03d45c18b9307bd2b4e56980bf96aa2d5c05f89dc858b0a9c16289a29627299c6934aff93be198c4ab82c0841b107410688f295a72e0c0da4aaf93ca231c2984aad855e102c19849bb93ca0fd44dd856c94ff1f843cb48498a7e2ab2423c6990c8d1b7648b8a97123117660a289048a3309fc2b6437993c2092c4f081dd06f113c62bd845d147e010412e819488370f9c5574349879a223c20d42259a5e0d2469841ed874231bc64240458dba2c4c4af87b5126a278434a804503da276c54a89dd01a2273c4f2404592be24d434a86dd13be13144df8849008a211c32841ed81762772022c6dd137e277c4af89350d2a13143da8697008a180c11289e113b609442328271099d03ee27884eb0a5d01164af89350d2a1b744ef84c5137e212434b8a7f0f6a1634022895f126a1a5436e89df098a26fc34b87b51635011658b84c5109214644f089db04a2123c4f28aff007a03ac0748ad3033204640ca85d903da011404d84810a5e0bd44ee80fb155213ac0574b1b909227944e889dd13c2092c3be8b1993c2077429f8a9c962f22644d6866311ea14b2374c1190dd200d41784847931a279239dc66312391b7642386dd0f2627921d0c73b07410e7639d839c87ab1cec1ea47098e761c221b4c73b06d12c564d68ab48837106c17a4b13830226fa588c2ab05392c3e4aa893c961b033c0268672942300dc0e889ca93fb27840ee824d153926fe4af8a108fa720d44f245398fa614e23fcc73b18921c1462e8369109627f202fc83d137d017602e805f0759019e1db806707591c4e6868d2916161c346a587131ab61c7c6b5821b1afa1cfc53987f90e652c2e69488ee9613277402a8814960f279c41e866a960b07941b6809900f5233e6ab8d6d0e4e086c39f85e509c2233c28385ff0b92379c6ec857f14e635f43ba8b038c36358a425cc7313da187c4254b018cc2277a57fc77b07de22d441889e495fb196436586ba904b277c1498a6f10850d36282834c8eaf1b843ab46bd931a2092252c6bd0d76015c252832695f7278405d823f13be09c457cc6630d75113e3bd88c70f89036e22789e480b7016c06d4af7800a0bda57ac0690fb92ac604380f2889f2714227487b93ca21ec5584af38f621e9448d4af18496280a577c015002210c2505c69713c2092c54e432d8662282c1964aed895201541934aeb93ba02ec4ed4ae984e21dbc23a4ae793b60934572c9db02261f72571c3fd138d2b86330864695bf1b9c44c4add92ae116c49d43898fb60e2256dcaa913cd1b160b7802c8c6718cc362473b9926097464843638e760d8c51a8c0886c70d8c6104a359826305451a8c0095b335146a1883513c92b1e3b78ac713c12b5e3b7822f142d0a2649289e50f62176c227419d84520a24179402b8d22285a014c02b0052067256ac4a509322462569c9db049a1fca156c2ad05392b463e88957128e24fa567c17511212b3604d82bf10ea10341d64acb80aa10241934ac9838206f44f8464b8baa192a563c0d113b929fe49e8a7f12692b165f785cd183a307c42a8c010b892b0e4f288cd0cf1273e1a989ce9583288c4e789e4957f26cc3364abd9372145c4894abb828607240cd4ab98a3e2ade6bc8d7b0c36358c3ad429b853627944bc898d056627142b4405780ae277255ac66312ae244a559c83113c92ac63cc83f4955f0fb44f84aad93c20934062852e955720dc5144aa990622a32552cc650426319a550c7e10fc6131254fc94912ae130254ec9e10a5e28841204a8d931a18ba042c08505e91c163828c4f18b9203e29e857109e51a763f1893684ef1a7413b86268e6f0934333c1dd048918be4f38651151a199a0bdc62f02f51006200817a87d7100439b43a187420faa1ccc39918411cee1b18c2282f705ec39d43f782f637321bdc3f7101e0dec68b4a9b87ee344a533c3f71a210fe66c783f88dab035453346d193ca157c36a86d10bf92a6605f89dc952b02fc4ee4a93817e27724c8c485132124562968919122a25a415f832694d7004c5354a8f82c205743f18a129107279c0ef8882941f10344ee497f86ce283a448c0b911211f3e34887ce8297058c0a542e193ce26344bf417f85c205fa20fc18f083d289e0268a26907320e44f24629818618a22e7c6e50b9e179c32547bb8f7627823c8c82f0f2117362de85cc892317542f58490950b0c9417844e98dca13a2541c5030aca1d8422e48eb84e223ac4ef4a818fc61f841794a7d9356199a083c9dd021a28840834a1f93ba09ac50f4a7b820627c2213c425084e0bc253bc6ed0ca129d64f3857109e929ce6c683f880a7014c339424f891a0d32123c24f048e27c2536c0d114d929c617983550cba1b8c3274a6d817602fc10f89da94d71e244334a69931a199a533c0d705e1193e327864694cb248c3d2891494c70b0417b4a619052) (ReplayFast.packedGroup 6 0x104428b89b908c6116c235846d08d2255c27786630ede2ce4160839f10320a5435d880300ae0bdc55d828387b62642140c24b146d09864ef80e113ce01e4465846308b611ac234895706f218245b08933125e1f8c3f084ef11fe198c3b78a4d0d7620640ee8a1d0a1215ec35b8281104503864ee8549105e20cc4f3883513be118c23483bd05060d7423482830a2e26e4231845b08d6255c277840d0cc62ce43b782c1052a11ac231845b08d213bc3318a99119611b44ab876f15a20e7c40c80e100ae201417b89910682176c20e814304c213c2141c9e114421d8a130c26105061aba2a4c9e708d215244f089dd14421d8a35bc2f70f620a3c2d2454988da11a4231846b08b6227c4ef84ef0cc62a6403c88cb12ae19045b0876f0d2224bc3f187e111721acc40c88ff00ae2b5c5ad875d0e9e0e4c28d88e90d6e2874284857b093626ec2b688470c92271224dc8190cc60b242a489b3052a2b5424d85fa8d6f2d9446e88e30a0506c660086b680f306c4418807883ef07dc22e407980f206c44ef846913de0de456d49ef931a2612452c1df0dea14bc12589e090b3346c682862110b106c603c846913ce06c41bc48438d1a1974327481f8bd6192a3d1c26b0be90c0e18181988363279c1b381b08c8b11ac231845b08d213bc348895713be2d9433189b70ede20642fd85e90f6107a612e824b0c8906c6236846908c611ac22d889f09de1a440d889e700f2255c2c08ad10ce6277c331876f1032285c0f484f313721eda35bc96d0f4515f622285db0ad906c60d889e700f211a430483788363279c1b384a300f211a44f38379103e118c23481df09e61a4422d846b08da255c44f840513be0f943788a8b0cc626e41cf86b70ef222941a989190bb624fc33681b1128a15942be481f88c611a40ef84f50a1213cc251807913ce0de4348845b08d611b44ab889f13be2a2c33189b90d6e232c40f82810d5d1f662ee87d880f301e442189ef15660d9c3be49ef90860d9c4f3484380f2210c4c689ef1062261a4f7c843135a277a4c0c85305ea235e6b983cd1ae922fe0f084468d7b20ac35e48439086128c2348463077a112403c89570d22277c4dc8663158e20643db484393c203444ee47b7908616fc16088410bf51e8e29b889d0b811d8e4f081dd0b1d1cc641388be8cf335cc6ba88531302157a03cc07913c203444ee457b8f322caa151c7930f521a9213cc87b01b506ce3c9856880f301e437a89de819f1b3c36b82f680f3077c231846900f2142450e40bd84ba1d645ab40798cf206cc348846908c62a6403c8835019e077c279895713be26e435b8a8b156a198c1cf85db0546246447f81b113ba02f446588a50fe215ec13c86268cf3278406889dc84f31d742b241b388d2118c2358079106a033c41a89df03be13cc4dc89dd03662ad43db82bf053a18f2067c1df09e6145c4f3407993ce0d9c03c409198ca084c633407988d2077c23184f3026e033c2ee84a30cf2023c236807908d2077c23184f3019e176c251867912ae1a4435b89de80f327842c780d10496160436a81410276081c048807904ea05340a782788d6f26e45458aff14b119e64f381df08c611a41b386788b3f167c1ae89ef05e514b63d8891b0a5a1e8c32d82f68cf3279c28b84f2888f050409d40cf819e03444ee41f186ce0ef2067c0cf11ae1e6c2b440cf93c2277446580cf08d2118c0ef846b13ce15a43c984a303e2050431e845509e60a7415f844713be26e455a43db868210720fec9b7071907c63488679058611ac5ac8a9908b611b44ab84f1050a07f412e87590e62066c0f882f70fde277a0feca9908b611ac5ac846d03be118c234862700820c1c1f683db04aa27fc2c988ff13bd07c60f881fd0d6d0f6e4f3830707b613d42798501026e03e23b0c7630ec227ca5bbc41d062a019a5bacd73079235d25b3cb6705e52cee30185d2964b1e4c4424b238ce616040f448bb904e238445d4673806a19cc18c830a95b310c42c040e181c21f1253dc5ff0a0d03e6183830b01f229ea4ffc195133a2c9237bc6f7164502fe05f89fe8e272b6459d8712919f2cec46747f995b22cec3fc45c18dee02fc2e04a2d967628b23a2cb3b0e89188e56c8b3b0c4500fe05f86f7007d1cce59d87328e932b643a4435f817e1bdc1af471d95b21c72290cad90a4105ce05f81728b5b02fc37b85ac8b5f02fc37b85ae92db02fc4b645c3817e1bdc2e1496b817e1bdc4b54967817e1bdc4b343df817e0f7a0dac0bf036914de37b85368dff1bdc37f400b8dee002c61b8c4c89c32cec27045079676141a5b9cad91a912dc637b8c3496df1bdc6194b6995b2352a3ecc8d70fb122fe3ed88be96cf19844894b6588c6116c235846d08d2255c44f86630db92d8e32c89250db92d86465860911692d7e01a802c96bb26dc55a4b0d806a2c3245fc8cb0c1222fa5adc6090e952d661f787c491db2cec20c88ec96af050c50c808b04092d5659d8dc30ebe35fc539857f15721d125a9c9e7077a078421840e7807a039a5a8c00713e12d3e0a28906969b31c461d85e292fb123c4a4897c9697279c418877c969302ec4ee4b478fb622da5a2c20f13e1184e30983a094ef279c4c78a76968729241824b4185ea107414f830c967f102c1dd4b3d8f362aba09ec149027a04ea496c517125a279a0f7c1ef1a35)))) (q (q (ReplayFast.packedGroup 6 0x32146278a5e8053313c33185630c42283c68d89e1049631f46828ad3158a2dbc6e98d6317de0d941b18b710dfa37bc56c802906760cbc15f8917124a19e43fc8d5095ff313c5008c5916992b7e6b18d5d10452b666b18b710dfa26046a887f8959b26b45508a7f931a261a474ce1b189e31f46e98d6316e21bf46f789811b861fe2283c7e50fb621045f78ad3158a2dbc60085c50246361447489df189e141a2ffcc850741141e6828bef06ca0d8c37e8b7118921c1463e83690e16346c310871118ba212c64483d514ce349c69d8b690e3a386c6e98d631bde141c4c085fe94c70bd420e82cc94bf00740108aa50f1631bc4c9c537188a31622ffcdc31aa2158c3fc407f80fe19d2283ce1b18fa374c6b18def003a0084552878b0a6e311462c8c6f190a0e8442c8b731aba35ac393877514e610042b1873f0bca13841f883bf0a0e17fc2e48de71bb2370c2bf4915856a0eb2474c9df135a2a844c689868317062c0a18b770615210601d833b0615208e6b587270eea086c539873f0afe37646f385c911d91fde4e88a99048627723f8c9e7135a2a842ca430f95b6277a170c48f127504a609489f082470c3c09182e10a7e276c30489570d2224d43f08a4d13bd1f1614e82f0861f0c3c4f040458fb60112187c1230a7e2b6c4ef412382462b6c4ef42e193ce255c3488a8f126a1f8426c82e080b3015c02c429d856a0a7204ac3c7012a0ed2097c511025e0eda091c9df061e048c3e289db0c121f8452647c5861e255c34889348beb144428084f8869b019c20e429394f226cc3d1425b84b60d32091c123052611744ee4123861e276c30489570d2224d43f085f512ae0c3c348893511521f6c149824b03ba048c4ef45f5949a277a091c69112ae24ec4ed860906ce232c4ee86630ede1eec56b85f504ce1aec35988190272015c091430f852619144ee430d861e282418647a3928a258428189a512311e8628880668b87170c1ce42938526277216fc29514c50a4e0d7869712ae24ec3d0893513be22a43f087e305be276c30486971196198c47f876f149a1aec2a487bb05c60a6456b81dd06ce198c35980570d760b5c40c8405050a1ec448a89171372269427c8acd12c2142414987a28e671cfc2bf87f70e651e8e2d982f68f431a5c4ed88cb12ae278406881dd02ca08e4138813904ce277c40c8663101a1aec02b893b0f461f1445888a90f761fc455089ad0d8617ec14a87a08fe30d9c0ee895702451f164ab89348247251409147bb93661fc2091c2d70cc610141688785050a0fb43d88915122e26e415f89bd09f20cbc09188f28f47255c3ff89348c9f23dc298445d849607743d1428593b6176c2b682850c6e0a6422e423d93c2034411e464593c2092c58c451b8f3626340ed449b9bc2249c6f1444f858e14c2131cd591ace2adc6a840318062128a12bc257032d05fe330864e809b013405c817e8063208c131803088772b6417843e593262b7a148c09905e1098e3488ad084071dbc4ef403190461a44420846308b611ac23689df0ede00c4370820305220f5c1178a5e84070a44411846b00f2276c4ab846908c621044ef876f0d22198c35d803104062d6422787c507fa00f4370845b0bee11b413188b5133a04640cb87e30fc2127c0a2841d039a03e457083410a220bcc067843b07c90a46411860f08d601e44ed89df00622d64227845b0bee0c6c24d87e10521126e45e869113be1dbc406805712ae206430883930a3623a430786e113361914538849b0f2614c2351cae508390f962eb82c28407277c370876f083e1ecc53f89c28063208c34889df0ede203402b89570cc61aec420807913b611ac236820303be07740f081e507ae19a454a860f04ba00c4351869f127e2b845404031933a00c4591420388d2116c03c89db10822b0441189df0ede255c34886630d7611ac2fb846d0406255c41189df07ca198c3dd860f15fe1e5a3ddc82313ba127c4ab846908c6277c1f2845b00f2276c4208ac10ede11ac2fb846d0f7602ec39b826711e6140456b8a1c840700f412c81990232073424f841d11e608540438202964705141788ae10002270a580cae113852bfe3408a80805b00cc0164ad7931a26121f2c6f10de62a043cb40c586ce0fbc06283e48c8b277c4db866312ae191448986f10ef21eb44e188b495ab23843ed88bc9583097c1fe834c8407140410149ef93be1dbc34886f513dd296628084fa9047278442081dd14b11c6638c882294bf079c591867308612966234846d13c201e44ed8251153a27724ffc7470e910ace05d89dc854f0acc153853093df277c26385e9138b26dc52f8ab493231b8c37282f290db0fbc1834105820a2772420c9df1552279a3d0c2c110810dde3d083768f730d9c1f787b890bb0774342481f8cba191a13bc85d04ed1d8e379881e8a931dbc3a544f193c21a1c34243db86ce2b02130c32515010386540886d0c9501e6234807901c226344ef8adb04c22a64304837884c320c44e88aa11131038623489e701c20984304837885231f8c538426180f20984417883313ce20d44ef80e11196118c234895706f20ef44ee835d07b6145c4dc846906f20d74231845b08d611b44ab87e30fa22a0447f8673064a2c04277858105e20b044238b0503ca27240a2876f0b7e023c278881905210f6e3cb834f0502) (q (ReplayFast.packedGroup 6 0x3074609828513ba06444bb82af09f9053e5668b15127a0afc247830706160f641a6407793c204d44ab897d143224f4306810f150212cc18e84b9029e01dc09d857305e2119444881b6829b313c4ef86211a3630042b18dc31a0a374c6b18bef06ca0d8c5b886fd158a17145b78c490e0a31741b4884b0e16322438883d514ce349c69d8b690e3a1b3c5b988590742321413a8a5f0a6e20746a886790ff102164f08a8f007a077412c895709b6132c4ef814d0d2e08c449a893b0fca1f84247829d10820c2c50a8335063a01f40408a710109053601e89e104b2255c59189df1372255c3318919124e249459c82bf0582313c26e8e1b09b6188468d8bef06ca300460485631b8634144f0853f1b0a077463e82591ba6358c1b18b710dfa37bc14e8b4d028619e46a887f916de30746098285032225dc0a64b4d826a255c4be8a19127a18340878a8109660c7425c814f13ba2244178807702752c8e3f282cf127a123c0cb877f0ae611dc2328b05036d053619a82cc80ef01dc0a64adf81320eb256ccc850742343250fc6f5142d196e32d89250ca61c5c33b45a5891e1692476c537188923a64e986ea912b03d417a485b8a6e178a3bac27518de14dc1e7878a8e9335cc6ba885306911b3e6e98dc30ac62b7a35bc57b0d6d16ae4f0853f13ce26b42b344bf9a1e348a1a4c895069112f66b3830f9a6e2dcc6ab40ff81fe043c0cd426390320b7a0dbc13912ae098a091c24b02ca286207ac2af066a0cba014c1b7061e276c09180f516c2232c30488b90822190401484bf049627743f2816503ba09ac12280cd097a10c40a081ab143112f60ee816513ba09ac1228a0d035628640a1814101a60a74053832f083a025c25e8a1e897f1f844ed8609149a277a25ec073076906de4ef89db024603d45b08641061e00a4465860911721f840db8a4c872b02441bbc00513a506de3f187e111fe28342088957046e08ac0b287e510b6092c3f0860913ba2c24031809b0132192c1ae8a8112760c9424782f10aee10741978431014e0a7207ac029061e048c4ed88cb13c2092c07a87d1053503d618789e103ba00a40b2824b036e341401489e102ca092c63e8c4f13be0c3c0918d8513b6232c5698ac516de374c6b18bef06ca0d8c5b886fd1bde0ddc68d8a0d141e188414d87e501ea13ac6a88e1b1b86158c3fc8d7310a6235c1ca81bb065e0e5c50c40f593b6048c187802913c2092c1bb89df1ba637bc2b18acd1c362b4c5628b6f13be2fbc1b2836316e231246278c5d109631f464483d51a0a299c37e87050e120dec42a8d8513b6232c68d8a0f0c421c446938d3b16d21c7407a8537188a2bfc64283a110b22dcc6e18ade836f06dc12043978286107214dc29b11690dde465838f0537277454c855481eb27840b2824b16d62fbc4ee855503562a6407a8a19116a05043f280d3053a029c26d83ac850b304c60a878b0682033a13dcd6318ba212c64483d514ce3164637870f1a4e321469d83a116d2343438e8d230c4509d66228afe84c7043c04e84b304ea09ec25f4029861e276c4ab804300521f4446d402993b6048c014864116c2255c46586091172277c348893b0fc2276c54788cb0cc61dbc47f8b5b0d761acc40c874f04c6015c3f088ff128225144ed8609119626cc149828505921ec41c9856d122e16ac2ea82bf097a2a041cb8847120216ca131c91905be23dc47a81da8087077c0ee89df005727843b7802a8053048c4ed88cb005227744f08957126a1a5c187824b116a2a6462789df0c06284c1bb852f127a123c5c188b3082230046c28ad3158a2dbc2b187911452346c31080431a0a2fbc1b283630dfa2dc45b58ad3158a2dbc624870518fa0da43858d1b0c421c4462e884b19120f545338d271a762da438e89e1049617144ed8dd31ac637bc1a1801d00422a9452f85bb0f1632142d683a10dd621641ce8b730e8e35743a48d6b04c61c9c3ba851f14e60fdc2008dd90e82379c2e488ed1c360f9458c404385360db407d8043028210c423b8672808735444ef89e1049634145f7836506c6010c474429b9a0a2fbc1b283630dfa2dc45b58ad3158a2dbc624870518fa0da43858d1b0c421c444f0824b08ca277c6278c5d109632241ea8a671a4e34ec5b4871d057e0004133813913b6255c6f7829b0282370c367856313be198c6e984dd1372386c48c8adf124a2dcc2dd88590362141a367c3ad0132040456c429b9a0a2fbc1b283630dfa2dc45b58ad3158a2dbc624870518fa0da43858d1b0c421c444ef8c4f18ba212c64483d514ce349c69d8b690e3a158c24789e10496276c6e989571bde2864021810f096612d40eb81d50dae1b3c2dd81b1188a2bfc64283a110b22dcc14d8e1b1b862b7a58cc4d516ad2b6623b885b05e1141e1d08c4515fe3212014c9df0a0e158c6e18d0517de0d941b186fd16e22b4c5628b6f18921c1463e83690e161f6c68d86210e2230042e281231b0a374c6f78acd1c3600a40c88c130a6e311410b8c8907aa299c6938d3b16d21c7456f8b7310b20e8457f8c848053255c283848f12761a5c5668e1b0ac6370c6828bef06ca0d8c37e8b7115a62b145b78c490e0a31f41b4870b0fb6346c31087110fca30042e281231b0a374c6f78029003a00843c58537188a085c64483d514ce349c69d8b690e3a2b7c5b988590742) (ReplayFast.packedGroup 6 0x27744ed85f713b6096455d86a286371f84214842b13862a04526831d05e2027406689dc863322c452640df891e04bc4ab869112750146033805101bd04be09781d713bd0c4e60e8b6e81f303e4183412f804a04bc4f081dd062605bc0b5843103aa02044e689dc862f07242a9431583ba00f43bf83150862075404089cd13b90c56061809c86270094097844113c2077418989dd01762c140ea844d088d0c4e09789e1007a030c36289dc860b31bc29b8291909e274a118c3551275089e5b589db17de14dc2e0881d0b7507ce0ec844683af2a344f341d588ee04aa0d6c36d15bd062e4208517057a0c742ea856d035a0dac37481b70316162c22383cd086e298a0dbc09707a60eba0d6c2bd076e019c43383cd0dd2162a0b1ca731af215fc28f8744825f04bc4ef8aa913cd04de2a28c14825f00942248a0f057a27844ab812f0d2e05bc0b5893508621f941d6812b01322772097c9e103ba009422684410496111c09783670a7e0b4443381ac825f04bc4ed8025057a283c22489e103ba113422084471196058c097802513c207742268441088e112409b809d019a27720d6c6d50a5d062e0958011006a1ba44cf4163951e255c49a88b50d1a277454a8603013a0bcc218800105220eb209bc7e5141e0af4218812b075a02644ee412f93c20774012844d0882111c4ab848f141224f430687e515020c7409589e103ba092c09789e1049604dc4f082270d8a277209bc465019a2772097ca9d13b904ae2188a6b05e1043e69b8b72812b00f44e54025804a0252081c9e7135a13142ca40f986260c1204acadb13bd01de2f385ca808b0c6c19185f6805307840f282f0804b009402289570fa21a4449a402592ae03e434b809501f21a5c03b8029007a011412c8957126a24ec2478ac106160c5c01284ad035a28ac0b18167032610c40a1818b083a1444106812b11e5009601e848f06160c5c34b825912ae04bc01e848f0d2e09640b7810f004a05bc01e848f06161f8c3f0869704b2255c08189de821f064c0a2810f13bd04be09b803d091e0c2c18b831512ae04ba09bc1930286050420e84310682062c4ef876f0cc6206c4dc82de825f1f8c3f0869713be1dbc331881b11fe1aec3db81c913721074033836d06d610c450a832513862932087c7e30fc223fc5808a4c82071dbc33188ff142e1aec0e486a313b903e603b8029007a01144ab80f9095a125c08187e506260b5449e848f0efe06645608305086211dc0de83f303ca277c4f88ad70be9040e014804500ee03e42568957020606dc24786911275040e022802900ee03e451389dc81f3255c34880950d2200f412c89571276123c08c819915820c2c20e831501f222444ee40f98efe0c5c21880670a22277c09b876f15f102563f2893480ef00a401e804512ae04d403b8697046a24d449d87e5091e21b4183830b07fa040c2a1854b097606bc2594077826a00a401e804504b2255c03b849701f207543f2831f06260c8449e848f0aee1dfc0cc87ab060a10c423b81bd07fa0fcc4f88095021e04bc1e58a6283ab00a409a804500ee03e40db848f008a255c348893a836f00f43bf8199060e0c2c21883fd07e60c5419a8317021f06ec3d08ac881f30b54014804500ee289c4ee409d85aa19ca03bc135007a09644ab8691129a24d424787e50efe04640cc886d060e0c2c08783fd062a0c6420e8317096612dc2a3854303ba08dc314843100ce01f426d87c4808b00a44ab8077013a011407c86970b4d03e64fe89dc808b02740148077007a06dc34b89e112ae24ec247816f02d610c40ee80450bea0c8c56089e103aa04e407c826713b9075623a80bb13b906de01489e100ee077415983c0813b01dc014809d12ae06dc34b8947127506de3e888c713c2077406383c0813b255c04e8697126a1f94014895713c201dc04e86971276123c01e8d5110da3614420830b02de05ac2188ac117de0d940b28c01181224d42b18dc30c42341468d81dd18fa09646e98d6306c62dc437e8def13be313c5668e1b0bea06dc09b8c13032630740a18b6f140a1fe209bc30b062a0c5c0e481cd083a03e409b8066836f2bec4ee414d91e606da04ec02900ee27f44ee407792ae01dc3e888da80ef00a403b83b113b90216208831711721dec1864077805200f44f0853f0a5604d412c895700ee1f6c15987c7127a24d424789450d2e065c08c8465021e027425984b503ae0c8c0878307061603e43bd8051069622f40ea86d30aa101de014803d13c2255c042836d06d628540f9808500520db44f0836b142a13940ee825900ee05040a689dc83f3180c4e741f38fca11dc49e848f0efd05364488430810b27845478029007a14ac09a81dd04b2255c042814d0d2e24d449d87e50fc2123c420830706161dec18b8315066a0edc033818b05ea064c04581c513be03e428083d1040215b42eb8a70836f271c186414f9ae635d44c083d10792072a0a6c029007a278412c89571646313c4ef8029010a188468d8bef06ca3004604803d1a0a278429f8d8503ba31f412c836316e21bf44ab8def029e278429f8d8518fa37bc2738e1b029a2e0c0da414f853a01dc0a28143029e386c27b850903e607e421a8d5118ca30ec3838c4706d231743858c730e22322429083d514ce349c69d8b690d9e2dcc42c83a1190a31bc62c8c4316de))) (q (q (ReplayFast.packedGroup 6 0x36144658c7d004a186c6f788b911ba238c0fe8c3b0bc62b346e1894d1c36086c4a2894113aa1bac1ce84ad145907f62e98a7080d7278429f88cb0d2e1a3434a81fd00d6180c4538a6105e501ae465853f03fa10444ee84e514760c1445a87e515020c742e985d5117e092c1788a6b0ada134c035888116ae1074166858a8dd3168c2d5c76f1019159e34885aa83ff277c37985eb0ede131a0f2c1e5010207fa16ec76f136e1ba20b3c25d04a21a1205fc0bf004a279c4d5856681970b740b340938bd61fa203fc0cb012601fa35ec8d91471191e4b5839c82c735f46b38162860729841ae416782ce2c3214dc75d0e9e140a070c7db126902fe070803d053606ac0d780bf0d22255c0cc848f1275038605f869112ae24d44ed80bf0c12191c070430186020c0a323c29b035e1f844ef8a4d08ba2772070c957004a0a6c4ed81ab035e02fc348893b119618243ca88b9033201044ef89db0c121f8c3f089b711fe03822d5c76f0dc20f5a2a7cc6f0c25153622287b10a9a0bda265c4d90d790d7e1af83a081c3276c46587e30fc21a4407084cb0a9e0bcc32f88f90c8d132e47188dd0eba1d3c28140e18dba246c32f80e0853702fc01289570d22277c3b7881b136e132c3bc8934847b251c3cd8904817f277c05f89e102ca0a6c2d5823d13b91bde301860705e50aa620e82f505520cba14dc0bf13be1bdc14d89db15b60ec44ee429b93c2092c0b287a1119627841258acd05351e863f888830fed1df62f488768e67238451746f793be00944db8ab5004a27744f380bf13c221bc536824b0aa909064f0824b03ba0902374c29513891b3e34b86a386aa11942f588ea8c9f374c6e185630e65183629b85de8aa323342b64315942a08ea0fec8b903fa293a182c8e10fb6293a0fec603150104e654189da817f255c2a880bf151e00944ef86bd0d9e131205fc9e1004a279c0ee80bf06ce14fc2fa89dd13c214fc0ee8957080e0344322823913be1a5c138813904ce26dc331893b073e2ad40fe848f00ae0afc09582d1062902fe30686a313be009433181fd1a0a31f45f7836506c61bf45b88c3b188e1c141b4870b1a36188438889b712ae0b046278c5d1b0a386c6008def017e26dc55a886f0cc6255c465821f0c2e1ba205fc0bf158a17146a88b6f0a42310c4258c5919120f545338d271a762da46ad864f16e621641d08c85060a2bfa327cdd30ac6370c467460d93ce00944ab89db11961bdc4ef89e113ce00944ed88cb12ae26dc3318ab50dba21bc43188b9149e180c540860d0c9d1bde4ef89dd13c2092c0ee8a9d0d2e26dc3318ab510de21d445c8a95047209c41b0881b05be09fc374464f91ea193a351c6f713ce27744f080bb007a094401289df0d9e1df41aa803d0d4600923cac48f15b91df64ef8663136e175c2f588eb08ca255c3be88cd0dd11df634b80f9091e2b723a2c7e114c11a8e4ab899b126a24ec540848f0cbe03e435186dd119a193a37bc02513b6277c46585dd12ae198c374c6a30ad91b3e4db87ad15691b16439886f12251a8e4318865122515363d287990a9919ce5b4881314e5192e5ba8b510bf9172e5628b6e8b2b34e45b944b38a7e12ca2bbc76f142d15763078a808a931a442a4405180a20eda1a6c2bd0699154e5ca8125172515463e888da89cf0af428b84e70a9710340d645478fc61f845384543807a0ff424680f88a531e544478aae83f306040fc44e793c202ec01e86c503aa079c49444e5819a2d7a26dc8c111be22f20e5c1cb05e904a61358244824f2e4c09381288997277c348876f0cc61eda25dc61f18a112e64a3893a896f2854297429d82d605bc14e8a1484af1f6c49a41bd837a095a25ac3f71bb112ce20282d1018905fe371817e844f2dac5f782270a6e001437b44ad9a0a346c31089fe853b10c414e41f783ee189a24bc51108f50f064f085730781111e691810e887f251c3e8893c886f231c3e888b487db35cc6ba83e187920f444f8434b989223b413d41f193ce145c0f8434986860bd2191c3550c610c861338480804b255c01287d111b5035e64483d481ab279c1f080d501ae1e241de431f829e1e9c4c0431b83ba2a7218ac8f3065d096e3c48432825f37844938de2804b0094097895704b6279c3f087e309b21df212dc6911269037e1e98348804b009406f84a8825714a41f6825a81bf04ac4ab802501be04bc3488935141e277c18d82bd0fc2145c52689c313ba0c940d683150022075218dc31b057a1f9428b816f02d610c415d831513bd0c6e15e85170852277c18ac7e30fc21f9434889570ede23fc18a8a15035a277218aca4d031619a454a89c313b609744ee865d007a17dc57286bb108e10740a281c9032504ae09780df12ae00943488935063604aa0c5c76f063d04ae4ef82bd0fc61f843f286910a2e1dbc47f812b0fc21f8c47f876f0fb60af43f286910a2e255c12581dd062a276c30488cb141e0c840c5809d019a27720c5c431064a2a040c589dc86430eb4033809b0c960bcc32e86b30d76015c55d855c82570f5c54a89c313ba0274192840d035a04aa18dc12f004a037c4ab8691063624d218fc8ff142d0c663f083188637277c3ed87e30fc21f9434889570ede23fc18d865d108e1acc35d814500ae0c7c420842b087e145c12585c7157610c4507806711290c7e5268a17152a) (ReplayFast.packedGroup 6 0x944ef88cb0c1222e44718b610fc2255c3b2450f8a1e296206ac0d512ae1e9a06ac0d5008a00944c689c113bd1e9e3e888da81ab035422080be81ab035405f808503e1195637886490caa211a3d0c51709e511760b282408793059422e40d5804a276c1e480d5119622e447189f5116a255c4ef87658d221f8c300876f11fe2a041188b5b0cba25144a0874f108e1784481890107e90f264ed86090089072e1e983c90395021623480848ec70cd41864757912202dc21d47098ebe2ae2367c469010919de4db87af12250486090803b00e3012403846478dfa208a1cbcd6d1af90b3660981cd18290216042839712ae1f443488934845730ec6278646810b0e5c34889df010a0e5c012820d92ae24d43f187e1017229c44e184e8810b0e5c34889df12ae24d41cb8085046e2a4c246408592ae24d4042853f063102164ee8c3b17de02145b68ad30b9a02fc1cb895704ae12a460085c50dd2310c6278c5913b609645728897126a370c6a88d1b0c4234141b283630016311c3828c5f13da1c2c38885210a86125401282cd1c36361430d8def026a083419b83350c0a1e2c3ba853707aa178c53386131a4e34344778d230dd6043c3908d57043635b45aa84ad1706170a0dcc1b911fd08364ab825709521dbc4ed89350fc21f9401e830d0616233424782310c1e105424280570cc61aca042c3970d220212105c20d041623ca042c957126a02141cb8a93046e12344ef4085810a277a06dc1a3033e036a042c397010a14fc11546018c021d8a302cc6518ce08645a2422b92ae1a4418c8934810b0e5c3208025017e2d843f28609010a277c254869116c21f843f187e50c12255c3b7876311fe123454081e9046a08ac32e86b30d76015c0318485083a050c0e48a1888732fbc5948647104204de09b8c12872f01144ab87d111b50cf650a8464859b2634550829d935e261a11fcc13019e30520b1cd5702c5017e550805e841f194c33b409d813a1e240f2c9db15ea07941cb85f680d7034c4ee404581aa00f4035879501f235441f78d85008a346c01280bf17de0d942548c011812186c4ab8def0c42341463e83630016277c62782cd017e12a44ef802501aa00f4035879501f2083c4ab833d13c211044ab893513be083c3f2823f063a0a7219ec9e113ba02ec33189b704a2065c232827111d60e7c35d809b0bd217ac02b8545047e044c1ec8106859b30ec49a8c470fca2b346e1870518ba21041858e1b09c20cd419e87110122148463980d714ce349c69d86eb0e42086c5c181b50b8a1ba46218c5918de17fc6868d23021e355c6b68b55095a2ca42f18537103a1e2c42783410a9901ae4f08025017e110421c820f03ba1a5c1668251089a29144ef89dd0c0a01ac54e4605804a02fc166803d0882083c25486970c0a1c244ee89e104a2077405d848104ce225c5f7836506c630ec6238c4f18ba277c6828c7d00161c142708dc31b0a113445f85430d2a1a346008c09092a129c30d89571bde18845b68ad30b8a1ba442580d714ce1c3c5738d510a422e0c0d882750bc617fc6868b0b0dd61c8410d87570c421f9456687db029a386c68d82191a461b3a3abc93d14c2123c1798119063a107423b830a8d9f2ca408784ad14591816166802513c2094410789df136e198c4ee80bb0d9e1eb43f08a288b3f18140ae859e8e3b05840c78aaa83f305740fc470993c2077442441838022003c0c1437b8e120dea1b4c36906f51c2e384870a89c30da438543f189c20fc21eec4e107b91c665b4871c8dfb2da46ae46eb96d2356a1ccc39916e10d8e1b18b7087ab322c1ea46e9983e2dba340c9b913bd03764f2834101ba076a319c71913bd100e2418402894b0e1c252418b831627822fac80f13cd174e34d86e88a5314a44f245b58eee1eea28dc5f513cd139628d89e489a723842088973065512363f08a4c8897004453543a19552279a1cec25d0ec904ae246812a81731b8c421402d817200b21c9c7d913c90c6e46a8632816f02dc5824305891e2b720fec75713c107ae37886610d01067602b839281ef07ac0ce40d5859a009405f8441041e03dc224895703fa24d406a8acd13bd03564f081dd049613cc06a837106de12da11fc7e10fc629c20fec2cd17de0d941b186fd16e22b4c5628b6f18921c1463e83691a0a1c2c3108025017e083c07b84a9180217144ed861b0e66346c5c18711044e311410b8c8907aa299c6938d3b16d21c740fe8957059a276c49a87e30fc200944ef8b3b14e107f661d8275190a0e8442c8b731aba1c8405f8441004a083c6e18d850436278412581dd12ae24d43998c7d0892186c6f789df189e2b342f181fd1c3613ec54c8a2d0a1221ec11f84ad04e20e7440d88e8859b009410780f70d2e009410789e113ba092c18d420f93ce26ac2da416f82de139207bcbef06ca0d8c37e8b7115a62b145b78c490e0a31f41b48d050e16188401289db13c20c1468d8711017e12a460085c50a7e2e0c1138c45042e32241ea8a671a4e34ec5b4871d1b0a14ac253844b089a10e4220861b12ae37bc4ef8c4f04ea32141d0885916e63574390806b126a1e543f287e10fc621040fe860314e230ec2f18acd1b86386c10d8d511aae35b45aa84ad073a1bac6328c67154a0f3c10c820d041e298c18680f70c4902760b7809c83fb255c49a87e30fc2)) (q (ReplayFast.packedGroup 6 0x1ba46248c5d0e0a0ddc27080d70e22299c6938d3b0e32370c2b185430c8e03b456c844684771f6c4df41fb9026133c2558c7d13c202744b489df1ba62fbc1b28c011812313c1b1800b104e20c46b18e1b047637bc0ee893b03f609c43b68777104608e44ee8b831b0a02ec1e185c50972158c4a289411b861ba41138d050bfa312413a8c4518ba1c142ff89ed09c2035c53387131aa107ee11d84ab013a25a4267893b13c207744098827106a20c46f78e1b106620bc4ef86631ba630041cf88190d76134416b868113660ef427c8d511b8612e42b18649128a361424989dd1a0a27840ee824b1ac631f45f783651812313c4ef836300162a742c0816b081a188402b8bef06ca302462789df06c6002c30f81fb14e21c1c4e685a309c2285423b8b831a3603d405381b500ce17143c586e90695160661d8c4718ba1c141bb84e101ae299c38985ff01da2b4c2e244938abe2bf42fe423b93c208ec13889dd00f2124c4ed423b93c205c440984cf106a12ac4b489df073e015c03c846308d6276c31489dd0b0202ec11d44e7903e0d4a268c9df0cc6053640c85fb029a1b0a249c0bb0925133e409883113cd12ae40986950d1a0d4a145c9df135a198c267890910320536132828a813b277c255809d029a1bc4379869109ce12620a6c14d1026277c04e876f09321a4425585c7126a0c94522882711560f5c26889dc8b8f20cc27345438a8e24d2273ca811269112e410836f879e04da0b1c76f04ba19a20a6c8131062279a04ec441029a204c4f0836f0a7e02741168d850a56112c24c84a7092a29144bd81df18fa12ac6008835104e145c23d882f06aa358c6f786211a36386c5f783651812313c4ef8363001624d42a387d11502228c61d8d0504620c942808c47128225146a88c5d0e0a0ddc27080d70e22299c2908d271a7613445c081b50b8a03b42ff8d0d088e058c2da864a89a3145c0b7854b03a90dbe04e81df102605344bd883506dd112e40989e1029a027411684ab089614f441787db06aa24d2225c09d03be204c0a6897b106a0dba0a6c8131062279a04ec9e10956204c4ef85c713b6094442188351092209c417883310620d5424c8a45092a129c2a1844b14760534215842909a224d418285730fca151c04e414d93be278428b814d09ed112e2e388431026276c41384e713b9053628b835513b600f412889350fca2a042258231064a207c2b98501091e0514078814d0bee064c0e2841c909312ac409882f106612641aa89471275210e409883113cd1926456882f10660d5449a45c78c92204c4138517105e2784419835500f212ac4ef8935150208c4192881f148a092c24781450b8e07542a589dc82c7370c3758d6b0e46086c0b1437790960ddc4278312904709c456382388c93204c41889e681db30ec62789df0dd21fac076437798e60ddc3244817807a05ac3bf44479a36188422348138582277a36bc76f0d221b5a407c8e3136a1ddc33642c1808a2b6a145c91905820a2c17b47f993c2092c0ec8a9c8c9331cc42583cf0c910fc6161823e877f0fc41df46d78ea62d6a086c09702191ad636b86b48e2f1a2c40c443f93be1dbc370843e824f049c5ca44bb8c2612ec1af41cb879a072a1fccd7907f1093e05d824e8caf2a6c6934037806e066221fc9df0cae1c5c21f47f7885e15c421889c88fcf15c421d45198a321aba022c0450fce00c23f8c68b102d1fa644880b705e11e9e28287a68a1b29bc28647e7808a1262003c00713e51f663d889188f8b26344c247bb8cc6206435d83e905ed049662789df187630045f78b6b15a6171409289da86f3277c34083791579049611385e302490de615f85fb01360ed2120c9e102e20de451082408f4314244c68a1c8eeb268c17b47658d160bcc2d1876f073d1b563c989748d9b2a5457289dc8d970ef434089df0cc6244a27ac509131a13d21fdc66305810f761ee83fa8cef198c33b427b9a36188413d4673816e01342b846498f160c4a2e1c1dd049604a606981288b6f02dc2b8450f989e370c3748c431096316438580ed0e220f542908a670e3e349c10d8d3b0ce6193a265c5d50ad1112628b8b53086510fe2868a6f0fcd10e650085fe87d31b2c36689f286e3199445f436f88921104279435994b613d2148c2d108cd04965948359079e10e45ca8b930b7604940028090849f09440b28128841b06d42e241e59a761baa0adc9e106de0dc436a84b681f30d9c3d040ed84ea1dd46378537000a0a4206ac50507fa093a022c957087e035407683ef008a00f44ab80f9091e1a4449d40ed808a255c01280ed0d2224d43f187e1099503b64ef8957008a02fc2548691126a1f843f180250ede23fc0f289dd004a011405f84a90d2208344ab89350fca03540ee8dc304ae346c3108d0517de0d941b1800b0b6e2db456985cd180217143748c490e0a30ec6218c5f13da1c2c3888495094e150c6c2861b1bde021444b80bb02de2e0c6a8803f0a4209d41ea8a671a4e34ec3758721043603b462781dd1a3634145f7850f029a056c16686050b860d7c25687471a1e0fa42ca876483cb123430789c3114208c432e86b30d76211c0fa86491202240c222853081db096424a84a70a861e24182808103ca03b43d3c501022d1d9670d8a2c8b6f1d9406a83ef008a00f405f80f9091e1a442db4765808a) (ReplayFast.packedGroup 6 0x13b2108ca810f2d027e4ef8211013e075a108c09f1062279a025c04b0655078628f84bd1af106e64f3882b13b106be53489e682f70bd420e804b066505e669d86eb1a36370c2238d231aae35b4393821b02f5052e30784e8820b085410882f4813f0b4c082853d013e1d6430486870ab61a1454589de813f0414235809e820b11ac082817913ba052c4ed84a300aa0d9c05087cd13c60bfc1cd89de82f304141b389dd0296276c3048759106a1a1c5b081b90d0a0d144ef414b80aa128c0268673086205e4235834b08f904fe0f0814a820b0b4c082813f0eb2182429e86870ab61a1454589de827f0414235809f93b6277c4ee80b7009a297429e80550f9a128c58e89e3057e027c17d82ff03d60bc4343817903c205f451b85f9010e04fc20e417d8c22183c4e1835315021a92082c2d308d62774082817d035e128c02a80a30f9a278c17f89df073719cc21781eb0c121d6423983a90eb2252435e8609119620cc1a98a810b261e5c221862712a615941cd43a996c22a0418e86f305e2275c278439b909a26220d7c9dd014610bc02a84a30f060bec23589e282fb277408289db009a02dc2b8410585a604143ac89dd00aa128c4ef860902fa0bf423589e282fb1a1c23e817d1461041616989db13ba06bc1de80550946144428a840d016e013424b809f07520e6c178810502f209a4201847c89571abc3608a8b13bd125e2358b1c8907266c3ce446b8fb6290a22dc51513e10dee02b89e286ef145459f434b85fa278a1a2c6f10de62a02152c48709dd09ee2418ac0840b173431c8312837314f40b389db0c82232c304817d09460b4c23e82fd164e26a20b3c53d0176059a0d7c9df10621f12058c0ab01620cb20b3c17d04d61cda04ec7530c121a12018c95713be027401881b9040a20cc45584a302ce28943788ae1060a05140d7423b98de0f52109c72515ee084a102c1b912ae00c404e84a31436059e417883306ba059a0fdc501092d07a648d8a79122d06e60dc808503f506e60dc8827008a08120dcc23b0372255c018802503d2123c4198a25127507a611d81b9091e255c49e41b983720a944568957006208ec152882f1066239a0d7c1af03561dbc34881e9033506e604e885517de2b4c2e6831313be313c1b2836318923174425800b0e0a0a9441a823b1bde255c0188d851062209c41788331c360d742548a0d1ba60d1449a81b90ac612e43f287e3150230ec49d8d05108223fc3308ae118861c2c0a288f91b86246448b89b9057e277420680f500ce02440dd827b024631ea1a2c82f10660b5e1ae825685831ac44ef42a5808a0812147cac9033108ee04e84a2846b198448c420593ce20c40fdc1d713bd07364f386f5135a19ba018c09d006212a2076c9db16da2c7a018c09d10aa2fbc0188ad30b9a0c4c4ef8c4f06ca0d8c6248c5d1096002c3828c7d01ae0dec6e980ed13c205940e6853d0a7e1b3c6f78d851062209c41987951c36358c3d589350c62158c0dc87e50fb6341461d8d1b14ce310c50686211a4e31643878d3b0e32370c32384471a1a17fc63789dd0122103407a41cd93c200c40ee824b013a059454e89dc837305fc540893482f7158c6e18dd30c46193c6b18a730c3635f209aca7302f504ce69d87188063279c4188031017d03fe11585ad01fd03b6076882f10660d5207fc61f165103b616089de813b277c409896901fe04cc234809d0ede1a441cf813512690276099881301fe08b404e8c01104e20bc418835501d904d615281b881db27844f3853f1b0a386c6b18c7d08d237bc11689691ba62fbc1b28c09189e277c1b1800b0972158c2a189351a0a30ec3ed8c471a363174382862106ee138438880d714ce349c69d87191b86191c2238d0d0bfe03b456985c48267204c07f822d013a25a44ef8133026a1bc43488167950224d209ac9df1026027407f8133045a25a44178355026a2a0449a41359026027407f822d13be04cc41888271ac620bc1aa86e3026a25a43ed8934826b346c5f783651802302462783631876311c62e837700161c1463e80d706f625a470d8def1ba612e42b186491a0a36143108a670e22349c69d87191b86188c6918d0d0bfe03b456985c4826725a403c846308d611b44ed81330dea1a444f38835077a26e43bc89dd04b224fc3ab814112f904ce0ef89e10d8e02ec4ee41318a7a20c44f340ff97de0d941b1800b13be07ec3b78167102620cc417868b013a25a441889e7126a22ac1eb834b1876311c3828c4f18ba198c40c87b713661aec49d82d7134a152414c82e313e60d140ee8a8f09ce05140f488ad1b0a1e5411d8b2d0fca21045408d050c42346c6f7882711f2245c15f828f026a14ac11a8abb033603fc0e689f10a02081450181310266298a147cd6317de0d946008c09051e2b4c2e2434b902620cc0fd882f0d16059c4ef89690a85059e409883303f620bc345896913be01e4235846d08b6276c01e834b007a1dbc1cf80570cc61aec2e986110ece059c50889dd0232103407a843d05ea025c083434b86e6139a191c25913390a3e4ef86630ede1a2c35d88191c361fc4147855f1aa2143c2718c3a83f702744b48dd310262fbc1b28c011812313c4ef83630016278463e84ab099e07ec29e853f1bde3614413882f106620c46b18e1b126a0c8c3ed8d051a3618845c181b50b8a))))) (q (q (q (ReplayFast.packedGroup 6 0x7461d85c10552160413a801f0e160f543888a670a42349c62785e30c2634340bc47358ede10cc4e246cf856e2bb2358c9e508de277405d89db1196209c54988b888df03444ee43898d0e2d6a183c957042107d64f281f501a227720fac6f11526048c57540bf93be2a4c05f89db13ba034432a89e50247232c3008a81110502fe05d89dc814f2d0c183406b91fe1522025c41d0952012c42140218042279c35889de804311bc367802115262794465882713ba220c06680c90f1215c405380bf014601ac1928a810c02277a053c6cf152611bc4f288cb110627741c487e503ea015410f8411064e029c0358325150218044ef40219292204c216842f01a6277200ec021003a050c0dd81228c4f1f4431346cf81a227722e1c35d01c113c624789490f5511be4ed80bb13b90c1e247803d060d0e464a2875d11a6262c338437592a2250449d42778fb61ed20fac27703ea10ac21480d313b909de4f386b113bd07d60ff889112ae1a440fa873909e2277406680c9111a15c40c7865f0b86223c49d41f58d222b444ab8233152608844ee80bb019a0324446815f031e0c9432f837501a6009c35d86dd01461b3c0fa87b1127603840ce8341091e252447c85a91576170c237841d0e6a0e4413b830c9123276c05d89dc911f23e436e488d8d22255c5b18a81126a15c44f789e6910722dc55388b490ef27dc39948758d3205fa154c7db15020aa4542487395922862436c95716c503864aa80e08c27024430940278152009c17848678d2221964ab89348c4f23445498627154e22da313c7d112dd164e3b789db0f7a1bc43b789db11961d643de86270de6164c54089ce89f71a044d784fa86af1f8c1ab485d857e0af458a485983b614c444682f682131dbc084424193c214f4120451d8a2e1472132c6c304ca17ea029c27104d6206a019c0c30066014a1bbc687126d05664ab893a82af05640ab862506ed20960b28094864705a419144c793be131c2f489b70cc6209440c82f70f621e9448e484d890e00f430a4849881a0af457640e98cfa0fd404780e8908723c417a484192aa24d241fc9ab0f6e2a24335482b935e20aa1acc9e706b213e2415c82b14fd0ee615e840d0771204e34881768fe319fc0bb46678496199a288c9e7084614ec0f8445b8a22116a3a9c28704da1aba311cac30f9a0c1a2e3c82113bd0e661cc8c1306c60d945f78a331829036654c80d8872301041c844bb8c4627921afc4bb06bd170e0af85c682c7058c4f0459f82ca170a2a6c9670a99014e0088052817b1d4c05e43e187c22782224c44913cd056e52a815a853b20f414e40c58a7e03122c4c1610b3d0a960b8858883f707ec4f3409d813a278212fc2d30549035612f80d4812720b404946cd8c121b3207cc0f913cd1b5e37086d68acf159c4f040db834e036a3e2cb3d13c9156e2ad89e08a1b277c28686c283af10440eb472994622782109c72904250ba61748ace8c0320b43004205840a172a3dbca7d13cd006e00d80170f151e56010801d0f151e1e01e877e85ff00f43c3402f866200bc19342fd93be0bf454a848c85fb03444ee428f82ca1bb419b82fd05fe0a3a3bec34d057a0cc23bbc995132e27ca3abc95712751c4e20e86ec825304a44f346ed865e283419846e3853e2c42367c42d13ce136428746c792ae197c2e388fd123106860d381a112ae2bca337c6ed131e19ba134c2e704d10a3650f89e084d3128c565411d84d20474146455b8ab62a1c1eb4329895201541948aec8d83121c04a46bd93ce1ac641e894a8d2720fc39946858822101c45b4677928e163233ac3130c72172a339c1710d26278222fc9e70dce26b422f465181620cd42fb464d92ca244a156c29f0559192e6bd851e8c931dec1c7449d83ee1272323c2f5083a0ac41964631890e005c00c8b32806f00dc17a4629906219020e5c3d103950ea631f83a8821b2774089810c8c47178459745c78cbe1fc22d7c1ab03520c9a194ca49065116b64f385170f1213da2c4c69702ef255c49d40e791962334073405382ee014a2c0cc4313be317c425433d93c2094419e40e793b60944073457792ca19da2b2c2bd00cd153656985bd18120c4c13a43e18d1615da003c88b07c2224c00344bb8b5e12ea29bc9dd1706225c4b645278652292c197407b93ca01ec33a89db011e232c2b6450f93ce20f42c444f193ce26ac58344ed96da276c4ee8b83112e08aa274c8c914710d7e56985bd18120c4c2e2853704ea30ec627835e89cf121c457409f85a6027a1d1c40d07050d2e256875a848f0cac056832683af0afc4018326813f027c4ef89e71062075a094c4d90ca1027e4ef809f13b604a429e86090eb21a1c518417d866a0d2a094c9df013e276c3048759099e0a94217842d13ba103402a868708d611cc51889a901a60cdc584817d081a128c343846b074628c44d4851b04d604a419c8377048d133e41887c48877148438f43a58baa28fa1d1c1df10b9027e04f89de82fb0e941d18b16813f27740b384cf013e277433980b7009a10ec19289c30f221e4c58e82bf02f9133e24689570f2d09ee293827a897b1934482420b866a0cec105449784e60eea223c08105e1110e21a82f688070ac419a833287532b3c178439b936e11143be854c84170414105434b855e0cc21a2c2b105e908563d8890b0af6) (q (ReplayFast.packedGroup 6 0x1ef437982108047028c02d800712ae1a443b7839f10121b5c310802313ba198c4ab86910ede1aec11082330d62029455d8c0107862fbc2e28d1b1a0a0e6400585bd181219d462487051876160438587111706206470d89e71b8600846b18237019a02ec06880c9044e36142b882751bde0dd440983d5128a299c6938d3b0e3227946a886eb1ad61c9c10d864f14e635f433c849313660a5202dc05b003a016c01189e70042277406680c90ae202ec4ed805513be028c2088233045e08844ab869104ee1b5c17081bf01b603d417a8097020e01a403984cd09ae0eca050cd731aea214c4c089830006147202dc02313ce016c216842f01a6277202dc94910250166348802f92ae24fa011c9df099e2792003cb4913b608bc11b8023004e00bc11b822f0042008c01380011692276c15e80a30822255c24c8495094e0e4434882a9126a0dd444d88a30fc624e426c844113ca2d2c4c6802506d613fc4c387cd076e14141758006805f00bc4ee80d10c522792017c02316920af4051841101f2016c0548425025200bc19388671152016202dc0f900b608dc11780210046009c5a482bd0146104405082cf002a004400989db152600bc193805901fa2794329883101c22742003c0070a610166008801300b103e615e80a308220ca44ee405b925a145c5a589e4804f005400889e7085210ca011c02313be133c4f240238146104401089e70046108c22080270ff6219a011c0a308220af44f385171692276c117823709e625fc011832913b9008e1198a93046e08bc4f3851709e62d244ed83db12ae1f944bf80a30822008c07c80d313b9008e34882bd064e015c011843300b6050409d40f981f2279c28b84f31446287428489db13ca232c1ed8325150217542b487cd0fc6141c2c989de81b31f9424784610b19028634889570141016e33285f30d65016602c805b01b11ac63488ad08cef1eb458d403f970627744ed8897007d04fe215813e8b971c3438781ef1a4d0e961d289dc875b01542518326874b010c56985cb074a276c44b8bef0759194e178843112290aae1558b11016613f2321cad30b89189e09588728223044c04b811085c3255c34882e08a0f0d4c02241e9857e07a226fc1dd13c10d2608f8553069216ea261cc0906250eb60218b8316da17021d2c1dd18f6141a1bcc9db1196180c1d242fd9502219a074c9e50a62233407442ef82e2034445289de85731fcc2a242a193ca209c29842978ca60a5c397872d12c2242a147c8cb1175095e4af825684c3317463941798aa60e5202ec7d11105009e15e851700ba009a0acc7d10ced053641d8354814f251c0534129819a03243c489df15b62792070c9e70fc21f8c0948800804f10ac3c4802700460c9a05ec32f12ae06fa051c0e113b602f405189dc817b2a4c117823701c2276c0a68179017a0564547886713ca0a8417e84c31196197c45c87d309e6277c340876f11fe0992070c0bb13b902f605e80bb13b902f64ed89dd014627740a680d10d22038420688670fca255c1548a9313b60324066817913ce056415f8237045e287427d89e509860604192865f04c20bc428d850509e60ae44ef86810a2a0a3c3b7826281470884549822f046600840ac82bf02f2279c0a680d10d22038454788670fca0a8420680cd01921e2405189570d221a0426f84cd13be1dbc33188ff00d61b5c1bc84d1017a01b438940a392ae0aa41ba881313be198c2da806b0e9e1e8c17789e50bde130c3e98325075a0bc407e80a300620c9a0a6c17913ce0534216842f01a627722d2cc13182a1b4c36c89f2829b053406889dc829b16940bc8237045e2a4c348895713ca0d3c12f814d017627720a6c9db1196130c45c865f0fa613cc4ef86810ede1de40a6461392ae24622d2c22f046e05e45498b4909f6276a0bcc17901a227720bcc17913b602ec4ee4179952605e44f245498ed21d2a28ec85311ae1d240dd803b1432065c0a285a489f7279c07c851713ca13cc46587d3117111be3f287db10910f8e20e833282f320c4523415982f22a4c0ac89e713ba02ec06880cd0192276c2b8878913be255c54788670fc2198c2da83e303d201ac47f88470e9e1f2c23789e489870d3c46587e308df0d4c45c442792ae1cea130c64304c210c2205c7b103d10f8e4ab881311f207a216ec7d111b50aa64a484c2839b102c4f8415982b2198c4ef415992ae05e44ee80cd01920aa416e86910f12109c4ef815911ea073216ecb1513bd0aa648e89ad13bd07d646288b8837f1f94169893482ff14744f3417982f2279426789de82f308dc4f28179152608bc0bf89e70fa613cc59c89de82ff22e446589db017627720bcc0d113b9008601089de814f00f424780a681b700ec0df8196817f20fc4f340a5891e121c49d40a1846e08cc17e83e3126a24fc247889e804302fc0108237046608bc549822103ea27942378d850786209c4ee80bb019a03244ed8b6b0c021ac420888e10c4e048c56d8b611a0a057c0c783250d321f9417880db0a1213d44cd84fb014a02843b785490d8e1ef440f80bd008a05140178a031085036e4f2882b1c360c9417888e10c421f9434c8b831a36104446586010b7a0d8c00588271aa221ec13c80db0b76000c0b9867518921c140bc87e51262097c243889f05b905e66f7873500aa1b3c0f5817f17de) (ReplayFast.packedGroup 6 0x5cc18945678a421c82249c9df09261bf436885970ace2684216842f0b3e277237ec5670b2e1b444f3842d085e29742cf89dc8da3165c368825e8dab13042a746d18b2e159c29e89e70da2277a1c5c09907151b464d084928d4b2db429b440f881e125a2b3c9df13ca27742b3860f0c22165c43a89c315020d4c3c987910daa1a92202c411080a0d3a1fdc95707f5165e4f289df10ea277420680550dfa001c40a809b06fe2a04433422f8b2e08bc368463b972a18ec5c946fd93be1a444ab82e50a851bae215813c8dd309444be46d187d21b42119cc6704663192112c01700320892249c9e7135a124a274c755128a13a2181ca2506051aae3a687690e2a1aaa306c0ab008909d60b4827487030e046ab45c5981217122a4c9df136e1f02087c10f0a91147e32b851e8a3b343428e454d91da183228ec51d0a991b964aa8a1a8dab0afc58e46c7857a103419446c198fa001c63d46bf93b61dfc3c782f08d4320c44c3467591fe277a28fc62103c910e631c88ed0c7231ec21c8c3b0b950f1e1e3851e8cdf186c6b18d668423304c60a82cd04221e2a336c699126d170e1028c3b0b0113fe68684fe876b015c2e143af875e294c1da464f85e60d74570463f92a626c4336462d98b21e2c47644f3906a20c427943c7878e2792314c953157d182e260885b023e04da201c4a900aa102420145ff82d2121c3d54275890e09d22b2c5170ac9038625b80e117dd164e60085928a9b07942a681ef1a4517ce42f871c8bc700cc17845df82e2092c12242c593460b1434145d980920cca255c9e506a615b2129c25304fe12aa25bc4b706261ba451a86428b9b2ca43c5885a8b9718342ca84fc896312c43db45c590aa0c4a1e5c85510b5020e3608083133900d601a819903760f141e58ac8808301043b345c380aa1aca2e0c517057a152a2dec0070489160e31f858305e1070e1a9864080831dbc4e186f311fe1f5c34585a30e521f0c35f80410d42121c0e181988b4f14ec1a7438b80aa0e2a2cacc4f10b509564ef876f0bf5047612a811c836b06d418986e9146a08322c9c26118121ba40708bef0419162625e88ed0c722fba067c6ff019d118600584d70e0a0814230417384c205ca2a6cd3d0dd5152669e86fc8a8334f438c45339536172a28eca9b1a51142e53385ca89ff299c69443d598e20f5227ecc710bfd0e661cc8c4689b30e64624436386c6311a26bc3631891002e1b1800a899717042ef44c18b82178a25ec5c1188912de56985cc85772b4c2de41b5836a17320abc013057501e603c89e082a7054c0ab44af8de61bc43b244a790b22792084c10913c10d7e2a6835e851b1a441464273881e09ca1f2c83107c904a609489e085df150417744938cde279a019c2d5006511ee0af858880b7016c4f3436990521b52049c6e5012506561688194819f1c140674295852a31f42498c4906d2081406b446181ae0da2067c0cf06d110ce4af85a687131a4412b4261836a16f201fc03f13bd08164ef8c4f0c3e098201fc03f06ca0d8c569820509261c2c6278460807f2fbc56985bd06c6002c219803f08662fbc23d809f13c900fe0708c490e0a1c2c4ef8581042e30ec62286e117de1d443b78389007d124e0058c490e0911ee2198bef12922fbc3438957127511866248c5d1095048e304812288672b4c2de836318fa10cc27044418de21bcc17e4433989e277c00587070e0a187c61d8c46838b2a0449f414f829e07140e383ec85771e2415d442993c2092c257442592aa236a146c76f05190eee4a1862c84e709cc28a853307750fd608f85530c1616ea046c08d04010f1e3af8ab6878725943b242ff84ba051435482fe87671b843a685488723209c56a4381821e16540f7874685cf104c25383ba8517255c14542e5831a05740c089e10d22270c08442cf93c21a1c13441f591ba07d214ac36315a616f213ac2db0a7611f2134c9e10c12290211bca93000e0f5a119c72513bd08be6b9888b1ae9089e68d86210e21088642988d70b1508460e983c684071f6c5874187830e064a09dc9e5027601120d8c9e7048205da0cac405070104ee3e685688253059412140b382262ac2056c26905ce102402a80ad0a150096059802513c903e615a80f881fb0ed427e809b0d0217ea07cc2e5064d038660086390985033e2c080d6814704640ca8983164101e612584b680b713e452e847a80b305840ae85c280471bc4423400793ca001c26789de800f1a444ef805b13ca232c02c87930f9a08bc11b8023143a1424003823301462a4c3318957037e033c03c848708f9033e49d8935151e23dc48188a300d623fc309874f103e0a4c16489ba80b32794051800700b608bc11b8023143a1424348895711962a4c07e80a3000e016c11782370046287428480e112ae1a444f3841104660884549825f090e016449783db09e61b2c4ef8681057e200c331876f101a1aec131805715760d0407c4059943a142407089570d22232c59580590bb2228c3f087e31432076c2b480cf0baa0bcc32f82030d7503f649d8935151e228c3f0856907ea17541648a8113be197c4ab869100d623fc570874f11f20a4c30940f9883a149a070c9571196252426084bd0422228c26540a98f4624fa039c1b10bc5016e4ed80bb13b9008e01189db01762772011c9df12ae2a4c3b7802303d6))) (q (ReplayFast.packedGroup 6 0x7b442b812e832b255c4ed872713ca065441983550a86277a09ac91f0ec104be1878d67026a370c0974155881a145c0aa85fd08960bea0f4c9e70b8213ea0cac9db13be27944cd89dd052e279c1f48393110a1e7468281951b0a07a44f283e913b61c9c4ef80b90dee06541c741e99a36137c15d8bef096e135c0058c7d09c218843888d630cc627844f289e712ae35441e5824b02ee0dd454e8dc3128a23dc0b2816b0b86035c58981e50a42086c3118dd30c260dbc4d98a73045e20420cac9db052e279c4f2899b13c227741f4879d008a22144ef8195052e279c4f081dd092906560ee89e101a2124421482d1081a198c4ab8697054a0ed447b819503d20c9a09cc9db13ca266c2ee8b3710f2209c4ab845d03ee04e419c8278826b165c09a457593b607e450944fb8f1213ea260c8e50b69125614b89e713ba278429f83cb0e1d0fa646589da852f27941f289de841f0fa414b820e854717b42ba82a306a90dbe6e1856306dd0ce632c891c8663125419c833088bb2664190444b942a1baa20bcde5082d0f7e47f84c087bb27940d181a71196139a1b7c73f07b900ce1ef80330daa0dbc11d44378476112c36a43c3928e10dc3e8845d078512d625a874309960efc25e870d0b910586290821b025f359c33b8a73025e2cc42bf84190bb21bfa020c15f13c20584020404788222384023400f802a05ac00745c585761c1407042618b2609842e245c99bd2172220bcde9082d10666f384188bb3379c2e444cb9bde132a099c1330bc915062a085e48a4314842f245cb82661c7a2cec1330e4116462a08720842f23b410b448b8916172a20dc41b13c1162641c85d8899323fc32741538a6a054a124c24913c1026629e809889231dbc41143cb8d22282a039c3cb00e5100e4a9840282ab00440aa448b82e61622229c31f09160fb20a9c26f02a5106e0b78a150ff10d664ae880e84d309a44f0432191a62514338424984920c8219bc7e10fc61dbc3048a3c80bb234402e40238cba008a0a6c53d0a7e1a4c399814d04ad0ca6303869506ad06ce4f2899b03650ade135832884cf278406881dd05a204ac322823902de05ac133826f08aa0a441ac83e70a0223cc20d8625065a122c15b82b100f201fc2f88453038e132214ec9e50e4e151c47d8a7080bf279441388cb131a124414e805f0df222cc47d82f30be626ea069c24b104e232c09f85530252105445a80d30fca1b3a00cc20b066e006447943578b2216741ab442b88561e24218807a83e3145c0f883bd004e11241b68a15064a048c3fc407b93ca209c064807a8afb1f844f285250dee218410f45258fc627944658a810baa12aa273c57d13c9130629282f28133108c273407b81321304440807a8e4f27944cd882f164919b64af83550a85188e2e085fd82de0752147c0d115321f6c14743519826305416683508867147c28e8d1b086634122ecc6230cf90bee15e81b7083a176417a40bd857a065405e82fb006105ce0b980e089cf0b4c27343e3881a015416983e28aab24944aa8870845f08bc2fe876d0d75154e54c86090aa9134e4ef876f0d22134a292c65d0a490c4e1898c5889a7255c26844c18a2e02641dc44258f92109222ec69b0faa24da1e1c66d06a50d163c883c2823b2fbc1898c3b0b95012e437886911710066564811c802f005c00c804a825304a44f0432993ba0154194806306890f56550866a844b359c112830e82f330ec5c181b51886313c62c89df16d60aec1b1858113ba276c11d83d502f21302116cc3b170606d46218c5913ba2dac11681ed09fa00140488553098104a61258128846711744f0422d836a310c5b589db18b207b427e82330459091e4f0853d10d5011e2698247008d0e2e4ee826b01920e2a392c363001510de3048436833709743ac819a8e4708ac256470784e20ed2305c48d10cd0e162af822f0709173661d885311ae182c2e6463b987603846218c0117de190c2e5435f98762e0c6278c0116d62fbc321872313ba03846218c5913be276c2a7835f104218ec383460b84662a9433c457d8afa0bda1afcc3b17de3004321860b01c2310c62c854f079e0d7a38cc76f0f221c62391c85b113a182a38cc4af098d01de1a980768dab16541ea44a192ca198c25041798c7605e2134c67b04d1182e5b589db0e32216a1afcc3b16d603846218c5913b60d7c0d181a70b8e1b521afcc3b01c2310c62c8c010c8604dc305835e8dab16ec36a435f86be05e42a74719903a130430581a70b751c1e61d8c010a9e0dbc1af46b5929219fc49d422d8b761302114c229045a0e3a2d0c5a10d69172e6278c5913be07b422585ca81c30aec070445f93be1c1c4f3898f08bd1c564ee8b83112e00ca05fc9e7107a02fa1eecb311bde0f72389c9490fe1090e05d82428b9337bc2e4470f8fb62102386cdc310a11c1e4ee849307611c1642a84c28dff12f41df46fd9ace1884187417390aa05ca1eec4cb1bce0f742e484bc8da3371c36843f787ee1d022bfc57f0e811b462bf8dda8cef35b46bf45e59ad61c8a2cbcd6b1afd002e00587048997386c2f244199c36106225ece1b14f507ce33b82f2801f003c0f944b18962279a201c771157d055e168840282ab0dac0ab415382aa054a146c28d13c100ce18984ca801b0034019447b8fbe11ea189c4b7097901f603e82f082e7) (q (ReplayFast.packedGroup 6 0x11c394829b12ae08d2023c82700aa001c135807500c6107417a80470c1a1bb200bc9dd13b618244ef80170c16001c15b405993b6009430489df0c16277431082bb001630ec1b18bef096e160439289db004a279403d83c31a0a1c2c02c8d1b0e22012c02a840d01ea361402e800b13be279456d8007049609ac0ee8165048a14d4295840d13b6188415d8c3b06c62fbc25b85811196204c17084f1063e017c048823b189e1faa02cc9db0fb6016437281c280f727944ee80250096276c30489df15b60f24305405d93be2b6c4ee89db0d8e11bc0ab89550f2207e416b404b804a276c4f288cb13be204c43386910ede2a3c3f0881b009618044138a8109921954480827880972774310800b004a09dc68d82bb18760d8c5f784b70b021c943588d050e161c444ef89db0c12219c34889570cc61dbc1da860b02de35446b1804b1ac6188400582771a360aec61d836317de12dc2c087250d623414385871113be276c30488670d22198c4ab860b02de204c4a0894513ca2b6c02184cf1aa214fc454840303d2370c1178dd3087605e458981e510220fac1c983f91ace0c3c1af88568097361402589dd081a03d44ef89e515b6276c2428517057a162c1a681b7092a10c2025c17916260794290869113ca133c16f402593ba276c4f289df15b627840ee824b02b60094094855300ba0a3c069804a80bb27940ad89db13ba002c4f0824b13be2b6c012816504d608cc6c282bb18760d8c5f784b70b0231f406b80cf0c42232c02e89dd052e1b1a02ec40d00ba346c11380a100bd012e4ed89e51196220c3f189f513be26dc025857d0302255c5b3405f9b86374c6b18d51151e05641528d051626079429083e880bb0a5c4f2402582b636145b582bb001630ec1b18bef096e160463e80d7019e27844ee862113b6279446589df15b635446008643004a26dc30d88271706053c0a6805f00ba346c1138d05162607942b3819513ca056c012814f03e2276c4ef8adb13c205344ee816f00f506566e9886d03420fd4273848b109e215c115830f095a0e5c3af819483e30da42ba407b93b6277c02f89e515b6077446589dd081a10ac28b857d064a10c403d84f705e2075428482ad0f9a162c150809707a60ee20a7c9df004a0d644f288270cc6255c56d89e103ba276c46589dd079605dc1ba8945029e277c4ed89e1004a27740ad816f00be04820a7c6dd124223d414488f710321db425d412193ca2b6c0ee842b03e1009615d800b18760d8c5f784b70b0231f406b80cf13ba056c11c82271a3610346b1895713c2277c4f28adb0c42276c4658d5105ba2a3c6828b1303ca1484145852b0a6a04841458d630576002c61d836317de12dc2c08c7d01ae033c4ee815b0472089c6a886211a36255c16e8d0516260794290840d1b0a277c4f28adb0ac608844088a730802053c28b840d106213ac2b2847f0efa00942c5414f9b860ce44b18d67061e18ec42b4121854a374c3108d510576002c61d836317de12dc2c080d712ae0b746828b1303ca358c6c289e513be0b7c34b83851022214c4c0814f08a61074090438594e610041c942df9ba6358c331895705be246449286791b860fa216fc177128a0dd46e98d630cc6255c4d9822f102229cc2008392854b198c4ab89e515b626b4418898d09d6137442e8919130e0edc033898312f21312145cd630576002c61d836317de12dc2c08c7d01ae033c4ee815b0472089c6a886211a36255c16e8d05162607942908a8f1b0a27844ef89e515b607741e589350fc218ec1458dd3093a26b4418898d098a261a145c9e102de092c0ee8a9d02d610c420685c10aca188c20d829f0b1508e614b89e482b7277c4f28adb13ba191434b8957126a277c4f289dd15b627841e486630c8a1a5c0ee80d10a7e08e40298491101a092c0b5815b08ce02f4413817b12ae131c4db89db15420f7413382de82f726dc3fa8809100a15541cd40bd8016277c4f28adb13c20f244ab86450d2e12e4682853f03ba124433183b501a208e402982a517de12dc15d8c3b06c631f4067858101ae18ec2998d51086610243108d630a421c3c68d8857061e359c33b894513be12444ab8935151e02f43f088a91ba616d41c283f908020e4c262828a82af0d9c2038157057a12a42b2817a89bf165427e44d793c21da43a78688896b0774578449d9a36358c6828857061e359c33b8a7308020e4a24ac3250a490d2e6b189630c9617341a5445d829e304a005c9db00161b5c4ef419594e60652225c8cb00950ce62bf86d106710dbe6e9836e86931cfc539834887d3086c4088a730727370c2b1857f06932cc419cc4cb0bb212f41df41f392ae1ad202ec7d113b6017430186070c6a1a342c687ed03e50bee54789db0e1e1a3443b41958802065214bc7db0f2215d20cac963096904e629f89ce826b1644581854080171c4c005412f93b6232c301849d06f1021640285a316cd002e4ed872713be02e437b866313ca266c1f489570bba002c4db8359166e21e443e8863123a04d409c400b93ba10344ed872713be02e430f89e51336278414b89e707d218845b582bb17de12dc26b800b1706255c2ee8d5118fa358c0ca853f14760b7454785751b0a3414538835313761f943ed84e1063a1e741618d1b010a1c440be81551ba6313c2e180d71626079429083490626) (ReplayFast.packedGroup 6 0x147442b8d510b2e1bf203ac95705b901ae41388bc80c709c4240405f9706164c6008537062622744c9405d89c60d1202cc10d0e0e042a021c6970d4500ee05d89dc804b0e5c33786768033092c0b885bd0b1d001e00389e50742277a003c9e50006001c29e89e1004a027c0128003000e0064169853d13be14ec4ee8849163a0afc1578003090e17fc4ed89e10c12198c348895700c600ac48b8a37105e23fc49189250af20d5c2dc40198006001c01289df02d21e44001853d13c21a4400c402593ca276c00180070a7a009413489de804b001c4ef80030a7a14ec01289db05a6198c4f0876f090e182423c846912ae018c015848d0d22203440d86bb105e23fc2d38405146e015c55d8b3507060172012c9e113b619044b28791106612bc1f0400793b6010c00389e480332594331800313b601040c5400b8ede198c4b2864d09a21ea42574007800e002c4ef89db066e2a7a005c9dd0482000a003c9df0006277412084cf13b61824003840d05a6002c58e89a904be0afc15a82af085e167c24683db0a36000c2ff84a3090e0f2c59c828109f2103c2bc850500320bd2005c9df13ba001c012800a806b00ec0e88198804b000c24c895704821dbc33184cf13b61824243840d05a60f2c231846d05020ed435d8abb004a1a041de84f306ce0db41b58058804b198c00182d30506098a005c0250006277412089df0ede198c2678007006a108c005403580060904243840d05a61a444ab847d076a05d40b683a3064e10c415f86ca8017000c169840d02fa1dbc33189db0c12121c4ab83cb08e60a0402f83b50d762aec19d832705ea0afc005402593be277400182410ede0f2c40d400780d6000c03d846b02d2277c26789db12fe146c0bf86090fb62774465868512aa001c3c880a9085a10bc2388463004a00d403a89df0006276c1a0846308d6121c2ff860913ba1a6c51b857905ea024203ac8ff00ee135c34c8ae100ea28dc0a282730f060f9c3134035800605a4243817f0a5a102c34082bf137a13e424b8067035a141401a8570815301ac001825e81230abc1f1407791fe01dc17940258006118c238842f085a05a424384cf13b625fc28d817f0c121e44465847b11fe135c03a80cb025609cc3c1863d0ae20f9c3fb831d1592023c264802503ed01d64aa87db13b618243c888cb168e01d40fc81c311be0d7433080a8800f2774035826b000601ec2ef800680f72774120800280eb1f6c472834e80d7277400189db00d625fc120406b93be277403a87db09820f2c4b286630f22000c4ed817f048218242e9876f00d624fc34788190e9e202440287f50f460c6c20540758006133c1204063891a2d8202cc0030f3e121c4ed88cb0cc61e844ab869100b22d8435d88190bb624bc35b405f8d22118c1bd86b280bb10740eb800a80b3279423e84f30275012e13084d8804b05140cd400b8682102a001c9df00062b6c4f2400393ca000c3f2800b05a207c2005c0030fca002c43389e080172774005800313ca0f244ed824b0aa6232c3f288b5105e15d2005c00b03ba092c01286210e26000c3f2886713ba0b4411c8d1b01c20aec61d836318fa033c388858101ae30045f786431b0a255c4f28d511ac6158c02c82dd01b206fc5c18d050d2e0f2c589852b0a6a079418f8133102218ec0928a7310ae12b41c084010ebe012a012c00300160b444ab89db13ca232c4ee87e513be26b44188935131a21742ba898707961e4c26e84d50ad2152c04781e308ed000e00189df15b62792001c0030686277c4ed80250c12017402f801d0c15017e4ed860913ca232c4ef89490d0e1d640f5837705520eec34e8353150214943f0895306f217540978a3d05960b0c3b4877680bb276c304834313be255c389866304ee219c40986910ede2a3c3f089411032203435d806b03921d3c36d86df0a460672012c00313c20094389801c804b002c4f081dd18fa27744ed89e51196354400187950686277c5b582bb18760d8c60080e10e26198c2c080cf0c422fbc06b824b0c86005c299805d00be26dc413861b1706018c6c28075001630ec5b580e100061e5463e8c010e262fbc32180171aa20aec1b1858101ae277402f80251a36147c4f2861b0c4205646828857061e0e5c32b80cf0a6616741a189db119627840ee824b00ba209c0318d8514e610040f88b8302de277c2b1840d0afa048415e815308560cc4192852b1b8610c419c81fb12c6049c391875e80eb374c1c681a11a3616ec32b851f0456167425f830f072e29cc200839280c7277c4db866312ae27840ee89e513b614fc24883cb10322034273817b04ce0fea02fc00313ca27744f081dd049601746a8805f0e2627844ee853f06ce02f43c2405f9b0a08e402c405d80161c4c4ab89df135a20c44c68987154224d434b8b19079501666b18c7d0576002c61d836301c2033c2c080d70f2a30043898bef0c86005c2998d1b0a3e1484310856302b2341442b830f1ace19dc5398401009731f46e18339189e0d2a023c8cb104e22e2012c9df0f5e26dc21382030e1e0bec54788f50d2e1a3432284b080071c4c00140178a9a137a001c9db13ca232c4ef8adb13ba0094304804b00b226dc30088270e621054181800313ba277c4f28adb009600944ed86090792182a001c12303ea087c32a866111c6005c53284e70006)))) (q (q (ReplayFast.packedGroup 6 0xdcc34089e5182a304c079801f109a1514095863902e2034c34082d301e6121c01e833506220a7c42681dd0a7a1ac41e0412b93ce2634418878109c903ce31c81710496034c01e800f13ca1e2c14280870252279c29e80c503ba142427c806901e62bbc2b94129931a0312093c1dd13ce077c33589ad13bd0496126824282430ffc0e6411b8ce619ec29741158cae346c2bb89de821b095c15987ce82171f6c4af879681ff04fc12d406b91c201aa075c69704ad034637a8986818b15ec21a848906e5014e4ee80c5000609041e48052805f19ec4a4802e80a70314029800713ca0da40ee800301a214fc2ef80eb12ae277c0ff82710e2d031620382d1018903a63a989df104e17a428c405393ba03ac001853b00fe034407489330cce014c4ef40eb800614ec03f809d0f62001c04c89df136e198c309409d833e0272074c0030a7605c403f40df93ce1bd44d688310cd5034e2438786819f3414310803f0e2102ce05d80b28197171c11f407d83b201f2060c0bb15cd02fe243803d032502e64438889047d0236184841d028604640c382068113022404640ad818211da03fc07f13b60a344ef407f8006144403f89e1000e255c34889df136e198c3b78263103602764f28007104e276c46580958346069c273407f93c227944ee809500060b6c0568409013e097c0b489a9085a10bc06580290c7a0bc422a829100fe06ec1804095800e276c4f2873113c1024e0018093012a09044ee40439662010a04ac9db0dae277a049c0bf000d024600789e10d222b44013407b8a3e07bc0f24043883221440214027801e278403d800f13c2255c4ef869105ca150c00789e109261a444ab89df03fa1b84052803d0ede19a412e89dd046e009c511880d00ae198c35d836d06d610344f2879f021a051c08c856b0a8a1dec4cd863280f7279c5598a768087105c03d4027801e27844ef82e50d22255c2a1800f13c2124c4ef86e10d2202744ee895713ca1dbc2ad80a51036198c33482e50ece058c11b803d05a6009c20689e50cc61dbc37084e31336151c538835314521e4c02182bf01d21dac06f80fc804f1524413850d088a1c04013407b897a0efa03cc40d182630543ca82cd0422074c21e895880e3169414288c10b65017e6b1807a801f017c259800e80bf279c4ef86e716962792007c00f13be0f944f2405d8bee1f340ed404f809e060a025cb61116a1dec3f9856a801f003c4ee40278e061622007c45f004e012c348803d04a2277c4f280bb133613a405c805d001e10fc0a5882706b2151c2a1895100be270c1d988830bc21dec07487cd014e163202fc95106b2279441384e913361b5c0218793023603a44fc85570d55003e4ab8027071205bc4f385c10f12103428b80bb0d221dbc2a1837f0136194c0f3816b027a017c332800e80bf10340df83b500b2042a02ec9df017227944cd86910dc2134c4ab88131366269443382e1151e0dd42a181bf0aba0d4c1bf8209076617bc2c482c90525012e4ee89e50176117c0138691133605c4243803d04a2277c3b7866312ae0174406881b0d76015c0258a1105a6103407a8083129e161c17a81450fde0d04221405d89c6198c3b786e10f2201741c389c302ba20cc2e787bf071e070c2c3877b0571012e4ab86910ede1b843d9841f0d4e183c0e24027804e277a021c9e50b3603ac3bd81b2804f277405d89e5004e209c048845f06b2266c01e825113ce255c33189b70e8a010c0bb80a506ea25142a189350bae024c3f288a10b120b0c43f887910fa17843b687ba804f01c46e1845f180204545f78b83041a012c2c989dd112e358c04880b913ca266c1b2861f1aa231f46c28563004e346c3108c4f040a118406b871100f201d45478d0506a62c4c0f2852104360254187885703da017c4c98b6d0e4e232c2ee86f7053a26441ad83f0812b27941a989e70a5628ec2e081531ac62fbc6a88d670cee29cc19c89630c9635cc6ba8b7511ae1d6c1e88351095a03fc5b6872711961bdc24181390a0e1f940aa407993ce277403885c102de1e2406780150891009e038845f0cc602444ab89dd017602e44f2899b022a09444f387db0f2213040138a3b151e1c3c3e382030cda0d4c4c88697091e25144be84db090202540a2871b04e2168421a86c30582269448885e7041e0bda013c07113ba02ec4f381dd016e009c03c40719b86117c600811517de2e0c106804b0b26358c30f8d5113ca024463e89e71b0a374c03885350a5601d40928d051a3600fc3108711189e081406b8b1303ca1484069821b061e0e4c42b8a7303da204422e899280e3279c4ee80b703ba158c22f86630122255c6e98dc3180204545f78b83041a012c2c980bb0c3e31f414a8929079611d46278205097209c402980d71a0a0e7c28580570242346c206847700e2016407a862d03d9049622f80b9151e0d4c33189570fb61e4426082570f8e080c15184db13221a5c24789450f46025438d876d0da61684160865b0bce256a090c9e713ba024405d82570d2e10a208ac0910e2502f66c28567072e02f201cc1150071042e07a858a81a7358c6a88160819f02ec0b7831480e3358c6a88d850a3e215c2908071017b086c1a440719ac635444f288110b2e08943a4403980720cec03840a9805a2772048c9e702e214f44fe89dc80b301644ee407b9aa2) (q (ReplayFast.packedGroup 6 0x3c0ee89e5103a213c05a805b0fca1f4402e868d007a279460a8c130da61b643ca83410f1610740548997132a026c2b6855108ae18544ae80a481531e540288341083a1e2c31c800f03ba016c3f287d113ca304c054879500a20d0420e878b00b61f943e8805d0d1a00f44f288cd0c2a0c3418280b113b902a62b480a90f9a0fcc1fe80450bee0abc5568351032214042b78200816b04dc17b80870f3202bc161867d01ce0b1c03740af83ba003c125850915ea02ec4ee409b8d1a0c9431b895d014a17dc14f8a150fd2277202ec0511a36002c029805b0fa2033c68287e30fca370c3108639007a361451a800f18760e64427881d13ca157c5f78c1518261b4c36c8a8106a602bc02987e313ca0d4c54087e10fa21f9402882cd103a213c02e88cb0baa1bdc45c8411016a026c2228524816b149405a83f307fa038c05c85090a020b0c312817d050902e650a87e503ba003c4b887e913b902d628b89e508220af440e884f0ac202e450a88cb03ba003c1258c1518261b4c36c80a90a121ddc03082eb05da15144ee816f0fd21d4c3c4837080bb1f8c4f28a810fa21f9401e87950036017405a80c5119a2d04043803d049617e44ee40c580a627941a9881d109e22e4208809b088a12ac4ee85d101762b9c09b40b58fca014450a87950036277405d816f15ce1e241788647089a22fa057cdd312ae02d4029800b0fc627941a98a810baa1f8437b88cb117202bc3e887e5007a092c60a8c130da61b6440e884f0a4a02a405c877705d60b144ee82f7050a02ec13682870c2a0d840c482e108c902d65b685c50b02354406e801f066a15142e385d101a62c4c0f2859d043602d400289570fa21f9401e8d850abe26345488997132a0e4c53988111ac611142ac84590aa2115c30a863f0d5a029205ac0b5018a233446088c90c2a0c3424780a50f9a243435685030c52277a06ec00f03ba2794125878b050a021c3cc892300de1f7405d89dc81a71c5411d40c58fc60d4c3f289dd081a02aa05ac7e50822226c055406f80de01a41038509169d02be20889e511961f443f2805103ba003c1668c1518261b4c0e986d900360ff40718551017202ac284877701ca25c45288009032206141058ae313ba17dc082829f0fd102ae31c856905861f34142804502f902a62b482c30f9a1d8c142409b802a00440ea8431053e15943c5405d8fc627941a98a810fc21f940288639103a213c3ca801b11422a544e1821d13ba15b457384450f16191c15883cd008a10341d7829f01ea040419e405b801616340288d1b128e341402d800b10aa28d40078c3b0732219c63e80d701c2160202dcb130016251c68280511a363544310805b061e215c42a800f00b902063c481dd13ca0b3460a8c1303a620c441a8827055a1e2c2d681fb0aca1414090405d8c72219c63e863a80b7014c6c28dc300a2188468d800b128e033c427881d13ca157c6a881e50b3a086c4a28639091e00f41cb8a7300ba002c02d869712ae24d202dc0531b0a370c02886211a36002c4a380cf109e20744f2855f1aa207942ce821b0c72123c01e83730efe11dc02d87cd0f3217dc19a828480b720cc6c2884f103a157c1cb8a73128a016a02ec05d00161a5c4ab893480bb0dcc3bf8a13105e1e4c02dcdc309363614427881d0abe305460986d30db21e544ab89350d5a016c4c689950672258c6b38d6308b222f431f845680b70374221405180a6002c4f2863904961e543ed803b007a016c028831d03f22774572878b01d605bc20e858d091e1dfc178847700b9014602989e50c72002c0ee87db00a220bc000805b007a00ec075810d0b1a28a4247878d10060a1452788bd119a185416a86be80bb0a7c2fb405b80161f6c4a3858c80a3257c1aa89348017279400581dd13ce20c4093400b80ba279442787951826002c028853d003209c402d89dd0482277c04c86630102277c331824100a6279440e884f0036231c3cd87730136277c331873d04ca1dd43e2409b916a14e42df826504aa084c09b82f70136044c29480b48103121c01e82d312ae27a41a0875304a61544315405b80a227944ee853d05d202dc2b887a080a3279402e81af00172794098805d10aa20c44138aa3106620bc511817f0016277c331805113ce277c331801904e201740b889e5059a305460981d3109e006c00f854504ca016c2828a1d085a10bc1e088ff05f216dc4ee405b803209c44f382650ea60abc4ef85150a36048422d83c5067e0ebc04d86af042609fc04084f50b321f34243803d05a602a2028c2851246184a005c17f13ce146c00c8171059a305460981d30f2a0ef402d842d085e14141e081210d16277c00580ab055e02bc028852702022772055c78b050a019c49189a681532b8c188408193ce05c4007842d085e13341e08a5111fe020417c8a7480bb18e40b8824b007a003c4f2884f003603cc1f983fd018a03cc31c817101a61a044f282cd182a304c0e9801f0a8a0174284898d13ce077429e84f9015210c202ec33507fa23340b88487007a0dcc169805d13ce077429e823d0bee25dc3e680ab03b6209c41a851b02420eda062c78b050a0d04043812913ce077429e809912ae0064062850900da018452889df020a26dc2058351057e05441d7412b8f32113c483405d9062139402e40f38c72121c0b882d3007a) (ReplayFast.packedGroup 6 0x279442b810f026a017c10d8a7300fe01f46e982bd066235441f681e080ab103400180bb0e2609344ab8059014a06fc135801d00aa059406d80f502220bd2035c00308ee036440b400b83fe000c172808112ae0b744ee8d5100d61c4c001803d13ca016c1728061005a188468d80cf1a0a1a5c63e8663136e20b412681dd1b8630ec5f7836506c6255c0628d8500120d642b185eb0c36063405d83b1018211941248c01189e002c1b0864309861fac42d80f70446005c10b84370cae215c03d830f0b22009410d8a7300fe1c242568b2918ca086430c872b01160d1c48f811715c6247422580ee8117115c2f788610ad902064ee83b100b101ae01686210006346c0678d0518fa279402d82e51b8630ec3898bef06ca0d8c0048957018a158c30d8dd313ba0ec46008c4f0c86130c3f58017042e10dc08a885700f60c3c040403b8d0227a2016c02d0cfe1f6c05c402d8006279412c87db0cc6255c04581dd00a600ec12b8389084a1e44053806304062a3c4df868d0f9e00f40308465028605042478353063a07e429a89cb13ba09c423b840d005a2b9431587e908621dec32482b500d608a410e80fd039615b2045c38913c1016602c87e5018d016612b89570972000c0bb803d091e1c4c4f28adb0cc6016c40b81dd049a277405b840d0176230c1788059056a032c0a180b503261aec35c81c7011609c45748057040214d43d3837c81971074197830b00920a7c17a40c792ae24d2062c0530632278434889348187300427680cb1651017602e89e0804f359c01340c184de14d428982e6812f277c04b805700aa02c204bc2590d9a021c08989e50182277c01e80c3082a025c083848c81871dec46585f88183209c5b088830ef627ea05ec7eb015d02e64aa85b080bb1a4402e40b582860c5a059c66304c502c634885aa815f07b42a78c7b0012216a056c40d0cc60ed44f540ab8282018a048c25902821082022c007006300c44ed88cb0721009e013834a803f024400f8044815319ec1ef4077938601da053c17101d50256048809481070934041406d83ba01b2051c12513c1024e049822c801f003c52b40318062000a007c00f0125009e01380928067007c019409b803e03fa021c01f008502561ea89e6812326b44f3408f9062279a046c01f06dd020600f80bc80ff007c19c407d803e0e4a03cc01f036101c64c689e680df007c224406d803e17d2034c83713cd00ce4f3805300662782031c003127a24d434b897c80c314ac06a401f93be01840018063028a27944c68831003e01a44f0858d0dd21a5c432406380c2279441889df003e2784029898d00d2018c001858d091e252401e80a7102e1f34037806d015a1e3c23b406d80c2279441889df003e27844c680690b1a000c01e8949091e26b435086fb03be018c11e805b00da0004509406f93ca232c4e886170ad101b600189dd102e0934059816f088e0232031c9e5131a018c4ef8069935a2a84350406380d2018c03089e500060fbc50388cd106222d41ec89dd00c2000c4f28831018e09340ee898d03e621942c686970f9e123c0b780fb0efe13744ef889901ee00043c989790e3a211403e80a280d32794418801f13bd018e4f2883113c2007c4ef406193ba09044ef84cf13c901763b783d680b7024404940338066277c06f89e480a309f41ce40458d020ef405b8570806700cc16d853b0f72277201bc25902d215e401b4033800e00c44f380330062001c35e89de8067278428782ef13b900c6029853b00fd007e4c689ad01a100664ee8b83112e05ca005c25500c617ea004c84f13ca00244ed8003000e06e404c81dd0a7a255c00c88cb04e2277c33189b701d227a2004c9e500122b6c4ef4009801202dc4ee4009807a014c4f2824b182a304c36986d9103a213c02d87e50fa2017401988cb0012017402d87e500a227744f28827106a0c9431c884f0f2a05bc20682f101020ad44ab865f00160d0403386810fb1002e3c5841d00610026004844513ba002c059855104f2185c4cb899508b2291a005c84f182a304c2a2809480132794465800b0d1a014431c824b182a304c36986d9109e1e545078045141e232c60a8c130da61b6440e884f0a12141428080ab0bb6187409b82f70642007c3cc85b3094e27cc004807913b9011602281dd001e0d04030806d075e277c15f82bd12ae102a022c78b0a8a10740be85db008a1d5c3e6894501361a0a032c5050a020482019c00b00ba014468d805300b61f440678d050fca370c24d86210c7200f46c28a35001e30ec1cc884f103a27942af824b17de17143218d510b0201944188835104e358c21d821b006601444f28639064a1e541a0878b083a00c44ee4033826e00cc0608b808067047c6b18b6d18762fbc0198b1303ca2044539857f0672132c4b183bf1ace12f418785d910ae2cc408e8dd30d820af428b80f080cb016c3f2800b0fa20174346832500ca0d043c580b1053e2854178802d13b90196054808f0496003c0ee805d064a27941668c151826074c40e884f026e0bdc057879900ca27943cc801f03ba003c12588c901ce01a4096806f0a0a14044958351001201c2032c2a7025614c40a28445058e12d4103806f13be1414280806502422ce43ee80c30ca500c6157816f065a0bc414f803081631e541a0841d0bee123c0bb40a98496))) (q (q (ReplayFast.packedGroup 6 0x255c0ff84d30de21cf43bc83070106012a002c00513ca000c120869113be00044b28718800b3004009801900123414003800d00b630ec1cc8b830b26160406b84ff007e142c0018d851a36188442b810f002a09046a8830f001e29cc2008017095a00145f786390cf6277c3b7801b0c72000c00482d300b609ec61d86310676012401c81cf07e6313c42d8b290c0a127c209832a8037006c5948c4f10b5006e40d8394800b300400980091a0a001c006805b18760e645c185930b02035c27f86211a36215c087803f0a1600546c28d51061e003c5398401002e12b42768003048200645b688970002025c3c580050186313c0394017801218840038d051a36215c6a8830f001a000c1698d85078e158c00d8003048200044f28745005e1f8c00b401b87ee006c0248dc300860e8c6e9401b8ac60fdc006800301220904000809705d200f412c8487016e1f9c2b883a9053e370c17a80430232374c23c806e802f277c0ff80a8802b04d44f2401393ca000c12080150026005a00ac001001a209c00182410c12011c5b0895700021b1432f8014802f000400688270c122d8424689de802b2184292400793ca2e0c00b8bef036a016c00189dd0482002424380011876277c62787eb000e2e0c00b8bef036a016c61d8c4f0006277412089df0ede31ec00d8c01041a02f42e386910029001e00381ed012603b410683cf007a300400f8169033206ac39882d30ca1006e00b83a513ba000c0008c7b002214f413585de802f005c4f080030036279404f401b802e2e0c2c98c010872006400b82cf13bd006635289da802f2794001853d03ba18e44ee805b1876277c00b88cb13be0004413800313ba26dc33180990482255c5b18a650ede19ec04f881909cd005e4ed8b6d049a059c05d8ae90032046c60085370a9a313c05785c7002b000c0008099136e255c059401380060262008cc7d004231ea004c6b113c2002429e800280131ac44f0824b03ba277454e8697128e01e2003cc3b0fd602bc00b8c6518ce006c427821280030004001824113b900064ee80090006126421182d300221a44003809112ae096415e89df0cc6145c3b780b7081a0ba41da83a908620ccc00082ab069a008c0a1801d0d750046008840d13b9004600689df0ede000c331867b002200244f2809f002627ac02b8003013e02c2009c013002a1aca008c00700220964366401193ba277c3b7800913ca183c3088025000e19ec20680030ede0b4c33182bd013e1294364803900b602dc24c8517084602b42c28843121e02a400087930b0600a44c481490a120224228400993ca00ac00389dd016e000c013853d03ba00444ef800903d619ec3b7804f005a15c43d083071292206c0ae8077042900b600380b70a7a0774027857112921e84377402b8022277c00481eb0cc61dbc015867b0d3e255c35d402b8056183c183402b93be1dbc00481eb0cf61d2c3798306804f277c00481eb0cf60c1c0ae818d0c1e0422008c0090006277c0f5800713ba059c0084025801a000c04f81eb0f2212844e180128047000c169848704b2059c00f83ad12ae1b34012401f837600da004c00305a6001c048803d090e1a444ab825913be198c3b780230162206c00489dd016e103417483a90ae210c415a86e3004e0004001800705d2103402b89df02e211e423682e5003e03e44058084804f046401a82f5068200ec03340258d22198c001805d021212bc0b480408047000c0038091007a121c4ab825913be198c0b4819706e606a401189dd0006128c4ef8007016e10340b383a905ca000407c804105e500760e480be802b1ff4403834e80271ffc404834e80230b94183400f804a2792006c0330005002e0098011002a1f9c005809f13c2059c4ee400b89460a7c21682d90bfe0c8c24384ef04ea050c29e82f513c2025c4ee400393be2794001800d00161a5403880690c5d002e001800b012a2192006c9e50006057c0c781028017023c4f240098d221dbc35d400392ae002c4f0869100061f8c49a40038012002c4f0869112ae24ec247805b0ede00b4331800305fa1104570866900560bfc35482e301621aec40d819d053201442d4400b80160e2c005871302ca000c01e8009005a255c00787e50fc22a04118848f13960dcc0d28023046614d4006400f8006255c0078003049a0504031400f8bc60004509400d807a05944e581a9035607040de8061003a01d44f1806504161074043800e8017002c389806b000602dc4ee400b8012255c02c86970d1a0d54540800113ba000c12680ab0fd100264ab82dd00f600b418e800b05ca1c4c6e1862100aa279402d8c3b17de0d941b1856300a636140ee80091ac6346c68280cf004e000c0678d051b86188461d8bef06ca0d8c0298d8503ba09344f2800d049e007404d8165170202840da858101ae2c4c2e5821b011a29cc40881e51aa1009e600805909860f2c2c08b8101ae0834589801710ae043c09a805f043629cc03f8d51061e313c013407b80aa1c4c172800318fa1b0434882e100b220940b281a50e6d015602a89dc80eb003440b882505e20ad42d74055805a0c74172871300ea01ac0018d1b019e341429a852b0ac6077400580bb00aa1a5c34880a3049231f402d8c3b17de0d941b180091802130c2c080d70c76346c5898dc3081a18840298d851ac6) (ReplayFast.packedGroup 2 0x2d744ef4005800a0004003886d001a1e9454b87ad00120bdc04e400d80022d744ef4009800600144ed8329048219d42694007800602644f080070ede277a003c00513b600344f086090d2200041eb89df0de2048c4f24005800600240028c7b049a00040088c7d001a121c01e817113ca026441389df136e)) (q (ReplayFast.packedGroup 1 0x1c002800300022c7404f83ab074e278412380cd019201b2003c9e5000600140008007000a000c000804d016e024400582f0800f01143638b1d057e) (ReplayFast.packedGroup 0 0x27944ef8adb13ba000c0008005000e2794004803102ce042c4f0400993ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008a4080000000000800040000000000000100090a0000060200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008a4080000000000800040000000000000100090a0000060200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008a4080000000000800040000000000000100090a0000060200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 54, 77, 79, 84, 87, 100, 158, 175, 219, 226, 229, 231, 235, 250] 0x40008a4080000000000800040000000000000100090a0000060200000000000 hsat ?_ (by rfl)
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
