import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x144e82286)) (leaf 0x1ce2a4538a3)) (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1f23d46a8b5))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de33c6584f)) (.fork (leaf 0x1021c437851) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x2b5)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xba16c2a84d) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3183305609c11a2284200c) (leaf 0x111e1c268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1626bd578)) (leaf 0x1de2bc4782f)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1be3646b857)) (.fork (leaf 0xfa1ec3585b) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1aa334628c3)) (.fork (leaf 0xf21a433829) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x101147) (leaf 0x1d632c5586b)) (.fork (leaf 0x1b22644b889) (leaf 0x12ce52278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x14785e)) (leaf 0x1d62ec558a3)) (.fork (leaf 0xe615429813) (leaf 0x2023fc60881))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0x1021842e851) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1a625c49883) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1518f2)) (leaf 0x1762dc59893)) (.fork (leaf 0xf21642b855) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ba36c6989b)) (.fork (leaf 0x2022043e841) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1b43582d) (leaf 0xd259d338))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1de39c6786f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1408d0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 42 4 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(start h 2 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 70 [69, 66, 78, 86, 102, 6] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 50 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x149e8c288)) (leaf 0x1762bc568ab)) (.fork (leaf 0xe214426849) (leaf 0x1fe3dc738b7))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1c2344678cd)) (.fork (leaf 0x1e61dc39863) (leaf 0x1288a0)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1762cc4d83b)) (.fork (leaf 0xc217c2b84f) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1da3a4728a5)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x14e86c)) (leaf 0x1822c457891)) (.fork (leaf 0x1ae17c2b853) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1b235c64859)) (.fork (leaf 0x10317b) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x19e31c61847)) (.fork (leaf 0xf61bc3582b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1be2844f88f) (leaf 0x13466127c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x15b6af292)) (leaf 0x1622bc5588f)) (.fork (leaf 0xea1742c855) (leaf 0x6a054))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1aa34c62855)) (.fork (leaf 0xee1cc33857) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xde1a433863) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1d239c728a9)) (.fork (leaf 0x16e2644b893) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x181efc2a8)) (leaf 0x17a2d452895)) (.fork (leaf 0x1b61742d84b) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x19226444809) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1d636c658c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1662ac51883) (leaf 0x13ee76282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 43 7 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨(up h 40 [38, 36, 56] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 48 7 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 59 7 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x144858)) (leaf 0x1ce2bc53827)) (.fork (leaf 0xe21442784d) (leaf 0x1f23dc738b7))) (.fork (.fork (leaf 0x820c417811) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe2dbe37a)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xc21742681d) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1be33c4f85f)) (.fork (leaf 0x19e2bc4888f) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x165ec4586)) (leaf 0x1622bc568a9)) (.fork (leaf 0xee17c2c857) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee35c63857)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x19e324638c3)) (.fork (leaf 0xda1ac3182b) (leaf 0xc758723e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1e23b4758e5)) (.fork (leaf 0x17627c4d88b) (leaf 0x130e5a27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1566a5290)) (leaf 0x17a2b45288d)) (.fork (leaf 0xe616c29813) (leaf 0x5))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1b635c69853)) (.fork (leaf 0xfa1d42a835) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe619c31843) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1aa25449815) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x17aeee2a4)) (leaf 0x3643c85d0b61682cc51032)) (.fork (leaf 0xf21642b819) (leaf 0xba15426845))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1b634c6585b)) (.fork (leaf 0x18622c41803) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1b63346588b)) (.fork (leaf 0xe21bc3384f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee3d479873)) (.fork (leaf 0x1c22844f821) (leaf 0x13be70280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨(up h 40 [39, 38, 56] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(prev h 51 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 47 4 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 57 7 (by decide))⟩,(low h 89 [90, 91, 93, 81, 121, 25] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x14d69328a)) (leaf 0x1d62b45588b)) (.fork (leaf 0xae15429843) (leaf 0x110a1f))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1a233c48851)) (.fork (leaf 0x1e61cc31833) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xbe15c2781f) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16228448889) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x16fed829e)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1b23544c859)) (.fork (leaf 0x1021fc3783f) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1b232463889)) (.fork (leaf 0xf61ac2582b) (leaf 0xced96242))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1be27c4781f) (leaf 0x136e664ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x15eeb656a)) (leaf 0x15e2ac5388f)) (.fork (leaf 0x1aa1742a845) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021e43a859) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x202304588a1)) (.fork (leaf 0x1ce1bc33847) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f23a4728a9)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1887092ac)) (leaf 0x17e2dc59837)) (.fork (leaf 0xf616c2984b) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ba3546685d)) (.fork (leaf 0x19626c45883) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1da3446684d)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x141e7c284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 44 7 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 54 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(prev h 49 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(inc h 61 6 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x145e84286)) (leaf 0x16e2bc538a3)) (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ea3545a875))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x19e31c4784f)) (.fork (leaf 0x1021c428831) (leaf 0x12781e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2bd)) (leaf 0x1f22e45b899)) (.fork (leaf 0xba16c2681d) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x15e2444788b) (leaf 0x11361f26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x164ec2298)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0xbe1642b853) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xfe1ec3985b) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ca334648c5)) (.fork (leaf 0xde1b435863) (leaf 0x11f80e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1b22844c889) (leaf 0x13d8ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x153ea028e)) (leaf 0x17a2c4568a5)) (.fork (leaf 0xe615c29843) (leaf 0x2023e460881))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e635469893)) (.fork (leaf 0xfa1d439835) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1822fc5d8af)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ee39c63867)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1776e75cc)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xc21642b819) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1be36c698cb)) (.fork (leaf 0x20220438841) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x19e3346588b)) (.fork (leaf 0xfa1b42682d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023c4768b1)) (.fork (leaf 0x1822844f891) (leaf 0x13ae6e280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 42 6 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(start h 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 51 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 46 6 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(prev h 56 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x14c69128a)) (leaf 0x1d62b4558a3)) (.fork (leaf 0xe214426811) (leaf 0x2023e47b8d9))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1c2344678c9)) (.fork (leaf 0xf61cc29833) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xfe17c2d857) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1da394628a5)) (.fork (leaf 0x16224447889) (leaf 0x118629450))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x16ced229c)) (leaf 0x1e22c457831)) (.fork (leaf 0x1ae15c29817) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1c23646a859)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1d61ec35863) (leaf 0x121892))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13f84e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x15deb4566)) (leaf 0x1de2c45788f)) (.fork (leaf 0x1aa1642a845) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ba35462895)) (.fork (leaf 0xee19c2b837) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x2023045f8bd)) (.fork (leaf 0x1ce1bc33863) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1d239c54869)) (.fork (leaf 0x16e27c4b893) (leaf 0x126e4648a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1857032aa)) (leaf 0x1ea2f45a835)) (.fork (leaf 0xf617c2d84b) (leaf 0x20238440861))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x13623c45883) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1da344668c5)) (.fork (leaf 0x1de1bc3384f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1428d4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 44 5 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨(up h 40 [38, 56, 8] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 53 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(prev h 49 5 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 60 7 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x148e8a288)) (leaf 0x1d22a452889)) (.fork (leaf 0xe214427849) (leaf 0x1ee3cc738d7))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1e61d439863) (leaf 0xe3dc037e)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x17e2ec5989b)) (.fork (leaf 0xfa1742a81d) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023846e8d1)) (.fork (leaf 0x19e2bc4788b) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x168eca29a)) (leaf 0x1622bc56831)) (.fork (leaf 0x1ae1642b847) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf61ac2d83b) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1d61b43584b) (leaf 0x120810))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13365f27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1498e2)) (leaf 0x1da2f45682d)) (.fork (leaf 0xaa14c22815) (leaf 0x4e01c))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1e636c69893)) (.fork (leaf 0xf21dc2b837) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x17e2ec5783f)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x10f195) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x17e6f52a6)) (leaf 0x16a2cc52895)) (.fork (leaf 0x1b21642a849) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x13224444809) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d636c678cb)) (.fork (leaf 0xde1ac3382f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x14e29451883) (leaf 0x13d673282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 43 5 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨(up h 40 [39, 36, 56] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 52 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(up h 42 [41, 34, 10] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(inc h 58 7 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x14f69728c)) (leaf 0x1d62ec578ab)) (.fork (leaf 0xb615429843) (leaf 0x2023fc7b8df))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ae354698c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xfe17c2781f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x12e25449883) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x172ede2a0)) (leaf 0x1762d459833)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1be3746d8cb)) (.fork (leaf 0x2022043f879) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1d232462889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1de3ac678af)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x137e684ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1616bb574)) (leaf 0x1de2bc5582f)) (.fork (leaf 0x1aa1d42a815) (leaf 0x12222408809))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x19631c61883)) (.fork (leaf 0xe21a433849) (leaf 0x11e80c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1da3ac658ab)) (.fork (leaf 0x114197) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x18bf102ae)) (leaf 0x16e29c4b837)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x19a2444688b) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1da3746684d)) (.fork (leaf 0x10716f) (leaf 0x12689c))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1ea3cc72875)) (.fork (leaf 0x10e1a5) (leaf 0x142e7e284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 45 4 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 55 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 50 5 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(inc h 62 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x145683286)) (leaf 0x1ce2bc548a7)) (.fork (leaf 0x3383705009e1282300e) (leaf 0x1fa3d46a8b5))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1be33c6388f)) (.fork (leaf 0x1021c436869) (leaf 0xe05b9370)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2b9)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xba16c2a81d) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1be36c6789f)) (.fork (leaf 0x11718d) (leaf 0x13583a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x14c8e8)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1ca354628c3)) (.fork (leaf 0x2d03a03c0700d219832028) (leaf 0xc4581300))) (.fork (.fork (leaf 0x10c147) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1b22644a889) (leaf 0x12de54278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x152e9e28e)) (leaf 0x1d62ec5582b)) (.fork (leaf 0xe616c2b853) (leaf 0x2023e478881))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1b635469853)) (.fork (leaf 0xf21d439835) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x10f1bd)) (.fork (leaf 0x1021842c821) (leaf 0x11a804))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1d239c638a7)) (.fork (leaf 0x1a626c49883) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x176ee65ca)) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1b21642b855) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1ba36c6585b)) (.fork (leaf 0x2022043c861) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1b633c668cb)) (.fork (leaf 0x1da1b43584d) (leaf 0x123816))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1de33c5786f)) (.fork (leaf 0x1c22844f899) (leaf 0x13a66d280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 42 5 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(start h 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 52 [51, 50, 56, 60, 20, 116] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 46 4 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(bitC h 29 1 1 (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(prev h 56 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x14585a)) (leaf 0x1d62bc568ab)) (.fork (leaf 0xc214426811) (leaf 0x1ee39c6b8b7))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1a233c66891)) (.fork (leaf 0xf61cc31853) (leaf 0xe65c5250)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xc217c2781f) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x12223c46889) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x16bed029c)) (leaf 0x1e22c457891)) (.fork (leaf 0x1ae15c29847) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1c23646a8c9)) (.fork (leaf 0x10817b) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d61bc3584b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1da3946686d)) (.fork (leaf 0x13e26c4781f) (leaf 0x134e6227c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x15d6b3294)) (leaf 0x1622bc5388f)) (.fork (leaf 0xea1642a845) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1b235462895)) (.fork (leaf 0xee1cc2b837) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1ce1bc34867) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x10c145) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ae27c4c897) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1558fa)) (leaf 0x17a2d452835)) (.fork (leaf 0x1b61742d81b) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1c23746d8d5)) (.fork (leaf 0x11e23445883) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1d636c6584b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12589a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13f6774ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨(up h 40 [38, 48, 8] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(inc h 53 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 49 4 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(pinD h 60 1 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x148689288)) (leaf 0x1d22a453889)) (.fork (leaf 0x1a21442784d) (leaf 0x1fe3dc798d7))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf61d439853) (leaf 0xe35bf37c)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x17a2ec5983b)) (.fork (leaf 0xba1542681d) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023846f8dd)) (.fork (leaf 0x19e27c4788b) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1686c929a)) (leaf 0x1622bc56891)) (.fork (leaf 0x1ae17c2c857) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf61cc3583b) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ce324638c3)) (.fork (leaf 0xf61b43582b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13e8cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1576a7290)) (leaf 0x17a2b45282d)) (.fork (leaf 0xba15429815) (leaf 0x7))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1e635c69893)) (.fork (leaf 0xf21dc39857) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x17e2ec5789f)) (.fork (leaf 0xe61ac31843) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1aa2d44a815) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1538f6)) (leaf 0x1141b3)) (.fork (leaf 0x1b21642b819) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1b632c4d85b)) (.fork (leaf 0x18624c41803) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1b633c658c3)) (.fork (leaf 0xfe1bc35867) (leaf 0x124818))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x10e1a1) (leaf 0x141852)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 43 4 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 52 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 47 6 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨(up h 42 [41, 46, 10] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(pinD h 58 1 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x14685c)) (leaf 0x1d62bc558a3)) (.fork (leaf 0xae15429813) (leaf 0x2023f46e8bd))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1101d1)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1822f45d8ad)) (.fork (leaf 0xfe17c2b81f) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1a22c448889) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x150870)) (leaf 0x1762d459893)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1101d9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1a232462889)) (.fork (leaf 0x1d61ec3582b) (leaf 0x122814))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1376674cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x160eba296)) (leaf 0x17e2bc5582f)) (.fork (leaf 0x1aa1d42a845) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021e434839) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x19631461883)) (.fork (leaf 0x1ce19c23827) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1d239454869)) (.fork (leaf 0x10d197) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x15787e)) (leaf 0x16e2cc4b837)) (.fork (leaf 0x1b61ec2d853) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1181dd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x19a3144684d)) (.fork (leaf 0x10416f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14267d284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(inc h 50 4 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x146685286)) (leaf 0x1ce2dc538a3)) (.fork (leaf 0xa213c26849) (leaf 0x1f23dc798b7))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1be33c4784f)) (.fork (leaf 0xf61dc3a873) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x63e)) (leaf 0x1722d454839)) (.fork (leaf 0xc21742a84d) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x15e27c4888f) (leaf 0x113e2043e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1656c3584)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xb215c29817) (leaf 0x420740c815))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ee37c6b897)) (.fork (leaf 0xfe1ec3585b) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d61bc3686b) (leaf 0xc658523e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x17627c4d893) (leaf 0x12fe5827a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x148860)) (leaf 0x17a2c45682d)) (.fork (leaf 0x1a61cc2b853) (leaf 0x2023c460881))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ea1d439835) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1822fc5b8af)) (.fork (leaf 0xd619c31843) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ce31c53867)) (.fork (leaf 0x1aa2644a893) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1528f4)) (leaf 0x1762cc49833)) (.fork (leaf 0xf21642b849) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1be36c6585b)) (.fork (leaf 0x12622c41803) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1d6334658c3)) (.fork (leaf 0xe21bc35867) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227c48821) (leaf 0x13b66f280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 42 7 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(finish h)⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(prev h 51 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨(up h 41 [43, 57, 105] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 89 [93, 73, 25] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x14ce9228a)) (leaf 0x1d62ec568ab)) (.fork (leaf 0x1a214426811) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1c234467891)) (.fork (leaf 0x1e61ec39833) (leaf 0xe75c7250)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xbe16c2781f) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x14224446889) (leaf 0x118e2a452))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x14f8ee)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1ae1dc2b847) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f23646a899)) (.fork (leaf 0x1021fc3d85f) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x19231c62889)) (.fork (leaf 0x1d61ac3184b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1e23bc678af)) (.fork (leaf 0x13e25c4781f) (leaf 0x13666527e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x15e6b5568)) (leaf 0x1de2c45782f)) (.fork (leaf 0x1aa1d42c855) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ea3746a895)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x2023045e8b1)) (.fork (leaf 0x1ce19c31827) (leaf 0x11d88a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1e23a472869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x15687c)) (leaf 0x1722dc59837)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x19623c45883) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ba3446688d)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14167b284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 44 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 40 [38, 8, 104] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(prev h 49 6 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x14968b288)) (leaf 0x3a05c0b015229852028)) (.fork (leaf 0xe214427811) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf61dc39863) (leaf 0xe45c1380)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1762cc5589b)) (.fork (leaf 0xfa1742681d) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x15e27c4780f) (leaf 0x1368bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1696cb29a)) (leaf 0x1e22c4578a9)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1b235c6a899)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d61bc35863) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x133e6027c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610f) (leaf 0x15a6ad292)) (leaf 0x1622bc558a7)) (.fork (leaf 0x1aa1d42a853) (leaf 0x5d03a))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xfe1dc39857) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x17e2dc5789f)) (.fork (leaf 0x103163) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23a4738e5)) (.fork (leaf 0x117195) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1548f8)) (leaf 0x16a2cc4a835)) (.fork (leaf 0x1b617c2e85b) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x19224444809) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d633c6588b)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16629451883) (leaf 0x13de744e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 43 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(up h 40 [39, 56, 8] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 52 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 2 (by decide)),(inc h 48 5 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(filled h 28 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x15069928c)) (leaf 0x1d62bc5588b)) (.fork (leaf 0xb615429813) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ae35469893)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x10aa13) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1de3a473867)) (.fork (leaf 0x16625449883) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x173ee02a0)) (leaf 0x1e62d459893)) (.fork (leaf 0xc21642b855) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1be3746d85b)) (.fork (leaf 0x2022043f841) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d234464889)) (.fork (leaf 0xe21b43582d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1fe3bc738af)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1386694d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x161ebc576)) (leaf 0x15e29c4782f)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x15222414809))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d21c434867) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1422644b889) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x18ff1862e)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x19a2344580d) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1021c43786d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1131a5) (leaf 0x1438d6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 45 6 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 55 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(prev h 50 6 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 63 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x144e82502)) (leaf 0x16e2bc548a7)) (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1fa3d4728d5))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x19e32c4784f)) (.fork (leaf 0x1021c437831) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2b7)) (leaf 0x1722dc5a899)) (.fork (leaf 0xfa1742d855) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x11518d) (leaf 0x111e1c436))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x14c868)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1b235c63857)) (.fork (leaf 0xfa1ec3583b) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d21e434867) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x105147) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1422644a889) (leaf 0x12d653278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1478de)) (leaf 0x1d62ec5588b)) (.fork (leaf 0xb615c29843) (leaf 0x2023f460881))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1b635469893)) (.fork (leaf 0xf21d439855) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x10e1bd)) (.fork (leaf 0x1021842c851) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee3a473867)) (.fork (leaf 0x16626c49883) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x176ee62a2)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xb215c2a819) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ba36c6589b)) (.fork (leaf 0x2022043c871) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x19e334658c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1de39c5786f)) (.fork (leaf 0x1822844f899) (leaf 0x139e6c280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 42 4 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(start h 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 51 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(bitC h 29 1 0 (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 56 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x149e8c516)) (leaf 0x15e2b45588b)) (.fork (leaf 0x1a214426849) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1e2344678cd)) (.fork (leaf 0x1e61dc39853) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1762ac4d83b)) (.fork (leaf 0xc217c2b81f) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x10d18f) (leaf 0x11762744c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x14e8ec)) (leaf 0x1822c457831)) (.fork (leaf 0xae14c23817) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1b235c4c859)) (.fork (leaf 0x104a07) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1da394668ad)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1346614c0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x14a864)) (leaf 0x1de2c4578ab)) (.fork (leaf 0xba1642a815) (leaf 0x79072))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xee1cc33837) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1ce1a433863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x102145) (leaf 0x1d239c72869)) (.fork (leaf 0x16e27c4c897) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x15587a)) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1922a444809) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1d636c6588b)) (.fork (leaf 0x1de1bc3584f) (leaf 0x12581a))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13f677282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 43 7 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨(up h 40 [38, 36, 104] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1448d8)) (leaf 0x1622a453889)) (.fork (leaf 0xa213c26811) (leaf 0x1fe3dc798e7))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf61d439863) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x17e2f45d83b)) (.fork (leaf 0xfa1742a84d) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x116a2b)) (.fork (leaf 0x15e27c4788b) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x14d86a)) (leaf 0x1822c4578ad)) (.fork (leaf 0xbe1642b817) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee35c4b857)) (.fork (leaf 0xf61cc3585b) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ae324638c3)) (.fork (leaf 0x1d61b435863) (leaf 0xc758730c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13165b27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x156ea6290)) (leaf 0x1da2f4568a5)) (.fork (leaf 0xb215429845) (leaf 0x85))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1e635c698c3)) (.fork (leaf 0xf21dc39867) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe619c31823) (leaf 0x11b806))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x153876)) (leaf 0x10d1b3)) (.fork (leaf 0x1b21e42c857) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x14624c41803) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d63346588b)) (.fork (leaf 0xe21bc2782f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x340380600a113826048020) (leaf 0x13be704de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 47 5 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩,⟨(up h 42 [41, 44, 34] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(pinD h 58 0 (by decide))⟩,(bitC h 24 1 0 (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x14d693524)) (leaf 0x1762bc558a3)) (.fork (leaf 0xe615c2a853) (leaf 0x2023f4768bd))) (.fork (.fork (leaf 0x760d419823) (leaf 0x3a03c0700d119c33064050)) (.fork (leaf 0x1e61cc29833) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1be17c2b84f) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1a228448889) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1706d929e)) (leaf 0x1762d4598a3)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1021fc2f83f) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d232463889)) (.fork (leaf 0x1d61ec3584b) (leaf 0xcf597242))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1de3ac738af)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13766727e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x14b866)) (leaf 0x15e2ac5382f)) (.fork (leaf 0xea15422815) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021e434859) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ce1bc33827) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1d239464869)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x188f0a2ac)) (leaf 0x16e2cc53837)) (.fork (leaf 0xb614c2581b) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x1962ac45883) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1ba3346284d)) (.fork (leaf 0x10116f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x141e7c4f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 44 7 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 104 [103, 102, 100, 112, 120, 40] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 54 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(inc h 61 7 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x145e84506)) (leaf 0x1ce2bc538a3)) (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f23dc798e7))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1de37c6784f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12789e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x2bf)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1be35c6789f)) (.fork (leaf 0x19e2444788b) (leaf 0x113e2026a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1656c3298)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xb215c29847) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1be35c63857)) (.fork (leaf 0xfe1ec3983b) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ca354648c5)) (.fork (leaf 0xf61bc3686b) (leaf 0x11f88e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12f65727a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1546a128e)) (leaf 0x17a2c45688d)) (.fork (leaf 0xe615c29813) (leaf 0x2023c470881))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1b635c698c3)) (.fork (leaf 0xea1cc2a835) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe61ac33863) (leaf 0xb5563234))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ee39c53867)) (.fork (leaf 0x16a2644a893) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x152874)) (leaf 0x1e62ec59893)) (.fork (leaf 0x1b21842c857) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1be36c6985b)) (.fork (leaf 0x20220430841) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1b6334658c3)) (.fork (leaf 0x1da1b42682d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023c4748b1)) (.fork (leaf 0x1c22844f891) (leaf 0x13ae6e4da)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 42 6 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(start h 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 51 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 46 7 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x14c691520)) (leaf 0x1762b45588b)) (.fork (leaf 0x1a21c42884d) (leaf 0x2023e4748d9))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1a233c64851)) (.fork (leaf 0x1e61ec39853) (leaf 0xe6dc638a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1a224447889) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x14f86e)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x1ae17c2b817) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1b235464859)) (.fork (leaf 0x1021fc3d86f) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1131c7)) (.fork (leaf 0xd618c2582b) (leaf 0xcd593242))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1e23bc758af)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13f8ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x15e6b5294)) (leaf 0x1622bc4782f)) (.fork (leaf 0xea1642a815) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ba35462855)) (.fork (leaf 0x1ee1dc33857) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x2023045e8b9)) (.fork (leaf 0x1ce1dc33863) (leaf 0x11d80a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x185703604)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1b617c2d84b) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x15623c45883) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1da374688cd)) (.fork (leaf 0xfe1bc2782f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x140e7a284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(prev h 44 5 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨(up h 40 [38, 56, 104] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 49 6 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(prev h 60 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x148e8a512)) (leaf 0x1d22c454889)) (.fork (leaf 0xc214427811) (leaf 0x1ee3cc738b7))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61d439853) (leaf 0xe45c124e)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023846e8a1)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13683c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x168eca592)) (leaf 0x1822c4578a9)) (.fork (leaf 0xee1642b817) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23646b8d5)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ce35c648c7)) (.fork (leaf 0xde1ac3184b) (leaf 0x120890))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13365f4bc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x159eac292)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x1aa15429845) (leaf 0x4f01e))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1b2354698c5)) (.fork (leaf 0xfe1dc39867) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x101163) (leaf 0xb956b236))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e23a4738e5)) (.fork (leaf 0x115195) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x154878)) (leaf 0x16a2cc52835)) (.fork (leaf 0xf21642a819) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x15224444809) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1b633c6588b)) (.fork (leaf 0x1de1bc35867) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15629451883) (leaf 0x13de74282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(prev h 43 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨(up h 40 [39, 48, 8] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(prev h 52 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(inc h 48 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(filled h 14 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x14fe9828c)) (leaf 0x1762bc5582b)) (.fork (leaf 0xe616c2a853) (leaf 0x2023fc6f8bf))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1be17c2781f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13625449883) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1736df2a0)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1be3746d89b)) (.fork (leaf 0x2022043f861) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b234464889)) (.fork (leaf 0xe21b43584d) (leaf 0xd159b244))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13866927e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x161ebc296)) (leaf 0x17e2bc5382f)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1ec3986b) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1a631c61883)) (.fork (leaf 0xe21a433829) (leaf 0x11e88c))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1da3ac6586b)) (.fork (leaf 0x13225c4a889) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x18c7112ae)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0x1b616c2581b) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x19a2b44688b) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1da3344684d)) (.fork (leaf 0x108a0f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x10f1a5) (leaf 0x142e7e4fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 45 5 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 55 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 50 6 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 62 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x145683504)) (leaf 0x1ce2dc548a7)) (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1ea3946a8b5))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1be33c6384f)) (.fork (leaf 0x1021c436851) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2bb)) (leaf 0x1722dc5a839)) (.fork (leaf 0xfa1742d84d) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x13e2444788b) (leaf 0x1358ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1646c1298)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1b235c4b857)) (.fork (leaf 0xfe1ec3986b) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ca31461845)) (.fork (leaf 0x102169) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1722844c889) (leaf 0x13d84a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x15369f28e)) (leaf 0x1da2b45582d)) (.fork (leaf 0xb615c29813) (leaf 0x2023e470881))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1d439855) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1141bd)) (.fork (leaf 0x10218428821) (leaf 0xb4561234))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1a62cc49883) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1776e72a2)) (leaf 0x1e62dc59893)) (.fork (leaf 0xc21642b849) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x2022043c841) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1d633c668cb)) (.fork (leaf 0xe21b42682d) (leaf 0x123896))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x114a27)) (.fork (leaf 0x14227c4c821) (leaf 0x13a66d4d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 42 5 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(start h 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 51 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 46 5 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(bitC h 29 1 3 (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 56 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x14be9028a)) (leaf 0x1762b4558a3)) (.fork (leaf 0x1a21842884d) (leaf 0x2023e47b8e9))) (.fork (.fork (leaf 0x102131) (leaf 0x1a233c66851)) (.fork (leaf 0x1e61ec39863) (leaf 0xe65c5388)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x14224447889) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x16c6d129c)) (leaf 0x1622bc48831)) (.fork (leaf 0x1ae1dc2b853) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1c23646a899)) (.fork (leaf 0x1021f43a86d) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ce33c63847)) (.fork (leaf 0x1d61bc3582b) (leaf 0x121812))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x17e27c4d81f) (leaf 0x134e624c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x15deb4294)) (leaf 0x1de2fc588af)) (.fork (leaf 0xb215422815) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ea3646a895)) (.fork (leaf 0xfe1dc2b837) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x118a2f)) (.fork (leaf 0xde19c31827) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1d239c64869)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x184f022aa)) (leaf 0x17a2d44a835)) (.fork (leaf 0x1b617c2d853) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1c23746d8cd)) (.fork (leaf 0x13623445883) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1da3346584d)) (.fork (leaf 0xde19c2782f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x142854)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 44 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨(up h 40 [38, 48, 104] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 53 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 49 5 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(inc h 60 6 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x148689510)) (leaf 0x1622a452889)) (.fork (leaf 0xc214427849) (leaf 0x1fe3dc798b7))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e61ec3a873) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023846f8d9)) (.fork (leaf 0x13e23c4580f) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1686c9590)) (leaf 0x1e22c4578ad)) (.fork (leaf 0xb215c23817) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf61cc2d83b) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d61ec3686b) (leaf 0xc8589310))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1b627c4d81b) (leaf 0x132e5e27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x157ea8290)) (leaf 0x1da2f45688d)) (.fork (leaf 0xea15429845) (leaf 0x87))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1e636c698c3)) (.fork (leaf 0xf21dc39837) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xe61ac31823) (leaf 0xb8569236))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x17def42a6)) (leaf 0x17a2d459835)) (.fork (leaf 0xc21642a819) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x18628c41803) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d633c658c3)) (.fork (leaf 0xde1ac3384f) (leaf 0x124898))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1101a1) (leaf 0x1418d2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 43 4 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨(up h 40 [39, 36, 48] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(prev h 52 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 47 7 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩,⟨(up h 42 [41, 34, 58] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 58 6 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1468dc)) (leaf 0x1762bc5588b)) (.fork (leaf 0x1a615c2a853) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x340580a012223846010) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1508f0)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1181d9)) (.fork (leaf 0x2022043f87d) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b232462889)) (.fork (leaf 0x1d61ac2582b) (leaf 0x122894))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x137e6827e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1616bb296)) (leaf 0x15e2ac4782f)) (.fork (leaf 0x1aa15422815) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021e42c839) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1a631461883)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1de3b4758cb)) (.fork (leaf 0x110197) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1578fe)) (leaf 0x1ee2dc59837)) (.fork (leaf 0x1b616c2981b) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x15a2444688b) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1da3746688d)) (.fork (leaf 0x10616f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x14267d4f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(bitC h 43 1 5 (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 50 5 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x146685508)) (leaf 0x1ce2dc578a7)) (.fork (leaf 0xc21442784d) (leaf 0x1f23dc738d7))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1de33c4784f)) (.fork (leaf 0xee1d439863) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1722d44c839)) (.fork (leaf 0xc21742a81d) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19e27c4888f) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x165ec4298)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x1ae1642b853) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ca35462845)) (.fork (leaf 0xda1ac3184b) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1b627c4d893) (leaf 0x13065927a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1488e0)) (leaf 0x1da2c45682d)) (.fork (leaf 0xe616c29843) (leaf 0x20238460881))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1b635c69893)) (.fork (leaf 0xf21d42a835) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1822fc5789f)) (.fork (leaf 0xd619c31823) (leaf 0xb6565234))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x17a6ed2a4)) (leaf 0x3643c85b0b416628849032)) (.fork (leaf 0x1b21642b849) (leaf 0x20230440841))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1b634c6589b)) (.fork (leaf 0x14622c41803) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1d636c668cb)) (.fork (leaf 0xe21bc3584f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1822844f821) (leaf 0x13b66f4dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 42 7 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(inc h 51 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 57 6 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x14ce92522)) (leaf 0x1762b45582b)) (.fork (leaf 0xb615c2a853) (leaf 0x10ea1b))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1e234467851)) (.fork (leaf 0x1e61cc31853) (leaf 0xe75c738c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1a224446889) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x16f6d729e)) (leaf 0x16e2d459893)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1f23646a859)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1a232463889)) (.fork (leaf 0x1d61ac3182b) (leaf 0xce595242))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1be27c4b81f) (leaf 0x136e6627e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x15eeb6294)) (leaf 0x17e2bc558a7)) (.fork (leaf 0x1aa1642a815) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ea3746a855)) (.fork (leaf 0x106a0b) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x2023045e8a1)) (.fork (leaf 0x1ce1dc37867) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1568fc)) (leaf 0x17e2e45b897)) (.fork (leaf 0x1b617c2d81b) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x15626c45883) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ba3446684d)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ca29451825) (leaf 0x14167b4f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(prev h 44 6 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 54 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 49 7 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14968b514)) (leaf 0x15e2b4558a3)) (.fork (leaf 0xc214426849) (leaf 0x1fe3dc738d7))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1a233c668c9)) (.fork (leaf 0x1e61ec3b873) (leaf 0x128820)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1762cc5583b)) (.fork (leaf 0xc217c2d857) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1da3a4728c5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x116e2626c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1696cb594)) (leaf 0x1622bc54831)) (.fork (leaf 0xbe15c29817) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1b235c6a859)) (.fork (leaf 0x102a03) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ce33c638c3)) (.fork (leaf 0xf61bc3584b) (leaf 0xca58d240))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x14227c4d897) (leaf 0x133e604be)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x15aeae292)) (leaf 0x17e2c4578ab)) (.fork (leaf 0x1aa15429815) (leaf 0x6704e))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1aa34c62895)) (.fork (leaf 0xfe1dc39837) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x105163) (leaf 0xba56d236))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1d239c728c9)) (.fork (leaf 0x13e2644b893) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1816fb2a8)) (leaf 0x17a2e45a835)) (.fork (leaf 0x1b61742d853) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x15226444809) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d633c6584b)) (.fork (leaf 0xfe1bc3582f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1e634c59873)) (.fork (leaf 0x16629c51883) (leaf 0x13e675282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 43 6 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨(up h 40 [38, 36, 48] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(prev h 52 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 48 6 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(bitC h 48 0 2 (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(inc h 59 6 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x150e9a28c)) (leaf 0x1d62bc5582b)) (.fork (leaf 0xe615429843) (leaf 0x2023fc70881))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1b6354698c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1021842f859) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x16625c49883) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x151872)) (leaf 0x1762dc598a3)) (.fork (leaf 0xb215c2a849) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ba36c698cb)) (.fork (leaf 0x2022043e871) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1d236464889)) (.fork (leaf 0xfa1b43584d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1de39c678af)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x140850)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1626bd296)) (leaf 0x1de2fc5782f)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x19222424809))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1be3646b897)) (.fork (leaf 0xfa1ec3983b) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ca324628c3)) (.fork (leaf 0xf21a433849) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1722644b889) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x2b3)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x19e32c6384f)) (.fork (leaf 0x1021c437869) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1161a5) (leaf 0x144681286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 45 7 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 50 7 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(start h 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2bac5728c6e86f7113c228826286ef2a7413d436b8746098a1b1c80b0fc50d864468d07110d0d4e09b813904d50d4633280a3051d0d3e3328634869b262c1a5cb5f165d0d2631a8347889611241314345888210fc1314343881a104c135433fa1fa4432166c2cd1ead0cf61668f5486770b347a94339859a3d4208cc1191cd90cde08c8e6a866b046473443338232399a198c1191cc90afe15f8e5e864f0afc72e4325857e396a191c2bf1cb10c8615f8e5685830b04720431f858238fa18ec2c11c790c6e1608e3a862b0b0471c431385ae377a188c2d71bb90c3e16b8dda85fb0b5c6ec42fb830636f2168c2d11b590be61688daa85a70b4c6cf42db85a63672163cd8f05b60b1c6c042f785b635f217acc530fed0bce62b877285e3314c3ab42ef98ae1c82176cc530e010bae628836085d334bc56e42e798b60294298812885cb223467c888a85c7111c13142e1900a222a16fcc5f0bae0de41ff42dd8f921f2c63742d984fe1d3c521874885ab3dac7b682cf934e0dec62f42cd9e9600047a6402998b604a4014812e8593020c03d42c58792016c1e842c3886212fc1b484b6858338d41428e36857f394c4088e54830b390c6568e44823339841448e62821738240858e0a8017002c70d8e091c16061400582cb05ae386c08c8dcf1bbe37c40058e1d1bf2380a0c2cde3194a379208cce0b1c12371464c8dc680170b7408c82d71bc20b2c6e982d51b860b446d9818505820b0c16282c9057e002c88591091a85002e0058d50857f0afc6af42c9859a35a2162c2c91aed0b0e1628d8685830b046cb4185859e369208cc2d70596060c16882d31bea37dc6f18de51bbe373c6e88dc51b8e36fc6d68d9f02320b1c1618d7f1b0235ec6b781851ad904666c78d891b16046416c42dd9bf2381a16dc2db1ad609f46b642db858635ba16cc7a318b50b5e6ea82871bad0b2e0c182d51b81060e16b82d905960b1c1618d911b26362c6bf8d811af635bc0c18d6c85b30b4c6d042d785a236ba16ac2d505a60b3c6d142d585a236c2169cd990006366a168cda704fe36a2167c2c105963652160c2c505823612162c2c9058a35d2164c2cd0592359a166c2cd059e44248838d40859f002c6a742cd857e3572165c2c1058e360a160c2c5058235ca162c2c9058a3592164c2c90596441c8828d3e8597002c6a642c9857e356a163c2c1058635c2160c2c50582358a162c2c5058e44148818d3c858f002c6a542c5857e3562161c2c11ac20b0c162910121fe34e2162c00b1a8d0b0e15f8d5485830b041619103220234ea161c00b1a910b066ab82bf98aa354a005cc511a8900260048cf300150af60048cf100150ae60048cef00150a360048ced00150a2e0048ce90015001e0048ccf001500160028c7f000d0a260028c7d000d0a1e0028c7b000d000e0028c79000d00060008c7700050a160008c75000509fe0008c73000509f60008c71000509ee62b8c5318d509ae62a8c5118d1099e6298c5718cd098e6288c5518c909860058c4d0011097e0058c49001109760058c470011095e0058c450011095661d800a84a730d400542519866002a127cc2b0015092e5e5800a84932c6c0054243962e002a120c9bf000d08fe4de8006847b26ec00342379372001a11ac9b3000d08ce4d88006845326bc0034227935a001a112c96f0015085e4b6800a842725a400542119036001a107c819000d07ee40b800683db204c00341cf8fbe000a0e6c7dd000506fe3ed8002837b1f6400141b98f12001a0dbc787000d06d63c2800683631e0c00341ad8f02001a0d5c77f000d06a63be8006834b1dec003419d8e8e000a0cbc73f0005065639e800283271ce400141918e62001a0c7c729000d0636393800683171bcc00141898de2000a0c3c6ed00050616373800283071b940014181800e1b8c002417d800e1b840024171800e1b7c0024161800e1b74002415f800e1b6c002415d800e1b64002415b80061b5c000415980061b54000414f80061b4c000414780061b44000414580061b3c000414380061b34000413580121b2c005412780121b24005412380121b04005412180121afc005411f80121af4005411d8d62002208dc6af0011045e3558008822b19dc00441138c0e0022088c6030011043e3008008821b17fc00440f38bfa0022075c543001103862a0800881bf14fc00440dd8726001206dc391000903661c7800481af0e3400240d587160012069c389000903461c38004819b0d2400040c9868a0002061c343000102ee19c800881730cdc00440b7866a002205ac197000902ce0ca80048163064c00240af83220012056c18f000902ae0c680048153062c002409783120012048c187000902160ae800080ff056c000407982b2000203bc0bb000901d605c800480e302dc002406f816a0012036c0b3000901ae058800480d302bc0024067815a0012032c0ab0009018e054800480c301c4002405f80de001202ec06d0009016e0358004809701a4002404980ce0012016c065000900ae031800480530184002402780be0012012c02b0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1526142816288ff11fc630448189023182242c48518c10a2e14585488907120c63046b784fe01ea07dc0fb18b104160828c5881fb03f462c40ff81fe3162081c10318b11ad613e802e83330a240cc460b851a182a039c00300e51ace14287e28683001c1a044018802317a358c2bd186d10262048c5e87ff0ffc62f46af97d2318a356c00918791aae5f08c628d4f24b462e469f97d6318a34ecbe318c504ae0958c5a825304a462d46378c6e318a34cc7bb18b51a5e13f87488d2b1efc62d46918f6a316a347c7b918b51a2e4948c5c863b249462e430f80121ad2169c31d061e38a47158e211c3e37e462c813f18b638247078dfd05a619be6f187971bc90c3e1878e090cde31646fc8dfd05a6378c0638de48d0b31744938d1112551a0e1d883b704c519fe6958adc8cfb316c1948051025119e675088991d4504be0978c5a85c32244170467786c207b444a827a8ceb2ecc339cb8b1a5917ce2f98d8c861f0c3c70945d58baa4342338c5d5219d19be1878e148b6f16dc6dc459f8b3e3722335c03d00c20f2a32dc0a506520a3a326d0ab176a42b231fcfbf082a3f0231dcef1120e3bca31cd011153e404a319c4350a6e1ecc09546318792035c1e54625914e088413d800504d5188e79884351e5d187677e8eff1de23bcc7728ccd1db9184e7df8a271f81182662c80fd193a03ea303c955124918163ca89248bc7178c5e08c5e8c070f4464183cc8c030df456e45ff95362a5c63743818702318a2fecc59020a320c08045f7853a0a5a25ec5e1034216e221ac95918b910163b787b4862310d463142fb901e220a16bcbb307110b2e0b784da858305bc18181d4857f1c6c38e8185880a317a0c1c8411086099a08cc83d106a099a085ca43147e099a084c4c1097a31b2074cae915da0e3c27a400b830a17dc08c82bf05a23944160831105f6002c0c182cb05ae38c470f8e331bc637e40848de31c3e36d40748c58821336f46e8810b1bca378c7108e1f1b8a371c084879f18b5042e6ef8dcd1bba37cc701810b1c2d0bee17d8ded1bf23802188cdf90622380c70c800b1c6517de2d98e7a830b3a3474585f7030a39f22fbc2d11c9a0c9c19b831f8b6639e2168c31f0bee0c3c70c82d1062238122fbce2f061e384c7048e0b1c5a38846548e1e861f0b446fc8e0085a70b1c6f442d1858e0bec6f742c7861e17dc2fe82d105a617cc16345fd8b6e36ea2fbc59f1b9517ce2f98c5b1b161c746c445f39b1201646c545ef9e7a001c79f45ed9ef200147bd45e99f0e27922edc5db18b6410c29b90408bb7410422690428bb342842e590a28bab43342af90ca8b9b43b415e90ee862743d400490f686230bec6f983130b3e0b2c6e742fb862217342db82fa8b9b167c6e645b79b6a31640478db68b6739bc62e88451ce116ae1508273010e31622d4c26713a9167e6e280a71b8d166e1b983b106a916666318a410ab116464c58a7a8b1f0e24133458796623484599458594e23182216c22318d907b644181ed110d108e216842304d5160e334857d0b0313b42bfc09d04d515f60bc84f08af7318c5f08d3517d10b8e22182e28af318ec631457598b61e542b8c9550f6915b662f834304d601341cb456b895e035425a456598be14c42b1c05307fd15864178c5c8abf2fe43268c628abb0a7414f82a304d6107c28d8c6c8ab708ac11682628ab32fd45f545478b7616fc636454598da0c6414e82948a87324c13a4541834205b410181da8a7f0a7c0b682768a7700fc083453382fe0a3a28dc5bb08420f42289c22d00f5143e4eb89dd04cd0926124822504a631ba286c5570aaa098a285c5bd0b8231b2283cc5f080a1024644844d18b513ee630898d15d229045fa84f289f3318453b8d2114f106a662d87b903521ed227ac343079513ce5398c6089e30a7c14b44ed851e0a5405484eb854209aa274c08d01f9138e8418b63210913861bb84b109bf2aac558827a89bb2aac5548ab104f6228463744db84e2323c13a405980b21c7c62f43eb8cca0faa26cc09704d50e6652c839889af272c13344c5a1a619b486a44ad911633d444444038806317a24dcea71d79124677882a51de504c60988c5a891f29ec630447b859e2d4223ccb511a4a2d52239c5e7080911be413846d8fd61f8a0d2c1a503621eea235d0b5051a42da233c80504f50ebe0d683ae88cb4044262901288c7420c8428b6716d209ea099c13318b511862198638825b316c64a812c88bf3f8c7fc445da09a0a2c8274455a1ae115222dc54b0c69115e62f85e108050f9e1f390e088ab0f9c86f445196ba2d6c637444d962214cc62f44399826302c63744358c7e331431a4427884e1eea215ca5707b9109e67a87bc880f304c4ad8c3c87f720b45c543f98fe209ea1facc5f0bc210121f9c64b07e308bc31d43ef91661f8a1f6c8211292224c44543eb845e19021f3d0db057243721eec8cb1192099a1e1ca5507850f164168b8a8787294c13343bf9106342c44243b99442288c63743af848209ea1d6cc5f142634a21d4c95512510e6652b8266872f317c1ca8cd508050e562038c5e87270ae433c43918c72318a1c7c39f0732098a1b5c3ab06d50e365fd8be2871705dc14c43899016220a1c3c4c3097e09aa1c2c81f06c50e0e0048bbb182630f21c0c6630c690dfe57b8aff18dd0dde54c837686fb) (ReplayFast.packedGroup 6 0x3b44772420f965a083c59a47b98d2a33f4347476b8ed61a5a3dbc70d110e064434747b58196033c131435f931e0d7c63047b18b8600fc1e447af852632bc14a47ad926e2084498415798c61994188415582ae055463647ab90760c723d4cc630cca0fca3d3cbf518c6157c11785788d8b0c7468686c48f4b06e427c407f888e156c131807f04dd1e8e14f817705311e8641b883304cd1e7e0d382628f27029c05286908f1731bc2288b9f16611e2629580c509fd1e1e415882704cd1e1601984e88eb710d405386908a273164065875a888f111c06585128f0705a40cd85488f030a8404e82928eff31843a78c070e811df6408880d05251dee413846c8e8331844c687408ef3098c2ad81628eef2d7c5b0827a8ee7081c01e86c885330a5c64d82988ee3192c2af869c8edb0e94067874889d3316418184e88ecf0c5c1958c6c8d8f252c49a86c68ecb00cc067819f0d690fce1f98c628ebb091c12282628eb73164181808101f91d661018207070d068e0d1831c8eaf05ec2a445538aa61544131475583a632cc0ea47538406081c1354513814602042894751860605a40ea474b98c62fd434e4749806a06ec35a47478f1a1a5a28bcaed0a2e31823a2caed15d231642e1803f07951d0e80e901f08ca40147f38ff08e83318457484f28e7f317441089370d4d1cf662e88370f360c7239dcc59020a324407f4739a0ca41e219cd05b20720ce239bd015204d1cd67f690068e673fb480047319f8a3f6a192cf991f5d0bf617e83248e5f3bdc785472d9dee3c42395c5e91dc11ca67668ee08e4f3b3477345b38b663af218ac3151d311c0e7408e988c470c5474945f39d023a4a2f7c5ef0c463c322f7c5ed0be63be22f6c5e90bde3b8a2f4c5e90bda3b3a2f4c5b30bd23afa36eccc50c9219142a245b3866216cc7544331862a0cc474a42c984fe004c1a282c8862b0c8418a8e82805f003c006827d00a60e3c0174625913e086431246d998ba20dc4aa879112490fbe419828510161fb41f7446f850a232423746a396261c0a2fdcb130eb517e65e387fc8beb30c43bb45d9986228d229ecc2f12850cbe61787d481cf0cbc07340e58a7a03922e6c5fb0bf10bde35185f4858f0b1c70782f70bb2389a190c2c70642173470845d58db21752235c46b0db91c9636c86dc8e434204848471fa0fe424238bd081211d1c2e83f908e8e1341848384707a0c241ba382d03106791c0680790228dff403481146fda01e408237dd00d20411be67f18ffa8def3f947fd46f59f763f42379cfbd1fa11bc67de8fd28ddf0b547d242cd9e2e0b32376cf1905991bae7778f008dd33bb478046e79dde3c0a372cec51db11b8e7638eda8017002c75a46e180163aca163c6e1058e37aa370cde71bfd0c4e8728312866f438c1894327a1ca43a218fd0e321d10b461688e9c85f30b4474d400b85a2002c74f42d385f23a12168c6e1063e0cdc19382d305a2393a370c2f91d111b7e17c8e868627439c18943e7a1b20f9a2ead0c90ba91b7686385d48ce3431433846dba18619c2235d09f08d51b6684e846a8b6f426c2db45dba13216da2cfd0950b3d0cf681f833c867740f419d445da07611742ed904688bb117482942d59ece0b5219acf6506690cce7b18332864b3d7c19242cd9e560b32191cf2706450c6e792831a85fb3c8417e46239dea17ce76f85ef9d9617b675d85e99d4a16ce7488331862a39fa190ce2505ed0c562ec85b306620c847238e23062916ce2d98e728bb338342e6cde71bf50b6e6bd82da867f35e416d4313867e0c4c2e690f286270c4c87d433f867e17642e690f08bb30c4c87c446b88d642cc2ec90a888d711ac85e45b78b6e42c42ec90a68b6f11ac85d459f8b3e42bc2ec90a48b3f11ac85c433d867a176c825433d88ba415a19dc33b0bb6412219dc45d20a90ce619c85db20890ce622e905085ab0ce419d82d51eed0cee2f68f84867317a47c94335866a0ce416a8f74867317b47c143358bd23e42199c333066a0b547b943358bda3e02199c5e91f1d0c96192833305aa3dc2199c5ed1efd0c962f48f8c859b0b3419286231e750c962f78f4886470cf419186231e710c8e2f78f4686370cec18d86231e6d0c6e2f78f4485fb0ce417e86231e690bf62f78f4285f30be419a82d31c960c9217cc5b31ced0bde17b833306460c6c72442f78b6639d216dc2fd0b3e16dc17c82db05ee17ca29bd037206a14dc81a8517206d14de5768c60889b113429b8c5a8abb0a842ae41c98006229c16e870d0e6d071e0e381c9016213d226ecaaf09b90d26631866106911b5e63186650691058e14281b302f6058a36ac27f0e9a1d22369c27f0ea21d2215ec2bd186d01ee13f808100f51b4662e89550c09166e000859a813f09fc05f809f00f515663028c5c8a870a7c0b685430a7d11b6142846c8a2709fc28944f18ab2318a203c17709e1002600484068d9f002461e4363850a0d8a1c2c28507091b363cc88b505b11b2e25c8c9709651b260eb8cab03b104b60968130834b069462d46c79252317205ec287017918f631e8c628c6b18d4631447d88fa3182146c28d17990ae615c8c2c8d530af4354410182023162362c92b18b91b0e4938c5c8d8329e463046bf94ea31821c1cb0307050d5600083548d7b029c62b877085e7029c17946bb94ee318235cca1318bd))) (q (ReplayFast.packedGroup 6 0x4260d3803f0b861d4206ac0a518b5023e46889e50f3a012c6308c5d0212023c28b8ae915d62b9462c824b00f227840258c5d0cf61a1c30b862d116e0f7426d811501520a744ed8c5f0686317c43a803b04d6036406a851b110a31b42c588c690eb3184326898f10e9092e362895712921142047c62d0c4e1a4c62e879d021201e4042884b102227840258c611482185c30f862b15ba0ba42268c5f117a232c45b8bdd17ae0f743c389d1030e05cc0bd834310ee23143458361110624fc49e8891177a09bc62c824b011e1aea45ecc5d0f3a012c6308a410c5a042403c861701761a1449f826f02e631640478c6111ba2f4445e48dd91421aea46bc08f18b1234e2e1889291a3069c62c803f0b861d42466c00304d521b64368c5c918f037c20448c597ae317448889551292316c026826b01aa217c5ad8b5d10ea2c7c358837e90ef100c1ca85e3059e2d3a2d0c04d04d504263ce804b18c22904313861f0c5a05a42a48561021216843ce86270c5a05a42a480bb0b2a012c630867b0d0e185c28b8ae918b2136c442811511620a74135803b079603ac2148c6c8b432314349804b18c229043ce8c5d05d2317c56e844d0c4e18b42a481b3017615842d0859513c22f5c1ee88b113a2061c1a188bb080603541358027009a0f3462d898f12aa21dc583848f06c224f4448824a918b2fd45f648bd97ea2fb245dcadd05d2141a45cc8b717f62fb2458c6170c5a229462c410998ba2f743628607021122be5978d03166921d66308bf51482170c43a48ad9186306c5f6487598c222842478c590a2e221443a48a195621ddc44ec003099e09aa449c03f03a921d643a84f5873a13d23cec617009631845208c5d0f360a143cc82670c5618b430f86270f3a1e5462c88a113aa317c62d88a5014a227454f8892914b059c14f84da9143316c1428c5d116e2fec1e180a51142069c2a48165113a275462f48a198b602940b9889d13aa317a44ecc5b10be14c406a826b06a6226e026813091272b0c630898517ea123a442c0d901ba180a437cbf717d916a64ed85a88097170c437867b0d0e185c313862d0095220614b8c95052518ce026863290fb05a4181826e90f714543d841d993c621f2025c1a710f6012c0b48548821321c462d40bb98ba22dc49b86848097317405d804b126e220205dc08500f209c413780a901760c1c1c381091102087c01e81d88097317445b804b12761a12440cc5d105a1b0c43fc9e310fb27841ee487b98ba1e6c142879904ce2782025c08500f2012c0ed8097070d21e6185826e90e310d44a88870822703ac0898c6c90ef317441083a890eb00ec135487398ba22dc49b868490d321a462e4871814a0a3a437c08d18b121b64a8873c90d730645f6486992a21cfa432c16f03b11e5e49b893b03ad00a643280290ad609aa063c0c70f2e316a1e1cc1907862fb23b5c78f0ed5219e60d86aa90cb316c09b809b025d218e07e806b01fd21867508ea304320884135485f8a62029425740ab83aa02ac0eb40ad84de02b413947ef86ba0f423d6c71b0d1d04ee09d813d18d91c164aa87ac86430b1c190813f1c111bbe21a8951052d19361e38cdb079d188e325847c87531e541d445b3851209ea16dc2db1d1e31643f78df90c46126c40985b28bab19342ea45378a6e1c1219cd0590a6e0ce22cfc64d0b3d117629b845c8dbf0b6c36f42fd8f820bf2199c7c106650cd63e08334862b1f0437742f985b60be2169c2db05a5010e02182db06290b4616d82d08e570b6c021872a8bdb0b6c02185ec90b7010c16d86228bdf0b6c02185ee90af0b6c02185b286630b6c021833086430b6c0218320858f0b6c02182c68bd30b6c02185e91dcd1b9600586e48dc7002c37147258c9a1c92235c64d08d516de32685b68bb719342ed4709a0b21c22383d0590e0d0cee29b833a867b14dc819833c90a3416482e484fa0b2417a425c17f0a91012e0ea804b03b5181e3038c5c9093124477e484597222e546374843903e0a2c636483d8d7e347435d483198b2142401a80fc905f13242688c6c9057104c01d83ce874f2ecc5c543a187420e9c13143f198c619941f847f598c23fa423287f49053138c8454827903e0f2a411c30301f9207e207841118d920761a1836f0811206e046808f09e5040e62c80ff191e040a40cc087054209da274cc59007e145427444dd87ce1b6c22a88148497092c26e4817889a2c141ff46e184c605a413b433f811a3162005c2db0dc2002c3f28e8e80170be400542db9c8605bc7224043867e010c16d4815a1d60c4a409c6791cf92016401889f1115147e28f84fe88e7317c1bc847286e30dc425f86ca827f388409f8e1e812b02545aa480180a61ff601986b48ff31a640c68690808f00c402386b4846b0dd41aa4095846a2d3a03ec09500f91fde448827a8feb3fc48029018858f37e416347ef867e010416d47e99f9204067ce8fb28093040402480fc8fcb3a841058ea28fc7404426a9012842320145aa821111151f8683390768fa30bec40787d08fbf3b2476847dd859e12e23edd01109be404a0dac48f036a13ca3ecc14906811f5e04c80bc8fab203c5d982fb0fa3063c44547cf8e36316a3e5ce211c3e1f260a6815304d51f1635982668f87402480e407d80fa1ada3e0cf5906be3d6a3dfc0550ec91ef65d982fa8f77) (q (ReplayFast.packedGroup 6 0x248e19a8fa292270cd47d0433ba05e0cea43bc39710ed1fce0af87f29003005448947d780421f5a3b5ca370e9e1daa3a4c0c110011b1e3638c5c8757318c5fa8be285930eac3a4400d801a0b2211ac3b10469215e0288856907b20f463046c58d8a3172178c8d705e10bae1af82ea8e071b7c3814921886212ea48fc9e313c2099a48ecc190d3d246e0878c6c923322dc34e454d98c6143431b42358a9a08d248bd02d067524562e486a89227154c11a47f38eee1fcc59749118fda1aca487c09504f5243629684fe818f031c62c45378a6e1c1a474c053068d18a647486290c2a32ac037806b11e6021c62c490b98ba25444f1883911f1242662e89e1107223c430348578182067c3fe43318662215c24d87e51d1d04ce2e1881f0b6104be62d812f191204ca483c06300ce09ca482cc59010e17f2481c9d513b623c2428d01908bb2144814845c9203317401080190d161b0c21a8d19013213b247fc4510b0d23ee4a988f991e20c72254c4a91ff901be037807704e52256125884280d701ac03882728fef22543fb48f380420064275809d017923c646088bf04cd23be010801f003213ac3eb4873814e21ca414c021003e1f2c62c4721a0c6419c83e87210e4a0f9c40a84550db620a42ed46b198061ac2475cc5d060e1a2c68c86c28e6f3efc66f8fc086731cdc19c48e98c2a18a4474806d04de0c0c62c48e989b63162473ca4508663182471cc5d0d161b0c21a8d190529135e4e884d691bf318c31b8ce50c79237662d8b050d21076e0ee8c8503b520d641a8bb31715234613389e0918f40443f180dd81ba09aa462c26f00da09d2458cee51df50c8662c8df9064122965fb8b348faf0d4c3eb44eb853e13aa448cc59007e0c0c07d4873854202f2432c64b0c811e1662c850518b2033c3c248039122200c44547dd97562edc2ff479d806a0f223bfcc5f073a0b7a36cc77716a91b3e62f818519a6100a213c42718b51ade60c84f08c670d6c1e9462782d2077a185c30b07530ea462e45b1879a33441e5459589a60e4a2b0c05b00be03ea1bfc21b043e31b219fc0a10d6d0a0605f80c104c5092e2888c6c809705a4025416b8c6219ac1354113a05a41ec19d80df909e41aa025c28518ba012c3cd879904ce2782025cc5901be012c349862b0c2e189c30f862d02d62f745ef824b0b6a044a125c3030ab905ae62e86850ac221e4183808d11ae3184520855d0d8a24d449e895716b62d74228860106fa090c27c411398ba208445b84db0496232c08982850a920a045ad8b5d0b2a1a2c4a48957067e05ac5d085a90d6218cc575837e867f2b74300833e8b2b22dc4888879126a24f40468c6102d618045de86ce82d711340b54561926e24ec2aec1a711a511ee4e589d107b90f0e04684fa86ff318428d835d04d5044e5fa8112867f145c630808d09010b16668848082d70dfc25a412b8f361e64133411582523274095410982de2caa06fcc5d01be1e6c3cc828504ce278206fc0df18b103ae25a8cd30965037e08a80eb01be0d7c0b540df81d6045402581090c2e18ac06f898f115d05ae0b58b2e8213069c18188d281d70cfc08a82850d2603ac1cc804b18ba19ec34386170c4e187c316862b02d2234405d84db0aba11ec16285491096204414084b518320f0c5a8810907b90b1604285950b620b1428b8c8305d20f341a18c5e8abb317414283990a36234405d867f15d2272c17483dd17da1b14452855d0ac21b0c4c686d88abb317c60c86330ab91b6640d88788abb12e41b6826a8a3731842428c9108fd0cfe142869301d60e64226867f15ba279428b833f0f610b162a4859507a20b142ae447b98ba185c313862d049605cc452893702ce1b0c2b08548867f189c316833f02e605940d38548867f1a4c14280eb073219fc1af8add0a2e279408a88af034e00fc2e1863104d619ac4328b2e849722dc45241158096185c3158bf5022504264d187dc81d7189c31680eb17a205a40d381088227318428a808d090103ae025861f0c5a18ac31380eb18ba076206fcc5918c20cfc06f40eb834e05a42a4881101d629345ed817f16a20b3c36586d918b504262a4881110962ecc5aa40eb98ba2fb460c88370c0e316c05289db096a14c462f40df8a2a121c240898f115d023e5ab8d0716a1012e62e86870c2e189c316804b13c2023c07588b717ba2f5c1ee8c5913b6229463089d118be0e741a1810909b6045414e81130b2a162c2a385491096037c408847b0811044e6308c5f073a22941a18a41110a09ac01d83cd09ea263c28b881b10f904260b78b2f131e170c30140eb98b205a44f0879d00960a1430b862d01d627441338c6114821a143bf887911ae13ea075c1690f3a1a4c0258c611482185c3168109049603ac28b8add05d211340898c5f18ba1b1434280bb12aa21e462d80f101ea22f2089c26b017622c2075c04b011e3184075898f18c221d408440eb84961e7431686270c2e05a4084867b0d0e03ac2ca854910e605cc26d826b022a00ec089864c81d703ac2d882c50176229413540eb8a9205cc135803b0176193426d829d01d610a428d463398be31742a480bb12aa136c62d8281027218ca45ec04d025921d65fa88ae8a3704546364113853a044a125c79d0c5a185c0b481090d0e146c43984db022a0a74125451b910a2792125c4c70a8d) (ReplayFast.packedGroup 6 0x3b6a1f3c4c507cd11562628454941710dc7ef4a058dca3b0a4fec6e51d8127ee21b8fe093f325d463680b7043a0a5c4fbc811111527d640f840d016e08542c049f3901a2d3a4f7c0450d69270628487b089bb131423584dc8eb705b40ed80b104e915f60bc829f0afa1d6c14949bf839a2cb24ddc4c520c61cd480f891701be24b439049a798c60c4411c834693371c34453899e923305bc59748db86be180a013c027081523661c38c609127172c5cc889291ab2fd40468c60919f318c520874a8e5b1cb418d48499022220a40acc6317ee24623faccd9078d037662d8b050f5901d603a805f01b91e7e297830e8e6f26344dd416582ca152237bcfa90e6e3eaa371c6e51d861b8a30eceeb0c391b9675b82311d710d2e76e8ee91091090601e83ca832b2dec8498ec90dca124437482cd062a1bd422f86fb0dbe0b447618ed51dd23bf4789832312263edc7e68fe11fea402480e8917067a1c2c39283e7102a115436d85db211641ec19a845d1732406449890051d823fc44ee89bf1fbd025601e84130b61023e01e84f480bb090411889c100ba318c0478095032a0fcc4de422995a22b14247419d81be41ea0b0c9d513b6099a04ac161039e2ecc04a4161811e270402e8c63048208c40ce8bb3012a203c4e0805d046205820cec3f3137905860c0834b13d605bc46c82f5119e17e446a408f8482270404789bd032a269a047c9c1011e2de42fd408f80ba09044d389d913c627844f289cf1766025440789c104523f0486a817d02c22e2c04785cb18c610cc332819d1fae3eac62f81951f2a3b74849901304623adc0be816108c641cc167899b10be3ff433786df05a23b0c37189eb12623b0476b86e71dd2212437683150dea418c1a5816f0f3e3c5419189131f6e3f347f086f70df61fd453e8c590a2e00fc1e48475129a22cc62e47f59fd206747eb90c11e2a0c8c4898fb71f9a3f847fa9009203a0ccc385872507ce205422a86db0bb6422c83d80df06761fd47ef8fc91f663e7418d8f0f1e09023e3bb808e8f3b14543ce479f91b6277233ac8390ce917ee5af8b3485e306bc3cf405d93de017412089c102fa06041a589eb02de073417a87ff0bf60bc434f864b129a3162178c9bd032a0bc24f8c72f05f927be45b8c5c80bb017445b8c5c93db0e7440f8c6d0b9e10224d3cbb3123e073c04a405d98b2290463089270462270428a808d069627ac5af816f166a0c0c4eb8543007e172c4d381d300ba03ea4f5cb5f115d27a6293823f896e326c25c4229845208fc0474487870e10cc24349df86e60ffa4eecec909223b4445842418466090404749d7860620624e9c75302da077a4e8cc5f0bc20e741ff49cd864227266f180c71bc9270e7698ee5130527061138237011d26fe7878fc90636040245ac9131f6d0fce33284330c960e4467583f2916722cc45a8266856b0d0c15a881e937b31842c28d330d7d26ee6308ae9091d26e609d81550d1d26de46b808d0d7d1ace42086b2936b05bc59649b3835e069c1bd45b3899e2aac2d9402b807200ac0e949b186f219a442f49af98ba22dc34244239f7e108c7e049ad86363bec78744e5818e145c27282e8935712bc67084b0820b01c4135410398b2040c082851710351f061c38371096a026c135431b8f820c6a17ec7c105f90c8e3e083228ddb1f0437642cd8f820b324d4cc6117f613ca4d3cc6104d60e1c1ae84829343157c34f45b38b6609aa4cfc83912aa221a218c431133b0da41aa49978a2a3182323c6470d5126561a383909327317441986d080d312e403484ae871b318c520838c9323318c52686aa931f08ec22580a100f51f7e31c8ffc8c773bf430e863b0fbd262638d895503d9261e7df8a311f81260e2488efa93031924354495d94ce29945964869915621a2388c71114621ae247ec95d101e23f2446cbf510d5178e446888b00b2178c1ff497f901e222a4bec935127a31ba4bdc51715d21ec2382c8b70e0903e6043810681ef03dc07c83c892873174461894291df021c4774979826e021c07d43f598be0d0c1fa497783e60a3a4bac2a3053a31b24b9c099025d25c6408829292df0a7c0bc888092db317c2048c89030925ae49989490d4d241662c8137120925a628e824a92cf20243594965901a1aca4b1cbb30b1a2e2a4b0cc63124e1aaa4afc299053e16024acc0a50a5612ba3e0cf1d060e3c6a168c7c105a2253c74b42d185a23aba4a7cea11d4632fc74744379fae3f5421b8a4518c11f362af8bf509011f1e3e387cd04f5212e2af86110d5d153e115854f10952536046830304de252e660826c928b00ac01381dc928731744a8883b063924fe0d787489277316428a803f0c110036140800c8f1b1e343c88266920f317c02b852d07fd0826104820518d901be13584eb011601ae035806f120e02f2498ce7d0e063aac75687e51d1e17ca35dcc6115da1aea497cc210d5924b622e892ba032406c31c8ffd0e651c765d983be80b31c7402c8c5a9253203c5d98b4e924f10dc5208c60924b257417d484f8eee2cd2375cc610906324c24246e78dd61b9c7788ef31dd2333476e48278022005c17183730e13149c257466f98b6382433782c68e0f151c413433d867a1c22199c33d0e0d0c6e18d833285f30be475747c185a23ac2384c84f0e110cd6427906c85ab0cd43e082d51f4d)))) (q (q (ReplayFast.packedGroup 6 0xfc2e583cd07be0c0c0778c5f007e172c1e683df07ca0f641818025023a009441f81c5045e00d208ec1d302da0d0c0438665013a28f42fe40ef83c6317c01f85cb079a0f7c20683d90792145428b8309145620fc1818bb3038a08bc33284eb01de0c0c4a8880f0faa2014445821906860a1c043809d04f609e42708227032903be0f4811d006a27d4077864504f1078e0e98169068e19940e541958abe123a01acc5f007e172c1e6840d14562ecc18189e113c600d427583c90a2a3f9c1ef83e5143a4094184819519ca078c32289f5023a07a20cacf0518be172c1e683df07b2278c4f0863f1f2a3eac8398ffd1766199442f806918b619bc1a187950c0e266c14480b312121cc41ee87db210606520f4c95f012e16020f1c27909b603d445986d1025900d64a8880f11e2222c3688219006a316a076c9e518b241cc62e81e918be17ac5d980ed03c6172c41c8b8a81db317462c8c5f01c241cc0f485d3191617ac01f87650ffa031c5308a3905ee172c3648309079203bc102875301da20bc47942f798ba2ecc41c8b8a83d3279441c803f18be0c0c7fe8bb31716172c05586c914560f34463834307b20a1c0f4803f0b96287481289e11072317c31f8f951f562ecc13e874918b619bc3ca879d13363f9c78287310da2242423183dd032907a63a883df068e199403441959dba43040ca40e198b200fc5d9811701c220fc5c589e50b9628741e483cd0a3a043c34d86a50b9a07dc2f840e193ca316462f811718ba0bdc07081e30b9631745d988391715078e01f87510d920f241e683470a3a14441ec840d07be1d4c50f820881c308bc62f839f18b2317417b8c8b0eca1ff40638a611472215c62d827d022e00fc1d385cb0d920f240f481e3040a1d4c28e80e105760a644f08b7911f50e9e62e8bb310722e2a01bc39f006d0bde08b803f176620e41d385cb13ca1b2450e83c9022214742f882f70d421a6a125c81f0495298622683df15ba145c1e8424b84960f4252fc51107a1297605084ae852333041484a5b82f6196a138c271195609ca52ac49b1da5294e3d7856b09d5294624d87288ce310bc1c3857e8b3f404480987e30b6511562cf867108a921164228b8a8b672ac42d9458f8232163a424c8490525293e7d9900514973f245058ff092372fd448d4a478fa2243a51ec39500ea12c251ccc5f06da10341ca4a359d423a8c4308287113d15fe25c84b506da15fa518cf0f063528b624d8ed31dc91b961b984ae8397072c0b686e5079928ae01e84130799137606f907b2116176c26e4a298b962e2a33ec0a50cf9289e32a86450af12896034834293030c144c04a23863628863f48a0a87a30f4464283ce943f195403445ef8bde0bf2487c211121d286e58f848e93f302944ba8319052123fe4c68bf5036922e68418b632109169621a895110e23304052829081ef03dc2f08c5f13b10b2618081d680a3014406082c881ef273c07b44c5898a098a01ac905068500be01a802e81ef03dc62f89d881ef22e462c803f0b4a23fc2c6860318ba20e42d383df081a0f9407b89e313c222cc303831d18b610d408ac0a5022903de0638795025a03dc62d497f886a0c7245cc97f0b46163462c8a1b061208bc62e88ff126e19942d28603021e20e42ee83df07ca103c4ba88b918ba23fc49b8839075122e662d80a5022a238c21a879b117125fe62f89d891ff288c62c8303143608bc332858d0b4a180c62e8413081a0f9447f843512a225541738a210b0123fe2d1858d18b2286c18485a50f621444301810f0bba25d462e8303007e08bc33288390b4e2ecc4bf85dd18ba169462c87b10a2216342ce8a1b045e1994301810f1072168c4f089e313f2169462c89c112f631743ca8add160e2bec5cc883911fe0ea24fccc5b014a287c485831d0dba0f7446f497f8d920b040558343050e021c139855f0c8a0d344fc889f12fd288e62f89d891ff24f442a893511fd03de1a980f701552886077853e943f316418180c70f2a241418183df07ca0d0c09680f50a7d22e639f89e111650c26184851d13011cc64aa86071a2a1a2a31ecc1911710c9632b86450c7908de1928730844f08dc1138b52943b14241e44a1b8756318c62e88cb1192247a078c11518b503be07880ef079128664ab86ac89931e8c2c041418136050426480bc8cef1114284878885c30b8413d870d0ced0d3e222834e942f08c436141fb84f61ddc0fd858693933a3c4e44a1592ea2202509c56b09d91fa67d58c5f1f2a18fc3f449c990b62722508c44502ad28364ba827693e71f8c13589efa022133c809488d947622324e4c49b10260cc24cccb0d0d59227680890130fc622743ed416582e6059248dc98d09e5229e4c585fa89e319b433284f0913f227c453827a8a9f05a42a748078eee2d5c23c8999100e09ea2a4c1690a9106462228310831b06340c888868dcb0d0c1ec8068806300c44f746db93e6099a35aca2b04f500de01b86b507ca0f32262c3470b3510de36d845481c30f241e680e11235065621b86e5098a0652190c9c906410cc637289c906611c86262872085b7272437282da8e6310dc39846f9886e1be222fc43708bd010e4e480428e572724372872a8bdb272437285ec90b7272442d45ef93921b942f742c793920b1a24dc6e5093517a637289c90bd1002e372800b1d8a) (q (ReplayFast.packedGroup 6 0x1b4c44044f993c6278445989e50cc6316401f8303045e2414369896f068622041e883cd10222bb42e589110b9a04ac3a782d915ba29fc27c439796021e5456e438f98ba20e41cb84fd0be20e5c063818913ca316401f803513b2317c371811713ca174430286d3045e198c06080bf110205fc1c746e398b62c0456e85170dc60f22369c0ed14be25d21cbc9e518b20e5c3718624872f17c40c489e518b200fc62e80350da631645d989d918be18142e889e1045e198c4f28303007e045c4b7890506860f441e685110b9625d42e6888104fe1e640bf8a61072e014c1c746d398b62c043ca8add0a2e1c041e445f18be2031c3eb45f18be22ecc0c489e518b20c0c01f8c5d006a27644f189e118be23c42f389510da6316c48287d7025620244b386e3111605bc1e681d304320d0a369c8f116021e543b78add0a2e0f2407e85cb0da604621f3c319056b08541a040ed92ea109407642b3856a0acc40f431b8042026427642dd85ba3a82009cff106350036009801500190b5637682d4862b1bb418a42cd859a0c52193c3e7064d0c7e1f3831e8df327ec37c490b93f63fda484c9fb1fe90be617c8a0485a30b4450243239e2a0c8a47fcead13f903a6630828701d206d247dc9ed18bd178e4ed8c5e85cb0b942f1453b860e14ea463c8fb18b922f648d8c608b07160c62e4869944e318a17bc2f718c51cc63988c5c901b23fc6304325864a318a1f9c3f318c51c463888c5e8fe7276c62f47058f2a1c123f4c1710fe51f5e4f0890a8f7b007c3eb477b860e2502017c0c1005d1cae05f898e88630d6421846e38b96258a36ac86918b9187645f880d0ef50bbe02c82ee85eb05bc17a42fd8e560bf22f4c45d0e6a40622d9c9510f7904a6094897e8af720e447d44dd98b604e445e43e58e1a1a3a1efc64b12990e9e040809e86cf388470f85b30f95062662e867503110c861b38354833f0c1c361419b833e066c131431ba03a40141d341f1811602f20c4cc59007e06240f881f718ba20e45d986c90b962e2a156cc1f1431062662e80350312318c60c857b10fd062662c8c5d006a1b5406388390e0200fc7478f950c7239f416982d1140a1b8c84988c70a1214544f289d9031240947f383cd18be3eac3ca89e1081a0f7c1f2863f18b6382c6fc8321027e272449889fd1dae3b4c373861d0dda0c5437a845f1e0a3c4c19189131f6e3f344fd8ff50dfa0ab4096813710c217a477d8f0f06361fa45058ff12016407448b833d09b91b564848c5918ba20e4380803f03d2142401a8aed15ba27941e6840d145627845d9890b1602316c11784eb0cca02944b886d49213317c4ec44dd911a430426e48fb92a222ac18e472d9df61cb2076c0ed09d522361ee888c91e72e5c4c68b2c918f1c044f283c8900b150c325806e9003199426447ef82761cea397c49b0e4d13e6576851509f11cae39584910e5d137683984e30e16418c26e47d98e26220a3b0ca8115b91d0e62f89d88e432c7450d47018b96258a36aca8f15162d3a35aca83150a2d3a352c93113f91a863cc891e87a714241e9469b86f22892337c70d0d29181601f851d0b9207a22fbcb971715138627082fc8b6700143e342b183ba05bc5964115822a316a156cef11de60ac415683428b07254c30242c98e9e247a102c20505911386528872e846f3e5462f8fab0c7e08da268cfbf1f82261c35a44cba022404c246c4cb09a631b20c8cc630cc2064201ac035139d0f1e18b85f684f33c4c19141cba1062d8c8424035806a317463189e113c60f743a5403789aa16ca01ac035006e179c4ec8c5e806f138401b89e50c4a316201bc037006a138462e883913ca19847ca8e7d05a60b4450286e3212640944ec89e113c6317c7d5863f145609e478283c71dba124411786e9059a0c5437a8c5906420c0c01f860312620f2420689fd0a2a147427585831dae0d2c7f384351e26117c19189131f6e3f344fd8ff5039613441178edd0cc222cc1ee89dd21823c3c511848c89a31b4418e8c5b018e25bc482856c839728ac20684eb045e179433081cb1362074c62d89f50f2a1cc43228274891b418c7fe90090e023fc43a19005122e0cf406f87210ae611741499019091a40421e3c9d918be278c4f089e510722ecc4a888f112161a9c36880c7025631641838c5b101200fc301890511161acc1a1816f0432074a13cc3df0c06316201bc03509c231744f2866113b2317c1bc85e5145613444ec8c5f06f2278c4f089e5107219844a888f1063a1b44063812b18b600dc1428531078e09e2268c22f18b20c0c01f860301560f2436483df0686147404e89f509a212c2312c03f143917c64f085f08afb25bc2be45f195aa242a2e6c183171513862e58c5d176620e45c544639d5627f20f4c1e90791046608c8b8a88c3172c5c543d9881a1fba1c7c38f04f10f563228640878f112c52e43a7922e406406f845d0e410bde325846085bb18947514279868e200413142279f92282a01ac03518ba318c1d588cb1192247a0f4c3d5078d078e3b086d4838b2ba409582e8806b276401a419585ba1dda08ec9750f5d03be2b0826a81db107c4ba40e1847208ec1314035939e2794076883f01c2316401f8c5f18ba0c0c5d98b8b0b960c241e683df006a17ac0fa8cb30336067c0e9834702da072c1a18655056a1f6440f403598be) (ReplayFast.packedGroup 6 0xa1433287930f5e0a7c0d4868f15ba2b941ce82f30eea0cbc08e8665009e01541fe84eb068e265208ec3c709d6000c0a940d793ba20b42cb89e313c20d442448795073a10d42f0802301b6034406b83c7081201640f385210f26182c08e448989d609ac3d780a710ea1b3c40f864504fe136c24480af072518a61ce803f0c62274c27a44bd88a22d620a9c1530fa512861ce84350f2a0d7c2f08b0515f62c1c18489dd09d620b45cc868b126e24f449a84510b0e22bc2af82ca83c3129425083fe82ab0e740aa81e1097a1874521891e8b5b016436744bd946e1784117862913b218ba0f0c39d02aa12f415e8155148a055c13f89d903c112f6521861d123d07863228665045e17844ee862f1002015406c80db01a2035c1ab81e104c61de40bd84bc84ff08bc332839082ab05542d6827e8f3f2e64596419596b62d740ca44898912122c1ff427f8f2a09fc4a9861d0d8a230448f427f82aa33ac2ab822f06be178433289d91732278c31780550a1a0d1c13f87a70a8e234232ec65d0f3d21d602c80570d2118be4ee86cf01ae2002314c6650aae013c02a88010a1a0d1c06c80a301d505561ce882d02a916fe11c823b0d0512f612d8298880f0c1c07e415582aa160c45f88c1123d05560aa84070046008406889d907e9101e20385e113b22772203c22f10010f1e01080d113b20fd21a8c93711661b0a0aac82d02a90c2606880d70a0d0ae676888b11461055602a82bd02aa058a14dc5c3097908362df830882c708bc1af85e70dae058c5cc816f16590556332805700b20af41a8867b0d0e08bc02b804f00b21e5415e835f0bc211345808b0515f62c1c1f983c70abe191430a840712a6160c475868b115623b447b88f5127a24d434a8451132a0ae40aa816702c505562268055009e0d7c27582b902ee0a6c051826301861024208881f02aa08321e3cb05089a19ec343822f00aa013c2f083910c5e058c0bd8167078e160c455862904d60d0c0688506878f17842c08299078e034406b82a310ea23ea1a8c9ed06a1151e3f58b2c86a308bc02a804f0f46160406c80db06ae034406b83510c8a18540f082630ef205ec126829886a308bc3d180550bc20e44317817b009e160414780d101ae127c4ec840883c319ec343822f0bc20d4405181e10f5e12ec14e852112ea151c30549ed8f2a254c2c188f50d21265601189ec841b08341a042b98afe09ac26a8819091e0ae40848b9f06f910164a984048c5f19944ca42bd8c5e20b415e462f98b2316c194805713e90af631787950d8e0af24b9cc5b026e25ca4fdc0d101ae25b24facc5b0a62045243ac52113ba21d42044407880e16044f6c0d90afd21d606884ea857b0d7c15e887493bb013c4ddc4130d9d0af65ad8b5d17322fd44dd8afb160e11444be837d057926ee3ca8a410c022dfc004462f98b214241d986931376033431785570f6a149c27f49bb888a0d7c5fa8b99165a1fac0b78bf506be22bc28483b30d261f9c62d8a41045e058c4f6835f09de1ed4000835b0186277411f89bb1196247a4ddcb5d16b62fd44168bed1376304c4be8aa9045127b629384fe93bb22344f1476d80aa1db24e0c52709fd00a662d80c518b60ca4052852b005126ee3618cff0d4d269e77d8322931f05b4135424d849a096c1c8498796ae34245a941bd837a2cb21d6c0590759184e3098f9483b7080c0ed497f8606234a4b8cad30639259e1d286768027418c48490090dfe14dc00947cf8f9e2372193cf9d149d0c4e193831292c7026c098495f8cca0d1c32049418ed21a42497c71b03510f4e01f83d2830f061c0c58924921b406419d47e7818a24323ecc9550fb11f1e4918fb68f8b00e43644749a0360cea04fc247013d191e18686468233143426240f7823203da17dc951106e1c4c17d46d38f421f12337c7490e56098a31acb07125d1816324895e800f001c63745f197ea22b22a7c1a70a9d0fae325843307d5179e2af8bf511bd15be332824514b515a63d082670e32254417d4567874a270219bc0c70f2a241462d431f863e0cda27cc72b00a2143224dc661134e0d220c6c18d04f50e3e71087c71c3d0e0662d818d0cdd0c5640d8a0c849715bc2b4863483d30b1c2f941899f9a24220bfc445128104664e7811918be276208ccc590232142462e803f176607a42e588391715046662e803513b2317c08c89e313c2223208cce7d05a60b4400589cd0e0606242f38e8f0be623fc76b86e718ba2ecc41c89d91f56279431f85d10bca31643029025007e3e5401a863921260e3c3f38edd0696198c11783150dea3c1413c89131f6e3f3437c824b0232316c2f884f90182159c0bf83470701092e2f286050ba21b4c11783031f5618fc7ca8ec913ba28c47ce8fb3044e242c125876b1fcd092e83186fd0a6e12442e885e50c0a43047f8900b137608dc4f8872909361bb4125856906491dae325808d04e504665d989e113c622cc1cb876b0a2e04642e581e88fcf2ecc62e81890bce20e44f089e3006a254447887d7018e1e640958ac309d20464404888311161acc0c787e7164e2ca41bb848e92bf191409d49418cc218d21c7c5a3071d24b639a892c92370fbc48d4931809a01ca134c30304d2234a48dc9d502552446805901c8ddb3a8410e8ea2871f0e3c4e745ed9d9217b424889f08dc7026407845f1845e))) (q (ReplayFast.packedGroup 6 0xb643a780a7137a135454384b28177317445b868501760c1c055459b98ba22dc48c85b5165e22bc45281d50fda2df4183812b0d8501b662e831d033e10d44a8860718b60274304806d052911be40586d2859718ac30b861f0c5a317433d86870d2633ac3c38017002a0dac2e18a410002166c4ce8c5f02ce3164181897b0c0600fc174879b0f2a04ac3cc833707ba316c052846f085203b43be86d307de0b2a237c4eb04d61df4440816d012e11bc0e9479f860613ac035816d09b51e1e315859b18be2712243c35d090d1de605583070d091dd6183893a8edb199442f459b8aaa166a23fcbb317150b1663082c508fd18ee768834b1dd618ea37dc811101e0a3a371c01f0032026c1c384b48d6f130c04d813701791ac602c871b05bd15d66318a410d39123605380a50ae9091e12383a68563081c01c82b0800f2aa42468aaf000d1ab662d8e0b027e216a200cc5f080233741ca467f82ee196a317cc631186219a314c66d014a15aa30cc8c30d5517c611888b704e117b66318c19132111e65e884788b7731640468303127516ae174859393aa04aa27ccdf918b2316c705813f0bd9131657586b089430bc42e185b8878f318c52083c6819b0e7406644978a620b7a097c2370e65024e62d835304d6024c0974317862e09aa141c28304e512261678a0707fd0ff64c589ea85670f7434e40cd819a318c52083ab1196232448f40cd819a3162126c40d07f906ce5cc82b282cf29042f8416388be1bea066c0cd041a058c117866502aa1e54244868702ce2c1450189c50b0a25542dd4167891233ac34381630cca08bc06685e113ba059c21a8801004210341b686cf0812015429085930146127c26281b302f61d5c14c804b0499059e2f089dd091233ac343816302aa1e54332822f019a1b1430c8b01092e015427c81b302f61d5c3c08167068612841354497889a17844ee81550cca08bc10686cf102e28e4208840f083620043d78767013a16ac24b8645068609fc1c988b7015e136a30cc5e113ba05543ca8665045e083430c80590f261ebc0f384eb06da10242908975139e161230cc5e113ba1994117820d0d9e1044207840d083620043d787670c8a16ac13f88cb1192247a2ddc7930f5e0a8c0f3897513721484288882b0516131c2754593845e08343d78975139e1612250c36d0a0d12264ec829b02c61994117820d019a17844ee8489086a1974400840d06da1b3c20480550a42143405187af12ea273c2c244898bc227740b1829b02aa1e54117820d0d8a12242268b01094209f402a85bb14722fd430c83dd09d622dc4c282cb0f3d12260b1829b02aa1e5436280cd0bc227740aa87950cca08bc1068593139e278c4f085850c060f74207840d100213ac3b387af10d2029c251849f0911128622685570cca08bc250850c8b7717844ee8665045e1b3c208840f081a200427587670f5e21a42d5c4a3093e274227cc44d0cca08bc26284a1868e028c52941638fae12840668c5b09f21cac02884c5050a058a250c9530f2a128436288bf123d165e28681568b0b16ec2088602841b19ec10641e7881a104c0f34547869a09ea250c9530941106e275841b12e908060d08753040112f649f82628943230436242b38fe22d842c341e783ce0aca244c87513a10ff61b6840887f3197c29c830e857b0c1c15e43d78eee2ccc45383f8871b318c45b838c819b03346318bf514821a7446488cb123d0f1e63188b7065f2fec34e406b89d601ac1354317810e02f20a8c4eb02a225d217fcb9916590bce0a5815104d50af64a588788577318c51d86b6856f31b44ba82ff04e50a9e057826c84770a9c40f41e785760adc13541cf8a1a16e2066c0cd02aa31620b1c799123d055662d8057065227d20a9cc5b07ae1b8c1a1411d827a0a2a06bc23b00f503360668c5880d7021c03540cd823a155c06b80cd0f6a1a4c1d985090eda0dec29384fe823b035c34982bd088a055a06bc155086a035c0a987950239054e51f8a430f0e291421a879506be08bc194832b195e0c5c332878102a62bec583868b127a24d40e78ceb0f4e058a0e7ca3f14861e1c3ca868b126a24f415e8a4506be09fc2af8451115d054e1178a37057a0fcc5218a450f2a054c51b8665045e34cc522835f19d61e9c45781cf04fa042c5cc8546839f143405187af01d60a7c06c88a104d6161400181a50eed054e1ce8665045e0af42f0815704fe19ec2af8645103e054c1af816114061fac3c981a9165e1ebc0758777053e0364466415393ba1b3c02c87930f5e054c075416388a222ba0a9c0d909d5035e06b8155086a1e5408ec61d0d8a230448f40d781ae33ac1068155086a0af41958317023a19941178ceb073a1784582830913ba13ac3d780a30a1a015440b86cf094621a440f411d8f2a08bc675820d0cfe2b7441685af0b26278c4f0868b06a20c1c08e40d781ae08340aa839d057a1784117832b062e0c9440f816300aa276436740d782aa10d43ca86c501ae22fc460891e823b145c1ce87450c52207c32285aa81af055418b8caf0f2a08bc33d8687073a10d415e85e10cca1e0425080d70f2a055411784a115ba2bac5728329086a1b144ea89ff1402280c46e819702c21e1c0e7868b126a047454986ad097904760aa84350f2a27543628329045e128450188dd032e1e1c345893502c2) (q (ReplayFast.packedGroup 6 0x19f462d44e598c212fc37580d1096d08fe1c3823e89b325ac62e402d881200b41ff44d38462157c5eb8636885310a463044c18cda2fb225ec61918c50d4662e882d06a10cee495833a89732ecc5c544b386861212159c2b318c5121662f839519161022238c80b11110f5e5cc83d688cf0d5c4ce4199853e080c0cc445198b61c4c3c8857088530d6c23e442598be0ecc2f0890688431a0435444178b8616c213ac22f12ea09d21e0c68b1a2a0c721c2c08b098612021b1c231116e14fa11ec0c709d1027e3da883104c5020e041809e846708cc11e86b88683022c138433f8fd60e1216cc55f0c961aba165c01700220d1c33284ae8563317c226850719160e52157c4630cf21a9212ac247003e01aa127cc5f13f61034301424789d609ac26d80911101080646483628317406c22e4131916e21ba076c32912e501864b7856c809301241c3404b80c21362017c29f054203b4210842904d50036135834306de25b2003c131000e3164017800d0c2e18b4025808710f900be017872b05e100be62c8131000e062c62c8131005e317c4ec418b8e56098a098cc5b0262317446588c9123d023e2e180190036023a098cc5d10721b42084c41712e9041639580ba81eb1f14135400d801a317c4ec40a184ce2752006c00d18ba22dc082403186861d12006c2010c3e18ac0188c59001a04240c58bfb0c5a217c05280d101d602840638247073a2ba4520835f0e8a0f041ed8531000e18ac316867b0d0e03c40988243063204f402580bb067e235c07a86bf09a61c1a123c00d14822fec30f803106be3164084862b031602940758007091e26a426a88d70096027c05d40a198ba22dc41c8531063a231c050420198ba22dc41c86d08317317445b8c5b10721b42084c00d18ba18ac30f803108d203ac05386cd08e2316445b8007014a316c05187950e0a264c17884d70b8600fc075809d09ea1de2006cc59000e18ac30f862d18c2062c298800d0dc604220c5cc5d116e316c41c86d08213012c05dc6830979026e0bb820080f7171415840318176317c018809b18c201ec62c409b8062145c05d8c5f0c56185c62c807b090a130c0258c590062145c05d8c5f18ba22dc003862b0c2e11f4041868304c624fc62d88390da101ee1ce897a806302ec62f862b0c2e187c316807b1482293452b8c610136316c29886e30096316428d800d0d0600c204dc07b14ae317445b8a5900bd01ee03d8c5b18ba255462e88b700f6316c5c0855880f701ec3498add18ba22dc62c809b0f662e042ac409b83161a4c05d8c5f00f6279449f8add000e0a041428bf7089a02ec62f8c5d116e001c04d89cf17da247c43d8a8d0211062e05d8c5f00f6279449f8c5d116e001c3158839063a10d44b9804b048e098a084c6cd18c1026e62d8bf718ba22dc315861f0c5a026c075856b115a20e418e80a1831610d40788295009a01dc135407b98ba31643ca8c5b0176317c084893f000e01ec13182850f32247a03dcc5d0f2a316c62c80c70c5618b4050807a821302ec1ce8c5e8137026c0508108817702ec4f2424398b604dc4b140bb98b202ec4e3887a817731743498c61148231644bd891b05d100c6003862d18b200341788c5d116e187c33d868709861304025828104c609f40198031070e090c3cc868501760c1c2de87ee8487316462e88b70f42090c438873f0d4e0c1c39d80ab0b7a04ea121c8110191062e62e88c7063a10d443880a501520a52006c0a1001904260258262820b2fdc03640ff8f7a0aa41578c6c819322dc13387ed0da501b6526886a80bf017c62e4007800e3184036808d18b101b60038c610c56185c036835b18c101b623e851518b1017e3d086d0800f000431586170c3e18b462e86930cf61a1c52082cb06be030c064835b06ae2fd4036800709e6123c0da88d704e2017c08280ff02122f74464812b05b222ec2758c5f1766000c2eb805d0315042646b82711482317462c830304aa20e408440ff91ae170c62e83cb08f603fc34289e7060e09bc0b7895c8317119c36c410998b214443688c5b06a617f406384e51176317c2e78974820b00f427540ff818e208c62c405f877a0412003c5c306be31745768ae915d62b943a28c5907820c0c082808704aa13d462f82d918b20c0c082808704d6017c07f80c70b8610a4212816b14822fd44db80070d0a25d412182750212317441d87ab0da210d462d80a5052904260eb86c510b210d4084834116da1654636400798b2041404389b711ae0c0c2e18c5d04d605ac02f8425085203fc063800718ba26f40c583030b86317436287ab0d921d6c335806a800f25d413a80070d0a3174362893510b2255c1278108800f1b2441d87ab0da2255c62d80070d950b6646588c90b5109560b6829f04e9093e1278c6e848731744a889430d8a075a082cc59060602b413888910ac204120c5c94912ae17fa036c2cb06be0d6c06480c3000218ac30f862d03162bb45748aeb15ca090c62c803f18ba170c03683ef025501b662e88b717ea01b434287ab1266255c228424398b200fc5fa85c30002166a0c5cc5d116e0b2c5fa835b01860d7c3498a41000218ac30f84f3091e1d3c0c583ef18b9062e095826715ba062c226824315021b0c18e84b9042624e44708255155e31bc5ad8b2e80db317445b868501761e5c0b5806d0f42) (ReplayFast.packedGroup 6 0x20e45c580130f32247c4f08acf119211bc5938bec8dcb14c433282a10f02090c26d805300f20d1a33ac2cb010619d42ab80ba8ceb001c1f540138026316231ac36d0ac30364258401380261e6448f40139832306c009879518b60a1460c80a50cda1cac28d8c5f13b1004e4ec823d00263182022cc5b04d60d4c022812c8a370edc3db4323860e05bc429856085b705bc46b88e110f10b5e630842f0a350ade2ee82b6855f0d7c4c6856684033fa463087350c6907c662d871312aa1ee2087c2a1098607c2064c8e70087249c63140378c961f9a009cedd0922273436f82d100161ba43ca8e0b1bf2316c09f8043055e3b5c1a58c5f05b6270c19182d511ea055441c80c70a62137439580a50f321e6c11786651ffa3eac849891f1766223c33a815b050a20d440589e515aa2b0c5678f950dca409431f891300a63edc078812d05ce090c51c8fcd065a0b5c4458f0504d61be40c78a3112de167c51080c9059e2d4c00980370e4211a43ce401381d610cc7f3801321822c8410040c9845e3ff44d583ff072a3f9c08780130c0a430406482468fcf0e44003854b0c8117ae28487e68a730cac2f5430d8a3a0c3448a430f8a72179418747cf8fde31823dbc5310dc910a64cb84288f1f316c10887b704f5140e62d878f0ed21f3a210c1590286053c62e883902561dba182c651060a140c210458398ba23c42c145b9874a1a4c2dc45498aae152247cc3030a7d116e219845a91eb3eac62f863f0de923b63f189ef0ad91de600e836d0ef114ce331853291d7071c0e948dd865a0c3a46cc16d0e6d1fbe28a87ee8833106408448d1810214fa45ec1390e7f00e4083442598c222f45fa842481f304dc07c44258e7e13ca069cc5f084a0ecc296805701a6115a466c03f0b8614241d28630897f12fc06c803518c10ec662f83730761231e140810687630ec41ff46d18da23172458c01d090d22867478679114115e63498adc872315e467583908d6722fc359406f8032008403745bd870e16f4135465d93921ca22f5c5eb0cb9019e04e806705291e5e3cb888f13ca0252310c66d0c4212222a8c39d0c310d2600b801118c615441a446f385961d7216dcc5902aa382c62d8c59027e0b6a378c6f10de61bdc7db47ad8f5a316a456c0570bc20ffa455cc5f02c11b9613183470dc90b2e29880a506e60b2a365c369133a036436545f3939a17ca360c35f0d81223e5d9883914511b4641c86d08417082c44748a5930628c2450ce9708c51e3662d878d1282099a1aac3a306a90d3e349834e90eb0234139876b134121be4f287888d0331842478aed0d0121265fb881c8967317c0108023096506de3d78848835706ac0db84268787235c1e147f598c228dc24744b59dd23bf203bcb970fe9019e033807709690a3e1ca89e4832b065448c41fd83fa0a3a435c43312c1219e28683ea847f10bc11f42c598c210cc32582c490cb149c12644b38a4e12ca2f7cec9092217ba42bc51518c2145c5208adc8d5f230c357447d8abe235423e4439887231bc5f78bec871f02741c7484b8eee261a1e2cb9907890fee5cc83fa9063157c425842b0d3d208e2978c6c8b5b0a1c0d483430b59116e330886487cb116c631419598b61ddc0ca83e4903b19b433286ae8feb00fc2e587f48c6f18dc63148178b96170c5c545438a86170c04783d904d51fd63fa87f08f071b5c0bd87828cbf177432f830e9003172c5cc8772879f10341e747f18b9600fc1e447ef98c2023432584288f731ee462d47ed983e256c5d7899887170a7c1c547eb812e077a338c5270ce112ce62f839b09651f4e336884a8f8b31841c382c4831b26240c647bf814e02943d9cc5b12aa1e543e747978b860e7404a479198ba20e436842038b86080c36443cf86ba0f3a3c3ca4107551df662e823110721b423bcc433070e12ea173c955086a0b9a3b7c95111f1071608581c486df00840118c5f073a0d0c1b785d712d9116e330845a8eb7316c3ca8b0503511cfe1af85668d77317445586ba8e6f08bc26d470598b61dbc58089530f2a1a6235dcc5d105a160a35ccbb317151ade0d0897e86e3198421983708d530eec42b468d8aae0dea024c04909011a2e2e1803f0c611a0635f88d701f919f640e826a8c8f01943d7463d98c210bc1c2429185220a3a31bcc190b62345c355463588ca40620f8c09d03e118b641c847e8c57209423f43898e362efc1c44009977600220c8cc630a961a4c0c8462993260e622bfc5270afd14a6346852880132c3c00445298a520c3a1c7c01f0032249c52088d901d50be635d835f079105c60be8171027e0e3c62d42ed85f23a8416882d31cfa32f475141c198ba20ec0e040e3818e038a020cc5900820bb2237c14508dd054e1ed8152813f027c62c449b8936318a1c2c38518c1187e60c862881db03b462d424d849a317a24bc49718bd16161ce858484ff09fc6314405880a316a14dc39d053518664ee8c5e8a331464323461792b618d20bfc17f18c50ab65de82ac8af715ec62e44618b8611822ffca3b0c7917f639b8c6087830f0462e448997d6318a041c4410105080641982008113022435b43b5889a12221d3c3b50f7d08b611683a6876f0edc49f45bd81160b122d8c91d18c5166e00e801910c11656011801f10c115c601f87508ac300fc3aa451b98c20d7425f86ea89d3))))) (q (q (q (ReplayFast.packedGroup 6 0x2024236419982ee066229ac5dd0a6912266318c1917ea28ec24447ad86f200b20bec1890dee108c0be8a350f59195e3f88ee48c87190c32b839092471194488419982da0662268c4d118b5185e5de86168bbf033473e44c9803200843c08caf09910cae2ef832a923b19a43c0491586f219842bb400d801a317a1d4c8390751215e8028857149521fe62e887f0da1244e2d28c5a90cb3b243f189ef054a2192484c10b03c50ade1c482b6877f2efc40783be914341a44844825973220945c5484389c6037a36fc6df114104ce01f81328697210c1a5433198b6382c09f83308c6f318c5268636886f10dc189431f833a424c18f462b973218aa485c4ab1ff9176e84985da85570aac11d435986b209aa1d0c509074213fa296cc5b018a14b2483c7e506250606802818114950c7e3f7908b063e176c3f24717a0ce241a19ac3350e2d242619a907c81bf037c38b490781be41f247fd00b203d1bfe80486fe9063402480f4725a17e1c9221bd0bf086d1fbe860872488d7430423547e5a18210da024c04918c1188e3368611106114061d185008657199c19544198c463182084c41902111b5601187e48c8f05643f745198cf61462259c4b318bd15263238c5c87e70fcc63145358cce14d2198c7f106610c162e08304847308e42a446138daa184a3f8c4630fe1239e5d988391715237622f86fc91572e74146478d8f2a254c362440598b61e5420246e798b62c143c6452993b2317a195c32b0a51002e00586e690f3191c62c815510f11ab66fc86ac8a47148c08e45198b82146211dc23b0685191e41c86468c273ea462f87c70c25130e04e84c301d512ce1b684b290f3276462f44d192a61e32152cef3054a3bc2211c0230042108a0c0c15d02be13420bec17d0302134242bc0190036108a309c1890c261bda262c939172a13121b3c59506cd16e60d085b88f5b3b743d6409b813609aa113c22711551b563e386d48def3e7437b47ad94aa1eb2397ca550e5d20de76888e68def21e437b463394a223fa1f9c22f07e50c6e00c831a8a03170c280863281df316401f85c30d1603bc1e5482994822fb23f5c16d0fd5138676e849109c11f9e46e8c5c8dab18fc0c442b989220ae21f1c67914aa19e478283e30daa3b743d6cee508bb12444d643e39d9220da100c20108b903c61f180f08e6318e47fe90048c8f31743ca87308c4702343114295886a254414a404598b60304022407180e2191a329cf9d10ad107602c841c896f12c467284b68307099c0c189648ad3317c4ea42018ad20802153c6530c8a1f9a05ac0b5054d1ca63948a5110520b720c6cc5b0e3606343d647738342170c3b945b98b8616e2268c4d10c7e317a460c8c91196247a450c463114239f21a0c2a1068122b674788c08def062445686f71f6514b662d852d09b923fe39681008e0714441bf43cd903e0f3202dc95510420b82013c05b004d17ce62f840f0a421022231c70308c623fc4a785f29207294439648dd802626ba436c387090121964f8886114a120de397849113591f96293801d06da08fa3ecc7e514a11c9e62f839b10c91a0e59c8b41111500de6318433006d071609582e90a2e071462c85c312fe00fc0eb816d0c12021c0b54533920621b220ec057110509161228532883720dc3ec42f798c6198417b41098212107427541098212106a2b1c72706950aa662f86830ac6098a04cc3190552026414a40378cc608bc01b45358a6a2372098c693026123ee461831c91cf3b944d348e190720c72163c2c708c623fc4a781e891831aec74b88ff114239f40f445ad8b5a317a456cfcf121122ae7e7890a8df33f3c37c46f192461bc243cc9231f7121be48986f090af244c7dc42ed85da3b52421c2ed1dad002e176800a85a30b4476a472785a23b5a198c3310e4d1ca619887288fe30cc47694703939a1c0a36fc9cd0dbd0b1e163870282b705140ad814f1766163a2dec5bd18c119f633e8c5e8fdf056c455476f8ede317232ac65518b917ae1cd85ea8a93069c2a44787923a318a1a7c34f18c501be00f806e826310bc098447d972e1fc21c7ca4d071d04d65fa847c824f142442b41238f0e318a08fc127026a048c08f89f887230e4463147478ed223043a3418d835206323dcc6a5139e3e52374c69312cd1b9e76e84910dd11aee16386de8d4b3c14166884300161ee43f786e71daa3b2443789cd0d761a92437ce0b058e1b54352484385a2273436f48359dba124425a47ef9dba002c24886e88f73002c76b86e68f6f22fc460891e8f3b0d4c083438990660e2232ac8330c0d0e264aa838887ab19541ea415182a2210a3bcc16f165908d622482348e7f22b462f4721811a192c372c23910f919d60b6826b06a61cfa009c0130f2a316a0b3c0b509b5004e009823d18c1004e0b380128ad31cd449542b7977e15a2098c50510dd004e00989d918bd004e3ca8531014a199400980c7056e316426e8a4d02620adc3cd888d13c104c6630846f0cca08bc32584eb011204c4123446f80461de215bc46f073a031c009879b18b214c426e80a50cca19d411888b717ae2f7c1ee87210a62137405286650866186c63086e5048e0db431a89cb096227544c284cf098e13341068585049a26dc15b4721895e15ac4d882cf09d60a4c4088bb3169d19d633a8c6114822fd45f6446f9766) (q (ReplayFast.packedGroup 6 0x1e409f424586020f0209fcc5d0c5a278c44989e10d420c1c459868481ff019c225854918b60d4422480bb05e2170c01f82e70ea103c601f80f101fe31742a48c5b00ce14541f7862d13ca278c23e89e10d42116445987750d0903fe6308c5d1072278415689e311661362078c06706a2317443c854918b603fc63086391fce170c1db839d1d1e382c456813f019200fc5d9863f10721ee47ca8f0520c60fbc4f08c07025615ec1e08edd069610d413c886f01e2316c1db844f119a13dc4d9852d06f61a343ae897308b903c681280f11bf23eac32b88b5114a06240808a4b0dfa14dc17e84a9094e112c22482450eba1bec35a82f9059103fe1db8441087e1464286875d01fe17741b7430f865a0c3a1b7c3b7073a110421f851909421d7434380fe86a3317c4ec432f8fe20c4e2db83e884d3418c27186fe81ff0edc2e1803f073a110428a843f10f60d1420b82f108b2114c207841101fe059427a419f865a1b720afc50302bd024e46e89110a6e245c385819d0e4a1fbc1f4406787a231741e38c5d0a92316c41c8269014a1994298806707a2067c0498c5d10720c4c62e879907de247a189c3c1129200fc15640678ad60c041e080650de6019a156c2ad146e20e43168c0707de13144f285cb0bb61f6448f430198ba1e641f7891e84d3276462f409398ba152462d8093014a20e41e883ef071a19941348531076e15ac379806707821a82134cc5f13b1024e1e8863718ba17fc2a48c5b176620e40cf83ef05ce278440b812b06020f041ce832f076e03c4332826918b610d44fa804d0cca02941ce8c5d0aaa155c2ce850d0eba0a041278871052a02a404942fda0c6138c81286391222245c06f8c5d10f237e41f789e1025615ec76e82e71cfa301c31b85ff0a92316c09f8e0b10723a3c7828351200a41cc428866306de1c5c3f883130fca16dc39c83390e6608dc17e8861146a0d3411788e51201019e62e895118b614c40528c5d086a0a5443889f500ce02a42d043e98fca0c4a078cc5d07de28dc48d816105d20f043668745086a029c1f480f08603317c4ea8c5d12360fbc51b87f315fa0c04133874f13ca317c4d285c3007e301c5df87b107960be41af87110fd20dda1a8d0250c721f0c48b819d0e3e401442887e108d60c4c3f288b90b6d0cbe34985ea84d30c4413f85b504d1057e0808ffd02bd0c06576850905d1067e1e88c5d0a2a1f9c18088390a92316c31683ef00ee278c4f0812b08ee22cc0cf893a848b31744a88435014a019412243018602316c2a443018fce0e7401f84170822103c1e8887b08ee11a423a835b0a2a0edc3ba832f18c6020c28c875d0a9a190c3438133027603fc18c830106a11f9e62f89d8865f317445b87e7065d0f4663085490b76316a173cc5d07de0b9a1a8c5c309ea08ec15a42e7923e050c0ac879906a1019662e805301820b9a031c4d509620194031810684430a241a183d107960d7c2e5820e80e70884039475b8b9e1b3a0b9c173110108a662f8c5b0e362554630875b0fee262c11446438c86318a0afc18102be20c2120c189048109161228262872f28dc1cb48578cca02944fa86fb08391bfe3f087f10b6e1bfa3efd0250dea184c22f87c30fbd211681288dd12221f7a409c13910251f7e29b87de90633ff47f38c610f8620c442b859e902700ec20989308fb31d3c17c474986d605aa21bc899111506067f386f702023f9c63087c3106206043ed42418482292c49184368caf1b7c747885b0cad1ca642f83730175195e32b88131459197674781e90cba05c4394414b98b62c1449740bd829602f2398c9110e6223fa1b3c85b06cd19361af864c86cf382462d8a5106ce1f62197cc6314820cba1bac3750175026604c881e825f3f9c7d58f950202292c802890d025e1d22412c0a518be14c43f1824d09d900f601e82210d911f8e62f804d13751c66478890904cd0ade4ea82b68c6723b4428445d82ca09aa1c5c72f08b905de0bb838b052208c440e42ad95fe0ab2193c665014a238a0c5cfab1ffa3e542488edd135a0c9c0c542dd8f8620c480890130fc6401455882dd0c66292a0c5cffd10a2062c097c865025d0c7e06f87170e310aae839831e852f0d0c0bb82ab052d1f7e38589170fbd10de29b8917086d202683184e301be1f7e0ce87198e4a1fbc37fc7e50625115683184e308a91be65d988248db71bf43ef86f8886f067406f84368aa7282438c86da886f1bfc3f784368417082c441417f8aa605fa18fd06309c60c7a3eecc5f0ba2104420444558fc2422422a45db95362a5c3ee884488ab1c7c2ed84548bab089c52588ab12462022120c4650df900be275802f0481115622a85d5062516de84485b69157119446e446d91e211b218fc70b063d202629b8917101120f680288ff122e072c404c19d01be1fc43f789068a673174299446ba11a11aa2edd08d0bb516de84685b68fe3422c23547efa116176a39cd0670e71115684984548e4b424c3f746ffa1261c922ead0930ba91be637c86fe88bf117c37f46fd8df21bf217cc83d05f1060e478818287530ea462e478d8f1a31723ecc7d90cb91ace40486b288db11b4133442d9d423a8c376842c8d7f0a540db45a582f2169217cc2f90d7d0fd602783f48f8b318421787c48a073ff423287c287730ee445542b792a2316c28182b688db) (ReplayFast.packedGroup 6 0x1e2462d80e918b218740a7814513aa0c0c0d0802f030503a60748009032200a44ea879518c61a4c0698c5900b21c3c38a87650e3214341888bb10cda201a074c6e70286143a03fc157065619941f885550a1a1ed401987650a3e016410487930f5e0a7412d807e8137317c1d385e10a1a16e203fc50b03bd01ee2e0898080af00241178c62805f05bc469402998c20fcc004c19d00fe31640178c61148200242af808909e200a40b688f90cfe0f0c22e8c5a805301fc02b8c59005e318452080090abe022427884c9055e27940698303005201ec02b8c5901a600bc6308a4109e200242af801d119a17f44e284cf0afe317a03dc26b00f6033462f89c508ba142413280ee80f71d4c18181a100f500260178c611482015c03f80ed18b2111c06984f1055e2fd404d816f02da05a44da802904c6022400488cd06d217f44e284cf13d2317a004c79518c22fd45978b5d16c2170c52084f1033a0c0c03584c90006081c01c877701d203d40da8c5f108e2e8457280090d8e1e2a04dca4109e231640ce8303039e0a7c6608029013609ba0e7c4db0e6e08c40914089846208bc34e404f8be209cc1178122805f2764017805701a601fc0ce80ed18b2111c0448c5b0606023418285050656279462f85270daa073c02784eb026208c42ad8373047e05b413681770ee1073e62f85e1033a115c1d881090ab61b820bbc9550e7a18a2098c2770a7e05a41c3823f04c6030c375402f80ae034c03f819d18b2022462d8303065627940d082af17ea05dc0988019040e00bc4e28c5f019a01ea017c30518b2141404685670efa170c017847504e104c662c819d00fe015c0988303011a05b41b183df024504c6069808918b605dc52084f1039e19c409841cf833a3164181856708ba1df423a816d00d501ee03d80f482ef316446686d50263271462f408998b20c0c0468505018a14ac09880a5117a022430f859909c902260528329033a0c0c04684eb011209ac0b681770abe09b203fc19d039e31641148c61011a192c181869301da0fac2aa807e845331640e78c611186306c06982d9050631640e78c610a0a034c2e182d704510b6662d82d9033a0c0c630808d0a0a031445e8481070e05b44a6422998c202344618c1b05b208a41c2875901eb0c0c0d0854101e90a0e461878c839f29041fc40ed98b2033c354804718b603b40e78c1b11861e146308bf51051073e62c822f0cca13244e788cd131e1172076cc590d52316c1d38c5f039e3164067804701a605b407683d11836230c63082d9011a114a076cc590d52316c3be8c5902da0e9c62f80cf008e09f418180ed119a27120e7c45d138903b60ce826b00d6105c264855f103a10ac34f40d398b2067418180c909ce13dc22280d3074e011c2748c5f138a23343be845d02da01ac135855f087d034e064844507d210bc630844318b20c0c0d082e30ab605ec0b484f10cb6316c22e89c518be170c066803f03a9015e02b822f046217b204fc9d513b6223202bc05713b101f601f868080af316403e805681370f0c22e405798be178462d852d018a034c02b832901da026a03ecc5f00fa31640ce830308d2317c2f08c59074e067418181cf18b200fc28485c3074e067418181a10a260a0c62c8509007e144c2e183b30606233420683c307a621f41ab809e85071d4c0ef86c90c4e05b406682630686140463041cf98c616e4346850d07220204065828301ad01f62af8c590606068403e844f0c96073c630820700720abc06686c903ba17143bc41cf8abe31643258c61055e073c4e7845c839f05bc0b68b2d04d62e5c466407d8abe178462c83a70766067418181a1103205a403e85c3089e1a4c0e7407d819601f421e837b09123182227c44f18c511a600c801f004201aa22ec03f119a019418185c30342077c3a9877d10310fe65fa8c1b07f10c06180803f12f1116662f85e10aa106ee5cc81ba868b31841a287ce844719243228440826b1d7c3a681a90d2a2ae43d240e981d2151a05ec03f0dda3a8c75082230b2a10b44b4816b010e0a8404e882f017903663e680d902690f3e1e789e48833036420c441f98da25a420f852288a71414436422998c6230c114886b0f99113e5268786889331843258433090111062908822887f318c34f869d0462105e3368c1b09910a967f38c61054a0b721fcc8c317d90d9e704836683a3172c0e843f587ea09aa1f7c66312dd0fa66318c1b097908a61148c628627124476e8ec90d760b4441a831284671e5462e422998361aba0c6cc5f0e3620844438b05045208cc0c643d198c6230c60d8a410d550f1e465891e877702a4048826c86a3306c25e88c3159e0d421c6c0b109b50dbe2e58b9703a32e6401f81d086d73e5431f86a50de90d4662e895105cd0c4e1638836820f05a43da810683770c0c0dd4301834209d217ec57106d506ee2e5803f0ea9011e1dd81bb008d0b9e4708c5c8593208441d897e855b170c01f81d284eb0c0c01f85c30ae202ac3a486c8848b31b410485c70d9107461e5834302da02ac475827682cf02bc0b3419d90f2317209fc1d104e9019e0ce806681ff273c03240f1865a197a03cc6870bba0fe2033c7f10fc20c4a032cc5d00ce019463189271029019662e8839048a03fc62e806701e2152462d8ce50892112c1a880650de6098c4388285010a))) (q (ReplayFast.packedGroup 6 0x3e462e8013014200c462d82cb014a032c298800701b23184520839d009a011c20989f5050210d4077874505d103e604d820d0a620294332822f0c6a0db42c284b7098e13342a240ef98ba004c18e8bdd073a21dc408823881db31845fa8a410cca08bc62e801309f62ba44c68b97101a11ec2fd8b2d041e09ec361831d05b6000c21a861b1425036662d85310e560294332822f0c9610cc23788670dc6030426e82468063317400980310c0e232c48f40d7845e104c206809a81a70d0c3674099800e152c117809908b63182050cc5d1186254418e409998b202841ce854f014221fc62d83b7068e028443f8c5b076e001c331830f0a9e3174520822f0bae152c320822d054e1924131837507f208d41f7809913b20ef44b6409987f2273c345808f0b8600fc13580990795032e07f8c588153317437788fb110102864ec8c5e808f011c62d40898472189c408843680ff318454c859080fb0f7463140638e6a0cea023c139113500a662e8009939e011c62c8509011e01940048c6315a201f44e7804718b214240478065119a0024568862f09d60c0c01f85c30052029c1d282310f3e157c227869f0cda111c413829305e21fac338806280fb1a741d5855f11aa31843e28075860605b41b187711299011e62f89d88063232432a40098d2601d4508807500fa316c004803118be25543ca80dd18b20c0c3498ad1005215542ab87b5177e0e2432385e304ce111422383f107e6064c02382f10abe31840c680330e820abc0818509029a09d203ac07d006200a441c8c5b18be25542ac819711920582018c07d18b600a405380090112065c03a828504722044018807f0c222f7430d854f1766106c5a78267059e268c384407f80ea155c349807e806301d42ab8c5901fe1c8411c8169011208c418186930dca231426d80a911be235c6308ad1074a3164018842480eb022462c80a10196033c65084f709de1ed4349850d09a608c408c835f01a601fc3258c6106e60e940148c5906062b440538611104e12ec543848f136e22443a2836300e9034e286895e814331643498029014e111429380d70741026e275830311b201aa044c07d18b61b4203fc44502ad01f662c807d0dd2318a03ec07f00fa2fd4044407f8dd2316203ecc59074a3184282807d0d2610ec3c4407d98c210bc2958c6118b203141818505011a22f4568809b01421a72014c02918c601f403f88c901a62b2c228839881a731640148c6300fe0c0c06c836311ae034c2128ac481b331640148c6300fe232c46480d9119a135a06cc02900fe316406980d900fa1ecc62f83a500c600a4631807f1192232c26b40e998be175c3d6406398c622dc2238c61060608c42b385c30a1200fc1af808f079613d403589d7013a157c0b4806304fa098c278882680c7318c45b823113ae05a4223852706060f74000869f05e2098c3da866d0ffa1a041ed806281b331640148c6300fe22dc18188cb119208c403e87b318be316c4aa87951602135c228869907ba170c284803f000213d404389d7029a041a069c07f18b200a463188b704620c0c282807d0f66317c1d280d900fe31640148c63116e08c4181850500fa1ecc62f8c5b074a2c0422883dd0b62272c2af80d281b310bc06c89cf0a85036626182a10cda21d2069c3410a8501fe03e8c5b0f2a2554173407d80fe14ac62c80c50052318c181807d01123184282842f011a22f405080d914ae293452c8ad30f421a144b8843512a2207406940d9805201fc34e40d3818a0c0c282808d117a14ac21780a51426156c0198406816319a42d240a198c2023418180a518c60d8c1c388ef04d6113c272408998b2111c03e82f10606031463183a514821a7404488c31192232c0508c6314821a7446588c909ad02862e18509007e03e4058803f0b8602240a380a10d3e317c33680bb09ea0a7c0b940b187ba09f4131862702d6025c05881650c42220203ecc5918c60e9422180d314821a7403e88d7011a03641578c5881b313cc4bd80c3057613c44ac40d381a6110c62c84470606029429580c518c63184282808d117a036463080110002293452c8ad305861e842758131116e212414a83c081b31a741b1838711de0d64241407d9482316418180c5074a2324465836300fa0c0c052852b018a141445e838711de09ac21883690c42248203ec07d0a1222f203eca4118b20c0c062807d18b2233426b407d84d623bc15784d500f9034e22180170002316422380a50a560314631823101a6318c520808881a7318440e8089149a29645658ad302ee26ac39487a1059e030c62f81290ace2efc1d6407f98b200a403f8c6281373164631807f8abe03145fb88d517ea31841818505085e253431e80d90ce9015e29e877a808f1a4c2238596805f19b4188872b0a1900a662c8693074a111c2228029005e1ecc62f85091382033c286815710fd00be62c8693074a19da014cc590d260e9433b8c5a80130e9462c84470012318c34980290aae0a6c294402998b2142462c8029055e0024631869301a60c0c0d0878918b601ec017843512a6055c195822f0cca155428688690f461e9c26487b50066011c135851f119a08242e181df0d922e6c4da402f8012318c62c809b01a60024631869300ae21a403d8c590f12316c3ca830303422c1403f800913aa318c3498c5901a6) (q (ReplayFast.packedGroup 6 0x206401f883f08c2074c08880250bca0fbc0b58aed0a22147418a4025800e032c02f8c6114822fd462c830300262fb460d822f001e05bc40c89cf005603dc1af883f0972009481281bb1d1e276462f8fab06d618fc7ca8ec91cfa0b4c16888351dba19b47f3906320e601b47fe80a50a621b4478286351c1609e443082c703d222d43dd817d054a020c22f80988137224c62e88390971012e009804198b61b42015c00718b200fc181800f02de0104003800f00562ca441f847e808307544478c5c8057001c4ec8c5f13ca004c62c80cb0606003c0b7822f103200ac02f8c611482001c5fa801317da302c609806d139e31640658303001e05bc60d822f103200fc40d80410a2e017c6308bf50026276462f89e514822fb44e78c5901960c0c007816f183608bc40c866d007e172c44981d30c620f2c0e3804b11020282015c27711f20d0c367802b18be0db44b68c5b0da100ae275802b128a172c41f847e8083276462f89e518b2206c28b822115862b9457589b711ae278c181816f166a229c59c8b5b171620fc0df81dd123e0bd434b87fb0ffe0ebc0d685d90bea1a8c0208c5f082a28ca020c6bd00820722012c9d918be279462c8509158a206c0e8401398ba003c0e688cb123d003e02f8c611482003c1fc8c5c801f2794003800f0b96239c62e400f98b2017c6308bf511e600fc065822f00260f2c007808113b223e405a8c5e801f02a402f8c6117ea3164479803f00260f241af82ff0c62032c181822f14820094007801702d215c4175881903a602141b2866b02d6039c275809b11f2184440d8881158a038a012c0a900be31845fa800718b223cc01f801307920d7c59682ff079618c4065822f13b2317c20980d709d61844012805f18c22fd4479801318b200fc06583c90152276462f835f165a0c0c1178a41018a13bc3da8001018602fc62d80cb00be31845fa88f30026316401f83cb01ae186c30880a9018e317404380690f220f74448814d03e102fe0e8881b1589009605a8c59060605b405581d3037600940e080970386220407280e2816b31641a18087007e0c0c43f860918b502a6054805f18c22fd462c88f3007e004c1e4835f165a0bfc1e58631019608bc520841301ae13ac3088c5d18c22fd462c89e313c22de41ee803f0606317443180fd0686206c1328ac303a60c7404b86ee8153276462f409986660262041cc5f0c7e3eac7ca8491135a04045258ec909c2062c11b86390bd1004e62e88c100be31845208c5d07f208bc5fa8c590a122bb45f684c10106004c4f28add05d2113462f8c190142029436882e7086a0a5418d8825022a0a7c1fb80f7009a158413540a190fe316a04cc11308a9004e0098c5c8107001c02f8c61148231745fa8bed17320fec59c858680bf032c02f8bf518b20f7c0b788f30a2a08bc181864b00de020c046809900d6276462f80a106be26d40e889e48143316428a882b13c9026662c85150606192c041808d003a121a041c0cb18b20234325822f0159017e62c80cb0c96023437283030866020c04c8033085200fc02f8048813f023403a40998a2a3162041c87f18b5017e0658c59011a08bc47c404985021e72006c00d008b006400e856c806710642404031816a15da003c029006215a462f80cb045e3174009800718b219943df803314b229045ef87a100be3184342831d18b6192c0468083086a0af443386fb02de09f4369403398ba00c462f8033119623242d4403398ba004c0188c5f015202fc62e80130062317c174868504a600cc12f825704ba10e2019cc5d002600c42b48c590e56011462f82e90d0a094c28b8665177e08bc003803304c20264408880f10e21e0418e804910ba0ee204cc09918ba004c0188c590e56011462f82e90a2e1efc3328bbf045e11e44e28685060e317401f8609010e012414a829f04b2028442c884d10aa0a3459b8a2f0c9900ce3958685060e0ba462e803318c22b941be897d0426027c18e40bf98b620e430340a992ae0e0a050c5c3007e0ab42ae87488093317436287ab04e9011662e8013006215a462c8c5f05d21a141838517000e2d6c5ae804518ba004c065803118b2317c11780070abe2fd446a8c61015a11241f58433070e15542ab804900060a043bb8c5b12aa052a022cbed1826092402280330e5631845748ae506fa25f410b821306021a0c04fc73d0f56170c41982fd038900ce1838517011a020c304803310cd011662d895501b900c662c8c5d107221fc06580070062316c041864b0cca0294298886708de030426e80468063317400980a118b600c460c822f000e31841ce809f041a01142988c5a808b03c4054801900360074026813909ba104c0228403017e0a3c43b850d0b9e20443328499094a047c1ea88948153316c0528c5b18ba00c4630809f073a306400380f10196083462e8013014208bc33280d909d613b4023829501520c643228811103e21dc5d9841c81b328e412680591766173c35f829d054625d4263841e808f08bc04d403198ba004c05080cb045e001c0188c5b014a14d429880d901da03e462e8013014200c462d82cb014a032c298800701b23184520839d02060134023841313ea0a0421a80ef0e8a0ba2081c61b0eda0b3c29880a50cca15ac62e8099002602841178a1309d610d4054831d10222f745d98b4e81f3) (ReplayFast.packedGroup 6 0x1d63d78313121601d202dc03f05460a744ba89690b920f2a014c023173220b45d98b8a8047317c4e7840d13c627940258c61009208bc5bd8023148a28dc085866506da217c0918c5b0abe170c301835f137e1b42011c049139e2dec62f840d13ca012c630822f00522794025807700b6093402589e500ee016c62f8c61019a2dfc002802100461134021853100b2316c4cf8955011500a601485c30e8a180c56e835f061216742d185a712fe179c4da408b8b5a1fda02dcc5f18c2103402d844d0e8a2b7202dcc5f139e10342c6860301a2012410685dd18c203345bf8b8113c2278c002822f072a016404d892512aa016c2c7808b0269026e62f820d045e316c3b7808b8cca022605280d880ef012411787270b3a047a03ac8b502c6062429b87c3122e0502025c0490a2a023432581c8808f01d462d8049008e199437487d70135011e0258075139e316c41c8bb313ca012406584eb045e199402f804710ae318418c832d146e1e7c01f88170abe191432483cd103e0d7c1e585170ec21fd2025c0750096273c62d883913b23eac81290730092032c275822f0cca017c0238fe702ee0c1c065906306d63ff431f8f951d92382c35d82d102aa22b431d8c5b176608bc42b8f0504f222d40c4845f0a6e0cb4747872b014a19944f2879f007e205c3228649017a01dc3158089037d01de31f8e0b0d760b4431d8279116a062462d872b1ffa39f40f4838b0202292c0a38151037d01d662f89d8808f192c023404b93b2012c02484eb18b60de4298883913ca032c117866302ee1f5c183806c809f14c4407841d0efd012e62f89d88093012463080a90756028405f891e8093007c4ec8c5f01963164282842f10720e6c5d989cf0f2e205c4f18ad107b2278403e809f07561dc42de404398be0e74069401f803e028405f891e803f007c4ec8c5f18b220e43038154803f409400f89cf008601240bf88ce80930124061804b13c601f2025cfe913b2317c831806509223a3c76482ed0c7e3eac1b58f951072278c025817d03963b7441a8f050dbe181c17387bb04f226b462d80b1116a0404027404993b2317c00f8c59139e00fc0218515079e019441c80750d72278c4f0807d0ee20122027d0730381012e4ec8c5f18b200fc28a83cf10721ae43cb804904d6040c083404980ca25340b4808d0a2a0c0c01f807706b6181c024404398c202a44f189e102260aca00fc9cf0182008400f801913b2317c1ce804b0152010c6308c590b7a193c3288107021e199c0a4813280970304045806518b20c0c06080870542013c2af85750096028448f408b98c23164032808b13b2317c1ce8021003e00fc181851510f60d6c06a8771068208ac3be80498092316a071c03f0b8613d4381826a8183273c0718c5900ca170c01f89d901ca0c0c0098c61011a027c07c833f0182247a072cc5918be13d428a801318c1038e62c85c3007e276462f80ff18b2019418185c3007e276462f839d02da0a7c05582ad0b4e16d40d780970432085407180e506e60bc42ad88d081cb316401f883913b2317c0bd80e518be01641ff853118b604c2072c361032e10d433386590532207c11880e50619065e5d9883906c2267c48940ff89ea03fc28a89e313c22b246308113056505ee1e5850701fd054618181690ab903ee3e480fa81bb317c4ec4055831a08bc06e8665018a14e432484c913b231640ec8055073e065a02ac6490cca08bc0a886490cca08bc24f85210f5e25d412d85d30d9e01541a3817b12ee1d5a0a8c4850916128c1b687af09d60a7430c85d312d205420ecc40f08221d9c14b41d1935a053a0e7caed0a120e5a0e2c03f060631840e2808d0a2a1c8446341cd8a1a02d203ac08d00ea318a0e4c0231161071e62f839d07e9071600880170689070e1bb84df096102260d380888383090400385d4825f0194097418b80ca062a041c065010500de0038036837f146c62c4177942e0c9a017c177000e00ba0d6c82108d9065e11780070f05064e1b38c58832304ac38c40458036011203dc67b00f501e61968078831b08bc0038324830710cc00387a880cb019462c40138026318a0bfc8c118c5027e04f8c6280cf001c033417d86a2318a027c04f18c505de60d8c628127001c0494173800e09a20b5c007065d058600382aa82af001c422414f800e1f7a0a5c00702fd051e003883c828b001c18f4141800e2022098c87f18c504a600383f2824f001c17b4123800e0e4208fc007069d0456003834882272fd46314107871e318a081c62318c503fe0938c6281fb001c1f240f986c6318a078c00704fd03be5208c6281db001c0ab40e7800e126a072c7d318c5038e4a18c6281bb001c46f40d583b2318a062c00702ad030e52b8c628183296463140bf9196318a05ac0070dad02a65208c628143232463140098012317204dcc59073619dc07f8839014a2ecc62c8673171602662e586890a1200fc1e58411081e1b7406b406d92de029402280610fba13ac2768255010e05040cf405f92aa035414a404b98c6232c524869c8057104c276832d0632207a012c0cd0d6d004e00988c9078d004e0038122801f10d4408805903f21c72003c0070df22794003800f02de3164181809b001e05bc0658c59060600ac5d989d90096317c02f8c61148203dc1af8bf500262fb44e78c1b045e)))) (q (q (ReplayFast.packedGroup 6 0x2667fe900518be08bc298906302c205141f78632812f02943328c59013219dc62c409398ba20e45d985f68123317441c8bb30bee3e52002c05d18ba00144ec405b845e1994264400598b2055403e80570066316447389e5037605bc02d8795045e316433284c9000a20040fb8618800b0014135407d98ba00cc07789e313c201f43a5408589d60a642c08091012e074a041c83912a2222a02bc9e30842317441c8bb31716172c04180cb12a227644078c59123e1edc4b286a70646214c128802911161f54177821700ae1c8a041cc5d0f2a1f5a040ca4b02ad01ce54f88ef068500e601c813900e501d633686d880df3f9c62e8c590a2a08bc046864b06062794473846906dd012e62e8c5918b614c40228020808f317c026841313ca273c4ec84030796172c2c6862c8043012c023401f860600640108087066e04dc00f80cb038a01bc02340718a2e1822037c1cf112101560ce830306860cdc00f80870826103401f8c5b00ea073c02a8c5b033a0c0c19b801f010e00fc0e780fb11221c14117806b0c1e01c202ac89101f60154382822f00d61834038405598b600fc181803300aa073c037407586060cdc00f8c610c96035a037c0fb0e0901960b681da80bb317c4ec40539fd2318423288dc80833b7415c4033939e3184019804118b900ce0328c610c963164181808d045e02b462c806518c2192c18189d900de31842198c5918c2192c0468515006609ac62f8c5d18c21e5a020c23d0091003e4f2882d0cca08bc3ca80c7001e276462f8531078a083403c8088801f2ecc0208665045e13ac44080a509da003c19680cb0a6204b4121813d048e1b7420889d90eb60f12020c9d918bd00ae02480cb045e012c275804720e6014c03a83030f3e157c4aa89cf007e2ecc41c89d918be279440b80851ffa3e54352863f1d923a3c17684e30ed63f9c83186490c8a3eac248804100ba029401588f70da100ae76e8835005613b435f83cb06320494196870d0a12144478286df0d9e31b42cf82790f76173c0e8405d8082012c023805d11ee1b4202ec04901963b2474782ed1c1222b431d822f009613ac023907300a601d4181879f0abe25544e7803f176620e44ec8c5f13ca205c0428ffd0c7e3eac1b58f9509c61dac7f3906309223b743dd89a7116a062422f808102de05b41a6826b13e628d4143809d0f860b8435f83331cfa1c3438581e90eee294448c872d06be3c14312812f204a0172040c839176601240658303009613ac117881713ca00fc3cf855f0ed601d40298047103209dc13588d701020a2404f8219012e266c4cf84ad05261c4c40580a70136109c1eb827b13160d342fd82f5172a0ea42fc8225128e1dea02ec08300cd010602480cb045e012c275804700a601d4181879f0abe255401f8bb31072276462f89e5102e02143b5821100820574143826b02da23e446b808100ba0294298809312520b3c25781c301920be2049c8810752204404b84ad109a074a02ec1a903561c4c02e876311fa23c44f0405d8136027a020c22f0126010405288810d7e2044386890e80831e3c02e8040813f074c0ef83c5034e06bc2da81cc8137086404b84ad0526202c053810b084e06e417c402b814a00aa049c80f148d02164e78bb310720124065876b16021fb40e783c906be021435a8a8515322a74408880f11021e3a042ca37136e26f43fa82770c120694575819480eb1994024405b82da06ec2c38b630331014e0258049019613ac1178c6106061daa025c00513b100d64a888030fa2064413d4029907216ca002c02318be10344f2804b18c20014024866506da00a403a8839006a01244e7803f18be0db43328023081a27940258c61089a149c2988c5b00a601240658ec9005239f416982d118be14c470482c70c7601d474781e918b614bc2908527139e00fc0118f950d4a10344f089e313ca012c63089ef1fce3eac2118491010a0a8c02d81210ba20434079842d20e6420c1e5872f20c6073c4d386d11ffa23c40a78edd1205021662f8049005239f42988e0900ea3a3c0f48839139e008c7d5836b13c2278c0258c6113de3f9c211906303961dbc62f85311c120b1c29390250cca3e547d580cb092208bc7648edd06261eec45a818911ba14dc0428edd18be149c8128f951f56032c76484ab12160b7448b814503163c12042c29300ee026c0494053857e123402985cb0c59014e20688850796145c0e78add148a03aa01ac409072a2ecc02c80351072273c01f804906061994206822f146e03dc1ab809f18b61cac052805304c60a140b4891f0e0207540e983cb010a0444288842111020a44196805a806b00d41b68665014a217c05084b6806b316c4aa81ed0152029c246869507022b2455c827b006a06e40d886c0815312dc2b580a1819212fa04fc839007e073c38083ca8137292c080808b935a3c1203bc57320e501d60148e7d18be0db402486650046273c2068fab06d63e544f089e313ca012c63089ef1fce108c065822f02aa0ac424284b320c61484298852f204a382403a8c5f0a6201240aa866500b2123403b84d11082160a03bc22f03fe07f203ac18508e62ecc2e9907300b601d4024853111e2254c0d180770b96173452187690e8e078c56e87f914da29a442740778a5e148401f840d110a180c1e5820501b6147412282230725) (q (ReplayFast.packedGroup 6 0x17462c80030f2a031c62d853109ba001403c82cb0e561e643cd8665045e08341ce8303008e0bc448282850aae05940a8826704d620844ea8088800700140948c6118b2017400180cd00b61dcc012816d04d6276401140038006032c7648f050dbe0102003c39d041a173c2ce818d103e25a41e5400390723ff44e7805d0c7e002400280cb02523f9c7ca89d91f560404525900518b20dac6308665045e124476e90631d92409401d805f1766002c22c8e8f05da20d40018413007227dc440400398b6382402587bb134e194c37b800702be14dc48b80030826017c002839d06f2175c01682bf091a06da001ce8f003a006c3e5859b0006418c00480cb204a41cc271870b00ce214410087db046e06cc73e8df90bdd002e5d98009019608bc332803b00be3ff44e7805d0c7e00140948fe71f2a27647d58101149640141b5839d18c2124476e90631d92409400580a50a62015c44086bf09c61b7c747881100b21eec1a5888b05be269c0c790730ca61bdc2cf800702be214429b89170e2e0cd40b9400b97660024065822f0cca00ec7fe89cf00ba18fc00281291fce3e544ec8fab0202292c8028c5906d631842488edd20c63b248128c5b1c120c2c35d804b0ac61eec4d386530dee001c0af8537122e138c06f801518b6017c002839d202227cc2cf870d036e029c051849307020334005401590a20054033833920e61ccc1bc8023046e005c002812918c2033402d81a100ca071a00bc0610bae3a3c002854b0196316462d830b045e199402f805d02523184764828902f20a4c48a80a7016602bc0b38381055a157c78283d702e2005a030c05f18b209ac03582871032247404e855f02de204435f834d11161c340fd8b7a80772ecc14f805d139e0a841a1829d05462764002839d18b2083403080590086173c2ee8969088225d451c840105e60a2c275848b007613d42c4858b01d9018614f829d05460a844ec805d139e001462c8063007601842e785dd0b1a25a427a40618012032c76489d9000a273c62c806308b23a3c176883500760a7c02e82a106860a741518ffd0c7e04a47f38f951f560404525900506d60e741068c6109223b7483190250fc6316c7048955009607b43dd889d134e058c42881810a6e138c0ad891701be019c83980611486247a031c005004613aa030c39d06f2175c07485f3117614bc57687068073013401c40578596001462c81a10ade19ba025c8ad0bbe0b1a023cc5905960412022c7311246318200bc4911dba27c46fc81928013002400240159142418c27188430e7205aa008c01118be2762008c0150022005c08c8045008e033462e4047808a17841ab855507461dcc35b85c3007e16e40b6826b18ba007c4e78c5b00aa073c1e5404598be2762016c44d18be0de40164033860605b41c681d2801b09b46628276801701943d1819b03e607d44ef4007844e1b6a002c0cb000e00144f2400798be2762002c4e320c6001402b80071c1201f41178c5b18b218fc02589d900fa01bc62c803f0c7e273c02280470a1218c400686f9139e002c62c8303007e01f402b8665045e14bc08b811b18ba0934447808508260f2a005c0051d1e015c0038e09115a0d2c00584911dba3b243dd89a705aa39f40f4808b0de200cc62d807d00de3eac30987c71f2a040436d90630c7e292c398833318b20c0c01f866509c608bc3cf86450c9201844478c5c80c30f2c05e8085103e02e405b8f050752074c2708265046e14ec03184fd028a4094496404780ae01f400280071c1222b476e8ec90f76418c2718e8f0df239f44e780330922022c1a589a71f56184c7ca810114961cc400582d50de21f1c36d8333204a245c0a280471e09012e0c1862b1fce39f44ec8c5d139e1e54782804b088a149c223850909fe033c566800d029600aa025ce8f115a0d2c00584911dba3b243dd89a705aa022c37880331f56184c3e38f9502021b6c52587310666409402389170289011e81280331f5612444568edd1d921eec0458f950202292c496823718b227c46fc865c808b223c62e400d939e316401f84130796223c62e400780ae0014747800b00fa3b7462c89d918be3eac62e84e3012219940528f05059a032c7648491045e0bb425a827911ea22d4049863f0c5a223c36f89e5007e01040808227012e001c831800d18be18fc62c8531008a204c3f1809520e6011c10d821f022e3f9c28e84cb01010036006809100ae0014747800b1e0a0b344ec80cb1d920bb476e8491096a09e447a80331f56317462f807d18b2024c36f8041020222d431f82270db618b44f28097204a001c8318537060608bc29886650a2a144428e8fe714961cc448b814120e60de403687dd049a045c03b8a14801b18c41e5879f09da103c208819e800f015c03e89d918be317406580930c5a279404b902501220014747800b1e0a0b3476482ed1dba124425a827911ea00cc7d586df0082040445a863f044e1b6c27181831fce292c3988917067a026401989d91f56024478280051d1e032c76482ed00ae3b7424884b504f222d462f80930c7e317403e8c590dbe0104080822703063f9c525873100160b3447a86db0c5a279404b9025122e0cf401f89e1111e08bc2988665003e01840e7816107de012c2b6800d025628e4003828511d1001e003824a80c308bc318806102c1) (ReplayFast.packedGroup 6 0x13b4149822302f202e418b400798ba001c0048c59139e00040018c5b16021e5400281cf011e00aa004cc5f13b1001e0018005000e001400580cd18b9001e2e181a10012317c62c866518ba001c01f87b30d92029c0f581e5052100260028001001228dc0018c5b16020e7462c86b702da08cc56e874500aa3172005cc5f13b1001e0018c5b0e360004580840518b9000e4ec800b000e000c0028c5f019a3172005c00502523182003c005000e04a4630400798b2000c002800100a21cac0a8801104c5000e62c8c5d000608bc00b40038e86000c3ca8001001228dc5808005001a2b72001cf0513b23a3c00c89cf1f2a005400480cb1d920bb470588ad0c7609e432986a510de409462f8fab0c7e0404113801b18ba16ec7f38a4b008a245c19e800b046e001c73e8679104213840078005139e317c04785110005003e010879b13c2008a003ce8f139e3e5400a800901963b241768e0b115a18ec13c865318be18fc7d58101044e1a94437801b0b7640947f38a4b008a245c19e800b046e13e4376803f000a31742e18001003e218400e85a30bba001a005c9cf18be18fc00a8f951f5604047f38a4b001200141ce90250402138c0128c5d107231845d989e113c6008c00585110006003c010400b939e00fc00285c3073a002c1e54025866a0094026906300ce125c839402589c60cd4004800502a23174000801f076e00fc18185c30e56046428680bb06ae418c1358067015641cc2da80e680070014630800d00f2032c181820d0002000c409821f0abe04fa011c02d0359006e36d8052802b032c7648015003639f42488f05135a31646fc8330803b317c1ce824e8037317400a8c5b000a006c2dd8c61019a317c4ec401b802a382c4568e8f07c600663568c58802b00543ca8c5c802f31840468433002d00564ec8014802f00140008c61058a192c24e8122802b317c782800518ba1f5c0658ec9008204a400a8c608017316c62e800d000228dc0658303045e103420980d7100a157c00580190bfa23e4039400b8012001462d800d0016000451b807f019601e42e1839d045e3164106803f06060064304851100361034301835f01b61fd427981b5002e0b2413b802512ea173c127860b1406227c5008889037a16aa00dc009000a28dc62d800d0032032c11783030a7e000c00f826a802f05bc4ae400d80f20e740658aed15d21d1403d808f18b2103420880d703ce00fc18186450c0a01c440f808706320ad4135400b98b200040048a3700fe001462d80790b860e74106803f001a000c00b800b03ce0a7427589e70c060f2c1af80d101b614444b481b50b9e20e412788bb0c16164c5df8a030412227c238400d800a316c1db800d0e561432006c005001a2e640a8400d800a316c1db822f0169002e065822f146e316c00c88f9073a170c00b800319d60c0c01f820d00f209c4006861502d208b405d800b06be0d5c3fa826b153e1ef2005c3210036002c135401b98b60e7430183cd06aa0c640a94019873a170c00b8303007e083403c88d7010e206c3a0835f0b0a180c1e6813b068608ec1f34017819608bc32282a301ae09c446b881b0e82236a001c0790b860e7451b80cb045e005c32282a304e2235c40d87410005005e409821f0436104c00e801b0032083451b837f01c625a429285fd153e047200ac4630bbe1b7a005c7bd153e17f2001c35f1455000662e80030002316c3ca87d68003002c00280dd0bae152c1ce8023107231640a88bb306060de4001880f0cc225443958531076e107405d834708160004365869b002e05b400a888a8047002c00280dd0006203c011803718c20334013844d0a62316c5bf80090c2e1874410895111160fb40c38897021618045fe8b5d115e0ff44c28034804f000c4a880dd000a203c410800b006e318406680270efe016400280cd0051009e5018a011105008e62c802306060cda011c0dd0f2a316c00189510016031c0138c610f321e6c0118c59104214c40028951073a203c1bc80cd05ca226440980cb0e56175c330854b009e159433e8b3d035a00044c282a901c222bc0ba855f02ce15da013c0dd0f2a316c298800b000a175c1bc86610a963164065864b011a10cc09383710b7e0c0c01783530f82009c39d402f877600c2005c00300161874410891f005b050c0ac87990edd008e00280cd077e280a00bc005073a170c18180170e7e0cdc01640178ea603d2005c0dd18b2273c01f80050b86032c1ce8033000a0e7462c8151007e170c41c8bb30606000c4078951002e00a43ea808300161cac29883b7017614341a3837308ce008c000800518b20edc2988059000616d42d38421005e0ec45078552804702ac01e826b050e01d4034400b98b200140a8800b0b5e06bc2da83470189002e62c80050006273c62d88390f2a002c00b8bb305f6042c15b861700520164407808312a21f5401f85c30606075c05588a91146087401185dd0b46001a011c39d0012010c143884b0db20ed4011403398c2192c219809510f608bc1ae80330b7900b641c876f0a65008e6088600802f001462c8151007e170c41c8bb30606000c40789510bc2068410181d7058207bc10586b3002e00142f0800318b21cac29880bb084200041d8853304cd005e62d89d90e1a010c143877716f6161a00ac2190559002e45f86548007))) (q (ReplayFast.packedGroup 2 0x1462d822f0002317433085d70f2a25541ce8a3716021a1c2bc851700161a44347857d001a003c0028009073a0f843a2400f81d2093433e87c9010e2242006c77f00861254043814d10e5002e002820d0012001c1bc86610bae152c1ce800318b6000402c86b1057e078424a84ab081a1044209810901e2) (q (ReplayFast.packedGroup 1 0x4c000c005000204a4630400193b2000c62d8c5d0f2a316400387d70001001e0028007045e00242eb854b073a03f408a844b094100060048003000e) (ReplayFast.packedGroup 0 0x62e800318c208f400080488007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008a4080008000000800010000000000000100080200004a0200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008a4080008000000800010000000000000100080200004a0200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008a4080008000000800010000000000000100080200004a0200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 55, 58, 77, 87, 100, 156, 175, 203, 219, 226, 229, 231, 235, 250] 0x40008a4080008000000800010000000000000100080200004a0200000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 101 ≠ false
    have hv : Q7.OrbitH7.ext p d 101 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
