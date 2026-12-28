import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xfa1742a81d) (leaf 0xc758723e))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1a224447889) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da3344684d)) (.fork (leaf 0xde1ac3382f) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x18620c21803)) (.fork (leaf 0x16e2bc548a7) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ce1dc33863) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1be35c69857)) (.fork (leaf 0xf61ac2d83b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1de2fc588af) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xe619431843) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1da3345686d)) (.fork (leaf 0x16e27c4b817) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1a233c64851)) (.fork (leaf 0xf21dc39857) (leaf 0x106605408))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x20230440841)) (.fork (leaf 0x1762bc5588b) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d61ec3686b) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1c22844f89d) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1922a444809) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xb6d66234)) (leaf 0x1e22c4568a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1822e45a899)) (.fork (leaf 0xfe17c2b81f) (leaf 0xced96242))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1aa2744a893) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1de37c6784f)) (.fork (leaf 0x1e61d439853) (leaf 0x1308b0))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1422741081d)) (.fork (leaf 0x1d22a452889) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1c631461883)) (.fork (leaf 0xf21a433865) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1b235c64859)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b85f0b015e2a85302e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x17a2d44e83d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023c4688b1)) (.fork (leaf 0x17627c4d893) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e635c69893)) (.fork (leaf 0x1021e43a859) (leaf 0x133836))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xea1cc32863)) (.fork (leaf 0x1da2c45682d) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x19e3346588b)) (.fork (leaf 0xfa1b435865) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x87)) (.fork (leaf 0x15629451883) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e63ac71863)) (.fork (leaf 0x15a2744680d) (leaf 0x125643484))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xbfd782ee)) (leaf 0x3d05e0b816a2c84a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 4 4 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1722dc5a839)) (.fork (leaf 0xfe17c2d857) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1de3ac7186b)) (.fork (leaf 0x13625c49883) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1a233c6388f)) (.fork (leaf 0xfe1bc2782f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x10d1a7) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x2023045f8a1)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x128820))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14227c4b88f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021f43683d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x17e2bc5382f) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17a2ec5689d)) (.fork (leaf 0x10c163) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1722844c889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1c234466891)) (.fork (leaf 0xee1cc2b837) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1a233c2884f)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d232463889)) (.fork (leaf 0x1d61ec35863) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd214424809) (leaf 0x110a1f)) (.fork (leaf 0x1822844e899) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13a2444688b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xbbd702de)) (leaf 0x1ea2f45c8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(prev h 3 3 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x17e2ec5589b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xd259d338))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ae2644b893) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf21d439865) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x7a0ec1682b)) (.fork (leaf 0x15e2b45582b) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1aa334628c3)) (.fork (leaf 0xe21a432829) (leaf 0xeadce252))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1c23746a8cd)) (.fork (leaf 0x14624c41803) (leaf 0x1378be))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb2d5e2ba)) (leaf 0x1822c4578a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1822fc5789f)) (.fork (leaf 0x1ce1bc34867) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x17a2744d81d) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ba3544a855)) (.fork (leaf 0xfe1ec3985b) (leaf 0x10e615266))) (.fork (.fork (leaf 0xba15422815) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ba344668c5)) (.fork (leaf 0xda1942682d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x610a212422843084)) (.fork (leaf 0x16a2a452825) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23a4738c9)) (.fork (leaf 0x19e27c4788b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xc357f2fc)) (leaf 0x1ee2e45b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1822e45b8b5)) (.fork (leaf 0xc217c2b84f) (leaf 0x120810))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1a228448889) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12f82e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x19222424809)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1ce1dc37867) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1021f43d875) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1622bc568ab)) (.fork (leaf 0x15e2ac5388f) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe61ac31843) (leaf 0x124818))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e23bc678af)) (.fork (leaf 0x1b22644b889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e234467851)) (.fork (leaf 0xfe1dc39857) (leaf 0x10760740c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xee19c2b847)) (.fork (leaf 0x1d62ec558a3) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ce33c63847)) (.fork (leaf 0x1d61bc35863) (leaf 0x12b826))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x14227c4c821) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x15623c45883) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xb8d6a236)) (leaf 0x1e22c456891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1f22e45a899)) (.fork (leaf 0x1021842e821) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1aa2d44c895) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61ec39833) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe214427849) (leaf 0x7e0dc17827)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1c634c61883)) (.fork (leaf 0xe21a433849) (leaf 0x1298a2))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1be27c4b81f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x2022043c871) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb0d5a2b2)) (leaf 0x1822c4578ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1822fc5d8af)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12681c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3d479873)) (.fork (leaf 0x17a2744d895) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ba35469855)) (.fork (leaf 0xfa1ec3983b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x2023fc4087f)) (.fork (leaf 0x17a2b44682d) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d633c658c3)) (.fork (leaf 0xe21b43284d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x5a034)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1de39c53867)) (.fork (leaf 0x15e27c4888f) (leaf 0x126645488))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x11e80c)) (leaf 0x17e2e45b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1722dc54839)) (.fork (leaf 0xfe17c2d81f) (leaf 0x121892))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f63ac7186b)) (.fork (leaf 0x13a2644a893) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1de33c6588f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x13a2540e815)) (.fork (leaf 0x1722a453889) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x202304588a1)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021fc3d85f) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x1a233c668cb)) (leaf 0x3b85f0af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1822f45689d)) (.fork (leaf 0xda1a432845) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x10213d) (leaf 0x1de39c678af)) (.fork (leaf 0x13e2744d88b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1e6354698c3)) (.fork (leaf 0xee19c2b837) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xf61cc2d853)) (.fork (leaf 0x15a2ac4682d) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1d236464889)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023fc60881)) (.fork (leaf 0x14227448821) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1e639c718c3)) (.fork (leaf 0x15a2744888d) (leaf 0x13a844))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xbdd742e6)) (leaf 0x1ea2d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xce19431823) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16e27c4b893) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1a233c66891)) (.fork (leaf 0xea1cc32855) (leaf 0x105603262))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d62ec568ab) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x19e324638c3)) (.fork (leaf 0x1d21a432849) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ee3cc5b877)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ba3546685d)) (.fork (leaf 0x15224444809) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xb4d62234)) (leaf 0x1e22c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17e2ec5789f)) (.fork (leaf 0xee1bc33863) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1ba2844e895) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1b235c69857)) (.fork (leaf 0xf61cc3585b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1ea3545a895)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba3446684d)) (.fork (leaf 0xe21bc3382f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x10f1a5) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1f23a4738a9)) (.fork (leaf 0x19e2bc4780f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11f80e)) (leaf 0x1ee2dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [121, 91, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xc217c2d857) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1de3b47586b)) (.fork (leaf 0x16224446889) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfe1bc3582f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1322240c809)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1ce19c31827) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1f63cc69873)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee35c69857)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1622bc4782f) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1822f45d8b5)) (.fork (leaf 0xe61ac33863) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1422644b889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c234467851)) (.fork (leaf 0xf21dc33837) (leaf 0x106e0640a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xbe15c27847)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d61b43584b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1822844f899) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x13623445883) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xb7d68236)) (leaf 0x1822c456891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x10aa13) (leaf 0x122814))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16a2744c895) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61dc39833) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xda19416825)) (.fork (leaf 0x1d22c454889) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1c631c61883)) (.fork (leaf 0xd219c32829) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13e25c4781f) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1f23646b859)) (.fork (leaf 0x2022043f841) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1ee3cc738e3)) (leaf 0x3b85f0b015e2a85308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x17a2b44e83d)) (.fork (leaf 0x390360680ca18822024) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1422744d81d) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b235469855)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x2023e440879)) (.fork (leaf 0x15a2944682d) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d6334658c3)) (.fork (leaf 0xda1ac3282d) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x5602c)) (.fork (leaf 0x15629c51883) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239c638a7)) (.fork (leaf 0x19a2b44680d) (leaf 0x125e44486))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xc0d7a2f2)) (leaf 0x2f05c0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 4 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822e45b899)) (.fork (leaf 0x1be17c2d857) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1a626c49883) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de3446788f)) (.fork (leaf 0x1021c437869) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xde13c1780f)) (.fork (leaf 0x15229c52889) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x2023045e8b1)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f23d4798d5)) (.fork (leaf 0x14227c4b81f) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1b235c6a899)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x114621440))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x1be35c678c7)) (.fork (leaf 0x17e2bc4782f) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1822f45a8ad)) (.fork (leaf 0xea19431825) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1de3ac6786f)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfe1dc33837) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xba16c2a853)) (.fork (leaf 0x17a2b45588d) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1b232462889)) (.fork (leaf 0x1d61ac3182b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1422744c821) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d639c718c3)) (.fork (leaf 0x19a2744688b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xbcd722e2)) (leaf 0x1ea2e45a8a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 47 [45, 43, 111] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(prev h 3 5 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xe619c32863) (leaf 0x123816))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c2344678cd)) (.fork (leaf 0xfa1d439865) (leaf 0x131832))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xde1ac1782b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1aa334648c5)) (.fork (leaf 0xf21a432829) (leaf 0x12a824))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x18628c41803) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x11a804)) (leaf 0x1622bc54831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1ce1a433847) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1422744a88d) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfe1ec3583b) (leaf 0x134838))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x1de33c5788f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1a23346288d)) (.fork (leaf 0xe21bc3582f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xa213425845) (leaf 0x640a813024043084)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1e23a473869)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xc4581300)) (leaf 0x1ee2e45b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1722dc5a899)) (.fork (leaf 0xc217c2781f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1da3ac5586b)) (.fork (leaf 0x340580a012223846010) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xde19c2782f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x13a2340e80d)) (.fork (leaf 0x16e2bc53827) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1ce1dc33827) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee35c63857)) (.fork (leaf 0x1021f43a83d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1da3ac568ab)) (.fork (leaf 0x17e2bc5582f) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1de3ac738af)) (.fork (leaf 0x1722644a889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c2344668c9)) (.fork (leaf 0xee1cc33837) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xbe16c2784b)) (.fork (leaf 0x1622b4558a5) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1a232463889)) (.fork (leaf 0x1d61bc3584b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1c22844f891) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1be33c4f85f)) (.fork (leaf 0x19626c45883) (leaf 0x1398c2))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb9d6c236)) (leaf 0x1e22c456831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1f22e45a839)) (.fork (leaf 0x1021842c821) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x16a2744a815) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1e61cc29833) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe214427811) (leaf 0xee19c1b827)) (.fork (leaf 0x1762bc568ab) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19a324628c3)) (.fork (leaf 0xf21a433849) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1b235464859)) (.fork (leaf 0x14622c41803) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb1d5c2b6)) (leaf 0x1e22c4578ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1822fc5b8af)) (.fork (leaf 0xee1bc34867) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f63d4798d3)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1aa34c62855)) (.fork (leaf 0xfa1ec3583b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1d633c6584b)) (.fork (leaf 0xfa1b43284d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x72064)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ce31c53867)) (.fork (leaf 0x19e2bc4888f) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xc2d7e23c)) (leaf 0x1ee2e45b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 5 3 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1722dc4c839)) (.fork (leaf 0xfe17c2b84f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1d638c5586b)) (.fork (leaf 0x1aa2644a893) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1be33c6388f)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1622a452889) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x18e31461883)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13e26c4b81f) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1c23646b859)) (.fork (leaf 0x1021fc3b86f) (leaf 0x115623444))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x1de3ac678cb)) (leaf 0x3b85f0b015e2a84702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xea19422825) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de33c5786f)) (.fork (leaf 0x1762744d893) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e635469853)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x20238440861)) (.fork (leaf 0x1622b45282d) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x19e334658c3)) (.fork (leaf 0xe21b435865) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xb613425843) (leaf 0x85)) (.fork (leaf 0x1c22844e821) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19a2b44888d) (leaf 0x124e42274))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x11d88a)) (leaf 0x3d05e0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1762ac4d83b)) (.fork (leaf 0xd619431843) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1d432855) (leaf 0x105e04406))) (.fork (.fork (leaf 0xae15429813) (leaf 0xf61cc1d833)) (.fork (leaf 0x1762bc558a3) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d61bc3686b) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x14227c4e891) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15226444809) (leaf 0x138840))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xb5d64234)) (leaf 0x1e22c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ce1bc33863) (leaf 0x12781e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x13a2544681d) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ee3646b857)) (.fork (leaf 0xf61cc2d83b) (leaf 0x110619430))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1de2c4578a7) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1da3446684d)) (.fork (leaf 0xfe1bc35867) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x12620c09803)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1d239c64869)) (.fork (leaf 0x14224447889) (leaf 0x13c848))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xc658523e)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 6 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1ba1742a81d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1f63bc768eb)) (.fork (leaf 0x14224446889) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1de1bc35867) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x12222408809)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1ce19c31847) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f63cc71873)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ae34c63857)) (.fork (leaf 0x1f61ec3583b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17e2c45782f) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xe619431823) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1e23bc758e7)) (.fork (leaf 0x13225c4a889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c234467891)) (.fork (leaf 0xf21dc33857) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb615429813) (leaf 0xea1942a845)) (.fork (leaf 0x1d62ec578ab) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ce33c638c3)) (.fork (leaf 0xda1ac2582b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x14227c4e821) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c237c6789f)) (.fork (leaf 0x11e23445883) (leaf 0x11e635270))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x11b806)) (leaf 0x1622b454831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822e45a839)) (.fork (leaf 0x1be17c2b81f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1de33c4784f)) (.fork (leaf 0x1e61d439833) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x14227c1081f)) (.fork (leaf 0x1722c454889) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1a631c61883)) (.fork (leaf 0xd219c32849) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17e27c4d81f) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1f23646b899)) (.fork (leaf 0x2022043f879) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x1de3ac738e3)) (leaf 0x2f8580af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1fa2f45689d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17627c4d88b) (leaf 0x13e6754e8)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e635c69853)) (.fork (leaf 0x1021e43a839) (leaf 0x10c611266))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x2023c440871)) (.fork (leaf 0x17a2b45282d) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x19e3346584b)) (.fork (leaf 0xda1ac3284d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x4f01e)) (.fork (leaf 0x1c629451883) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x19a2744680d) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xc05792f0)) (leaf 0x3d05e0b816a2c852034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 4 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1822e45b8a9)) (.fork (leaf 0xbe16c2b81f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1a625c49883) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1de37c688cf)) (.fork (leaf 0x1021c43786d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1101a7) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2023045e8b9)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1288a0))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1be2844f897) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021f42e83d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1ba354668c5)) (.fork (leaf 0x15e29c4782f) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xda19431845) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1de3ac678af)) (.fork (leaf 0x1b22844c889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e234466891)) (.fork (leaf 0xfe1dc33857) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb215c2a853)) (.fork (leaf 0x15a2ac5282d) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1a232462889)) (.fork (leaf 0x1d61ac3184b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023f4768bd)) (.fork (leaf 0x1c22844e899) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e63ac738e3)) (.fork (leaf 0x15a2744688b) (leaf 0x12263d272))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xbc5712e0)) (leaf 0x1722d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 3 4 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x17e2ec5583b)) (.fork (leaf 0xd619c32863) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16e27c4c897) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1a233c668c9)) (.fork (leaf 0xf21d439855) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xc214426811) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1762b4558a3) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x19a31461845)) (.fork (leaf 0x1d21c434865) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1c23746689d)) (.fork (leaf 0x18624c41803) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xb355f2bc)) (leaf 0x1e22c4578a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1ce1dc34867) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1aa3144a855)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1da344668c5)) (.fork (leaf 0xe21bc35867) (leaf 0x12e82c))) (.fork (.fork (leaf 0x10914b) (leaf 0x2402803004003004)) (.fork (leaf 0x16a2b452825) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e23a4738a9)) (.fork (leaf 0x19e2bc4788b) (leaf 0x128649276))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xc3d802fe)) (leaf 0x1722dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xc217c2b81f) (leaf 0x120890))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1f63b47586b)) (.fork (leaf 0x1a22c448889) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1ce1bc33847) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1be35c4b857)) (.fork (leaf 0x1021f43d86d) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x17a2ec568ab)) (.fork (leaf 0x17e2bc5588f) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xe61ac31823) (leaf 0x124898))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1422644a889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1a233c48851)) (.fork (leaf 0xee1cc33857) (leaf 0x132834))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xba16c2684b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x19231c62889)) (.fork (leaf 0x1d61ec3786b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1822844f891) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe37c6789f)) (.fork (leaf 0x15626c45883) (leaf 0x139842))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb956b236)) (leaf 0x1622b448831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1722d44c839)) (.fork (leaf 0x1021842c851) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1aa2d44e895) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e61cc31833) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xc214427811) (leaf 0xde19c17827)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d21c434867) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17e27c4781f) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1c23646a899)) (.fork (leaf 0x12622c41803) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xb155b2b4)) (leaf 0x1622bc56891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1822fc5d89f)) (.fork (leaf 0xde1a433863) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1ba2744d895) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1aa34c62895)) (.fork (leaf 0xfa1ec3585b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1da2f45682d) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1d633c6588b)) (.fork (leaf 0xe21b43282d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x6d05a)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee39c638a7)) (.fork (leaf 0x19e27c4888f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11e88c)) (leaf 0x1ee2fc5c8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f22e45b899)) (.fork (leaf 0x1be17c2d81f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1d638c658ab)) (.fork (leaf 0x16a2644a893) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x19e32c4784f)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1005f925e))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xbe15c0f817)) (.fork (leaf 0x1d22a453889) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1be27c4d897) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1c23646b899)) (.fork (leaf 0x1021fc3d83f) (leaf 0x11562326a))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x1da3ac668cb)) (leaf 0x3b85f0b015e2984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17a2d45689d)) (.fork (leaf 0xea1a432825) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3bc678af)) (.fork (leaf 0x17627c4e89b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e635469893)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1b23542c855)) (.fork (leaf 0x1622b45288d) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x5)) (.fork (leaf 0x1822844e821) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1e639c718a3)) (.fork (leaf 0x19a2744888d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x11d80a)) (leaf 0x3d05e0b816a2904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f62ec5589b)) (.fork (leaf 0xe61ac32863) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1a233c66851)) (.fork (leaf 0xf21d432855) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d62b45588b) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d21a432829) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x14227c4e899) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fa3746689d)) (.fork (leaf 0x19224444809) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xb5563234)) (leaf 0x1622bc48831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xde19c31847) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f63dc79873)) (.fork (leaf 0x17a2844e81d) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1b235c63857)) (.fork (leaf 0xf61cc3583b) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1622bc558a7) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1da3446688d)) (.fork (leaf 0xe21bc2782f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x11620c05803)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1f23a473869)) (.fork (leaf 0x12223c46889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11f88e)) (leaf 0x1ee2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xc217c2d81f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1a224446889) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xde1ac2782f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x15222414809)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xee1bc33827) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1e638c69873)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ae34c4b857)) (.fork (leaf 0x102a03) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1de2c45782f) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1822f45d89d)) (.fork (leaf 0xd619c31843) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e23bc758af)) (.fork (leaf 0x1722644b889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e234467891)) (.fork (leaf 0xfe1dc39867) (leaf 0x107607262))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xde19c27847)) (.fork (leaf 0x1d62bc5582b) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d61b43582b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1c22844f899) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1be35c6789f)) (.fork (leaf 0x13623c45883) (leaf 0x11f637270))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xb8569236)) (leaf 0x1822c456831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1722d454839)) (.fork (leaf 0x1021842e859) (leaf 0x122894))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1aa2744c895) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1e61ec39853) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xc214427849) (leaf 0x15a29416825)) (.fork (leaf 0x1d22e454889) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1a632c61883)) (.fork (leaf 0x1d21a433865) (leaf 0x129822))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1b235c4c859)) (.fork (leaf 0x2022043e841) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1f63cc758e3)) (leaf 0x1622bc568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13ee764ea)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ba35469895)) (.fork (leaf 0xfa1ec3985b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb215422815) (leaf 0x2023f44087d)) (.fork (leaf 0x1da2b45282d) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d63346588b)) (.fork (leaf 0xfa1b43582d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x5702e)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1d239c53867)) (.fork (leaf 0x19e2444788b) (leaf 0x126645274))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xc157b2f4)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 4 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xbe16c2781f) (leaf 0x121812))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de3446784f)) (.fork (leaf 0x1021c437831) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xba1540e815)) (.fork (leaf 0x1622a453889) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x2023045c8b1)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17e2844f81f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021fc3d86f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1de39c678c7)) (leaf 0x1de2bc4782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1822f45a89d)) (.fork (leaf 0xca18c22825) (leaf 0x12581a))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x13e2744d893) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1dc2b837) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xbe16c2b853)) (.fork (leaf 0x17a2b45582d) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b234464889)) (.fork (leaf 0x1d61ec3584b) (leaf 0x12c828))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c22844e891) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1d639c718a3)) (.fork (leaf 0x19a2b44688b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xbd5732e4)) (leaf 0x1ea2e45a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 3 6 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xce19431843) (leaf 0x123896))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e2344678cd)) (.fork (leaf 0xfa1d439855) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1622b41882d)) (.fork (leaf 0x1762b45588b) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1aa33462845)) (.fork (leaf 0x1d21e434865) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ba3546689d)) (.fork (leaf 0x13224444809) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xb4561234)) (leaf 0x1822c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1ce1a433827) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f63dc798e3)) (.fork (leaf 0x17a2844e895) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1b235c69897)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x17a2d44e895)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1da374688cd)) (.fork (leaf 0xe21bc3384f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x10e1a5) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0x1f23a4738c9)) (.fork (leaf 0x19e27c4780f) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xc4d82302)) (leaf 0x1ee2dc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xbe16c2b84f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1de3ac718ab)) (.fork (leaf 0x12e25449883) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1de1bc3382f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xda1341680d)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x2023045f8b1)) (.fork (leaf 0x1ce19c23827) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1021f43685d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1de3ac578ab)) (.fork (leaf 0x15e2ac4782f) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x10a163) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1b22644a889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e2344668c9)) (.fork (leaf 0x1ee1dc39867) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xf61ac2d84b)) (.fork (leaf 0x17a2b4558a5) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b232463889)) (.fork (leaf 0x1d61bc3582b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb214424809) (leaf 0x10ea1b)) (.fork (leaf 0x14227c48821) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x2023846e8d9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xba56d236)) (leaf 0x17a2e45a8a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 2 7 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x10218428821) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x13e2644b893) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc214426849) (leaf 0x620bc1682b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d21e434867) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1b23544c859)) (.fork (leaf 0x18622c41803) (leaf 0x13783e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xb255d2b8)) (leaf 0x1622bc56831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1822fc5b89f)) (.fork (leaf 0xde1a433847) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1f63d479873)) (.fork (leaf 0x13a26c4681d) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1da3345688d)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x19a32c4684d)) (.fork (leaf 0xfa1b43282d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x15e27c4788b) (leaf 0x13b846))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xc357f23c)) (leaf 0x1722dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 5 4 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1822e45a8a9)) (.fork (leaf 0xbe15c2781f) (leaf 0xce595242))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1f63ac6586b)) (.fork (leaf 0x16a2744a893) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1de33c6388f)) (.fork (leaf 0x1e61d439863) (leaf 0x130830))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xee15c1b817)) (.fork (leaf 0x1722a452889) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1a631461883)) (.fork (leaf 0xe21a433865) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x17e27c4d88f) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1021fc3783f) (leaf 0x13683c))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x1ea3cc6a8d3)) (leaf 0x3b8580af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023c4778d1)) (.fork (leaf 0x1762744d88b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021e43a869) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xd219c32863)) (.fork (leaf 0x17a2c45688d) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d633c668cb)) (.fork (leaf 0xe21b43582d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x7)) (.fork (leaf 0x14e29451883) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x125643274))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xbf57723a)) (leaf 0x3d05c0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 4 3 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f62ec5583b)) (.fork (leaf 0xd619431823) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e2344678c9)) (.fork (leaf 0x1ea1d432855) (leaf 0x106605262))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d62bc558a3) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1d61b435863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1822844f89d) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x19226444809) (leaf 0x1388c0))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xb6565234)) (leaf 0x1822c4568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xee19c31827) (leaf 0x12789e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee3cc71873)) (.fork (leaf 0x17a2744a81d) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1be35c69897)) (.fork (leaf 0x1f61ec3985b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622bc5382f) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1da3746684d)) (.fork (leaf 0xde1ac3384f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1d239c54869)) (.fork (leaf 0x16224447889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xc6d8623e)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 6 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x109e4d18af8882b3d8c0fc8f64881b2584130440988122b8a1cec9610739102e5638ad688131ab45bf86ae88072ac457c43e996ae0f821eccacd13a628b21bdc37b15d50f4e0a181c8874707b411c439d92be07220ddc1bb15cd0e6e0b5817f03b10e661ef8aea872f24d449b8af8872b1a145bf868287230f8c575437f88ca2d0c233437d924e2e64492437b937a0dde19b83e686df125c5a4849886db2ad43fe436991be289a1b3c1f90ac90d96135824286c3076419588bd12590d76576846108d201dc25181ca86b72b9c098850104dd0d6655b87fc86af2a74545435583be1c24373435384862cf411e435187760edc0e5434f836a2b9a19acae9126a24dc3ee87e515362a5c57c88210667207c195433192522e5c496432d953a2a7c1c0432b927224cc0ec432391da292c4924321886a14ba18bc993062d0c7e1a98355035d0c5e4ca81d881cf039407381ca86270d441a781ae86230d0c19f81ae861f2bac16f828286133e147ca427784ee375a180c2771ba90bde13b8dd285cb09dc6e842e384ee373a103c20719c50b6e1038ce085af081c66f42d3840e3372168c20719b5085e10b8cd4859f085c66942cd842e3342165c217199d0b2610b8ccc843f087c65942c7843e32c2162c21f195d0b0e10f8cac8583087c65542ab8016328a12dc25b18a50a6612d8c508527096c627429184b6313210cc219185908b61168c1c851f08b460d425184a2303a10ac251181908265ff8209042a2fc2145c20917d90a26570870e850f2b7437a428592ba2bac20983de85070fc41f04281869606ba13fc0db15c509de6e580011b9909c6404880b101a203c0ec895112a62be2137c1b115cd09a657180d700520372130c9dd13be072212bcc25184e08963168ae8843f329c0ef8ca8842f3324665813382662b9a108cce519ce058c573420799ae078c66c4201992632445908c688017315c005825904b632341008c4318a6318c005825b043232341008c8f18ea31dc6348c5f18a2098461f420198fe31f461a8b1d186d002e134826f04b6315412c8c4704ae30cc1168c23044a081c1088217043e08040058f931f222eca005c00b178108061008bce843f087c5ec4217842e2f9a108c21117ed081e1038c06844b089460a426f98ae319a134c25b04b2086463c8c7b18d2315c6318c53188a09866168c251632309a104c20917b6076c5ee420984122f7a12dcc4903c2312a12cc21904ae30c210cc25904b6086410a82091802300c5fd8bef17e22fac5ef813517b9096e1288c1084b308b460f425784ae09441128c1284af08b461042519812000c605422d982e077460c4225840e086460242078422081c5fa4211842e08445f24217843e085c5eb421f843e08947c88f8f176108960058bbe843f08045e64219840e08545f942078422081c5f14211842e08445ea4217842e08647c78f8d175d08660058bbc842f08045e54215840e08245f042078422081c5e94211842208547c68f8b175908560058bba842308045e44209840e2f4410482111f123e1c5d4421180162eda104c2011789081e10382091f163e245d5420980162ee2103cbc704032b7c5e1400b95b62ed2004c00916d2002a0ffc00916ce002a0fcc00916ca002a0f3c00916c6002a0f2c00916ba002a003c0091682002a002c0051612001a0f1c005160e001a0f0c005160a001a001c0051606001a000c0011602000a0efc00115fe000a0eec00115fa000a0edc00115f6000a0eccae115ba2bd20e5cadf15b62bca0e4cadd15c22bc20d7cadb15be2bba0d6ca5f001506ae46a8006834f234c00341a3914e000a0d0c8a30005067e44f8002833b224c00541998e4e001a0c9c721000d05fe38f800682fb1c64003417b8e2a001a0bcc6e5000505d6370800282e31b7c001416b8ca2001a0b4c64d000d05663258006828b191400341438c2a000a0a0c603000d04fe2fe8006827b1734001413b8b92000a09cc5c7000504de2e28002826b170c0014123800e17040024121800e16fc0024119800e16f40024117800e16e40024113800e16dc0024111800616d4000410f800616cc000410d800616bc000410b800616b40004109800616ac0004107801216a400541058012168c00541038b320022080c593001103c62c8800881c7163400440d58b120022069c5630011033e2b08008819b145c00440bd8a26002205dc42f001102e62168008816f10a400440b5884e0022059c2d3000902c61688004815f0b3400240ad85960012055c2c7000902a6162800481330b0c002409185820012047c293000102361488000810b0a3c00040818512002203fc287001101f6141800880f70a040044079828a001203bc141000901d609f800480e704f4002407182720012037c137000901b6089800080d7043c0004069821a0002033c10b0001019605d800480c702e4002405b816e001202bc0b50009014e0598004809f02c4002404b815e0012020c0ad000900ee03f8000806f01f4000403580f60002018c075000900b60368004805701ac002402980d20012013c067000900960168000804700ac00040218052000200fc025000100760028023000d006e0028021000d0066002801f000d005e002801d000d0056002801b000d004e0028019000d004600080150005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x27342118ae28bc3077430e86168abf2bac1f885d088d32bb454f82a708d1106e2a585e087cb0f9420d855e822b077c21c811b0229167e0ee859e8a4f077432b859e82cf07a4133858102ce091228cc1dd0146020a27bcaed094a149a205c1e513562742004c009081512a64e684ae88eb0774222446b801211aa194c1ed08e9079e27b81e709520ca428c4679875a2d241d740e195c600c401580e08cef016c02083aa8ceb012c03283aa8ce70ec458d83aa8ce308ec599823e8cdf2ba43f28b790fc5051e0f184a5024e06fc08e814686ff0dfc576466d8fc22ba2335c7df15d119a63f28ae88ccb0004455465583f22b02329c00511b516560ff859487cf0f9c575465187ca2baa327c1e10ca90a260998288852b000414a446188c22bb2326c1df0229192e0ee8082805f076c01741b7836e2b9a16ac00505a919262348aec88bf117c576446588ca2bb2231c46315d9119e2338aec8c8f079c28c41b383662b9a0c5c18b15c906160c28ae4830306045724187830e2b920c4c18915c90a360ef86e6800f001c146464583fe2b52321c00915ad19063ee8ae881b3036457140d781ae2b8a316c6b315c518660ee86168c2b1adc57146138d5a2b8a308c6af15c5183e3588ae28b4300242d044ad95ca2bb408f817b02e20a1a162c4a9095a2bda149c80b1009011e0238ae484a30b141498c9b040232446498c9d0d8631fc6418c6d18ae0942149c2930c1e0a4c62b825118de316414885af04ae0a3c10a85c305162fa45868bea8c1f31a46368c5704a113d6133824483a73a5427a8e96839f0eb41a883b9076a073c0e98af68307060c572460d956a161a305c559026215aa304c84b0c561a22303cae7024a06fc0dd460595c609d402c80d68c070cdc1a8838a887f10fc0d740dd81ba2b8a300ca2b1736288a2e1c5c317f910a62148f588bff10a47ab42938526322212bc257185116be2d78c388bfb2ba431485fb95d220343f043259c820c9472145f99aea20446bb45f795d22be42e9880f0fc117d674a89971d2d17ce00281ca8bdf36c41398dae8bdb360c6ba8b3f1aed17a6720893b1c85179e05380a30ff90f7e1ef8aea8bcb284450a8a8a8bc30af424d45df854e0e02030c0610bee2b8a2eec3510bb30cdc1f883888b570cac2d581d88baf15f412241b983722b9a2e9ca9b152e2be22e8c33707c9173e5768a9f054e11822e6c3e516960f7a2e5c63f06b109ce139888915c51726125823a8b8f07cc0f881ae8b8b1d243a581c88ad714342b5431b83b6173a155caed09420dfa12ccaeb06360c541ef421f80da023c0d742198e06202c3ff421795c609fc58d80e0840f0ee41da8af6801717142e38207042e08b4663821f0016315c10c8c5f05560804638400b8556080412c8c751916002c65245c7842233c22e2cd0519e90b1e1088cee845b0b1c2e28293191608b412c8c768b8b32841498c8718fa31fc64f8c9316463242149c22d18e6315c128c20918b508b6104821918c1082614985c50b8e08b412885c30411171e12b8c2a8b8b16bc61d45c38b862b8c5fc85f717f5170e5fc806117f517066de80071b7d16fe6fe80051bfd16f670588e31c1916ee2dd8ae31d96108c76445bb9d92273476545b99e5628ec796442988522bb214ccf7503fe3dda12dcf7d00123dfa12cc21918ca096c2d782591885086614c85b904ae08622dcc5af187d16de6f882bf1bdd16d657385010b620d442d9c127037e06e22d8cae7038601441a745af986a029c61b45ad9922324c36c86d503b106d671d8e4f1ca239047218e3516a238b20d8cae7036201bc0da45ab916a24322d4c9b513622be22d3c80d10160caa14ec00105ba0a7414a45a594562e7451245a38fc62ba22cfc95b0c42185a2cecae30aae166e32b86590391166657186330d5e05ac400459791da0f822c9c62703ba256c31784448b232ba454e87de8b1f2ba40be817b0fbd16362c58821072d162e41288290655162604e81ca8b0f2a245cf8a9085030d1c140457f9566274c5444575874e02a41d6456b857a12422abcae30d62155c2b4c6bd03b1159604c81ca8ac723a447581c880c30184573456195da10dc23184e7894612940e54449889611240d744df89be139c57b455f939a2b8a2abcae30d620514356454f8a7210ec2974547935a26bc0ec452d8a7e0aa42314527823a0dfa290caed094a0474233451f84d6052c1a94517856a128c28ac49b16561252289c6db0dba2be2019c03315c9142619581d9115a242a281cf5b0ab63d7227ac9a713420762279cb29036d13761ce8a8889ab275c4ea81c889a3349469d44cf8c662002265cb730d6d037e06f8ae288072aa420144c995ce06ec595834e898f2b8c13580e0896f253425b44c39e7e079c7a044c1967608ea1d1c265074512ee74a83bd1d2d12e67878f1113fa27fc0ec44b78d8227421f1caeb07c62d541ef40a7814e190457144b59cd239f2259ced503ca3b5a243cf5f090d036e571826b01b512be575834907bd12ae4b18398882b10547b44487882a3d9a241caad154a2be223ac47515d112061548aec88eb202c402446d92322454483446b95922ab443e8ad688b314ec57b44458cae185a1f0c3e115d510c61c28b43070d10be5148ba7144d10ae0f3842a885b3c3c2538f108857137424f84f30a3110a67a9853f1ea9) (ReplayFast.packedGroup 6 0x124404681af004a008c13747bf82962b923decab70c7e172c0be88008f77052c57247b9951e2e9c54647b78846104c19885eb15c51e9640487a48f6b029c3d3475390161d4a3c5c62b15d10ca63c583290cfe163a3d9ca4b0e721cea3d8c24b15c91ebe15d85148327064c2d147a78f4e2b8a3d6c26d0f57142c2d047a983921bac14647a784d6035a3d2c80f15f11e8e7468ea28f433a8c75a479f996e047c65a479d882e2b8a3cdc2f71dd11e660ee81ae8f2f09ac3cac16104711e4e02e87308f232bac1fc83e105c20b742e3478f8656076445e892e8f1b0fd41f0478b95d2202c194817b0b451e264638a4b125d1e1e1e781ca8f0b3cd42878f368f071c3c2dd8781882a1ac4163848705b50b1616281ca8eff127c57b477d8496147a3bdc80d03b11de6406864e8eef09b457b477585d60b9c2e3477395d619445a683e08ee335546b4476f920e2e4c484476d901a20023b5c49f09f212623b4c80d0c6e20023b3c61f0c311d9657583f50ca108fe11c8b31047d1d8e40588028ec3176c35e868a8c7718ec30c475f8d7a0e6a3aec24904ba0d4a3adcae304d603723accae304ce035a0b4c64102d2168a39ec3310e791d5e2a5855b15111d5655a87390b4e0cac3a9c70310051d460f687208e9f29143a6ca31145910fe29c843e8e8f2b940c28b2503151d1615283b707111d0e2ea831a8e8310e421b81ae8e7f04b4326473d82621564305892d12520afc28784908e77076419588bf125d1ce6319880d0e6f20145c388008e6b14fc29c8a8e89e72b9c279834e887f14fc545443d887a10fa399c7290e4e022c218429b85360a52398c039029a00ba397c2bb05291cb608e81888e570a7c14a4729837e070c1a8412b825619320c0c181165e060a393c1bf0386072a392c4430e4714e429745df8a7e2bb418883f10bbd1c86132824b0296091229fc53f15d91c7e57280430386061a38ec6610c311c6e17682ef035d1c6625d8ea28e2f3bc478242e59dca3b0417247159d363ab2389c5b71d151bde7388e8a8d6f39c474246ad9c8e3972147c28f1c611a9670e8e308b83387471b42cd8b820b322dec5c10b791a866bd8d8e8d3b35ec6ca469b896e359234ccd511ac91a566a88d6a85a30b4469d421184223452340ccf91a2919f61088d0e8cf733e468746578c3a1ab4757461d8c2e1a9474e46178b6e1a8474345b78b6e1a7473945b785c61a6c72f42e385961a6472442cb851e1a54719428f8b6e0a3c16582e31bc116de2db8e1e851f16e414786811b4d16e62dc867d1b2116e6261867b1af9130e25b86571acd12de25b861d1aa512de16886171a790b4616482d11a4d0b2610882c91a210846160821119f511164d981e5096d020e0ee808903d6020a212c9610c3e077431d844486132b44389427d959e1bda0fbc27d03ed0bce21282f28413082435b42578412320c12b85b919310b0610482c106123212214c4c308511abe35784288d67130c359470f8d5e1aca386cf0d1e391c2e7858f1c8e0f3c3478d47059e163c6a380ceeb1df91bee7758efa8deb3ae418046f39d263aa2377ce911d511bb67498ea68dd33a4475346e79cd239fa372ce3d1ca51b8e71f8e528dc338f472a46df9c7e395236dc2d71c511a4e3498e2884ef366c13b46d19b3a09da367cd731b0d1b366b88d868d9735cc6c446c99a8e3572005c00b1a651b1e0058d308d6f320c16042098d6e082462e46b798b231ba12dcf6d04b50b6e7b5825a859f3db47b842c79ed63dc2116c22d1a310a2e1168d16801708b40058d1c84a30a2c67e422d8d6e0b1c16d82cf04a208b466246b78516340a35ac28b19fd096e7b7825a882b3d8420a44299ea210a2359cf4f085117fe7a685fe8d633d2c2ff44c39e52130a357cf270985170e79285c28b773c8c2e145af9e4216ba180cec706010bde76282f689673b0c25985bb1d9d12ce2598eda8d5b3a64352ce830d4339bc34ece5b0d37391434cce2f0d2b16dc70d42d79bd60b5a349cded05ad0b4e6f482d28bdf379c16942cd9bca0b322dfcde3059916f66ef82ca8b6f0b8c2de85bf1bba16dc6f945bf8b7e38022dec5bd1c1d09de6d68276858736ac16142919b520a422e0cda5051d0b8e34082e30b82368c2f78db28b8317046e046819b1a19f66bc867b9ac6195e6a7861d9a72185e69182d19a1a0b261088cf68583325c12b42118b72084416882c9197232541604211842233a22dccc8106133164635421597d6085214ccbe90429096e184825b05323dea12dc25b1f050c2618485b905323de22dcc25b1f01130e2618f3d0b723cca261c4c31e8d170e2e18f3b0b723cc22e1c4c31e8916be2d78f390b723cba2d7c4c31e850c0618085bb1da50c062598ede85ef0bdc2dd8ed085ef12cc76e42e585ca16ec76642e589663b6216bc2d705ca16dc6fd42e58b7e382216bc5bd1c2d0b4e16982d70b6e37e216bc5bf1c0d0b4e2de8e14859b0b3416985b71bed0b4e2df8e04859b16f470942cb85960b342db8df4859b16fc70142cb8b7a384213bc277059617bc6dd42cb8b823722161c301058617bc6dc42c38b82371a148c2f7052217bc6db42918b823712147c2e5051e17bc6da428f8b82370a145c28b05ae094465f82cc85170844676425784ae0b4c16582c31975095e1088cea842b0a442d78257051e085414585c28847))) (q (ReplayFast.packedGroup 6 0x23427781830d5f116c2ca44cf8656169c267402594fe009233acf1f0ce919fe0c781970e4e12440f082bf065624ba256c6390ff9095e50a8a7b1e3e3d243e1416b95d61fbc1f081f103e61c6c78f852515da10b43c285031dfe17e43b985e91c323584716865108463af47708d371d5639646c58e6d0cee12ec3e08e79095a16fc37684d11c421bd434c8e350d42392c2de8e610d4a39d43568e8f0dee3a8c74f8eb51d620bdc2598ee91dce1c0477c87051e0e3c5c2dd86af082a0b1c16d84870bfe16bc7898f031dea0b9438a86b71d0205ac3e94209885a1e142818eff1d7a3b84736867709761f0473c84ad0dd216fc74684d10dea388475186991c6a3ad43508e4b05ee16f47308ee90d4a39d438086ad1d121c1435b8e9f0e2a3ac417284b31dce3be477a8f071e063c5c78986b30b861e02100c2090402095a256cd1f1a42063c0cb81d509ce12620ffc1ff1586023454582a98f5e171a0b4c50f08460ca40b489090cee0aa427384ac82d31dbc195893702d117962098ae308461ecc3aa87b68b23022c39344ad8a2a126415a838d024e072c045838686532b8c48a84ac82f70a640238214804b07c40f98a7b0e3628b2007c17b156a156c3d881e315ce1fbc57685170cfe2ad42ad87ef06522bb457587730ca2104c57187bd0822101471683e11d562b9c74087b11ac22ba42fc880b15ca102c0a585e5001a003c010878b0e8e16440c786f1004a13bc0c145e595ce08f412e85171dc2362c57285e50a46184233fc677103905ee574880b100605ec2c7867f0b4519d62818e7b1d1a1b12308c5c70f5e023427785948bcb206c72c8f490bca3c7c3fb4329956a156c3d881e315ce1fbc1f087bf06520bec17e8ae915da202c28b8ae50fe6060c33b811f102d0ca633a8ae70f622bac3f787730f7e08f412e8ab50ab619442098ae30f7a3a040f18411080a38b41f08ee11d5639646c58aed0a2e0ca45738ab50ab6145c3288aeb08262b8c3de81e3082210143b98e2d07c23b8475582ed0f5e3c7c04687f91e92205433b87f286531ea417787db15da3c7c5738ab50ab6145c3d887bf047a09743de8e811dc239646c58ae91026202c3158f490cd60ca43fc81750c72023430847db8cee1fca3d4cab50f62078c5738d611cb2362c2e38ae91e9217e43fa8f1f0fee1ea233ac7b115d61fbc3b98ae70f7e08f455a855b0ca2108c1f0867505be0bf421788fd15da1d1c497818f032e1f6a33acaeb0fde0f84328840508222b9c3d88ab50ab61dcc3df823d04ba19d401082ef085e2bb43a38a3b031e065c0c1849908b61654046467588262b8c7558d8b103e2ad42ad81e315ce1944575841315c6104420284230ee60f8475582ed0f5e10bc5768517011a28ec3f985950cee148c33a481f95ce1ec43df823d04ba2ad42ad81e30846362c2e3867515da145c3d4481d95ca052c3f9481b95ca13c45748ae5008a18ac0c1811f0b21205e3158590902b3a04409cab51ac22ba42fc87f68ff3148c53f8a7b0b2a28ec51647f78efe352c0f18e190bd22b9c3c285031b3e342c75e8d3715ca33d43f9879f038e09441e4828b1a5a344c3fb8d431a523ba46ac8d3f05ee35b46aa8eb51b0635a47518d971afe3a341618d930bde0a4471285bf1c7238847278e351cca392c7308e7a8fef3af42f4877f1c32367c6a58d370516002c36486cd04ee1b6c37282511a2634bc6a18d591ada360c6cb82c30bde389471c8e4f1cca1b9c37486f50e021f0c7778ef68feb288450e8a8a8fb70afc24847a98fe619de04583bb086119d657485f91e92352c70c85e9156a156c3de8e8103c62b9c6b08e2d1d7a3b8469b8e590efe2bb428b87f90a0213143fb8ab50ab62bb428b81e30fe6204c574880b0ab61ef42f8867515d22ad42ad81330b1e1bf42488623057e1f6a33ac8050c721ea445887dd057e244433b86750fea2422409c9250fbe0afc2ca85150922116c0c781888ff32b9c3c285031b3e342c78f8eef15ca33d43cf828b04a2002c68986c91a5e1b346a182771ab21b6c6b686e51b06365c16185ef1c4a38e47278e650dce1fcc1e486e90dea1bec3e18ef71dd20bdc75a8ea31d1a39ec7308e4b1c6a38842df82911b2635fc6b48d551a7e071c69447f79416282454547f5808e03420e3cd1f038e34821e4ce9507923a5a3f9cae503961c9c01f87468fdf0fd457547a984c21ea23f6cae30fd7029406b47e7858e0b6a3f2c55b0a961ee23f1cd4d1aa91f8601c87468fbf2ad404682bf0ab614523eec9dd0fb11e6e6ba881d1aed151e74a85471d2d1be65008a03151500962878499004a097404646c58de61c6437a879a82fb20040be87fc8013293c00446118a4a14543d782bf0b8e076c3ed44ad86560e5c36286330c210c26256828906121be23edc1c904c21f6645886648fa72adc57587650846104c1d0839f15c6172c3de863f02662004574880d0f661e3c24887cf8a1e2b9a250c543094212523cdc6fb1d6a1f0c3cd8ef68f9b0bac17381ae8f9707a40f581ae8f93097c11e47c78b9e2a7429f806707021f1601b81ae8efb24a45ca892a8b5317ac494440b8496052c11e416b927224a42f58ae30efa2b920b4cae90c5205a42c8816b033a163457c85a908151f0e77f842d0e0a3c1c78b87828f8337642408dda8eff376445b8dda811b12843bf40258a1e) (q (ReplayFast.packedGroup 6 0x8543c2867c8b731e1410a85b885a31e1410a82d085931e1410a82c885831e1410a82c084031e1410a8200896f1e1410a84b71ad51b2600586c88e271e143e082150e251c3e14c870e88530a6421446b385321aca2e1c2990b8516ee14c85ba8e031f4c38046fb8fa61bea17bc7c705ed0c063e38ebb060119163e98ee68ae71f4c77445558cba197c0e444fd9376191213cc55509fa106413c85730b4120c632e865f04c120b657681cb09ce0a94231482b854e0fc419b83809053352c6aa48279056209c0ec4825881e0e62411c95912b60722410c501025a09ba40fc1b3166a06ea1e3c33706a210c21e0c3c1078e2bda40dc2dd05c206ba40ccab71511174657583f50ba1205e1fa84308b9b173457546c399261b0c648416b9cda12ec0b5430f95d61604187424184ca090240ac2150f0a0b44685481395ce09943fcc13103710c961928e351c3238821bbcaeb07ea0dda3fbc2991e1201ac38686b30b761fd620a86b1090e1f12256c87509591fbe2e28a228fbf237447081c88f7f203431987fe8d8f16142be858687d30fa41c8428b881e0cdc1d3400b8f0a1b1c1458d090fb61efc005428b8516002a3edc1c719e51f4e77089e11dc51e165768cb5196e047c57242998f0a2b9a10ac2150bc60a623e3cebf137a3af23e2cf7304b51efe128822c8f7709ac20544ff82ae13fc26d450f8a1e1404513472d837e1cb23d9c6770e8a072a3d8c0a70c7e0eaa3d4cab513a62a4a3cfc50f0a0228b23cac2b5076e19ca3c8c8ad117619923c6c2bd081e0ec23c5c039005d184e3c68aea826f04dc09a86128f032adc3dc477f956e156c1d847618d7a176c3b0876d96ee1a1a3b1c6330ed91d5635f86c115f11be6112862b0861155e57181d90bd6155a378cae30d7618cc31640338066013401746c5881e108c19587b70e751abe28084da8d27242c48685e31476060a23ac63908e9002655880088cff231c4f7467590ae217c1cb4629853e18a20d3c907034e24120afcae700ba2b9c286813102be09ba338c861047a052c572417f8c8205fc336462985720a52308c03d005d1796574858f0ec515862a085310a5d14b62f58ae704d62b8a034c26f00d21c6a03cc49109320ad403c81ca89d32ad43a9438d8a8a2bda194c54d0a5d0b3604f8082855309943ca400f801e092c5724257955e00220bdc38f071a1452035c42d1e2d009617082dd0f95003e007867115cd003e0078b3b15ce102c572400f95ce003c57587ef0ca2104457683e1004a0b8416e8ae90a7e2a7415382570f8e0e041c484e9006e081c0d7825d00d608f2012c00f0fde2bb40128a4b0a1e13b4572817b153a2ba20bdc14b0cee14fc1544025801e1fbc57680250fde003c57681e30f760b34574402595d61eec11e825d0ca20f845748ae50f76104c571853f059a0094252811d0a421d1c2968a3b008e05ec19445039e063c4a0eacd1f03aa3482276c127094a0dba194c4cf12110b4e6ba88191aed05ee208840514ca299c55a8a2d0a02131417682ef0ab62ba429f8a9d0b2a02340bd42cd8a7e2a7433b82a98e8a1fca012c53f153a1d14399400f95ce003a010c1970e8d003e01087910f722bac3f783e10ca210442028aed0ee6108c17d82fd001e009212bc4ed03fd0826046853b06cd07fe29e859482f7145424c838d00d21f142184025956a156c572840b029609740bd850f0d8900865748aeb004a2b94205825d02962bb451d87ef0ca2104c5718411080a108c3b983e1001e17940ff86f90a1e148c29286c50b2a008404682a883ff09740bd87b9099e148c292892f0b2a0afc046851482f70974572814b0ab6145c33f8189023a20740f0832b125e0afc3ef86af0a2905ae73a81699d123a7a012caeb0fde19443b98ae9001e17942fc8d4b0bd238646b0841318fa10442028d9f15da38b41f0817b18ae34dc7558e591b162b9467a879f0816052c0e3825104020974363822d0d021b246968d290d9a350c69f82771ab235546b68d691b0635fc6cb8d9305860a4434982d30dca389471c8e4f1cca1b9c012850f1a1619ec26886990d420b347108e351c9639840b58e7b0a1e293c12e8ae502963bbc3c2850308463af47708ab71552156c7408e8d0de61c6437a8eb50df60bdc7748ef704ae1b140238021007e05a453f8a111e9219d20b4c1ff15160ca40b485230b8e1dbc08f80850cee15820b5c7b90a46149436280210c21009672c8aeb0fde1dcc2f48e2d1c32362c6cf8d6115d217e46a58d3715da2b943cf81c70d8e1b24366827719ea09441168d2d1a8635646b68d831b2e0b0c34986e502f619442098c7d18ae08043408d291a7e35546b48d7f1b260a441698e251c72393c73286e70296102c777800f0bca2b8c211816b02f62bac328841318fa315c572879f0402102c3b98e2d08460f847558ab70ab63a0428b867f041200947a4420995ca052c3a380470bd238646c58d9f1ac22ba42fc8d4b1a6e1e7c0e386c70d921b3413b8cf504a208b46968d431ab235b46c18d9705861a4c37286811a5234fc6aa8d691afe364c14882d31c4a38e47278e650dce1e1475e8ee104122b9457485e91c321dfc3b785bf0656169c71086290cd638d408f8e4b0312398427286748413082433d8d0a82d71ee42928d0b0a2e19ec33f816b0e8e011c267876e8d8b2b943a3818f0932) (ReplayFast.packedGroup 6 0x1c9c4dac11d030d26c6575841707cd26be575857d0c250b2662b8ae318fa1b0c16442c198ae0b024d6c6451c7126ae57583f50ca1239647288e7039126a60d780a3074d0b0616082010d8631fa1f5c40f07d5269e3a4828c8fa72b9401c87d2808f011c022890a933f2bb40e582a506b920ee2ac883a90db21b41a8899f039526861dd809b0cf1267e27382d49337108c49448899c9e06d47208e43127a38844a08889132f0a446bf8d9293270cec468498f913a3bca1d4c3a9074d262e27b88d087532d4c1d4497d82d62272468c3510f2a0eb404d81ca8f832bb408e84a508bd1e162fd88d08c3b046c23044b38702016c1c4412f825e045210ac90309661e143e082150c3a3aca148c90305210b9648182e48b7b240c2de42c392060b0a368c9030da109de48182768597240c165428f92060a3a171c90305c525ee5768539086a19224bbc1cb06a20a841c3497195da06bc08d897092e7156404e83aa92e32bb43a084e706fd25ae19c82ad0529259e4e98a4b1459258e1d683ab08460afc497495d84ca08e22c8c059005d14de1c4838505421642299c5330a6e236a4a9cae312a30294447449d826212724a5c3b1009e0e9a4a4c54b0ab62a421f5c3f1066e0faa4a3c3310a5a1cea4a2ca9d12aa2a324a1cae300be1e9a49fc65b1096210a3f1cd830bda17e43f14857847a130442b4827904e2ba249ece411296390a493c4711dfd2486230811e80ef01dc324487d8c521902318c13110f9178631885e0923b1c2414644bd8f9e12f4515491991922a2248bc53f0a722a42489cae704ca05841ad490f814a104c1d346d78dae176c34149039b4218a46cf422d845a342c68948f99cb2232472b48f59e1e129c78848f38cbe1d0a478cae9153a18ac08f884b0c8123b62bc83410c25146e29f851b1521198e46085f1039102a604880a9070d02ce05980af070d0abe15782948cc3198433181c891b707140e08af68c33188430c48d995c6104c134456b8ad6143415e8b5f0925235e67a868115ca34a469581c71a1219ea46ac24b0983130411e48d395d6105c3e683e291a305fc0ec48cf90ea196c31648cd84e6099440048cb9596171443a865b1085109e4cd842691930d3457546cf9e26170a365c6cf0d9635d46bb8d6d167e35820acc68702b21a12380c6610cc6098237dcc7d18ae08022b9c8e7126e29142f8877c86030c042b945bf86021bea148c2910b7d08b61168d2e8ae715cc38046578ae63be22f7c4b31d363aca172c2e50f8208543c2865685af17bc3e082d71c5521862f78e268c8b17bc71244b38966191217bceb705ed18a64308ae88bbf2a742ef433f85ce0cfc314486b86922baa396c72d15c92086575840f05b20f9a3eec15d104119c642586708f6f23943ee4751881e1eda307c65b10d61afc307471d8afa1d42311c6230e391cae21b82bb0e551e2e02c878a918b07ac1a5851884af271412b429d886e0d1c15d829c8c5f026405884928c3718bc30d871c8d031ad4340435384e621d41a948bd866e103c15e83ae91770cdc3c648b98846194245bca9d151d22ce55b8a8e915f176c48548ab9d6a0bda1abc9df06ad22a602e802e914f2bb4275849f0c9122964aa8a9d0f0121e64aa88789147274c363487984c221e2194c1ed065121e654e887891431c8c3928441035d037e57180dd1622037a37ac6f50df51e2e0a6878a913f3a7c44ec6451d6212ca0ebcd1f03ae348206dcae300be036a44dc875108522666498c9101e61b0c57147a19d1a1e8417b48979c822d4472147158e2a0b9244ac74913ae288a449c8df147628b2448c8c70645062e572818b161e06223b3c63d0ecd223e571826701b905560a98155035d22366b085f91ad235fa445c501092e2d2443d402d805a13222d9c5b315cd126624880ab093117b66c285ed1ac235a23cdc33b0aa2153a169c2d30f360762444cd75104e35da442cae50496061208fc11f15c9220e050864a910315cc77b487f857a19ca43ec501092121ee280849890e30a944384879956e2a4a439c3ad168a0eaa438c389162e0e0a436c2a5039521a643a87fc90cb02941d64863909618ac342485d953a2a4a1e2c003078a072a42dca9d0c81207e028881e90b32b9c0db8b110371215e139880280f701ec103485584ea09ba429c11b15d9213e572811f030d15d6427818487a709fc02580d6823f047c57641a3907e09a42ba81ca827b04f40d183d290a317a4725455d8a9a1574548484d95d60fd41a2877290932ad4544483f95c6039404d80dc907702941d345698d7615a241cc32d054e2bb2039c18300e60612074c0e901d62bda14dc33905760a6a3efc0b303951f1677f87050e1e105414c8f071e2e16ec3588487159a1f123e9c1550305126e57583110c250b165738127037e06da037c491093601bc16247c7936626ec57c47c389021f7c33242518f0a342c5738ae519ea071c1288d131a510a6614c87c28f070a643c146f58f8e1bd2172c7d30f8e0b922d7c2990b5d12ce3e384b28d6b1e1435a45bd8f8216f22dfc7c10b7d17be3e085ee8db71f0436d48358f0a0942108c2150f0a0842116c785045916de10a87c10f0a16dc74242cb8f0a1f0410a82ca851f08543c287c1051d1a6e3c282150d35130e3c282150985185e10a87c10f0a185a171c2150f0a1f041718e5c8cfb)))) (q (q (ReplayFast.packedGroup 6 0x108c01183e2852f0a5c4b544bd947612f219fc437067d1f763ee8ae68f6f25643db460f8c1e2b8a395c3390e550a1e08f828688cb119457649ab868226aa596c94f129a1e92513c5c511ca289a594c70910d12c9e1a083f50ee521a631f88688e272b8c63e86c30e252c963be878900c2108c06b4a1f85c2287a591c14d029206ba50fc14d143d27d64fa8f1096432bac1a48ad8963f35fc34e428386820a0a4e4c8c713912c7609d81c88c6b18d43274b1b89a21a524e6c57d13992c6678986cf8b7616bc3674b1791023bcc7838f031e2e3c4c2dd8486939b07b44e647998f3217120b4c16905ed2c2e0c48b0b030d09461288a3c91af235c51e4b13869215f45364af384c22bca14cc88105312c0e0468b029623278421a8af293f31c9c264415395ca092c0a989f881ab17e46bf40cf81aa033c57b4b0f95922a2a586cae71a16071c1654ac395d60cdc42fc3f107cd13f65618a3510be13f2584cae50496052c28b87f2960f206c3084b05856a19ca562c5690b361a2a3f3c6e91d1a2b1237dc6fb05821eec63447b1882a1f9a204c67307621ec42118408960714c457f45ff992603e46484487885216bc20a85ff059e121c12d4b01880a2bda57fcaed0c922c942314afd857e078c195892a95eb13bc29a8af495f709ac1224af587f609542ca49f1829227c2311c6390c4503f645a8933121503ee07d80fc8fb31d242e288e50fb12bce5658a1286672ba419986750cd92bc62c2857d153a2a2a577c40f0eea12ba10dcb7b04310086572814b04360082570c7550d192b7e3a38aec83df05240f74add88260f9a432c41310c92b6e21187a695b3104c3284a5f8382297a56bc6571e0d2b5632d89eb0b992b4e123824494db29b4575446588ca2d8422f414182821a12555ccf515ca2b9c68581c715552906572824b006121464288a4095a338d455c40e981d22b8a550c41315412b3e19b82070cf100c6572804500612b3619b820707612b263108260958b3a8c37a88ab11021f12560cd9705852afe6948a3c8e5f206c39749a9850226a255cce4b14812ab60228884955719ec2684aa39cea3a22055c0ab03952a8605083a68edf26dc3b74a9f89a2355a54cc629044a0e5254acae318fa1b0c25b4a7f8e5a072a53bc4d10d3129ce19b83510b1129b620985cc94b718cc52d47e78fce16bc535c5ff090d29a67118e3494cf0cdc1f340cd8d321a8205ec0bd019a0622532c483152528266ab8d61111a35a4504458987620eb415885888523364c14847df8762252c3ef47f598d22b8c63e86c30d3518162dd87f481fb03f457b42b7814a181214ac2b7052916f61e08097075d16e62dc85bc94c7028406b476f86561dba1f4c3e915d5298673b8e8909763a7a52fc2530309297604d80de863719840e485f106352946336866b0c52294237fc6eb0dfe269a0f7c1ef13e1162e2c583328f532a743d446ad93a62b2c559885c8d4b1a943564a13953a2a2a4e4c5630b1923e61308586872318f45ab83908de31924232853f142503a6074821682830504344463d937a0f8230cc63d0c31155e21184130aad0e464de83908a8f1c1444085468d9f10a42ff88f88c87272432145578de2155a2a3cf071de63c5c78186cf0fe90f1674a8e9707920f142a346218c4211d252dc121023215a430a8b730de11dbe3b785db0b551fae20987ea904b23244124a598cea23ec1ca4a55956a1ee2529c5e3030518b631681d8851f0a3c3564a51823e06224a3c32b128d29364958b73125d292673b8e888e8717c43a14a47848e27de12e823c8f93091c3e4490389761c5247cc415090e1f9a358c6b1090d14c6298853515ed0b8e1718aea842b23e469b8c5704290b9647c8c571a6e0b923e2c9f70f891fde4fb87f6902b34dc62b8814853327dc14c478393ee1e0a356c8f90d591b9e47c86e6896b23e425a421198ae08422dbc8f918ae34dc48185b6851f315c69b828e8d37315c69b869a8987315c69b84c28c2f23e469b8c571206185a33ecc570cf916e662b8d370b710b4662b8d3705a1080662b820089a334dc26844b79a6e315c25b46c99a6e1b22005cd370016351c6af471391f234dc62b89030e2510564fb8414890f27dc2434a4191f2398251fcd371a8528f669b8d3e947323e47324a37936e178c342462d917e1cec5b9892a8997132c3164a33938e17ac3c74a2b86561df22c6c9c70be22492199c58d06660e5a514c41707311dee405877a8c9b046c32649218cda19bc29f8920943f00f42c84a13823e1902171c413095d0b2e69b88f918ae0b2c356889705c51fd64fb86b30fe928363e58720941336046a68698940f0cec48c46318ab218c2501c5430aa6236a500c6990d3b1a7414849f995ca01144fc460d93a618324feca3b144927ee030826e93f32b9408d803189e2060a014c0290062132220ec41d0b41225e44b8e2c93ef3d6c2ad8f5c8bdb35bc2f6439b95d224cc49c832b0c4a0e6c346479d9596274c548468d8d122db4346419995d6196c3ce83e2832706640c949f382a22b9a1cdc641073619b24f8c11b025527b657583f907c127ae2098ae293d3220478346a18d4216f2024c04915c9020e051833d0105279e35b871493b722fc49549d5875e2c7c1d849d1810e0e0a4e7c2a708bd0aa62c082a8939b099c11f49c595d60f9c5a786509373) (q (ReplayFast.packedGroup 6 0x163678f84d3098a285450884ab952214fc4cf436195d63c7c17488e70b1a285c32c413783b6042c5758f1f0b0225845d0895f15c618fc25588e305d20bb426c858d0be2271c5228a4f142e28545088ae7125a04dc499893512720d8411c8ae90b8e1f2c3bd8a91100221bc2e944ab95d63c7c2c084ab15c63c7c4758a170cb10d8657189c704e609942cc817d06c123ae57188eb081e2baa475c8eb0b19272652589c8965f09cc132835888c70a7c231402b837200ac1374941928206ce59781b297db0eec1c249b187ea26c25f5c08911052fa63d2873697cf3a3c37986f50e0a1c3c12d86b10b762be678b8f07110222ac25d8ea2945328a457549a588262baa4cec1570a021c9c135812d00a206f22bcc99d134a2be21fec3fd0a7a0a9c1c4435d8af22baa151caed03960a8c1ae42f78e3222ac77f8eef11023c1c576870d085a0bda5f2c0d50521195653587170caa16ba5f1c70505ed21ee0e584e710f52f86750889c90b7216c5744bdf95ce053c280879517bb16c45edcae70e4e072c093885897b304c413a820c97af1c9c0dc4bd580c2249229bc7290a6d187630e8aec94bf06fc0e18727056a297a5e9c1b7026613cc4a7c8750ff9253620081fe84e3253c4a68270965b2ba43368b2d0f09016e314824b0d09010602d80410759012e032804b07591dde573814b0eed2f466aa8d6f0fc52f3e00c801301360d441d64bcd8082013c1c1433986720aec3394bcb8c5626dc4ba4bc9854e0e2a5e3c55907652f1651d81889787103c15e894a81b32b8c04d867900ca036252fc7df0a29035616086b51a262afc6ab84b701aa2ba2318ca5f15c9111e15d84470c612f0615d883a89332b9c0dc84990e4d2efe571841712851ef643a87bc919f2b8c3aa88ce8d0f23ec3434a5d95c6104c38d80a101bd22be49c88ae828b051439b469d89861a72072cae301ca2972585cb0b15c92ef606180c503052eee20c840711b51a960d7871b0b21075670c86a4839b347c6908ae703aa0732353c0a70d4e035a5dbc8df14962eda5dcc1c300aa13ca4aec7cb12b926d657283510e5226d25dbc8c7138e24925dac7410a2907fe27781fe976715bc2bb8af697630d0448c4baf91be28ec2728966975b099c3e5823e82cb174c0b240f595c6139c046805104c603d413f419995d60ba40cc4ba595d6104c4e246059dfe181227fc4e509fd253e3d2894f04e101de03b8460967309ac59c45cb8266172a4a0c27312810d1e43a8842852b0d1c14a4b17896a1ba23bbc8db0371097612e877693eb1e94401449d8ab20af424e44db82c2160426d41cd839a072a32ac42d1e25140e77f842d0a05059632a8af882bb05940ae4941826609ba43dc12710f510762a4841c85ef3a045308719113a0bdc58b493d93ea3c3a0aec15d035d1d4649c875085b7352c6aa82db15d11b865478ba515150b4e71686e50dc23904721893d1c72250432282d3175735fc1614ba98d320b04555472f8e5e06ba5d1c40501192ca655e8b28944f2b2c4ee89df144d2d0e3228b42973b01841be4b9b92b6232a5cccae304d6298a5cbc83d1082288a2edc5db0d7a1a1a431c65f10c504de5718875026d2e564ad89590b8a2e125c9c63f100121e65658878971f02ec46d4b8d87de10144e2492192422ba25c5c5db0d0d2e2655a879c970f2a1c5428a22970b2a1c5428600970700545c14b5785de2d5a5c1c013002e1fca5c0ce4f0dcd2dfe3fa89038d4217e457445b78b6e240a5bccae90d362de25bec6290a3d2de62fc86a0920324045164aad955a2b9243ec747109e21f25bbc6290c5619025bac743047d0a56173829496e307cc11f46a59c5a17a43524b6f80760e9a5b5c0050ef52da6575871b05c52d9e1f7808c90430fe44104b65852222366aa888c91472ad44514b6394c606ba5b0c8df0edd2d7620989c4819b358406642cf814219e212dc2cf04b52d6e1ca85db0c592d662e38afa96af0bb45aa444988922ba2490c62b109624825aac5c70b911a762fc869c96a7220c38d473b86561cec2f5833096a33a7c17b4847908e1a225a7c15711a92d364308e38889318ac425817e8627112c224831311051a566498513192119be3bd866e85b71a5406a42c7858e0b6a5a3c84f0c810c6e4468290826f2b8c31f89c7026e0c6a431c9b70baa218a57dc24b02962bea5a2c2010cf52d0e71c8b419c9e28f259fc3f107c109060a582409673171c2eb40cd95d2352c2fc80cc966f386452c4b358676081c1d64b0396062bb23dbc8c10f6d2bbe7478ea2957701442734a5b814a037a321cabb0c8529662e085e91571121e7898486947305cc26446198cba1862302c65715da3c1c2168f170e1a18124ebcaeb081e12ba470c8f714b114de1ff85368e872bac59e8aee8dff296c57146d193ae1bfa32cc8e10cb21d0a16bc6d105ad09de13b82d68db71b4436d441584ee1b6a167c415059d0b1e20a82c68dcf28e43734a3f947239ea51eca391cf108b61168a3e8587366416149639a5628f21f5c2d907d521ce4398962935726ac5754b27964e2baa141c28315d52b6656c8aea94c7298c57148ed91da2baa467c8cf15c51f0e1dd8559066e103c04e82bd0765043e08781110f852cce219814f09ca1aba178c8e305e111364f0844c96272c4c57541ef888607ba57ac56715e92cc630f847492d7) (ReplayFast.packedGroup 6 0x35c0308a4b12550576574883d106e2d3c4208849156a2a4448c865b15c62bb4135865f02ba2bac1fa8ad882bb055c187814309ca2bac41784e9123a04f40e4839d033e27ac20989bd0cce22bc2098001101a169c28486930bc6046c3a3815d0e52028433c46678e6e029c06e86670656189436a86690d06047c52946678cce1a4a21ec1af087a1932485c8fb0d05199e485811f0cce19a248ec709123a1f544014b5f837e04740c64b4f8b022baa57cc53f0a3a2a422d4c9390b511bf637e8aea8f0739d474786f30dea1c1457c8782965f274c5258a228213043408487ef93a6292c3f74b1d890a09ba585cab315112c0644e84bb1d3d2b6e576843509ff2bb40e584e709fd29d609981310ff9299657289f30e8e1ca45734a5b93ba09842f8880888d7295c2354a4380c20b1250bcaed09ca13da4b5c06112d6249250ac61f0d1911ae4e5846a8ff32b9c28087f886c30d8448649fb857e231c4ea49eb8cb627ac4e249d195ca04740df8b0a806700cc0d749cf9046284a4e4c39d0afd1abe0a786ae8633108c18c837c93830d742a7472f8c52212c11d46a5845a20d467a469d8d3a2ba2168c2810e5d035616880d482bb057435249bb85a22f924d9c57b16d119be3378ae8936304244e44809821220224d3c4e515d9267e5dc8ae6933323245d2449d8a1a12724bfcb8d15d5253643a893e8d5b2554356491595222e84545479384aa2532353c2730d4d190e175879289fb2a6c27e4619910e190a2e7c9570c310f964de83e488db11b474a44dd96022b32088c10d02222acc26e430d95ce052c409430b8a7e173c5af89ce85632b9c186830b05621c9c0db48478d7e211a3a6ca430e990ade15b8ae285332bb477782989227296c57149098e4e2c2a483cae304ea201a479c5590a2d23b61a889d491cf174c532480795c6029446c418183022b923e3c1e303a511164cc89c108891e1e2c08b4e8dfb1c6c476465385d226c22fdc1791639168e030835a8b330fcc1f688da8b1b0fcc1f6808c8abb108c4e244ff854a2bfa0acc8fb065623dc0ac446d9d2e0f243c3441995d6160430943838bf62ba20b8cae704d616c2032c98300c902ce575858101650596030892c826f2b8c20b805f07a501960328ae681c310cc2c082e909fd02ce1748a2880cb2ba45758f1f026e0ba4070839d11c6058428085811742106409986fd02e211b403285a70656233433886250cd10196070839d083204cc5758f1f026e0b7c17481df0e36134c26288e302c214044b082610b0225545d088c900ca3c7c2808161026e238c57582e9083204cc070839d0dfa11b438481df0e36134c4b0826112aa2e84464806104de06dc13588cd0a5a2b8c3bd8a4d000a2854445897901661204576891715ca059439489d081672bb4253865280cb24b43be8423138e22e450a8a0515c626f4135890d15ca00ac2408aed0b66245c4cf8bcd010e03740328382815302cc0548496898f0fd4044838088db18fc31b897f15c60cac13589fb125910665758f1f026e0b7c17480e1073a077c38d84d3098a0bbc17688e312c209845d0898715ca3c7c0b08581165e16340ba846d1e3e05842808ae50b66160408f86eb15da0dfc25184c7142a281448b846109021064572887515c616c40e581e1065624345b68908883308e44ae81f308321ffa263c55d10ea2b8c2d881cb03c2024c19584c70ef911b61ac846d12ba2b8c565893e8b1b3c7c0b08581134e0a3450b855c8af305b41bf455d8472257401d87ff0b4e1df452684c7925e018456d446d84d60d644038131175a1f2c04f88110faa2b2c2ae820c88331f54548413795d63c7c2c0813686c32db448441658e4e2b9209bcf1f15da2ccc57240e195d63c7c2c088f31e3e23244aa8aeb026e0c3c47381db0b022e8417484cd09b2131426983610b3217543e38061027204ec4898ae704d61f7413781b109921c6c09980e115d219c420c8aeb1e3e160409b82e90f8e2b9c1358599119225540ed830f09b2131426985d5027601843ee871b1742239c1b08913099a06c4264826f026603845748671027228645388aed0b1a05943cb80370076035c263842307a224bc21885a700ca168c273846c883310645658843145e21dc4338ae5146228d42d88165152e174c1cb857888333c7c2c0826b0f2e08f401d80d7080e1064572824d02da0aac46d45fb8c4a17ea479cf1f15ce2b945998aec8af326fc497446d823e0dfa0b2cae909fa2bb4421846d10ee219c57480370076035c21183d1125e10c449a89370b4e0e6c2bc819302c916360e18ae488db2bb4122846d02da2b92236c37f09ce021c049864a81c33c7c502891508da24244de89b3137612045748f1f149e291413582ed0b02232433887a50ffe029c070858d14ea171c479866c8b1b3c7c5088a1515221634043832c91e7089432547c7826e3c7c57584d905da076c2c0896112be202447589871e3e1364266813717422324575830f11ce0ba42ea8ae70b02257c4b0880915d21f1c3ff813310b2076c17687970b8e09ac11e84d3098a241c78f8aeb061e160450a8a11140a2a4429f8ae502da09341558461177612044798650920f260449248f3937a2412404c8e70b8a23ca3e3cf1f0b4e2024407877d140a291452787c7120d23ae13387cb047116664648aeb1e3e16041fa8ad9026d))) (q (q (ReplayFast.packedGroup 6 0x2b4e573805f0a1a02b2457c9b7115d247e47182e915ce0cac19880611726247c39d8ae308262b4c5cc871a9727238c174832b149624ba569c8e305d20cac1988061128e1f723b6c3cd0796236a00ac14f003a006400a850117b51a2e176872a825304a42528494825f1f2c09781ae8b071db43454381858e160c12d40cf87020e1c05c80ce904f238c1f341238246209a55dc955116d0d661ac8869014e2efa4d5ca1f035d24161f88aea836706cc137483f890224123e3cab717250d960a58364875f0ebc33980a70ab61ff2288cbd115810496573814b0249103629f8af9081a1ee21bec9bd0ee50c76030831d06f9039e57184a3094a039c2098217107e2aea12fc25f15a51076288841c8087010c57246e38f8e11b236fc6df0dc6225c71c49938a96264a21ec9ab18fa080446b843d15552ee66a58bd083fb07f410180d6975b0b0433d46b98c7e271c35c4ba5826226524d5cb3d174a0b0463488551355031e0638216974b235c21e8aaa90ab104c57540ad95ce04c442a4091812202b41d84ba19a262afa5c6c513058510f65748d4b05b607b421e46538ca62baa5b6c0890c9501e6015807903712da600d801d002e2bb429c8ada848307b412044098ce610245714b5d96ba2baa5b3c58105092d3e1fd8b6692a32b8c209895096732b2c5444b1d93a621ea58acd6d1b052b4671685e915a129ce2d98ae494af05c45ed447988f211fc1374a5390ce210a4c1cacb130523b619b88ec930717144c1468f8c561a3a517c56913f9286623e8b1c824b04940df81ba8543001400e8017066e0fc415089770bba2ba4112853f109605fc2b4868c9403237c39d41bd823e06020aec5eb02b9061602a81c30379010e02181c3030927f64258912932b265457349eb943228744a649d990ea18fc0be49c195ce017c4cecae7025a2656286826e8c6b278425f89fc8c4f189c31a498580c21f3c137418b91b6062a4c1c563165d25e62078a728a37156c28d494395ca13c4572872d0e520d440218746821f2764461810e92271894346490b95ce070c3a380270991236629c8320911f1d2c32c463b93be09841ce863a911b21ec574842504c121ee29f8539122920be77788808aa314e419d85510a5d1c8e15385d8852b0a7c14a46d5866e1d1231ac6bb132a18d20c1ca3703051816455889d06021812341c27310ea102a333c5390f6519360458bec8c93072c393803f110914de29b8184835b24940d6892c8c5b108c4e2461d8396145c57643218a960c822cac3410e45162e096836e8af71ce43a984cf0c5906ee57381b9162a06ea2a7c5c70a5d144e0f6850995d2352c446424f849e1652071caeb08262b0a069cae9153a18ac336407d80fa034c0718af689eb0ad41db83aa89bf0fd41e3449b83e219320b3caeb0b0213d40b381eb0e36126a26acaed054a128c378444b8ed20caa21ecd610bf22802203c54b06761e521b6c09f15cd0cd657180a111b10c4e3b4878e8127021c049864a833313dc27f40b3948a293c3d2409f95da02cc1898b3311c610cc04f8501106e2104276865b0cbe19740cc8ae315d609ac2098261087a0cd45718413066e07844d083d3130a26044c3898300c205f4203433586da156c28d84ff002e0cd221ec65f15da02cc189865d16662bac130865b15c6104c19b82ef05da21043ab836d179e20642e389c0880f0cac496436d8866145c571841304d621ec19ac99d00a2298c38d431f886614042768ae30a2e21ec0738051042d0c4e2c08aea861f1cd40d0c2b50efd067e177878a827b0b7c26d40b791b6062204fc09f046a07a40f58aeb0e362ccc576409f813e1604575409f95da02cc32d8ae315d609e40ab8265048a091c126813d026204542198b330e36027c05b808d111504f6098815715da045409e858115d504f65998aeb05de0c42059c0b30af604f40f68aeb033e0bbc0d0831f15da15442a740b795d62b8c20389c5016e223a0f7c40707da27120d0c1ef15d9067e059857b0cb60b8c571413d8cb602cc571813d03e607c44d9415d92720cc209ec65f0cba135409e8837157a02cc571826b15d21da43a98aeb0cbe1974576815d05d20cac471819f0e121ff40538a4b1649067e09e8abd016615ec463843b09ca21040e48917068214bc1ce810f08e619220aec57b1665050e4e18be8827b02cc09e853915d904f6059865b15c62bac2bd82e305da055c1778b39048e171c19d89eb027a0bbc1f6833b07720d8c1af8b53062614bc2a484df0c3904f65758413067615ec09e844b0a9614ba09ec9b30142152c1d640b393a602cc32d8ae281672d3c059826515d6055c09e824502ce07ac38d841307c504f632d8223169e02cc5748aeb105e210420980a512860adc489875900c2050c059865b15d6104c13288071082044419b813c828715540ef828113d60e644718b53044a0d8c0ae89fb122a2c2c54d8a97130225e44c38331124a24dc52b85130b160cd4327814282bb077c20982b705020994403813c82871bac195413d95da13942ac8433131502ce5768aeb169e20bc41b883d1082055c55a8849152224640a1865b15c609ac059815d0496088c574865f09d2247409e81c9000206844f5841307320bbc0cf89bd15c604cc21e80a114962b8c20980d701ba0184495832b0c4a1b544858a2e833f0db440180a70b4e) (ReplayFast.packedGroup 6 0x35606a869c864722fc191427b884209ea1e2c33b11b10e8e221849a82930cf45f54115829204521bcc9570bc10d2e2658ae2863b1f3c18e43198696220a17fc95b0c41005600a8ae68217042c4d8410d821a202211dc7cf0631048e08b8122836b094435281b504762aaa16dc82315e10b0e2c28aea829b1a941288d5b029a0b0c16d8aeb15da054c17f42c382ae0b5c28482c285ff020c40d80e285b71a94128814d18fa080455581b505ae0b6c16142f592c21d9a168c6cb05a10b9e560827685a3144413b429184021ad211dc201129a31fa0dacd5b1aae17b20bac1310ad5055e6b085f9162905360058d5b0d9503362788b5e816b0e7440c40919596274c424404995ce2b940248ae3016a02441ae80cd15d6104c4648b67138a0bb41778ae916b2171c431882303be0de45a940cd96e21e5c0f889b2812302d467a8835045a002c0248c7f0402235c6ad86cb12aa2bac571841315ca2a147558e81173e232478f809115ce2e7c5428a8712922a144ac895b029a237c3f740919b1627340ab857d16263584716823f05c638646b685250a56148c21e851311c617a420a87e31c422ba416186e51c6a19145738aab157206d428f814b0096033451f86e70c52075474680d30c560e0c37987191016216c3b78aed1156047c51d88f506023bbc233846117c6249c0488bdc829b2bb421a8049016a25545758ae308262b944648b950f9e13b40ba82bb029a012c30e417595da10d42768ae30826252c30e814b0b61053657184130b6201440a4814d16c5055e575857d16e902d60248ae304d62b9a024c04912b2256c2e28a85129a2ba202dc18f06dd012605a8aeb0afa275c0ba8ae9016a016c5728ae70296012454088c914962e140bc8a4b15d615f41d183990f7e055a0bacd8b19ea20d4116800b15ca2bac2be8ae70df6235c6ad86cb02ea386420a80b500b63c7c0a58a851d56255474083a313ae14247168d4b052217a45e88aab1c421b9456080cd0c8a075452c81b51cee28fc3738e891d1a3a9437988ab06020bda0bacae9016a2b945738049173e2324575857d0296291c1cc83e9080a10441fb82ff0c56052c0ef857d02ea18a4397867103e614ac168803d0c2206543a38aec82eb1904576811f09e2023423240b595d233d441a822d15ca2bac2be8ae70df6235c6ad8d4b17a2002c3658d8b15820b5c0a583a30a120a4443086df1aaa35846b4805b1e3e01240ef8a81150a3aac4aa8e81173e232477784a515da2b9457388e300b601245438a8512aa23240ba86eb170e1f3c21a88e3144a28ec5768aeb0afa052c52380b50b9a0b8416e84050822171c315872f047e08ec2b0824d04ba236c046864705ea1bc205acaeb0afa052c1d186fb1b16291c67a8835045a235c6ad8d4b17a2002c3658ac105ae142414888610dbe386471081b50dce3bbc57688e31e3e2bac2be8eab1d022cbc55584ed019a152c1e28a590dd228fc37a8e8d05ee075420782eb05ce1dcc20d878d0f5a153c24f80b50a61129625281f30e86206c7168e190bd238e471088891a162aac71a86e7019a2ae40ea8a3f14c23a3444e86f30e323bcc37a88ab05ee22043848a4b1e121efc386865502ae1d942fc8d4b038e362c63486c30c5616dc3208b7d18f912965bb823a80b72bac2be88c900b60bbc17685c711b22bb202dcae715ca269c575857d00b61aba0abc8df0d8a1d44042c21b0af5016e21d8aec80932bac2be8955119225645cf8a8515022b944118be502ae256c2b18ae71a16362c1288cf50df619ec0e384d114120a446b08835045a356c6b687e30586218400586cb05ae1b7c02d82e318fa17c47558085119225544ac8b9f15022b944118be512b6158c5738aeb0afa016c0a5854b03b627b4576843509e20a7457485c70a9e18ac2b08535073218f43978405082219041ca88db0092213a042ce19136e175471080fd036a1b9c57480cd0c562b1434184a90bca167202dc05b0296152c0ed8aeb0afa17241258b5508161d742958523057602141368aff15da2bd45c184a5011a10143ef405b95d6052c2cd8ae90c56016c5ab4ac58d8631a478f8d611b163a0470c89b70baa296407e8a3f1dde3a343798ae91a962fb437a85f90c562dec1658ac504320bda5abcae90c5615f411d835303e607c42f2881b136e175407e8ac4822b04b408a415797ca208c5728a81173e25645758b5702ae076c2be827315ce2ba42cd862b17de0bb42e3805b04852fbe5998aec96af2bac2be8b5715da2ccc5734b5782ae15f447182df16ae26dc2ea80fd17db2ba431585e51589016e4db85d500b52f96575857d15ca2b9c0a583a292072ba4315885a8987130c4814bcf8b7207523d0ce2d1c6a214214cceef0dda1bd43d08298979b0d24194494195fe2b9242ecae704e604cc4a040af815e119a410c57d164d1686411885c8ae32f3432d8ae28a932084575427b84f615242b885a08acf2bac2b383f30ca117ce44c85ff0be616b232acaed1dde3bcc03585bb0852195412d4bcd979a2b2c46f883d165d2f362a58aeb06ba0b8c576853906760bbc1ae843b05da153a5ddc3b710e1294e57584130ba1141628285a088c7118c5764095810e02541a181eb0c950c861a48320908b21145294b9390ea1ce2546c1c715cd1e6e1ae879a81bf156c2a58a8c80972b8c04d804b01bd)) (q (ReplayFast.packedGroup 6 0x4ec2e2839d0f211a9e5758aed065310d4194468595c609ac10b4681953a25544ba410993a62b2c40c8109139d0ba620782e88cf72ad42bd46458d821afc32242e985d20f8a306c061026606da0a2c80d028a27f22d2cc7d168a164658d86b4899b2b8c209847086f7103c0ee81af001a1f3432188a90c3e178c1bd8684891315fc46f8961091112fe55e8752897b048451744899596274c08887ee88e7292c5cb447195c609d43f644418bf22eaa20cc74913910e1624684890365035e571841701ae1f32194c3410a720ca21b3c481054e0d82192cab90ac5035e01d80d6853317cc5bc428d8fd20a3209ac4b3033103ee5a1829881ef0b7c3d640ed84c202d2075cb4d0649036671086fa818f00143c2406f90ea01ba062c207102d02fe06380c5018602fc532838481632bb429c84c9005206fc56d406f90662bac06c806f1596237c2c08b2e80df20cc0378ae515d6237c571841315da0364565827300c2085c1e98577046e15bc3ef84c9016203dc39389e1056a0a9428b82d50a862e3a074c06306cd02c619b8ae30826298c57684c9005206fc3948727056a0a94436877f15f20e2427f83d50e8218d4058859080df2b945758ae308262bb41398061153a01bc09d874902a2208c2648b110fca145c390872680df2bb4478862b15ca212c5758ae308260364565827300c2085c35383d3106e167c1138577046e15bc20d84c9038a070439382b500de03b407d81830a8612fc28b406f80c2085c3158ae310961064346813501d22ef407582610a8612f425f806e82eb15640ba428588e2119a07bcae309ce03dc07a41df850a183206cc87501b101a6266806881b316945658aeb04e6018446f8ae503be274c06c43a595c6104c052875881b318245768baf15c6104c5318337091e110450c84c90212206427b8729038619ec3bf80d90955077e572814b00c209cc5758ae30826298c5768ae50882342c0058c7f0522344c34084d10d9611cc70c81c703be33d45a28a9f0bda1b6c2d284c91066071c5658aed1cda3aac5758061074a2b8c20987ec874b35842fc8d691756144425a86dd15d62b8c209833713c21e9c32883d307da0fcc3938809074a145a36ec5f91ac23c7c576842d1dfe17a47a48eef1cda18044918e2d135a2d043c18ab91c6a38844308b1e88832ccc3ee871a852b110414a45a595ca2bac03082730b4918260a8814f165d16965b485a5029613222d2cae308260f4c393447395d62b8c19b8a6c83bf077c37381df050b2b2c02487a883bf21d4030827315d62bb4572883715c6104c53189b708e6077c21a854b0f2e2b8c10b83d301f21c9c27386090991077e27e8a9d1596219c1398ae30826298c10b86a701da1b742cf886304c22bcc54889cf050a100c0ef874914621c6c2d246098f5e2c8a239caeb15c6104c13980610c1211cc0638889026a2b64353834d0b3e2bca390c09b01ad1bee28986fa81072bac19b8082883326dc239408388321c8404181e90e3520be4178f0691132b8c0638b2090fb2bac19b8b3e90c3352c53b47839cda1e0a42ec41315d5216e2a58bde9033292c44a481596d61c9a404c1bf0386280c468413f827e2e2a12ac0cb086218c412a82068fd70a9c29c83888fc723bc480448f8916123c0d947df95ce052c39484c88f5b238c5258a228b3b1e8473a44bf93c212fc51d85a486d328ec1b445878b0e0124549432596820c942ce479b854e0c0a1a2c34515d50ece1a8833707651b8657284e513a10c7e54786e10ab60c7a3cbc4350a2d1a3e3a48a248aa3212c50a44fb87da0fcc2cc8af709f60d3a297c1571a9a2f42239c84b0d1d10ee3f58ae285c71c6c599410f95d60d0446e82e315da10ec57388c306ba0004572814f0f2e043c2e38a810876292c526893906ba15443b3857b15d1043e57685390002043c57f85c708e614ba397c225006e1cbc1ca479785de2bb41ae8b3285c72bac571835d00020b8c1778aed06ba171c1e2478d8e0627fc4f7476784e621d411c454f8a72153a0d8c50d03611d7e33686410ebe1a32157c1af06220aba3aec80110ba1ffa3a2ce8114c11c364af88188ac32e0437985608c93192457546fb96821674379c8971c69141e5758581081e0ba41f144db85d2141c26d46eb83da1e6a058c72702de0a94058845e8dcf2b2c30642c18582258c6858bac8dbf09ac11c42a38a420a8a0d9c1b315cd1ad657485f9132d15d62ba8b468d4b2b94278887c8d3b1db439346998d42073453b41b195ce017c13581b08d072b8c63e86c30cf91a0655f87db040119ee1ce8b0a8c93103c16c8ac28c8b174c2418a908c7b29dc3ed84a48c43070c0df89788c3b0cdc3d945f18e4e2c142f0c727077e0f0c46d45b1975a29da029c337078e1d1402981ca8a3b35a45d542018402258c6858b4485cf127c54f8a8d19e50b4636482d0854312a426586cb02ae0b9a00dc01b0541103628e840c84230a44108459d9ca228f22b1ce51147d158672886e68a6b393c51f453190c21b7a289c8611c75144632286de8a131a946ac44d18d4a356a005c6a5001508b61168d58899708b46ad44a9845a002a252c8150d31127e40a8d5685830b04340449b85821ad2100c2010d010ebe4ea83ae88cb052c324444392b22e6a0aac57d179904be0aa812e8837242c57243f780ba25aa185c30b15d9) (ReplayFast.packedGroup 6 0x2aa4467407b86f60454115899c8083200c053860d0e5219e2005c0290002246c16d807a800300a45758acb00de24fc32d816315ca01842f5800113a611ac52584fd11be1d3c33d82650ab2181c264848f03860cdc3ef80fb12e60eac0e580a716d219141a540019c5a00a45758d0b00162b2c037825109a21b2c57281c7127e058c67a80611e3e3a040d08c69175a2a7c2f680011cda12ec0638e190bd21b6c75586e5096a1ba402082650ab2181c0438aed1dde106c21686f501f62a5422089ad16823a3475188ab11021f147a4857d0a99010601481a1000212ec7408e6d1a16002c565806f04a213443658ae5038e33d46348bad153e17b40638e190db638b42f486e5096a1ba449f8eab15d6010419b816300c23c7c6b08d6915da3bbc220872b085a1bd44d68b411d1a3a8c45588810f8a3d242be854b095e10d41e283e90a9e1044202822b07e600bc26488db02ee05bc15540fb866e104c46840c780522bac1f8884b00de2b2c020893f02c601845728611066e04e406389e104c20a6c57681dd07c2085c0d740c7805206840008aeb008201bc565893f02c62bb41f88acb0036089c1f4404180522bac0d08001066e12ec7368d0b159601bc12884d115ca071c67a8c69175a2a7c2f685eb16e638b400586cb127e212c0b1813900c23a0447180411c3213f42f486db1d561b9425a80c704ca04c42ac84c90fbe0d645768087001203ec4f0826111e6187c598872714e20274596887281f7238c0148acb0e9e01bc5768b7300122b2c32d826500de24fc425816300c204c4137850b15ca1f7c26486070ab213f4575833701f62a5c57086f907aa0f441f982450406073a07dc4fd15d6212c565865b01f60f542be86f915222aa457040fb8ab22b2c13284fd00de24fc0b1854d048a2a441018aa90ff60eb442a88ce818f00a40d0800109763a047368d0b00162b2c12884d10d962b940e38cf518d22eb454f85ed0082386436d8e2d0bd21b9425a86e91d563bfc5758f1f1ac235a422089ad16823a3475188ab06022bb4777842d11021c143e28f071e923c5c2be83c50b7610f42148e2104b638d45358ab9061e16ba043c1c7153e3c7c1138d4b0a9a2c6c7a4844101f501065758acb00de2b94425813905ba0b840438041018e0982020cacb005201bc0d0893f02c62bac00080610bd6010457640c795da0774097408780522b2c037893f0e92212c09c808704c2187c5988a7d14e212b42f283090c81021e0148acb00de068457580010bd624fc0b1806115da01065a5833715ca212c153801b043a088c26487df022a070c0df86f90862176440d853f010e031c0e5401b854e2b9427883370cb6212c00d894300861cb437c83fd086217640e5853f0a76146c3208041023e1044202818a8003212c0378acb0cb62bac49f81630e9204e4030862b10461d4c000884b1596196c3158a9d11c613f44db868d108e1b04348852714b6161c3a7840280030e441ca86890bc61a4401785270b8a2bcc00085c70aa9068601482db11be01ee57583f5066e01bc5658ae5049617ac49f884b02c60184576807b034208940648a5b08ea02f4538869283430fd419b85eb15ca018403d86770342145c11287f30a7e1a4e002878485b701bc0148acb10962bac49f87490272208c3ac802915ca092c471869315d60b7417082da8eb31d4c1fa83e88ea72a74565857d161d1a4e4db884b159601bc09c8029127e1d2441181630c462b242e287d911622444478869285b7212c565806f027224fc3a48823153a2bac5648b0f05b6171c2aa453795ca011429b43c78782178205ecae50e661d1a03dcb8307ea0cdc57283c7086206fc08e89d1058a051c26480bd09de142c03d451795ca2e0c33b8bbb0f661c9c08e80b1058900c657284f113a21fcc01884550a2d11e615a84a30925068652181bf023a02c65e2879e805302c44648ae315d6104c4d0802915ca0184565806f109609ac0a588430f4e20c405386010f9e0d640b88bdb0fbe068453a4217846a045205dc29d135500a65768aeb15c602c4464841313422b940a88061005209ac5714029842e13240148729037e1c9c27388d1056a0a9416a85530a8611e405d88db0a7a13fa3a2c7cf11251cfe28d88d084ff352c2dc40b184fe2bac4e98acb109215f4058463583ba06bc429873e8a1f274451d86350a1e13b2187c50302d6263a13fcaed15c62bac2098745066e2684572814b00c22b2c135827f099200a40df872711a20c3c2a985430b311d16572814b153a2c443f2851715c62bac2098ae500c21e9c135809b0e4e1322091cd77024635d2187c337076e0c3c36a47218bd22d02373c5f91ac22a7c6b48b1f1a9629da2e0ce19166e17042b146dd8e8a227235fce6d0976279a353c33b07fe011427887eb170626d2339c4cb17722e322cacb6f0f990c4e35081d4827727641894139827604e44214555878a2bb22a6caed03da153421a859515d50d6603087cf036504fe45788b10aa902c657680b10676152c0378061078a15c40f684e90e8608ac57287df091e292c46f83b10ce6108c57186ff0e7502c62b886a715d604fc0378abd0ed212fc0308a4b11be0cac519878915c6108c135827f07a62b940a580b0827f212c0378abd0ed212fc1a08b2706fa04fc0ec884b00de2af44e98acb06b20bd4421870911be))))) (q (q (q (ReplayFast.packedGroup 6 0x1802058cab51596077c4e98917140e212c42187370ffa02fc3eb81330d1a06ec36c88148067212c57280310002143415e8aeb066e00cc4f0883115da0cfc0a5810d04c20dec08a812d045608d42b5849703761dcc2a981c10b1900ce57685f91ac233d441a84a90d9a00040188aeb0c923864572803304a2132c0ab86db038e342c207833710ea010463e8b45153e35a45d58511159624fc3a4810d029612ec755850d1e3e3a0421680b10ab6152c3ab851b0b423d247368eef096a1ba437a87c5110222ac7518e8d01b22c7c3fa824b07ea2eec326884d103a08bc53940b1867e2b2c43a893f0e92196c27e82bd10960a2c2b580a7026604b453a8615100a0a4c1bd8aa9156215a43aa8271119623944568a3106c1010615e850d00be09ac020403395da2b8c135805f02960cdc2868acb016209bc01982a5094611fc28d8afe80670cfc19b840f13420af42868aa10f2a15ac5918bdb025a1f3401940b1883e268452b404b922e2b94125814b17062b6c40e8919177501060d987df02660eba018c03114962ad44e98001159601045c48a9b11be1d343008b97106613a4058803114962b2c4e98001156a010448c8aed171214fc0258601106613a446f82511a1617a43a68e191d562a6c7778f4903be38b478f80c7172611ac50086a90285031e25d8e811cda17e46b08cf5106a12a436684cb02ae1b6c37284b50dd21bd457281c718fe2d1454f8d69175626b45a08e8d1d4622ac44087f71de622740b58ab91c6a388458f8d4b14ed02c6571846b099e1914495834b118618e43f7404b95d62b940a58acb03be0a9c1f883891286089c56a85970b9a0f84597842310660c8c274855680832b2c43580310ae2292c0008aeb0afa237c597883309d2012c2748acb11be259c43585711096292c2098a530ca205140ac89bd125622fc46181d900821fba025cae30dfe280433d86c507ca1d943b040418c3e0502018c84b0062277c4ee804110ea232c30f8b310c7229c453e894f02fa0a24388827d050e1902020c00100622b8c7408d610bf22b940e384bb18fe33d46858b4504022a7c6b488350996055c5d584a90d9a0b5c0258f49008239b46a58a77163e3aac043caed085a3bbc7168f1f010d010641889df10962b2c086804104c1012e576826b029627744f08acb10d6152c5b4853910ba268452b8a5f0f9e2cac26483a300a201644c9819909ce04741b484630f310106411859f116e1fc406940318bf2358467a883509521b347168f1f1d02010473684bb006238642f482510996055c36d86e5096a1ba475580fd0062012c5658eab00822bac19b8ae502961b0c25d8e811cda38b42f485f91ac233d441a84a90d9a386412884cb02ae1b6c37284b50dd2342c46f81c71e3e15f45768eef16d20f1437a8b8d044608ac4d680cd083631a40638c7d10aa264c4d0811d016103f67a48aed1dde10b437a87c5110222ac7518e8d168226b45d58d691a963552025c04109763a047368e2d006217a42fc8d6119ea20d425486cd1c32094426581570db61b9425a86e91a162b940e38f1f18fe2d1454f8d69175626b45a08e8d1d4603f4575804b0afa088c1e28aec81fb3d245768eef085a16fc3e288811d5622aa058c14b0e4e02c452b404b95ca2b8c57583370826268420387270a962b2c0a5826b14ae175c26487cf0a560144449898a8063010425d8e6d0bf2358467a883509521b3457281c71c5a2b2c78f8e8100961b0c685825115d6132c0ab80fd1e9200c4125822718d2352c5d68d55163629dc5d58b1f05ae14c45a68721096a3a343748ea302c60cdc536416398fa16e4014816b1d561812018c04b15962bac020890515da006e19b8ae5029613c400d86770a6e146c01840fd95d615f407e8223078a2bb207ec04100962b2c575890515da2b940a586a70035012e0208acb15d62b8c209833704d62b940a58aed09e20a9c0258223022a02ec0508883066a19e41b587c10bb9021e2988b4d0e4212d43f3404b854e2b942788413066e250c021872d0e7e1762020c84b00022b2c54e8aeb1292021c0208875127e110c17f88cb0fb222c45e583bd057e1022020cacb153a161c5588aeb010e25243158ae510962b8c209804102c613f446f89b70e9e052c025844901a60e0c3d2876f0dae28ec3c2800501fa1c9c2f1857482c72bac571841315962a74043894900962bb4572814b143e2b2c54e894911e213c438f8163044e29b20b1c41315ca1cb40c481cb14be0ad4550874080832bac5658a9d010e000446f810d15da2b8c1358ae50496052c20980e515962a744a488f101ce01044e787490d1e143c51d8b0903461f4c0508740819b2e0c1fa83370cce10d44e8874509d9031e160849f1ad238647168e810d362c7c7108e351572158c74682f704fe0752043c349069a2a2a03dc95b0c450106572824b08260d242a584350afa297c3d787e116b100a67118e3510a1002e1258045019900262f4828e80032b2c030802900de24fc0b180010082002c004404184ca2e92004c02910962b2c0378139127e196c0008aeb02c62b940308aed067e002403d8260801301bc0148b7300122bac4258acb127e0cdc27e80010a1a246c207865b02c62b94030874f010e156c4a48a9715c21f5c0208800810f0cdc15e850d081e22ec5e183a9076e1ca452b80a717a6) (q (ReplayFast.packedGroup 6 0x6457583f5066e19dc00d853f0daa119200dc33707ea19dc51d89d110962b94125846517060edc26f86f9019206f43204019800e004c0848aeb0e3a2b9200bcadd15d5004e57688df15d60cdc003826515ca212c0a584fd0ab204c40008017002600640f0809d077625cc07d8679057e108c208823b0c1e24940d6892d0372293c49a832b072e174c0fc801f02fd005e5658071129a005c63480070262156457280711096052c32d826501221f3c67a883504a2132c68580010036237c57586c3038e017463e8eab168a2a7c2f68a95088200744f08a5b11e6154435d802d15ca01c4425814b000e196c132800100361b0c575801700ba31f47558251038e33d441a84cb1a162d1454f85ed18d22a54220801d13c223cc39384c914b607740988559012213e4285841b004e01340788033048e2b92019c033057604ba019c4a109b900b627381cb15fa125200fc5990df1007663481310ab22b9404887cf11be2b2c4498a2d004e139c00f801d056a0edc152803305a9007e3e78ae50ab21c9c0e584c903c6047427b8159030e10dc21c847b1252007c21189a8804f12ec7408cf5106a12a412884cb0d96386457281c71a162d1454f85ed0db6070c2648027109e352c48180d51cda021c7a48539086a055200bc007026215645728acb00e2212c0a58265012213e428587cf0036237c575833700020fd400b84ef1476224c51389e10c3e23cc016833715ca000c20d80cb04a6081c40b8a9d136e11242c985aa805b072c0f181470252204415f866d125629c430d832a802f27440168ae5002e00fc058402d8396139c1a882b5054a0b5401683b0806723b4016c93b1335006e0388acb129a0004003807115d61d243a58ae502a200b41dd833712e60afc04e8679084600cc576813104ca0cdc1dd809d0cf225cc15f803d054e0cdc1dd809d0cf210142088acb04ca0fc45728559026202fc02b820d044607b44e7801a807b08ec0dc4033941e286c492402d95ca00b42788aec805b2bb40198c69000e212c1328ae502a21d2c575855902620a7404880c5099200f40c3802d023604744f0826111e607740e5804d035d00f627c850b054e0fc419b8ae5004e00f4273807b0df201f423d86f080fb15641d580a3176901ee1538ae5076a250c1a8814700fa1f02016c0070262156457281511596099404882a715d60fc419b800100f6108c063802d0185031e3e7830311c624a447e879e80f709446858cf5175a2b940e3883509962a7c2f6800715d6017454a844118fa04c42ac815100e2099404886c307e20cdc0638cf5106a09442658ae5038e342c5d68a9f0bda12a436582d7053a0a9c25d85591d0226d4394871f099223c408d8d4b009a39b44d480d508de25ec03d40c78df2275415a847b08de1c9c23486a481871be406140c5866e1564393819b11e613d421c80a3160e1d02061c1870d4a23c429f8388805b2b944da8729005900ce0388aeb07e20cdc0198acb0e921d2c57683bb011619dc5e48823159210fa019cae5006613c457640bf87160e1c29989ce80672bb45728045000e09940a88aeb07e20cdc2ac81310122142c27c80b111e627840388aeb066e0fc45728151008a001c098855915960994048850b09f202c43a5874916d2273c019801a8163274457287270fe6061c4788254812311e45eb407195da2b945758337000e2b8c05284130cf21ca42ac890f159601741d2805100e20c3203dcf491d56021a038c7cf08f60da44c5405d866e029420986790e52156448782750262054426481b900a2142c27c847b08de03ec08e8147041e081c29e84ef08cd0106425807b119500ce1258ae4806310e42c5400795da33d441a804118fa080426581570bf2358425486cd15ca071c5718d0b168a2a7c6b48bab05ae00cc56586c300622bac0ef84bb13a62ad45038e6d1e3e3a0448b80b100aa01740038031016200cc55a8acb13a62bac503857d04b1001e7a480911dde3aac3248e190a2212d437486f5000e31a43fa8b1f01b238847468ea3115622043fb8ef3113a05ac59b8d4b0b71001e572814b04960fd45dd884d0f661ccc05e85770ade27440dd80c3019213ac03880070189017601880b100aa0174019804115c621d4274865b15ca052c575840f1596274c55a8a07043a08bc1158195035202fc3a383a3052a178c0d78b2707d60e641be85830e5e238c2b4864b000a069c04b8a3b14fd02c60198ae5016202fc1c280b1017e00c45728aeb0fbe22ea05fcacb00822b8c01980911d563bbc0ef84bb1d0239b467a883518fa080426581570bf2358425486cd15ca071c6858b45153e35a45d582d70062192470c8511096a1ba437a8f490d863c7c117884d18d21fd458f80d91c423a3475188ab11021fdc779889d02d62cdc6a585b8816300cc55a8acb13a6245c0208ae310ea2b940a5803115d6103c503857d0ace0e6432882eb016215f4115832081631d0c20e8245048e13ec0838541166a2b3445080970bce04cc158404180622b94575840f159600cc4e98ab5140e02c443a804081632bb40198ab513a602c432e8571106e20f45c48473123a2392058c0331596274c572803115d62efc053826b081e017c1e980db029602c4135840f00be2e640a58acb13a62ad4503857d083a1d0c3b988d304be1c942a084fa81632e2405888331496) (ReplayFast.packedGroup 6 0x1f3c0568059035e1d0414f81348097036c5658001156e027c43a863f1002012c3ce89d30afe044459487d112c21714094404b80022bac06d809f156e18fc43a880100962adc5658345176202ec45987010e961f4444d404b902221a409988a507ea2b2c576804b0ee608bc11b823515ca0cfc28683f50c86051c0c28115035e02245b68817009e072c15280a9065a278448a40bb956e2b2c1a28bb111661c043eb863a8097000406d809f156e21a446f89c710ea04ec3e7863f100220440998aeb114a0fd45658aed15ca051c0a5824b17060cdc33b804b09ce27841b7409f95d6000406d83f5156e2b2c57180bb13a615fc088891912c2171404f84170ca6209c597409f81b600044e98acb022215fc4b085c5156e24643ce8a9715362bac1fa80bf09120524572809f10890526565839711be12242ae8788819310cc28080c881772bb45758ae307ea0cdc56c8413002e02ec02f8ae5046a2e6408a87cc81772b8c00080db114a2bac19b83f516ba2b645768f491d5608d40a48ae519ea045405d8e6d1c5a17a42fc8d6118fe0a4425486cd0402132c0ab8e190db61b9425a81c71e3e2bb42168eff15963bbc6858b45153e35a404180c517ce39d45688e21163e352c53b409190ea196c04841519e2e16ec77984290a061ec2060c0c100010516272871b0d5d014615280508287208457540db95d615f406d414186ce118209dc5a90275036e5728aeb0e3a000406d8aeb07ea2c8457140c180fa030209fc211157d04f625a86ec827313c43cd41298cc20d1a058ce19016104662d4878e8213271c49641078662261449740fd956e2aea07ccabd097e112a079cabd097e1da448f40f19c422b4473a40e7836e0d3c09982730ff9039618684c90f9e018451189251182171206dc9c70cb6109442587bd156e18fc43a88cb0ed202444af89dd118223a40ec899103561992065c1e9087227c2060c83105ea098205fc87704ad02ae16c885e812317ac35e86b8810735842fc851c80fb212c086806f0271001644c85ff15b50006002800108662bb203bc7550b0501c60b880fa800b0014000809f15c9009e2c08b3305de2832002c02700022bb40028aeb0262156428084470b0209940b08ae516660bbc24c8095025d009e0008aeb0b02009c002808315c9009e038802715c901c65758337000a0004425858115c6241c2668019082601641f1807715c9009e03d800515da0004283807d08d62bac19b86eb1096292c46f802700022bac2c08aed000a141c46f8a4b00fa11ac19b884b15362a5c03880ab07c60bbc17687cb13e21c6c28c822506c62b844fd8937125501c65758581003218b4048402780e226f42ed802702fe089446280bf00022bac2c080050a0e237c38d83990f3a13f455280aa80e32bac2c088df14960fa431682ef05da01c43e5822513e2231438d40bf83d227c2055c4230826024630783970e7901de17687cb08260cdc57684e513e206bc5a98095044a0dc41b183750de201dc05589d480fb0994000816101210106270853d0802093a002c00515d5007626a81ca800b00045768ae509ca00140b08581066e007437083f5049619dc5c184df01121a2c0608b32803b00045768ae509ca136c71685811ac217e467a883509521b340e38005097639b47778e8118d20b0426581570082212c0008aed15ca139426d83370b02027c55a8a4b11be13dc5998acb13a60074280833702c209ac20989a100fa05c4255401d95c621d403d857b09d2007448f40419dfe1404216868b1666032456582ef1c32342c2f486db175a1b9454f84b51ad21ba45d580c51d1a3a8c2df80410fea2c7c7108ad11d5605ac455889d017e151a060c2ef12e102fe7a480af8b8e0f12020caed0b022ccc177868b0a020cdc272816104d6104c4d081710b6a0b3c4b8401d87ca176a002c0af00022bac54e8aed000a02fc565801d0182256402040c180022bb454e8aeb015e001405f8acb003a27ac509401d95ca1604599850109ca0584571826b0826039c072803111160c7c38d8999173229740c880c1110900160008ae5013e2bb427280af15d616040b0884b0c5623c459982ed05de218c4db8a370d1a060c0a08223000a18d400e844315e502be575800115ca02bc17782ed0b8e2bb42c0853906410326271813c818f023401840af80020d745998aec803b2b94571801d04d6269406389b903950016315884b000a19bc3c2877b023e14fc0578920818f2b8c04d80f301b9031670c8e2d0bd22d0a061c24b170502fe56581de81633884568409180c20d6a043c63d062501f619d89a110b501ee32d811909790136740804c80e31d7c0bf839b117e24c202bc1c300ad0176273849c80af17842c4405188ae114c484404d8e3200f4746403f9d0212ec374403d8a6a1bcc2b14033936e04fc0a0402d91262742013c32b13b6076200fc059091d0076571805101f21a1200dcf11127a12e449c85a9149a270c4f189e513e9006620986508027014426440079c5a2d34390400195ca001c2ac8aeb0002052c00382650c4204c40dd400195ca052c57688df0032212c0098a4b13a600045658967112a006c00e846b0cb61d3c51a86450aa2260c461892b11ee1a1a00ecacb00262cbc572800715c60174575401b95d6001c2be83288033237c5768acb0026259c51d8ae513a2))) (q (ReplayFast.packedGroup 6 0x2bac205827302f6238c01b801115ca0124161840b04e61eec5718a790ec610b403e85e90bf2358463e82910276362c70c84151c5a1b9467a82010996055c56089ad17023bfc4b6896912de3bbc4528a9d1d56352c2f28d5506560c6c48681cd14163c7a0bdc337001d05366a58d5480fb352c57282c315d633d40a580c715d901ce2f485f91ac200443dd8c7d052204ec6c58e19082a38b437284cb02ae2b044d68b811cda031425d86ed1e3e01246a58d55063602c473a8aef11560c04021400d889e114417981f705e200340fa40439dfe0622020c405066e1e4c40b808d02f500de0088ae505862bac0a585c904960b841fc8041043e00dc5768b830016290422a84570c05010602180111b162b9416187bb18fa0a446a5822d02ae2b047168cf50402355418d8b4d029a067c10b804500922294740801115ca092c5758d8b05861eec63e82911a9608b40ab8ac11c5a33d41008d5506362d3477f840b04da052c5238eab0bf235840e384bb0ba21ba42028adf032e063c685836f168a29dc3508e230f420134455830100822bb2021c01115d60b0c57283f905c201140a585c904960cdc039821f0112010a039c01115ca052c1618aeb00fa1722021c2fb05f2010c039824912ed01f619b83f905c20114125814b05f60be40218073030209244bb80bb00ce022403e418995da3bbc21681888493022c1dd83868233271c08c4241953a2ad42c341d78586184c19b8aea839b38b470c89ad016207320e8cef31e2e140c07581878b86039c1c041838dda2ae437a8182819b17e46b08e191aaa0c6c71080d90dda29dc3508b371cea2bbc45583010e0a041412d80e70b763c5c77789e8818f39b42f48e2d1c3200446c588351ac217e409d84150dca12d425d822d02ae2b0406286ed1dfe10b4755833707ea01241f481d114a6174463e8405082208046aa831b016239d457788ab0602031c0208515030e0e7c1778e811e3e342c06641879cda17a47168e190022362c41a8d610bf204ec20a86e5096a12ec1168157158203143768eff085a01243d7851502f60e7c2188e810112342c0d780cd025a222c78f4041885a02340208f1f03ad031e20884051dfe10b419b83f5097601241d0838f1d0210c47448089113e2b5c0c38f1f0e36010428080c683071c1473a810515de060a117c2b510d906e6779816700d616ec07381b880f31f3c03c4211866e19da107c0950395083613589c083af20bc0c341d1849227da0e6ce21007e01340c541a99de6059c03585bb035106ae37481aa8307096c4558182832b386474080b11c4208742b0804d029206520aac0e704b5050e68f8d2103ae07340e88210819b39b441a822d02ae2b040628d6104022d146aa831b016239d47448155041a22ac56b8301030d01260088ae50092052c575852b045d0126024857d15d5012646f801115ca092c066814b041e0124575834906a6003a02dcae5008a092c0a58a410e8e008422d805a819b0cec06688e3135d0336066857d15d503360a1801115ca092c12080cd0296083c1a9825502ba292c33d425588461742066c0cd0afa2baa066c33b019a238c30940cd80222b940a5825700222b940a58255019a07c40f986fc84af08bc57542558a561722066c01115ca092c12a833b02962bac0078a85150e0334576425595ca09cc205425382ba021439d424593d23c5c2dd86ed113e1bd4779816b1e06121a11dc7510cf506c60d882c0846f3c7c2dd422f8afa1722113c76d0e8d08762f48534842f17a45c0421588421eaa108c3cb079a2bda107cae315d615f41a083f515b10836736889f17c23a5474b83c90d6e0f3c34c81d483571bd40d5420995da13c4151405180a22b920fec50d058907e63b6887083bf12ec0e7c6ed15de06562df8194832304140c841bd8dda2bbc0c541b9834e096a0d8c7db174106b610087db027d061e3858186830b3bcc0b5816100d604140c2418393d2060a0d5c7a3032906a607382c7034f10a40d1c42d02c506867798160833f38b42f486e481e3386407841958e0a22ac08289e90323096c0c1cf170305062e37a88ab03131c144f48187820a3c5c0c2c2c7030716ec073417d8c2e3a8410a41779d3e17ba0b5c6570e0d059e32b8f0882c72204383416191023c220aace8f1d49052674686ee827712a436641298d921b32088c4a90d9504167a4870e81d73d2435940e79e921ac200dc73900350396082820881b70b0c20640c389e6039a060cb91083102ee2328ae4815702ac575400b8296002a00cc01915d502b61748aea815306c4573404f804e12da020c56d0081012e0758006804f0b0424f401195da00440138acb11be2b9430480c2804f000406d8acb002215fc4b089d302221ab4576887b15ca237c3f786090dc2009a008c04b15da05d400880db00022b2c07e401195ca0044576814b04962e0a008cae515da237c57583f50002013c4e3804b15960994212888f0296296c446801101ca06fc30e4011819610cc008402795d60fd430e8aec8023160401380110289027e4f0874110f60d0c263407d90360aba027cae300962bac5768ae50196052c125804f15c60c443c5805907ba0f5c0fe8afa809f013c0cf8166809f012c5718aed01b62b2c00088a5059a2b9446f824b0296032c57583f51706030403e887b016a1d2434786011476) (q (ReplayFast.packedGroup 6 0x1e1c78f88d50aee15bc6a58049002e071c6c58eab1a16094467a800b005a14241688d5517a238643a086e5158200e477789ad0e8e06542f885a4808b2784479872717061d1c27380390f5e1f2a016c079005a2c22010c04900420cdc1fa88a50ced008646f804915ca005c006801104ca092c0a5824303d623542bb856f114a052c1258b8309ce0fd419b85590042278447987af008a02f2010c3370041011601c812e804321ec0a5824b1706014451d89d103321fcc01088710072089a005c14b04962e0c27383f5026207ac022802500161d1c09c87f301320cbc46d85450c5e2ed40cd861080a3052c3cf887b102607e43934017802200341328ae50586102a006caed15d6012400b89d3001a090455a8919152214fc5dd8ae507ea19dc125814b103a2ebc4e8400d801a0b0c575840f0ba1005e576800d0092005c45280510ad604b45728aeb0c860a0400882bd081e0e9c4a583b1024e092c0a580670e8200ec2e482430ade063c40e83c3077e016c12e4067802e012402888a5001a2bac20782bd0ad604b457286430502252c0938b0880a310b40288049002e22947408a9d001a3bfc2fc8d6100222b940e38d8b0fca23247778aeb1d56103c07085491e3e386403383c91a9604a420a8cf504a220d46aa84cb0bda0c6c56085311c42144c2b086e90dea1c14082825b01ce16ec78b89e911561e8c2e086a1134229dc63e8b451a15019e572800d0092005c45285430aa601442ad8aeb0a1a2a744a489e109da1f9420782bd0496052c42683770ade2e0c40e835110da22f41938305014e236c061405b89d6079a028caed00222b9402482c3174e005c452800d15d6102c136814b148e17243218a9d0a1a01442a180df119220943b983fb07de2d3c46d825d09d60c1c323405195d6103c15e856b025a0a042ca83de808f2b8c13581368043014404f401795da0034575840f06ee0c1c18a83f5066e19dc15e8ae50496052c5c1886d03f900360248ae50022003400b89d31496237c0108a9d0482295457582c31192102c3dd83df04e608ec5714021801a005c4e98ae503ae012455a8aed175e2a4429f824b02962bac1fa8b8313a2187200bc01115ca00345768aeb001e3c7c75585f91ac233d441a813b1b16016c70c84151c5a17a4372842d1dde011c0248017114a3bfc1bb8413004231f40ab8201158226b40ca831b1a96355202dcaed15ca052c520811f002e2a74006862b0cd6204457583f907d215bc125814b008a1d1c0e284f10c620ddc4a184051766150c0724047801a075a009c1c3002501060a5826b0b6601c2010c8351a9608b200bcaed15d60fd40088eab1cda17e46b08cf5106a04ec77f800d1c5a012457281c71b1610b40078f1f0bd200840208e19082a1b9425a83370976005c63e82010996055c5608d4b019a2d14685404195ca052c1258b8315d60fd40068045001613c45568631038a250c19b837707d218741fe8103080a1162010c00d03ad004e1358012801f1604599400d95d62b94024800f001a274c55a8aed175e2a4429f82411232092c0a583f5170627443d9400f95da0124006800f09ae0084452804100223bbc2f48e2d1c32362c2fc8d6119ea20d409d84150dca3aac2168f1f1dfe09442658157158226b40ca831b1a963552020caeb15ca002c0248021114a003c125814b07aa15bc2bb83dd07b62e0c52081531036010422b84550112180a020cae5049601140a58747038a13c43188a411706002c02385431692236c2de84e7041202ec2f0845d0081011e58483c1012e0eb2020c32f05a90086576800d0042003c7778eab1cda17a47168e190022362c2fc8d6119ea20d409d84150dca12d421684d71e3e3bfc02482510996055c56080c509761bb437a8705020a096c07385bb1e2e27a44558aef1cea02c418d8d4b1aa900de74084bb035500c655b839d151100860078ae50496052c02284f1054e054c3a38631038a2bac1ff857707ba206c04480cf01a1003e57580111b162b943dd8c7d052233d410084cb02ae2b0471681c7001e134c01880491a162d1454f831b169a0a840cf82171d563c7c4528e810bf235846a58a770d42388c3d0804d007a22ac0a483010085003e5768ae50062238c01084c500222a74205826d04e6052c523824b066e1e4c007897f011a25bc4b689691116063c3a38a510b4e011a010cf1f085a00445728e2d1b161eec63e829119ea080426581571582008470c89ad1d56012401888a50542067c77f800d1dde06540a6831a80430044572840b0296291c2e482e115da0fe4022826d0496052c278815300b600843a3824f0502063c3288ba306dd00c65728eab006200dc2698072806f33d40188aed15ca052c6a580c680630fd40088ae5081609b40a58a470b92092c2e88aed1706002c520803108aa1872018c405008a13c43c98041011a022440d80670062065c0c6400d80222b9416187bb15c6102c139800d0e72292c55a88e304aa094a006c01115ca0124161814b0b9200dc03e808f09a601b4006804915ca00441618eab006e01f42698073114a3c7c2f485f91ac21eec63e82910276362c70c84151c5a1b9467a82010996055c56089ad17023bfc216814d06363bbc0e6400d801a11320a6c7bb18fa33d4100814c80e700443dd8c7d19ea0804039407d95da238c0088ae50586) (ReplayFast.packedGroup 6 0x21c46f819b032e292c39d40879dfe010c216870513d23c7c03881751a96021a02bc057015a3c7a02bcd8b18d2126c5738d0b0362132c0ab8ac11c3202cc00d800d1cda052c36f8ae30d86023c63e82e706360364710863f038e044420a8511096a2adc2fc8d611d562bb4216850d04721d9c4668a751a96204402a863d028e1a842368a591cea054c45580210dee01b467a401b95ca362c70c8c6909362b9c68581b10996044420a80570bd238b43728aeb0036160478f80b305863bbc7558aed038e352c6aa8bd1158226b45c081f719ea2eb42c88e21016200fc02686f511563a04059842d02c6041412d80e70b763c5c0b08ef3048225f20fbce191c5a31a424d8ae71a1606c42658bd1158226b46aa81c7022210542f486e5032a16440adcbad19e9015e0ad8aeb003615dc2b78aed15ca2b9c13281250296103c09880cb0ab2057c0dd82811786015a0adc01b0166362c70c8c6909362b9c68581b10996044420a8eef15da055c560851103fa2b9400d8ae71dde2bb40598c69038e028c57381c71b16386424d8d0b0362132c088841502ae2b0428885f91ac22bac2c08f1f05863a047558d4b1aaa0c6c71085130ac207dc73684bb01b21e8c4558cf5175a29dc350815a83fb07e418d8d4b1aa907e62f48e191c5a26b45c08aeb0b023c7c1618e811d5606544518e6d097610b402541959dfe10b40ca40a381462b8a0fbcae700be09ac19b814b0aee15bc363855b09922f0c2f840a38d86362c70c8c6909362b9c68581b10996044420a8157158214446b08aeb0b023c7c1618e811d5631f404782e7063638842898561014639b425d80d90f4622ac67a8b7f02b7296473a8e89085a016a01bceff085a00da051cd6115d6160478f82c31d56362c4518cf51dfe2dfc21685c1006d006e00d81f515c90176573826515d604c428680a30f8610e40ad802b00b907d65738265047d006e5728eab03ae2b9c0a586df03ca3c7c70c8d8b18d2126c68581b115c61b0c0478c7d05ce0c6c71084cb02ae2b0471689ad016201344558eef0bd2044420a8511170200fc37a81c711be02cc2fc8d6109fa3a04576823f0ece352c0938ef302ce01ac0f3819b032e292c4a389cb0036058c07582c701ce170c78987170b6e33d20f3ceff085a1c1403841e59b163bbc0598aed1a9606a20ebcae503ae02b478f41d79b162b9c0a586df01663bbc7558aed1a9606a6634849b15ce342c0d884cb02ae2b040e3808f153e0c6c70c8111082a144471085130ac200fc37a8ae30d8631f42fc8d6102721a8452c804d115606a4093c6c30bf2358470c8c690dba33d458640a395d60cdc20782bd024e028c3b941d195ce09940928131067e057c409812f038a02540e584e705660a943b682d509260c9c1c641bd867e04ba0dbc33d059d060e5a08182827f04fc54f8d8b0d6a26ec679818f838e063a0d5c6250d761de20d3ca4b01f2231c49540a3918a028c1b18bc6831718ac18b818a81ff0fcc12681fe8167069c575409190c6173c43c407b956e237c27e807b10ea024407f81d90f8e111405941a795da15f41e2419d92660cac2b48912819f054c4558e810976033a0cdcab5043613a2042c11711be2ad45258084832f1d9c39c419195ce31a424d8d0b0362352c6aa418f9a962c6a009c14b00250636135823e82d33a0425d8168831722d4340418986e6163457f41878b8a25320c2c8df12cd0606573805f04d61f7c43f417b8d2e1a320bac6f71601054e25d8aee829b12ec376405595ce070c02a81b682932b8c3618c7d18d235540d68ae6827331a463e808f0c7904de258845e80fb388c014807c825b10b4010412992c22a22078c0f103bd049e20787cd07c50086777802115d9040e285827a81ff276408c408b8ab6022a055c311015502de19388da8097012c05b40df87e2299a060c74b0181034657583371451033e7448244818f2bac05ec417015502ee1168110816f38843d18e3511562ae4551805a813f00f401b40679cda019a04cc163012f27a40a8406d98d22b8c63e806c80b71bb444f86f500b5023e6348682811b11dc242846681170bfc47c407d843a01f2044c0291ce901f6740804d0292062a02dcef300b501e65718267100d00e64558eef0dda227c2df803880e70a74097407195da3bbc21681d080db1b0c16540679cea005a02dc16702d60642004ce2d001100665758337003101460758f13030d01260b58b18808b3bbc5768eff085a077a01cceef15da3bcc0b3806b0b76039c0d38380805b104c2af40218dda227c37a8184802f12ec0de4011845e072a006cab71289002e5768aeb0016003400883f50421003600589d3001a005c120401193a6005c120400d95ca002c00b8baf13a6004400682650496052c12188d50aee15bc3c383f511be259c5c189d10176137c30e82250a7e14ec43d89170e9e28d401087cb055a00b44768455080a02da016c2ad052e0f6c47640218496052c01c87d30e8e047c46d86410cd607940ce8482801700340ba8021001a1564098801104ca2b94125814b048607ac46a85770ade0cdc1fa800b013a022c1dd83ab075a0afc15d8423080a0f6c097873100720c74068877700c603fc072400b801a1564008826515ca092c0a58243008a0cdc2f48021001a1564716842d02623bfc008826515ca092c0a5824303d6)))) (q (q (ReplayFast.packedGroup 6 0x14bc5608511096a1b0c0478c7d05ce0c6c06c80ad1e3e38842fc8d611a9602cc3508b371cea054c45581c7097610b401086f700da33d2078c33f018502b60568aea81db3a0425d87a2815b160405640e18b0202b2061cb3b02be1f2a05ccc6915c631f436184a48167342c5738ae30d8604e2052c1c70b61020674086be801b0034574808100022b9a040c00d15d2212c5658ae7014a02cc006808115d2024c63f8acb01fa39b405c80bf156e17e4634849b15ce342c0d884cb02222bb4244842d1dfe237c7778eab09fa3c7c70c89150e1a1d3c0948a9715ca33d434a85c5038e013c0da8bab0db6144406284b503be39d40588d4b01a902e6059800d01022ba457580b595ce212c565809315c6105c02f80a515ce024c5718ae5156e2b2c48a81290e1a171413587a70c02029c3e781b30266082c3ff87fd0faa01bc086828d0169029641889df13ba0bd40e485c5012b0434037884281272b2c4a684250e921d2c076408195d616040068ae515d60204574884b15da10cc5738115028a0d0c0498501029e139452b84d5044a0c62046ce750d362c7c058408790620172040c0b3001a2ba4573807595c600042128acb13d61c340c3406395d616041f1405d956e019459c405592aa2b2c45b400d801a2ba201bcbc1025d006e0c581d8801b2b945738055006e2bb4059800d13a610b477f8eef174e362c70c8c690936342c0d884cb0222105400d8e2d0bd21b947558aeb038e352c5e88d55158226b45c082a91e3e017405988a480bb39b406281df1cea02c42c88bad19e901566c58c6909362b9c68581b10996055c560801b016600dc4528e6d018a386408884151c5a17a437284b515da00344e9842d1dfe3bbc5d38eab15d62b9467a81c7010e2eb42c08a9f1e3e0c6c0784037801a274c57389e115d62bb401b8ae308260154098855900f211c44798951014a0adc3b58bd900c6020427381cb06de1ebc03a8213034a23ac0958bb3050202e4432405581662b9c01b8ae31dde362c70c8c690936342c0d884cb0222105400d8e2d0bd21b94576815715822b941358d8b047e352c5b281f8806f2b94059800d13a62b9c01b813115da27842ac876b04ca3bbc5d38d8b1c3231a424d8d0b0362132c0888415003638b42f486e51d562bac0fa814b038e16042b785770486352c78f824717a2355456089ad032a16440478413014a2b3a01bcae51b1631a424d8ae71a1606c42658157158202cc7778e190222105400d8e2d0bd21b94576803703f220a418d4037801a2bb45738115029627847558aeb0dbe079478f8145143a077432c826080372b9c5768aeb003600dc00689e10a1a2b8c02f8bbf014e011c55b8ae515ce052c009805506c9015e0b98578806f00345768aeb13a600dc2b7857700ae2b94573850d0296267c18681c103a1015e572800d15da2b9c575801b067e18fc55b842504c2076c28689e1029604540d7831100ae017c0b883650126015202bc0b315da2b9c575800d0036274c4528d8b1c3231a424d8d0b0362132c088841502ae2b042888e6d096a17e46b080370b023c7c361842d1dfe3bbc5d38eab18fa023c173831b1c4203640ef8e7514b21a846a5819680ab030c0b984e70af100de02e8ae51b163864634849b15ce342c0d884cb022210540ab8ac10a2202cc5768aeb0036229473684b5001a274c31f8ab70a1a10b477f8ba71d5603840a581c7031a3c7c3b3808f0f8e29d46a5881100aa03340a3846c80372b946c58e1918d2126c5738d0b0362132c0888415016600345768aeb13a627843058157158214440eb85811e3e17e46b08eef174e3aac6a58d55032e0c6c3508e21166e144c2b0803d006d00365728aeb00ae160404680b30586006c6858ae71dde3aac576814b001a099412185e91b163864634849b15ce342c0d884cb0222105471686e515d6352c5e88ac1135a2e046aa8265038e160478f82c31d5604c40ad8591016202540588ae702962bac2c08f1f05863aac0dc895515e106e673680c51cea01145598baf176e018450c84c904de2be40b68284812b087404a8e75114a39b204ac0451616231c52584cd13022e72006c1c71b163864634849b0362132c08884150bd238b43728f1f15da02cc6b081570bf200345608e6d19ea12d40628bad029a2a7c37a831b016239d40a988ab012a0754092415b9a1631a40ad412582ea06e204acc69175a071c6c588610d410236572805715ce2bb40a5808d04ca090c5738aeb048e0994092814b0aee15bc098850d02be01540dd81c502da05cc0de809509ce072c15982a50eda117c16a853b064e2eca046c05701660b0c00d8ab7001a2be47368d4b1d563bbc6c58e1918d2126c5738d0b0362132c088841502ae2b0428884b51aaa0c6c06c814d0dea388405985f91ac2071c0a58aeb0b023c7c1618aed085a065c3508a591cea054c0ef88ab1dfe058c0828cf504b6039c2dd8f1702c23bcc0ba806d04d60d9402f8baf132a13240b6808c832f2b9c0e38d0b18d229dc5d68cf480af2b94573805704ca08fa033ceff085a2294033405d80ba2bb202bc01b15ce342c059800d1cda065c02b8ae4832f2b94043ceab1dde362c70c8c69093606c42658111082a055c5608511096a03140a686f50bf2358457680b302961b7c5718c7d011e1b0c4e382e7063602c473a81531156) (q (ReplayFast.packedGroup 6 0x8f45238ae90ce2011c01b88df15da03fc55b84e5002a004c21985011666017c17789d3118e292c04282190e061e3405389ef06fe2c940c9811b02da24ec29f831109922164215819915fe07bc030848d1122104c28288b90eb62bdc1af80e8802b2bb42728ae900422b9c1358671008e237c01b800d002600542198b33003a0cac02f88c7149624ac08c806100762c92033c0471e3e2b9c0e38d0b15d23aac2fc8e6d18d210b40b18105058e039c2dd8f1702c23bcc0ba81d50d4229dc5d68cf480cb2b9c0e1881e807700ec26c806880bf2b9c57680471cda362c634849b1a1606c4265852f158203145748d4b1aaa0c6c0588e7502a63aac45585e91c5a38646b085f90276105437284b5029a3bbc2df81c71dfe27a40f3817503aa1a8453b8bad19e900760f08625003900865728ae3006e011c02f800d1b163c7c0328d4b1dde2ba45768e2d1cda17a470c8c69093602ec20a86e5096a3aac63e822d029217b456080c51a16023c57386c3038e04fc0588067176e018473a81531156237c4e3815d02962cec21684c903861b8c01086f703aa0202032ceef15c63aac02388df15d213f44e386c318fa39b42f48e2d1c3231a424d8d610bf22adc31f813b15ce342c20a81ad011e1b94265852f05ce12d4560831b018a02c40a68e750dea054c455804314961e2412980f9126e169c31286bb0c9e21bc443842680bf2b94006805f03d207ac57682e315cd017e01b8ae9008e2b8c7778aed097639b46c58c69093631f43618ae7035a132c2978ac1018a342c04782e7063602c473a81530bd238b470c8d610bf204ec20a86e5096a053475588ab06022b9446f89c7001e352c09c86a103aa1bdc0ba80391de601940b3878103ce2a5c5db80f3010a1e2434f88870cea0672028c8ab025a2bb201bc05f082612ec7408e6d008e17a47168d8b1c3231a424d8cf50582132c08884150dca12d43748ae5066e00345738d0b038e2eb454f8d4b0bda2c6c56086b5018a02c43d18e7502d20c04576805103d600dc02f8051001a07ac0f484130e36018a01bcf1f0086007e573826b1076007c01b4051808e39b46c58c69093633d416084cb1a162eb45728ae7038e2a7c2f68ac1018a17a47168e190222105437284b51a962c6c35a80b11cea2ba46b085f914ee1a840ea805081032b9457381c71a162b8c3618c7d19ea362c6348d4b0985017e25d8e81008e39b46c58c69093633d416084cb15c61b0c63e82c905ce17b456080c50f4617a47168e190222105437284b50dd22b9457381c71a1626ec0588e7502d20c047448d4b0986075435b817715da3bbc779816700d6068c07582c701ce16ec78f8ae515ce003402f8aed03d607a4171405f808e39b46c58c69093633d416084cb15c61b0c63e82c905ce17b456080c50bd238b470c8111082a1b9425a8ae515ce071c68589bb016239d46b08b7f03aa01465768e811d1212ec73686b702ee1e8c37481690602017c7778ef302ce2bb40358eab01021c5c216805080bf3c7c755812c80af18cc0d5405182d60142023cae5008e017c574809100ad017e574805700022b9a02bc04715d20034573805703da2a7402f89550f72156c55980c30a1a04c415c8491086e2bb202fc05715ce052c286855910261884575405795d6003402b8775167a275a02bcaeb011616140068ae9008e015c5768eab114a362c78f805f1dde352c0d4405f857a103c573814b04d6083402f833701a21dcc523823d09921f3408081c500762a8433c8553078d022e0068ae9008e2bb4452840f15ce052c0e3808b045215bc2bb8eef01460cdc05b408b95ce052c056804715d2229415e8ae70c5626dc006826b041a017c19b8a290ce2035c3e683951542175404540ad9dde3aac02b804715d222945768d8b1e3e352c0d440a381462ba202bc0e115d5011e02b800d046a011a054caed1dde02d2023c0d9001a011c02b823115a5011e5758ae501b2015c573800d058608c41148aed01e202b458e804700ae0034114823101b22cf40788ab7058602b44e989150c7e0332023c04715ce017c0548013143213fa066cae700be2ba428689950eba29d43eb87d10d4605ea056c057001a2cf416180ad15da3aac06c8ae70462362c78f8e6d1dfe02a4009842d08da2b9c0e38c690936342c0d884cb0222386420a852f1582144425a8ae91a9603345d68cf481e3015c006856f0aee2bb406c8417046208a419b80b795ce017c05480130a1a06044d082bd0992150c52b80b710d90366575800d01b203c457640d995ca352c6c58c6909362b9c68581b109962b8c3618c7d011e0b9c2f68ac11c3239b4574831b01b238842fc8d6102721a8459b8e7502a6015c0e38111082a144425a814d001a2cf416180ad1e3e3aac57688ab06023bbc67a82cb024902d677f842d03bd015e02b87430019015e02b80ad15d22b9c00080b515d501b6576819909ce28ec41f8afe80af015c3a1800c80af2b94006805715d607a40f587cd066e103c1cc405795ce01b4755805f04d639b46c58e1918d2126c68581b10996044420a852f1582144425a8ae90bf2358477781c7029602b478f823d1a96355418d8e2101b2053437a8cf5175a29dc3508b371cea054c4558043132a132450c847700ad01b65768ae915c63aac7368d8b1c3231a424d8ae71a1606c42658111082a) (ReplayFast.packedGroup 6 0x38b46c58e1918d2126c0068d4b017610543728ae903da08b40ab8ac1135a2e042fc8d61167a052418d8cf51c4202c401f80b9009a1a8445581d506021b7456b870b15da3bbc21681508043005400681f103e62bac38d8aed001e2b9a00bcae9001a00540f68d8b008e005c01089d3048210f40588e811c3238b4634849b1a9608b40ab8ac1135a38840268e6d1cea05a47778f1f0bd202ec20a86e5170200fc2df8aeb15ca33d425d8e89005e149400f402f95d2003400a81ed13a609047368eef15da17e46b08d4b1b16011c2f48e2d1c3231a45718c7d0d862b9c68581c702fa0b94779816703461952010cae5001a00540f981f1167a2bac57382e315d9005e572801715da10b47778eab15d63c7c77f8021008e17a47168d8b1c3231a424d800d002a352c05d84150dca2ba40f6822d02ae2b044d68b810bf235840a4831b19ea388405880b9007a1a840ea8e77019d008600a800d0a4a007e5738b3d04d608540a58013008203ec3e4851f09f206fc12684c9040e016419c85c6802f003400a81f303e22bac59e8ae715da0b8c5724015808e003400a82290586005c57588df0042007c463857f149600dc161858115da2acc4e9887b030a28ec572857f12c2257c4648ae711be2cbc52588c7046208841148bb7149a01842fd88f711f6286424784c90cfe106c03684a715fe119c14f816f0f9600bc4da809d07b62f1a00fc021002e00541618ae911be13f402289b70c562a744aa87b7122a0d5c3dc8aaf154e0ccc00f8ae909fa011c212859b04c217542b98076803f011c575801f15cd01166c580150586011c57585811a9617a47168e1918d2126c05d84150dca39b425a822d1e3e2b9c68581b117a2355456080c515ca33d40e38bad0b2202c473a8eab008900de21d898117a9008600b801505862ba4006804715d616047778aed11be3c7c11882210452362c634849b156e22947368eab004215fc0c28a4b13a62b9c6858ae519ea094451d8915038e2eb4265852f0e5a2a5c54f8ac1063603140588e7502a622ac01b8047118e2ba44e38a4d0c32094c31288e0806f2b8c63f804715d22b9457381c704a233d46348d0b175a2a7c18d80b11cea126c265852f158203142f48e2d1c3217e46b0813b082a1b9425a8ab7085a106c236805b0dee261c0ea82190531008602385e91c5a362c70c8ae90bf231a424d8d61027610543728017002a0b0c5758581114a39b425a8eab1dde2bb478f8ae71a1606c4265852f1582031405a8e7501620c6c5738c690936342c0d88d4b1aa9005e00a8ae9002e00846c58d4b002a0b0c01b8f1f15da3aac77780470bd238b470c8c69093602ec20a86e5045a2b9c68581b117a235545728cf51582071c5d689ad0b22065201bc0150b022baa010c2c313a6090200bc4bb1d0239b402385e91c5a362c70c8c690936352c05d84150dca12d411680171e3e00541618ae71a1606c45e88d5515822b9467a8aed1dde071c5d685911d5610b40254017802a16045754015802a005c4528ae8803f26244c681650999005e5728021001a005c575803715da104c0f58337003d00de01b8f1f1d562b9c0e380470bd238b46c58e1918d2126c68581b10996044420a86e51a962f4456089ad17023554740808f0b22020471080b103aa17040268e771d1212ec0284037801a005c0f481eb15d61c6c5738b3315d9008677f8ae7038e011c2f48e2d1b163864634849b1a1606c42658111082a1b9400680171a962f4456089ad170235540f581e915d6008457382e315d9008678f8aed1dde10b467a8eab175a16440e6401795ca005c5748021002a274c1208ac7153a3aac0238a4b11be13f478f85e91c5a362c70c8c6909362b9c68581b10996044420a86e50a5e2b044d68b810bf23584740862b136e00dc13586711a9605fc33685fd1aaa169c4078b6116b60c6c5188c7f1c4202c467a86950976013401e8b0d1492014201bcae9002e3bbc5768eab1e3e362c6a581a880433bfc57480171e3e011c2f48e2d1b163864634849b15ce342c0d884cb02221054372852f158226b45c08eab1a963554576831b085a3bbc0e64017802e2b9c0238ae9002a2a7431589d314aa09045058a2100422ad4042865916c2208c38487be80432b8c135867102fe17f45b0401795ca2b9c77f80470bd238b46c58e1918d2126c68581b10996044420a86e50a5e2b044d68b8115d217e46b081c715da3bbc2168d4b1aaa0c6c71080b1007e01342df87051d5622ac4f480710dba07543508a77175a33d200acaeb15ca005457381310042004c0068ae9008e00dc0a584c1049a291c59d867103d607ec101820500c6005c77f806703c62bb457380130826006410a835107660fb4072848b0eed005e0238eab001a005457380211a9631a424d8d0b036235547368d8b045a2f4456080c50bd238b470c80bb082a1b9425a805f1e3e071c5768eef085a005c73a80b10b222eb467a40679496237c19581191649018e57381e10c4a0e0c406853f0cd22bb408f814709ce20b40e58741054a016451c845e80bf07ac0f4871b0826018a01dc9c7118e042408386ab0b95005657480471d563bbc5768e6d0bd238b46c58e191ac231a424d85f90276105437284b515ce342c0d88d4b099614bc6aa8ac106360314058814d1cea054c2df88ab00ce2b9c0a5802104d6))) (q (q (ReplayFast.packedGroup 6 0x545738c690936342c0d8800d0f7a31fc33e86e7016239d42fc8673018a10b475585e91c32358409d84cb0a5e1b6c2888e2d135a2e0478f84bf004233d401d81d4806f003c001801715d202447368acb15ce011c46f80151096003401b806f087a02c473a8039030a292c2b881590ef900e6007801715d213f4001803710ce011c05f8ae700de00bc03d8c7f15c60034634849b002a17e468581b10ce6024473680c515da10b4755852b1dde071c2f48e191ac204ec265852f0db6144471689ad1702237c78f884b004207546a5803906561df43e784ed0be616e467a403b9a9616e201cc625101a18dc21385f70da6193a01bc047001e000c574801700f62b2c05f84fd156e2b9c46f8015001a1da4195843d016200dc0c28789034e28c421189bf00c200e201bcaed008e2ba400b8ae7000600542168eef001e3aac2f48e190bf231a424d8d610276342c0d884cb0a5e1b6c00686730a2238b44d68b81012239b40628f1f1cea00840ea804715d2003c55b800d0ed20cac0018aeb00f62b8c5738c7f002a14ac5768539038e342c46f833b0bf235846348103082619442b383ed006e0d9c51d8cf50a4217cc13f40398f6a2fa201bcae3114e2bfc58180f504c6026c07780dc805f237c49b8a450ef9005e006801515ce2bb4575852903e607c41718ae4802b011c2f48e2d1c322ba42fc8c690936358409d8ae71a1606c4265852f0db61b9467a8bad15ca071c54f8083135a2e046b4800f00063aac00a865b06da197432f8087108231fc13080fd0912237c27e80bf122a1d3c5768eef1cda3bfc54b842d018a1a5404681de802b011c2f48e2d1c322ba42fc8c690936358409d8ae71a1606c4265852f0db61b9467a8bad15ca071c54f8083135a2e046b4800f00063aac55b80551cda031400a8f1f159612240548e7501622c7c6a5801e802b000c006822315ce08cc5728aed09ca1cb40238c690936342c0d884cb0a5e2ba467a8bad038e2a7c041800f156e015473680c505ea08ac2f48e2d1c3217e46b0813b0db61b944d68b811ad23aac219841b1596024c2368c7f1a96007c58f80b11cea054c00a8acb1096098450e8094802b0174255803911322f3c37b400f95d2000c0008ae680072b9400b8003001a00540f68ab715d2237c00788c713a61c0c52584bf0cfe1e3413985230a5607b457f819b15c62bb459e8ae70296147c338819314de0a7c5d785c708ce0fdc0b684c8801f00345748047002a005c001800f1e3e07b45768ab7085a3bbc40585e91c5a362c70c8c690936352c05d84150dca08b40ab8ac1135a2e042fc8d61167a2b9c0c8814b06363884058803d1d5633d400f86a103aa39dc010862b01a62a74314858f10ad008677f8e6d029a054c0ba86f511560262007caed15d607c40f98b3d05c62b9a001cae515d6011c00a800d167a07cc0f8801715da003c0178f1f0a7238647168d8b15d207b4634849b1a9608b40ab8ac1135a0cac010843d0162388401e8cf511be14ac01d8003115e00dc2408a4b0f122bfc08c877d0846139c030852d07a500de21680170bea011c2f48e2d1b163864634849b001a00546a580bb082a1b9457481ed045a055c56089ad17021bb47778eab0dea3bfc38285390bf2358459e8ae71a16007c0e3814b0d42075473b8153115627a478b86cf0a063bcc44f80370032040c3e48188807726dc00d403795d2003400a81ed0bf235846a58d8b008e17a47168e1918d21c4a010caeb008e003400a8b3d03e607c400b8aed001e00bc78f8d8b15d207b47368eef1d560cac46f8ae70322052c18d80b11cea00841358037149600ec3c4877d084601841e98b6913f100de00a80471b162ba400681ed18d2126c6a5822d02ae2b0473680c502a622ac78f85e91c5a386405d84150dca26b45c0814d1dde1bd42fc8d61167a3bfc21689e90e0a3c5c36785031de605d40ea86a1003e33d2010c0471b162ba4006801503da31a424d8d4b045a055c5608e6d018a054c45585e91c5a386405d84150dca26b45c0814d0dea237c00b85f91ac22cf457180b3138e1a843c4842d03aa3bfc3828175012d003e5748015002e003c406862715c6034c3148020805f0b8c573400f95da005c08981d3024216b40078f1f008e17a47168d8b1c3231a424d800d002a352c05d84150dca2ba40f6822d02ae2b044d68b811cda03140a680170c6e203477785f91ac22adc3b487ff15ce342c0c881c7063602c473a81530b7e00bc5718c7f004219f43148a7707061a8453781d50dee2d4475581751de6059c0d186550e2a185c67a402f89fa18dc46f89c7084a06ac43788871346109c1cb8a31148a1df4497842f02f2198a007c00d002a07c40f98aeb0e36003c573401f95ce342c052401795ca003400a8aeb002e149400f40218a3e2b9a00bc0171d563c7c00a8e81008e17a47168d8b1c3231a424d800d1a9602ec20a86e515d207b41168157158226b45c085f91ac22cf45718c7d02921b0c18d8ae71a163884058803f038e013409388ab06022bb47778cf51de616dc0b3806b0e2e10b4024401795ca00540238021021e005c0068ae9150a2a0c53d852b0a4607b40f881f311be282c51089b315c6066c598865903920d54384811f0f7e2bb419584e5028100865728aeb004200540068525003d00860108eab1e3e3bfc00a80470bd2) (ReplayFast.packedGroup 6 0x3b4455801f113e3a2401186a115ce12942ff89b480432bb4209826712a6009403c824300a601fc08e81371765007657580050006006c58989d307e200642c28241156a2bb4009872311be2cbc5258ae513e60cdc5488839044a0f643f188ff15ce0e5431489428037000c57588df15c600145258ae513a62ad457682a700361614451801307b21f8c30085d9105623fc4f98ae71532250a00dcaed000a00d4634849b18fa2b8c36180150996044467a801b00062bac3248d8b1582003c57288df0bd2292c716833709763a041f88eab005a3bbc5738d0b0102071c4dd802114d2007401486f501da22ac015889f1d12008c7368a9d14aa259402b803715d600cc001403783361b142e6403580062bac19b83f10afa00b40178aec8067052c14e895c805f15f414e80ae803f06840d1842d003d00b657582e107c1008e7168088803f007c0118154805706840d1801f058e039c2168022805317a41924027897604f2011cf17046d00867118512803f3c7c082401d97021ba200dc0270bd9005e54f85ec80270b0c57c400595d60014001857d15da0a7405782e10505003e16b819e800b2ba45728ae70036277c4ee800f1062004c161884b000a0bd400b85c5108601bc086401b95ce2bb400184f1001e004c1618005122a0c2c08d8a9d054e21ec3e0801b003a024c57583db05c2206c2ef826b006a09a42ee401d801e00140498ae280370014001800f0126038c57140138006004c0168aea802f0bd413080308027003c57180930009003e007801305862bac00183f10031003e5748005114a2bac009800315ca3aac634849b18fa2b8c3618015099633d401385ed0222362c56082d7002e067c73684b5059238b41618ae70102003c01480071cea05340a988ab06022bb402180c91e3d005e324800280272ba400988a50009004e575801b15da005c0028003156e0074544873513c22b945738aed054e0fc42788013143e032c1888134803b2b9c57680030036005c0028961003a278413081db15ca13c400984f711e6083c039401d8006005c5738aed054e001443d8ae509e2004c3e085dc8037362c634849b15ce342c0d884cb0a5e2b0457482a115da000c0648f1f002e09ac2fc8d61085a3bbc7368eff1a96355418d8531096a006c4f08ae519ea13c4009814b143e13dc00f846d0d42388c37d8eab039e39d43d08417138202aa00dce6d18d2126c5738d0b0362132c2978ac10542352c6aa831b0a6212d478f85f9000a2adc6b08003085a3bfc48c8eab017a38b400381df1cea00a43508ba8802f31a424d8c7d15c61b0c00a84cb1a16023c17385ed0222362c56082d715ce39b40018aed1dde032478f8649033e12d45728081001e388c0038e6d1d5619242ce80b4802b06b4573400f9b16003a002c00515ce00045744005800600141618aeb002a0cdc536401595ce000c576800505862bac0648f1f1d5610b47778d8b18d2126c68581b10996044477f8ae318fa023c36182e70bda2b0413b8ae50102071c00885311c46144c2b080150c92000a00ace2d00f900465738d0b027d003e0c786b4800b2b9400285e91c5a362c634849b15ce342c0d884cb038e352c6aa8bd105a22b043728cf5175a2c6c35a8b4d17022bac6c58c6909362b9c68581b10996000c6a58bd11582071c67a8bad1aaa2c6c35a8b4d15da13c40a5842d1dde3bfc19b80c9053a3c7c0078a1f0826004c4d08971014206dc1db894317b60934123850b09f22b3a007c0811c4600a4755809e801b35842fc828e800b2bac00182d9081e037a001c00d000608d4002800d03da000c574800f000a00540088ae70036237c3688acb15ca272430482650b460432008c003002a2ba40088e6d153a1122008cc6909362b9c68581b1099604440018015002e2b940e3800d000a2b2c08b800f15da10b477780471e3e3bfc7558aeb0246078c2f48e2d1c3200745718c7f0026352c3718d5517a21b6c37284b519ea2eb4101820516362eac4d681831c6a388406a8899082600442b283b2803b2ba400780930005005e573800515d62b945768b3305da0034280813104ca06cc01187ca802b005400281ed00190056572800315d22b9c023884b001e001400a801b04ca2b9c0a7813106b6018446f8bb7002e2b8a00dcacb0911005e576843315ce140450b84e5149606cc0328061003a28aa00ac005001a07b400a80031596237c0078ae9109626dc315886312aa2a745458af306ae20c40198379003500565728ae7038e005478f8e6d18d2126c68581b1099604440078003008e3aac5748aed159600140068e190bf207ec049814715c631fc67a85f3009e009c2f686db05a62eac25a80c5015239d40588d4b01a900565728ae70a022ba4007800315da10cc002884b15960994098804711be2bac272814f142e06cc3fc802b00c2070400e832b0efa2814508836710f62504576887b09ca10cc55b8075123209e42c68134800b00540068b3d15ca3bbc00a8aed0a722b9c0e380470bd2386457485f918d2126c6b0813b1a1606c4265852f0db6003433985111c5a26b45c0801711be3c7c007800309fa02fc56580911d5639b421680c5006e078c3de8ae318fe001433e86e7016239d401c886700de04340178cf50076075401088191496274c1ce877d126a239a01cc00f00062ba40488e6d008e)) (q (ReplayFast.packedGroup 4 0xe001800115d60b7c43e400195d2001c0048acb000a000406089d315662bac00186ad07e22bb448b8bb1054e0e2407b839307cd002657580030afa0fc41a08283005a0b742e3857d078a2bb2000c00700022b9a003c013001200144e98aeb000e2af4001800d0b0a2c2c48c80c71496237c1ec8981000a000c47e8788801b000c57583f10032001a004c0071626000a003c0030c92000c57682a70026006c4528e6d000a274c634849b18fa2b8c36180150996044455e8aeb07e23aac6c58e2d0216292c5738d0b066e023c77780090b0a15dc2b780db00620e24259870902862b9467a80810cfe005c00884a71582008c6a58aff001e001c0a980270bd211f445585bf003e05d4006869d061900265728eab00262b8c00d8eef114a39b425d8c69093631f4361801509960444685808f15ce071c00b8d8b1582003c5758011000e04f437a8003066e0fc40168aed0bf200cc6a58d6101661a840118153115600ac0ba800919e9006e0018aed15d60d041f8857d005a00bc001401380062bac1f88eab0bf2362c0028c6909363a0425d86491496006c589801911be038c2c289d3156a0f641208b2f002628ec5768eef1cda2b9467a8723054e27cc16083b9076a132c088801d18fe00846b0852f15820bf40078b171a961bd43b88997000e) (ReplayFast.packedGroup 0 0x15d200040058ae680030004001858115d5))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808100400a00000845000200000000000008000a000000810000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808100400a00000845000200000000000008000a000000810000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808100400a00000845000200000000000008000a000000810000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 52, 59, 85, 87, 103, 157, 172, 174, 178, 183, 205, 207, 218, 228, 235, 243] 0x808100400a00000845000200000000000008000a000000810000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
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
