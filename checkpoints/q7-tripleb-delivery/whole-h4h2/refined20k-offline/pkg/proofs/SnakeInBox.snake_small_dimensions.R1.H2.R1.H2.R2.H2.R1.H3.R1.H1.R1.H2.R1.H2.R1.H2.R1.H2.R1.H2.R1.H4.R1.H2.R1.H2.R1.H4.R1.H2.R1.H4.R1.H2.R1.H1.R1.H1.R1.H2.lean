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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1036116836f117a24b2205caed08c211a405784a3044d100e57381310a020b221fbcab70ff90f5e0988490878b2a7454543c384ae1bb439a86e6877f090c59e823c87530eec1db8226872f06d4573438b953628fc56a437d90421f1c44d437b95d224d449b87dd0fca2a6c54b8af910420de640f836e86ef215442e8af886eb24a45cb892c86e72a7454f838086e327644ed821c86df24e4499822c86db23b4525892486d7177449c890886d310d4297435593260da21a9c35306aa085a1b4c99504590d9e07280e7044d0d3e1a8834f042d0d961a1833f042d0d8657582df05c50c8e1908323044d0d767c28f94859f0b3c6eb435b859e37521acc2cf1ba50d5e1678dd085030a0467143458502338219ac28119bd0cce1408cdc86630a0466d429185223352197c29119a50cb61488cd086330a4466743178522333214dc29b19650c4e14d8cb086230a6c657430f853632b2186c29b19550c2e0058ca2855b0ab46294309855a3142182c2ad189d0c0e1568c4c86030a8c622428b851630ba17fc28b18590a4e1498c1c85eb0a4c60d4297852e303a143c29718190a0e5ff8283050e2fc2179c28317d902a656f80a8811f2b6c04742f1953a18ac3f342e5883e035a171c3f107c10b5e1a5821685a71b2c3668af880fb01f410b42d181b62b8a167cdcb00023732166ccb50de632da165c80910162034407822d12a2254c57c42c983622b9a163cae301ae009c06e42c593ba277c10e42c38eea2dac3b942c1984a309c15bc62d15d10abe61a8641186d0a6e653825719510a466648ccb026704cc573428f996a2c9c65b428999ca339c142c16315cd0a0666b825b19b109fe6498c91164231a2005cc5700160a8c1568c8d04fe310c6298c6300160ab41458c8d04fe323c63a8c7718d2317c62882af187d09fe63f8c7d186a2c7461b400b856e0b041568c550546311c14d8c330526308c1488281050a0a24147827f00163e4c7c88bb28017002c5e0427f84fe2f3a147c28f17b10a261448be6850b0a145fb42818502301a148c29118290b0662b8c66856f0ab4151828b18f231ec6348c5718c6314c62282af985a309458c8c2685070a0c5ed822f17b90a0e1418bde855b312412c8c4a85470a2c14d8c3085170a8c156828b050e0a0c6008c0317f62fbc5f88beb17be04d45ee42ad852e3042151c293183d0a6e14d82970522304a14dc29318410a5e604800318150a4e60b825318310a46140828b18090a06142828117e90a16144828517c90a26147828917ad0a3e14782911f223e3c5d8429180162efa147c27f17990a2e140828717e50a06142828117c50a16144828517a90a26144828b1f1e3e345d7428b80162ef2144c27f17950a1e140828317c10a06142828117a50a1614282871f1a3e2c5d6428780162eea142c27f17910a0e1408bd105060a147c48f8717510a160058bb6850709fc5e2428185020a0c7c58f8917550a0e0058bb885032f1c13fcadf1785002e56d8bb4801300245b4800a84fb00245b3800a84e300245b2800a84d300245b1800a84c300245ae800a800f00245a0800a800b0014584800684b70014583800684b30014582800680070014581800680030004580800284af000457f800284a7000457e8002845f000457d8002845b2b8456e8af4844f2b7c56d8af2843b2b745708af0842f2b6c56f8aee842b002c56c8008841f2afc0054209939e002a103c8d5000d07fe469800683f3234400341f7919a001a0fac8cb000d079e453800283cb228400141e3913e000a0f0c89d0005077e449800a83bb224400541db911e002a0ecc727000d06be3928006835b1c8c00341ab8e42001a0d4c71f000d069e38e800683471c6400341a18e2e001a0cfc715000d0676372800283371b7c00141998ca2001a0cac64f000d064e32680068317192c00341898c8e001a0c3c643000d061630a80028307183c00141818c16001a0b4c609000d0566303800682a3181400341458c06001a0a1c5ff000d05062fd8006827f1734001413d8b96000a09dc5c9000504e62e38002826f171400141358b86000a094c0070b820012090c0070b7e001208bc0070b760012089c0070b720012088c0070b6e0012087c0030b6a0002086c0030b660002085c0030b620002084c0030b5e000207ec0030b5a000207dc0030b560002078c0090b46002a077c59b001103b62b0800881d7157c00440e98a2e002206cc5150011033e2168008819b10a400440c985a60012063c2d100090316166800481870b2400240c18582001205fc293000102f6148800081770a3c00040b98512002205bc285001102d613f80088167051400240b182860012057c141000902b609f8004813304ec0024081826e001203fc113000101f6088800080f7043c0004077821a000203ac10b000101ce084800080e302f4002406f81760012036c0b9000901ae05b800480d302d4002406781620012032c0af0009018e056800480b701fc000405380fa0002027c07b0001012603b8004808f01d4002403d80e60012016c071000900ae0378004805301ac002402780d20012012c02d0001008e0158000804300a4000401f804e000200ec0250001006e0028023000d0066002801f000d0056002801d000d004e002801b000d00460028019000d003e000801100050036000800d0005) (q (ReplayFast.packedGroup 6 0x83a288c46711be241c288836e8b17237c3198639098e162610e82c50e6a28922c3c8150ad7206c57c44b3949612ca2b3cae70acb099425c456395c6104c575456188ee2a222a6c9d713aa087229bc36f120d149e6928d3a802f008400b83e2895318cc40040df81be2b8a243c1e303ce2412216caa909510e2e0cc81930d05005e51c85271ac200b468f803319e6007c672802b19220c2c14d8c57003a2fe4141829705260a2c18082ad18c600c46348c75058230ac620830918be31c46458c9f0626331c148828119e2341401b8beb05e62ff414382f5185230f41828c5b18da322464d8311198a0cbc1a28cef1a0234746988017186a30e41818c5918d6321464b830f19820cb419a8ced19fa34646968d491a16344c6948d451abe35c45738035007a390400a8dfd004208bc24385350a8e2bac2098c7d190232541868cbd06320ccc6758cf91a1e34946a08d5b1ada36242a6838b04de153a1c5c38b10b62ba21c5cdb115d62d5c2678d8b15ce3584233819f035a0adc6bb88051b06060c31f854f04ba36f42af8537100614cc22681af1d0206b46bb8f11034e36842408ebf139a2bac2088f7d16ae38b47658ae71ed6123c70c8e0b156a2aa45588ab91dfe34dc7ad8d3b1aae35a46bf85611e6a237c27d82c5120e0874771846b08360784459827d15862b547368df115da3bbc6ec8f75071614fc2568d4d070635441de844f1aca3aac74b8a171af63c7c216454d805600740188037002e00d457385350042153442d8ae88a9b2bac5ab84cf08ce15343128ae88ac3140428788df058a241c5168ac308d5157e35f87bf1135153e57381bb16560e5a2a6c36f11be241a29acae304d60382243c031006e00cc01a80210a9a140c2438875139a196c575841316ae14d4267836f11be241a2a6cae308262baa2a3c40f15d5121e2438b5715d515060cf81ad100514de34886990d0d14d60c3818b0d6514ce79f82691e8114c659d823a8a4f00b400f801d0a3d148674a83bd1d2d147e573813104ca06ea28bcaa9156211aa1f1caeb07c62d541ef40a7814e190457145079cd239f2226ced504c23b5a00bc021002e113227bcf5f01a9113657583e316aa0f7a06dcae304d6036a069caeb06920f7a048c907126611bc226408f89ee08bc001801d003e00c401b802d005600d400b8ae70a0e190404784b709ed023e23f8a39159a237c069826f011e241c0488513122628b4162861f15d1144e46f8a390956245451682c50c3e2ba227bc021002e13dc575450795ce2b8c13580da89ef0cdc1ef44cb92c611b200bca39002d02a60548f6881ab02a47b3401795ce00b400f801d002e09bc25c401795ce132c4e6801701aa19040198035005a00dc00f801d09ee141c25c851111be241c1b7819f04ca144a281c8510a0514561548aec8a2720140d4844c8a23189457445099232245448345078cd219dc35945038e72069e3b881a70edd13ee39a86e90edd06b60d681a90ed913de33586790d651356428865b10fe1ce456588428737195c30b401789ee0e6c1c884cb01aa190400b8035006200b401b801f003a000c57583d3097202444db838509aa0e1a27bc39b099600c401b8021099e119c42d8ae889eb15f457541af835e06ac3b644f38e6a11da26acb4315d9133e4de83e187c22baa243c48715d626f41f0447588a211d423344cb96362b8a264c38516860e1a216c0a91b36365c6d68dab1b7636e46e48dc7059e0d6c6f58de71bf637e47048e071c2e364c70a8e291b5238946c78e3d1b6e38e46d28e531b8a393c6da83591cd6370c6f18e7d06ae37dc7488ddf1c0a3a9c6fa8e131d72380c7108ec71c2238d47698e1d1c963b7c7188e671dd6391c73c8efb1cc63a347858e751d463c6c7448eb51e4e3a7c7628f331d623b4479e8ec31dba3d1c7678ee91db63bdc7738f071de63c5c7818f231e263cc47908f3b1e5e3d1479c8f511e863d647a6842c898f08b41b788dd115a2422261ca29174e289a25dc269097512fe78784a71e2112ee26e849f09e61462256cf530a7e3d52240c9051732240a055c9a315f102a67b182711ec90246571846710c6216425b8ae714722b3446f826f04ca12bc4828907126a07fc0488a2d122a244c2554091845e00341628657041e1a2c30b86bb14fa12b2047c0210881005e01882b709022b8c25d8641002200345738265015202ac00b8091011d12f64b082c4895712ac571419f833e06843b644bb803a007c01684b995ce06ec5958396896f160457544b39472237c23d447792c211da258cac715ad12be49b8a3d120d12b640081a3045912ae3568b7f0d5d083e40287fd041e12a65588af8885b3d847ab842c891f3cac5208f2c890f214432d868489072d5c1f04481805a007c00e8ae704d611fe5738397165606ea23dcacd13a628b2220c44115d511e60c2821c88ef257c10e41bb83762b9a23ac85b15d111be0cc81a9045911b61ef8aea88d724d449b8af888cf1a145bf868288bb0f8c575445b90b62ba222bcaa7155e2be2229c4651686119a228caeb137a0d041f0444f924e2e64492444d8eda241c0d6836e888326f4217c33707cd10b67b48f5f1ee23d9c7bd8f6f1f063de47c0835c8857125c5a484988853237c513442784e21592212c26b0485107642887390829106e46e88b1120910562ef8a390edd) (ReplayFast.packedGroup 6 0x1b9a146c0070519178613e8ad48bb31f7457440d781ae2b8a2e7c2530c2d17363568ae28b971ad457145a18d5e2b8a188c6b115c50c1600485a0852f0c441828c9b04fe32446498c9d0d8631fc6418c6d18ae0a5a182c3050b960c1462b829718de316418181b505820bd4143858f05e62fa45868bea8b9731a46368c57052d0f6674a83d91d2d1726574862b153a1bcc3ee45c78ab204c40c145c595c609d402c80d6887f10fc10b4575801215d42d040dd81ba2b8a2e1ca2b1736288a2c7c58f17f912b62568f588b8312b47ab4305860a3222160c2c1185106d60da8c388b7f2ba431485bd95d220343f043259c820c9472145bb9aea20446bb45b995d2202c37787e48b6f2ba457c85a3101e1f822dac005044d16ce6d882731b5d16c66c18d75167e35da2d7ce411276390a1efc3df15d516b6153838080c301842fb8ae28b570ea42d4c33707e20e222d3c36f0a8e08b22d2c57d048906e60dc8ae68b472a6c54b8af88b3f0cdc1f2459d95da2a7c15384608b370f945a583de87ef18fc1fb459991ce175c48245978e6a1cec10e427384e622245714593849608ea2c8c1f303e2085a18dc7490e9608720c1c50d03050c2e11785ce85ff2bb4250845285472bac18d831507bd0a6e03f80bf042d0a46381880b0ffd0a3e57182d116360382140c3b9076a2bda005c28f0b220a041488293198e0a6c0058c5705fe317c185827f18e1002e185827f054631d4645800b194916461448cf0851f341c682859119e60a3a2c8c29319860cbc1a28313851233ba149c3130b220c146458293054631da2c8cca1060a321c63e8c7f193e324c5918c90860b0a4c6398c57052f0a0c62d429385060bfc6304283860a16442c98293052e163c1414593858230aa2c8c1b51875163e2c78ae317f217dc5fd458f97f201845fd458d9b7a001c6df458b9bfa00146ff45899c16238c70645878b0e2b8c76584231d91161e76489cd1d95159e7958a3b1e5912b62568aec86133dd413e8f76855b3df40048f7e85470bfc63282ad036a0a8c62142ff8612159c16082fe8acf06d461f45659be20afc6f74563824e06fc0dc455f95ce070c0288396836b30d40538c368363324464986d90daa08b2040cae7036202040da4547916a243228fc9b513622be2289c80d10160dba14ec00105ba0a7227dc94715f1139e492892f0bd611fc116893f15f107e6497892903f217ac116447f927a11fa26fcac3146e289226aca45146628a214ec29d052912de5158b9d1449123e3f18ae888ff250c116445b8cb2174c2e744498cae196410e441b95c618cc357819910010c065748a9d0fbd0b5e157882108d50abe412882906dd0a2e5448b9f152109be1a382d6841f2acc4e98a8883070af424840ef8d7a08b2020c367044e010406840d591d223ac10e406180c22b9a048c4a3094a089a047c44b0892085a01ec4df09ce2bda01bc539087614ba01ac53f0552118a019c11d08a500c6135814b077d00b615a84a30057126c595849480431b6c36e8af8803f1f243e28af8803b1f1c3e68af8802f007c0188033045e00740108003006e00b401e802b006a00546fe8017041e023c25b845b1b422b3451c8d1f19e63394648830b0536315c5fc8283052e0a4c1458301055a318c6348c75058230ac620830918be31c46458c9f0626331c148828119e234145f582f317fa0a1c17a8c29187a0c1462d8c6d1912326c1888cc5065e0d146778d011a3a34c41578c39060631646358c85192e0c3c660832d066a33b467e8d191a5a35246858d131a5235146af8ae71d923904705847f0966237c077826f1dfe13547be8db10a3e362c6b0826b045209746b88c7d1a6a36f46408d3f192a356c1868d6d197a362418c8d9b066636b46758dbb19f2372468782cf1a4a34ec6ab8d691b0a365c6d58db91b8e0d6c6f6844108ce241c575857d0ade3d247ba80d5122628b416286570c721864343836f0122067c40240d58a66113446f8a39120e120475f8db11b423db478f848f1c32144c31f81830b163a042c482c5035e06b427a8487083607844598ee3145a3c446bb8e591cda37c46ec8aed1dde295448b8d7f1bf6379c2568f351c5a364c7048df91b52385c7038db71c5238546e28e3d1c4a0d647298e391bc639a47278df71cfa39947028e911cf2384c7468e211d5238d47258e611cea3a247528ebb1d8e3b4c76f8eeb1df63c2c78d8f271e663cf47a38f4f1eb23d840548f711ef63e0c1ae8f811ef23dbc06a8f5f1eae3d2c7a28f3b1e623c8c78b8f071dee3ba476e8ed11d8a3aac75a44b7896e005a27acf5b0ab63d72047c01d0056083c06f808e841f28e400b84f5041d0f664d389a104590f4e47289dd1449083e22d8563041e005c018803515d60f641e9802d0066007c00e803715ce08bc0cf81ad09f62b9c2b244fb8b0212e412e858504de157c46f84fb100a18e410e82c5145a29142a389b3137610b42a045478902119c20d848711660adc57683810a7e2a2a288cb29036d083e0188035002e00b401b8003003e0074117845b0a8e14444e68aeb0ace104c57389b31376083c4dd89b315d6159c573810d11ba131c319854f04de16042c282c5145a29545278a45036e04cc2c38804841f153c13785810b0a237c2c486570c721acc35f86bb045a0dbc48481f5125e295452281b70266))) (q (q (ReplayFast.packedGroup 6 0x125c3bbc49f15ed1dce12580308ec320341164747901a17e23a2c26d15ed1d0e17582e70b211d0657583e5169a0f8239fc76d0ee6094414283be8e7b1774398ca390e5f241c5c989088e5b2b8c2f585cc8e57203440047298dde1762393c49f09f2126238bc80d0c6e20020b4c5db120e1c5c0b48b770d151c9630f85ce8e472bac1fa83e4847f08e4598823e8e43177448381810ee118ee31d85ce8e3f26dc2ef862b10b61a1238ec24904ba0efa38dcae304d6037238ccae304ce035a38bc16902b21a1a0c9c5d90326123a0fec1fd04020b2238ac8490e0a210a389c54b0ab62a22388cab50dea144c1b7870f8e06200a366c1ed0d991c365228a31145910fe29c843e8e170a941db83888d8f0dbc40b86c68e0f175418547058e6e1ccc10e47018bae0c2a37fc439086e085a37dc22d06de22fc49746f990921bde39c88428deb18cc40686f1900a2e1c40046e78a7e14e454741cf8392073c1d4411583d20452057caed054e11842f680af0b5514465738511072d10fe29f8a8a887b10f421f46e58dba1b5c04584c88dc700e40a6802e8dc30aec14a46df853e0a5236ec1bf03860ea236dc12b0be91b5e0df81c3044d1b4e39c8a39096d1b4629c852e8b5b14fc576836507e216b2366c2650496052c122453f8a7e2bb2365c2ed05de085a363c46b10260dba35bc5211d451ad6250854309351ace7788f048d633bc478043359dca3b0419a46af9d363ab2356ce711d151aa67388e848d4b391c72e46a19c3a38c2187ce1d1c6d0bce179830e8d3b35ec6c746459aa235922c4cd511ad50cc61988d3a85130a2468a456799f234522b2c2891a1d14ce67c8d0e89f70e6c2c48d6687370e6c2b38d5287370cc42b28d3c86630c5c1988d26862f0a2418b8d1085130c341448cfa8107094c04481eb01050df642a800706f90d764b0861f04a618ec1cd427d90ba09f44da8a3f15462b52141c2830c890a1e1418c83050e14cc64c430d85060c341ae8c84895b13ec256458f8b1e12b230ec4fb0c391a662c7861c8d2b3c2c78e46939e1a3c6a347cf0b1e3519fe7758efc8cfb3bac77d467b9d720d6233cce931d5119de7488ea88ceb3a4c753466f9d223a9a336ce691cfd19ae71e8e528cd338fc72946679c7e3952332c3331c5116362c68e288cab163471542cf9b360b3a329cd9d059d19466b98d868c9f35c46c3464d9ae63622325cd471ab919266a48d5e85830b046994647858234c2005cd310016346a322cc8306190a0e322828318b9191662c8c6e855b3db415646439ed60ab21a2cf6d1ee10cbe7b58f7085270a4c68c43138526345a160c2930016347214bc2c119f90a4e3218313068a0cbc14b82931989190e1608d028c830b0467f42ad9ede0ab2054cf61015112b67a884ac8c3b3d3c25645c19e9a17022d9cf4b0b8113ee79484fa8b1f3c9c27d44e79e4a139a2c3cf2309cd0d6e790835a86b33b1c1ac43579d8a0d5a226cec3089a161c767444d889a3b6a199cdeb066516366f68332865b37a4196458b9bce0cb218ccde306310c3e6ef830e859f36b416743039b560c0a17acda905e90bce6d282f28b13353c2b3cd390acb348c198cd0d062f0a2467b430d992e0a1a144c53305120cc418b8cb9192a0c32144c28919d114ce640835d98b231aa0dacbeb03690c265f481b4855b0d7415683091ef50ab61568f8286bb0d7429983091ef114ce1568f8089f713ec79e85671e6513ee2998f4689cf139c79d85671e61139e2998f4486b70d6c79c85671e5d0d6e2998f4286b30d642c38ed286b3113476f435786ae161c7684357889a3b7219ac3350b0e3b3219ac44d1db10cce19983350aca37ea19ac58b1c110cce2c48e16865b0cb419985651bf10cce2c58e06865b162470a431986320cb42b28df6865b162c70243198b12384a187c30f063215946fa43198b16380a187c5891c210b3e167830f0b6636ea187c58d1b910c0e1ad83030b6636e2181c58d1b8d0bd61ac82f50b6636da17ac58d1b890bce1ab82f30b6636d2179c58d1b850b061608335052e32fc19642c1851233b2143c28706660c641878cba850f0a2467541b5860606d416082f5050e0bcc2c74423939a108c571447f90122034407880b09ce22fc11685eb125211fc27d454790122034407880b045a147c2a3445b8b2e035410e85f108b5045612b815d0256045230bc2530c3a185a317caeb069a104c2cd462d95d60fc42cf4429947210a2234caed153e0a9c234461584ae10e408d811482cf07a4133858102ce0912309c22f08b5184612980a3010500ce57684a50065098613089ab13a1183e1298089067a020a258c25702b604b408a4009801212c2306c2530735182e1d68b49075d0386571804700520382304c3b116360eaa11dc23b166608fa303cae90fca2de43f1414784b6129409381bf023a051a229c45315d918163f08ae88c071f7c57446018fca2ba22ffc007113517f600088aa84d309a4531427184e22b022fdc00511b5165613e859487d30fa457543e787ce2baa1f2c3e515d517e612c8654852b000414a45f780061832230c46115d917d612b81148863098421845f384b61ca22f7c253010500be117802e836f06dc57342d5800a0b522f6c46915d9117e22f8aec88cb1194576446388c62bb228cc2690a3106ce0d98ae680f3000c03c45e984ae) (ReplayFast.packedGroup 6 0x38e47278e650cda047c5548ab115d218ac3ae411f908e1f7c18c8e211c6a392c73086791e3e13140c68033023e089c43489330602177c3b1430185d224cc497411799e6159c6978d431ab235b46c18d970606163433585331a5634fc6aa8d691afe364c17a832d1c4a38e47278e650cda0a0c31583011586045a180cab115d22b8c315827d022d05063de81f103e6148c2928d0b10d61b2c6898d43098635641428d6d047a1c746c18d970606163433584a9125e0afc01587770b2a13bc22c8cf31bb214cc2c58d2b1c4a34fc71c8d551c9e35a47328d7f0cda364c17a81410e5e1d443aa87b50bb109a6019822683f32ba4397827d06de11ac42a85be822f045c5c185bf0c0a0dbc0fc872f0e7a1d6c1348546822f2ba43158aa915622b8c18086710bb2180c08b812112661d7c2a381f904d11d8e0fa89088ebb1da43b287630eba21923b4c5d90ed219c2254c36f0a2612a242cca7f10b121c60c781970dae124412c82bf06de24ba436cab71d02156c57587410b5e38b470c8d8b1b3e358457485bb1a9634dc166885d07ca104c63e8c5704fe190414982c10c96193c167886b1a8635646b68d831b2e0c0c2c6866b1a16344c25f878109ea3bfc1f08ebd1dc23aac72c8e6d108e14843ef85070cde162c33d8e251c72393c7328e791d1a3a8c75a83571dd219fc347886d1d7a3aac55b8e811cda396457587410b5e38b470c8d8b15d216ec6b08d4b1a6e0b344358d431ab235b46c18d9706061f7c2c58e251c72393c7328e791d1a3a8c75a83571dd21e041f081c71a5234fc6aa8d691afe364c17a83191c4238d47258e611cea3a2474f8eb1089a3b9c77c877d151610fc0f881f30d9612dc3ac8757091e1764289808d12120aa41c0486d99e614cc6958d3f1aaa35a46bf8d9305ea0c647108e351c96398473a8e891d3e3ac42268ee71df23c1c3be8f17151607c40f986cb1e3e12dc2c382850b1e08f4054872d065e149c321864509ee1a742e082f306b61a8478986a51e061aa477a86af06691df650a8a7b050f3c7c7a4877e82832bac41d83e103e207cc3658f1f0a4a2bb425f878109ea3bfc2dd87410b5e38646b08e2d07ca108c75e8ee11a6e3aac72c8d8b1cda211c29087df1cf21cb418c86750a4e388433d86451c6a1a7472582f31cc21a8473a86a51d1e1ab47518e9f1d6a3ac41ab844d1dd23b9c33f8ef90d1e3c1c78b85870b1e02a4197864309ee17041ad8f131e063bd419a86af0d523a040a087fa850712fc3c084f51dfe3af47708e6d108e14843ef8e790e5a19bc18c8e8d0a4e19ec7108ea30c8a38d475a869d1c960d5c1798e611dd21a8473a867f0d4a3a2434786a91d3e1abc7588335089a3b9c77c8ef51e0e3c0c78b8f130c3a139c3be427f850609fc143472d9a3e34840c7819703aa024424c46718e5e0dbc49b819886032ba431583010bb220343f8822d0ce21cb2431c41315c6108c3d887110f751d3e3a6874f0ea2218c484486b9a160c4c5738d2d1a5e071c6898cf3052d21a65748003045a216c0c9481995c6245440c48658e5e218e1b7846b0d8a20542ff485d861217940da485983e207cc53d86cb1459214e68f87c31a4119e627a8e7b1d1a19e2427cae910161bbc42d848e909b1c9c40942f190b60bc2423c08b077613220e3cd1f038e34821e4ce9507923a5a41dc3f515d520e624a8b47093120ce571882d814a035a414ca7314de2892412c32f0c85208e2ad854b0f7920866a68d548f8b1f14513481f94ca299c5178a38903b24e439e481b956a1ddc15f855b00551ba62cb86e88f2b277440346798cf21adc33d8794834720040d187fc8013293c004481986de11ac36286330b41205e51c8a2490271ddc57b8495071a109a403c8b10bf91fee55b8aeb0e46108c20983a1073e2b8c1fb87cf0c7e04cc4008ae9101a1ec43c584910fef143c573477b8ef612862a184a109291e5633e8eb50efe1e5477b47f385d60b9c10b47e583d207ac10b425f84be08f23f1c59d153a14fc03a83810fc3014c10b47ad92522e5449547738bd624a239fc6ed04390986125814b0479050649c8929028217ac571826b0ee628e41b585150e7d077e574880b0f590666574862903260c040cc81df05ae2be428f82608eff3bfc25f868f1e0e3c5c3bf47df9bb214546ed477789421dda3eeca4b0262143c24880bd042e009401182c88fb705840b18429147229dc51447d1849e092457b46e98dd217a23e7cab70c7e0fdc0d188008f9305840b1842914721f165358a288f7b2a3c5d38a8c8f77108c20983750bd62b8a3cdc8090f351ee611685a7116a1ede5b7890a8e1f202c38747b58c562ba23d9ca45149e151a3d8ca4b0dea1bea3d7c0590b211eb65748251091e1bba3d5c2bb005506ae0d5848e8f3b1e7457147a98a160c123d3c1d30a311e9627c8af68f4708b41aa87a1917a26423cfc21d045e16423cec26b01ad1e6e4078af88f333a347514085810a17ba3cbc41715c51e561ab8ee88f2709ac3c8c16104711e3e02e86e28f1b2bac1fc83e105c20b742c8473f800624a40a1873f0de62bb429c838108c6022c04840d981b22bda3c5c36f045a22f4497477587ea0f820a8c76f02a21dd23c4c59714491e1e7838f168f0b231c525892e8f070f3c11347819e6a143c79b477f8d32161c3bec0a90b660cbc27b86428ef7)) (q (ReplayFast.packedGroup 6 0x9742168aeb10761d0408b87c9047a097479b83e51b3e2bb41f08ebd10ba315c7708e5914720784255442d947207842168117153a2ba2216ce6d0a421f7c134400b9a16002c7558aeb1b162ba46a585bb059a192c777827f10d6193c3208d43059e344c6ac86651a5235b43358d3f1b06141c6aa8d970cde35a4181867b1afe162c33e8d931c4a1a3c17a8e390632393c7108e651c6a39e47258e8d1cc23a8c21646499e063c4a314cd1f03aa3482180c127094a10aa134cf5d1e6e2bac41d87410b5e38646b083e5082631f45718aed1c5a108c1f08ebd10ba315c7708d371d5639646c58ae91a9616ec43182cd09523bbc77f827f1252342c43584bf0c8217ac1898d131a861fec16086491ab23a043278d6d059e360c3328d970cd60c0c283858b0cde389433d8e390cfa393c3478e651cf23a347518eb506ae3ba477b8f071e2e0c0413444ab9eba214c575841315c61f3c74085af1c32358463e8e2d1a6e3aac6c58ae91a9616ec54e870f059a3bbc6858e6d1dfe09fc323886b0a421f7c25f86410c96350c689864f1ab234a41678d6d1a7e19946c18d550cd6365c6b48507060635fc337858b1b2619ec71282f50cfa38e418c868f1c9e38847328e351cf2392c7468e610d6e10b673a8eb51d120d5c74f8ee91d623bdc2268f071dce3c5c7798f031e2609a627384ad01520cbc32184f70b6617047a4835b03e207cc3658f1e83c310442028a6514ce2ad45168501098a0bb4177855b15d214fc54e85950eee0a1a08bcae7022e28e20bfcd0b0a65045e08b878d0f7a2ad42ad8aeb10760f8416f82dd05c20f942098411080a2bb43a0842305f60bf442781e1148a143c2558aa915622ba4315811f101a20243f8851f02fe08b445a8975135209a421644ab908e0a1c04884590955078657487db098608f412e86290c4a187c2ef836f0b2e1a0449781e1121d18a6574811f0a2624bc40d853d0b2913b627684588c070a042f2c7770b1f14ec213458d95d22034314811e8a8f2ba442a88090c0d12ae3bb825d020608f4068815b0fc1116629e8594850f00ac24c838d00ee1f842644269958609f20bfcae30bd612aa08bc1171471050615f87770055045e575883b0e8216bc70c8d6107ca104c63e8ae31b3e2bb4716842307c23af442e8c571dc234dc7558e591b162ba46a585bb109e218c77f84f50f0212fc77782cd04fe190414982c10c96193c16781170a1e342c4358d131a8635646b68d831b2e0c0c2c6866b02822bac41d87410b5e38b470c8d8b1b3e358457485bb1a9634dc166885d07ca104c63e8c5704fe190414982c10c96193c167811710d6350c6ac8d6d1b06365c181858d0cd6342c6898eef15da213c43184bf0f0213d477f842307c23af47708eab1cb22adc5548e8102fe39b429087df0a0e19bc2c5867b1c4a19f471c868f1c9e399473c8e8d1d463ad41ab8ee91dee3c1c3be8f1704d229fc508828684d32a2c43681f103e61b2c78f84b70b0e1d4c3a6858f19e6348405485331a52149c1978d3f1aae190c6b484f71afe17046c9835b05ea3c4c18c8f031c423bcc71a8ee71c96113473081f91d6105063de81f103e6148c29286cb1e3e09a4574817f101e0502134ce6d108e14843ef85070b16389471c8e4f1cca39e433a867b0cfa1a3c13485dd0ff63a047468ea31d6a0d5c7748ef71e0e3c5c2c3858f01520cbc32184f70b820c041ad426995d212a421189090a2a0e241c0838d056e00ac248811f012204cc40680030ffa08b4263863903ea24b42f882c504d10c067898f031de63b9c2268eb11d3e3a2473a8e611c9638d4710831905ea364c6bf8d691aaa34fc6948d2b038e33cc2994269878608720fcce7503333a2474f417f95d205fc2ee81410a261eca0bfca4f0e5e07e45618818828318ac08fcae90c062e0c30241179b16367c6b08ae90b76352c69b82cd10ba2bac41d83e5082631f462b827f0c820a4c160864b0c9e0b3c3a0884f10c616bc70c8ae3082210145768e2d08460f8472c81411b16367c6b08ae90b76352c69b82cd10ba2bac41d83e5082631f462b827f0c820a4c160864b0c9e0b3c3a0884f10c616bc70c8aed1c5a108c1f08eab1cb22adc5588aa90ab61f6c740823d10b23d24685811710d6344c2f28d431ab235b46c18d9706061634335811f0e5e07e41b78937158616fc5c18198823f00b473688470fbe141c396858b1a52389469f8e391aaa393c6b48e651afe364c17a82830a6633cc01f817f04d1045e575883b0e820f94211841315c62ba442788630ab61f6c11e8d0b07c221647a48ab71d022ac46c58d9f1ac216ec6a58d37059a217463e8c5704fe190414982c10c96193c16785af1c322bb47168eab1cb2045c575883b07c221647a487410fb608f457683e515d2213c431855b005a2adc7408d8b1b3e35842dd8d4b1a6e0b3442e841318fa315c13f864105260b04325864f059e3bbc3c085af1c322b8c71684231d7a3b847558e59038e21c46968d431ab235b46c18d9706061634335811f156e3a0427a85af1c323af47558aeb174e27744ef830115522ac4574862b04fa1d72180ce6d0a421f7c283866f0b1619ec712867d1c72393c7328e791d1a3a8c75a83571dd23bdc3bf8f1f098a0bbc0c680750d96094c22d411f9516342c5618d131a5234fc6aa8d691afe364c17a832d1c4a) (ReplayFast.packedGroup 6 0x13d655b855b076113b65bb868689d318cc39544dd8d7e1b0457c44ab856e18ac2644495802e0134017442d881e108c1b787bb0df50df628084da86d718e4306432d90b6177c23342d39442287454442a995ce04c4496892f00c2143c164428790ae217c23542838bbe28e42cb81a6843f0a7c10f41ff920e07fc482426995ce0174573850d0262057c16441a98bb206a4302425195d2216c394421f85720a5210dc9cb05a6270c00f85f6812f02442154085812e0212100c811023d078612581570479061e2f58ae704d62b8a03bc2c900ee1b2a0a0c49109320ad40598226822f0dbc3dc40e9956a1c3a057c7b7121902362a28af680f7137457b407384ca1e42005caeb10760f941f08aed00f6093c124800b00e62b9c208840504ca08e40ad8161004a0a1404689d3149628e4514408d8ab204c43bb84950f560e74307821680e72b9c03d8ae90492093c5768aeb10760f94202841100e6292c3bb80ed011a2a7406584c8811b01ec1288da11b162ba42dd8d611a9634dc12582cd19e60a5c149885d15d6315c41d83e5082631f413f85671a5e350c6ac8d6d1b06365c18182c10c96193c167874100e6342c2998d2b1a7e35546b48d7f1b260bd4196865515da292c28784050822092412787770016108c1f08eab03be208c3d58141093200ac096839f073a3a0404682e10c1e085a046ca4b10462b8c57485bb1ac2352c6d08e2d1a6e39646c58e190b5e061c712866b125a38e42f585f11c9e399433680af14722ba43d987950c0a023424740af8c1e085c01282390da23d241414009955e0022046c6230e7d01ce575883b07ca104c571841100f62ba4124824f04a22bb4211874107c2045c17082dd01d214fc54e82a706e60e240468089071e0a042dc821709d21674057807300061ec439340e980f62bac41d83e50e8203a4576411795d203a408b8ab50e1e218a08bcae9153a2a5c29f8a9b1472104c5718411080a0924127825108461ddc07684c90712023404482a90b720dac08b8633101a1804400881f15621d3a08bca390492093c3af836f045a150c5a4855b125e22e43e884f90ef604cc09687fd0d9618e42cb87c481db0e3c1c6802a81d3104c5718411080a2ba4124824f04a2108c0ef88630eee208c216875e801701ec5768aeb10761d041f083e508261014208800b15ce07ac0f4821b022e094410d821f0492093c0768ae9152e14fc54d8ae3084607ec1008203040a03a41008ae9153a211c29f870b04b616e4113808d06e6132405d82810fca074c01181ba81d31d7c319884d156a00243ad8785125224bc03088c903fa06ec1d580e9050103b60f687bd0aba09241278251084607ec10081df10362ad4393892f0fa2204c1b780ed09d9002e573807b04a2368469b8ae910ba2bac62b883b07ca104c63e8d61082209241278aed0e8238b41f08ebd1dc239641348a4b1dfe13d43c084bf0a1e0c040f0853f153a19e43858e6d108e386429087df044e16bc00186290ff63a0400541e195d61d04525850f07ca10442028249049e1ddc2098ae315d2108c1f081df03c20df43c682e105ba1ef42ad8499050e04cc03b858d042e094c1b7892d0bd617c411682c507861d521bec24f0492292c0f081df0a1e2b8c10d821f15d209442118187125a0184164813306fa18cc406880486fb087c525850f0436018416481330a9e17ac51c81df06020924127877715d208b4002837d0bd6077c11680051496143c1808249049e1ddc57482511552156c015838d095617ac51c8a45149e169c3d989b51362147c402801d0d2217fa255c8470992089c04681d30c0a1a043e8437d8f7a200c291852510221ecc0158847071a089c213872c84d32bac41d83e5082201ec5748249049e2bb41f086710cf201ec5748671152e2a6c575883b07ca104c5718411080a086c10f82511b4209241278aed0e82108c1f08ebd10ba315c7708e5904d2206c558892f124a11ac25580610d8a0df2255cae9153a1f7c2d78e190a4239b479b8d6115d6104c63e8ae31c5a34dc388836f1dfe1f3c42984f5097e3a04005426980f62ba43388a9d0fbe14847368f3704a23684576883b0e820f841f28ebd10ba315c7708e59095609a23b1c4bf1e2d1d6e57189350eb611ac00e86c5037601842d0475f86de24a449785eb0df605023aec2e105ba1f923adc46b05ae1b142ff4755843a1cf645785fc8e5b074c3e846819022163a0c3cae9122a144c1b781870c0919e654e853f05c20b7415387e3071213a4140437d86fa153a338c07b04a22bac41d83e50492093c576874103be104c5718411080a2ba421188630eee078449784a906de156c21644ed8b1a16f415b84c8885b16342de802b056e0e3426441e18eee206c15f87bd0a4a00aa03dc07b04762b9a0c3c18b030e168203dcaeb10760f8403d8b3b03d207ac11e86cb15ce058c51c8117098501ee03d8ae6822f15643ee407b822e2bac41d83e508222bb41f081e105c20b74574853f153a0a9c27687e307020e2427480530502085c12e807b0479078608b8d6115d620ec1f2841318fa367c57687411c5a0f8475e885d18ae3b8469b8e591c3216bc0f08a4b1dfe13d43c084bf0a1e0c042168117153a2ba2216ce6d108e14843ef853f0e16089c00187fb1d0218a400541e1822e2bac41d83e51b3e2bb41f087c9047a)))) (q (q (ReplayFast.packedGroup 6 0x23be1d88067074d23b62a5855b1521236e51d81ff0bbd23661ba81870df5235e54e895515192356571805f0f39234e32d884b108520866c185b10b762082468cae300be0a3a23cc23d0a6211e2467c36f0b4e1774397477d8efa2ba2466cd1f0f963482379c6f315d1232e57486230bb12326002822c8133026424d48c58262206a45ec1330785185e3188616917704cc2f448b78e1217a2459c651151122be29f8539152122b6573826502c2100a455c80f0ffd22a66d088611b3d0a4e1498d0b1a25229e72c86511cad229632f8706914715e4367c341026d1b2636486cf0459146e29f851b1521198e46085f104390ae615f82b9124919863308663043922860e281c115ed227e47183e0913b28b45c68a2291372ba454e811e91332b8c20982c690f7060c28682bd16be124a3b5cae9153a216c43d47678ece1dac2ec48979e2e3a347838ea310f2209a1f4caeb066e103c1f44895849614c6298823c91272bac20b87f307c50fa657582d907d106a60d4822c885b2034405842c8fbf09cc13288008def2b2c43a865b0ded19fe565831b10ea19f632d88428157266c0554651869a2baa309c1090c250fa61f883e883a7072c0e983a88c27165c309464d8ca219346ba8d771ada2cfc6b0418b8d0e062c34245e191ce24dc52285f10f59086e2f5821a86b30d642f0431986b219f217ac2f506310a5e14b8d2c85270a4c69745e18bc219fa2c5c5e11df10cce2c587df066638aa448c58b1c4d223e2c58e2486af3adc1ab486190c22ba2446c10f13ba19022d6ca9d0b59087e173833f043d1f8629f87e08eeb23743ba488b95d6103c16c83e68ebf05743af479591ca1e523ddc40f0f751e3659e878c8d9b15f436646df886e0aec36f459d821e1672444c1eb06961842004c9c500110a7621b834705760a722b3c2cd0acd22161398875077d220e51c81fe9103108c1f2487f956e2a3a43ec5db121521ee37685d890f33ad41ab43c593be0f12110c22107c1017602e802e90e728e42ef890490e3255454e855c8d7f274c35f486d88c617b43798a3b0edd21ae2ce821c8ba31744185459d821603f42ce40df95c6037458880de8bc7178c33e47b59d3e11363da8eb1089921a668f801d1a41075e68f81d71a412196571805f01b5218e6498c9101e61b0c57146af9c822d4472143358d5e0cd22bfc57f15d52176463836c8c7b18f4392415595c6099c06e415382a6055410b41018eee0404082809090b335842dd8d691afd1cb62ef872c90af140424b8b491031158e2b18ae690ab070c0c645b995d2216c2dc484f95d2202c08f483b807620ea03dc4e100f516c66c285b11ac235a2426c33b0aa200da41dc02f042d174e2e9830a905702842f747e1953a1f82413c5e11ded207e15e86089037140424848198a021262409c2a50ff5201e1d68b4507551fee1c48b1707051f8e15282268fc31f841538aec8fc30ffc1c447dd814a0eb23edc84b0c561a123e4ca9d15251f1654e85d88f732b9c0db8b1103711ede51c8a2e88f309cc401436184ea0b22032c2d100ca035a0f3caeb0af20d8209fc13f03ce11e23bfc5af1c951b1655a8a888d032b8c072809b01b907862c081e08b9b0cdc20785cc81df1aec077467986e6172e1538aec86232b8c1888b7b0b95048e09185f48193032411343099dfe1a3c34c80a906123c1c78b85870b6613dc566867886ff0dfc5a98380816b02dc05a83968cf72b9c09381bf036d19964d989bb15f1190628a86c50bf90c26184877e8bc71a0433d43358bc61a0419a435b86120d6a226c68108990b36166864085e71f7c17943198fbe0c622c5c7df0b150c4e3ef8664852f0b341894289859a0a5a0dac1b5059a0a22149c2cd052513ee16681b509f515960da82cd0ac90cc616681b506610c5e16681b5062d0c3616681b5061909fe16681b504fd0e6e16681b5073635aa325c2c10c951a661848698895b0c24256461d86121872273c30909cd161e18485868cff178c33f467d8bc619f21abc68106ad0d663408ebb06b11ed62f18ee68bc3178c77445558cba197c10e44fd9376178213cc55509fa106413c857306091ece32e865f05891ec610b826f05760e9a3c8caed044e024415284628f13056c0af82168f03352c6aa477d9056209c116477b881e11b23bac8c3100d1da64ac895b04391d7e280812d05910f1e19b83a909910f061e083c715ed1d6e16e82e1042d1d5655b8a888b3f2bac1fa859e8e9f0fd4264459b8b362baa361cc930d8632420fcce6d0a4207e239fcaeb0b020d82120c16104ca0902396c85b0edd1cae0da82cd0662342a394cae704ca1c4609881b8864b0c9471a8e191c4110be57583f5085d1b1646e88e104391b0651c87888c67203431987fe8d7f16142be828a8ce3237c514448395d60b7c1fc845d89061172323c42307c50b0616686470d7e3424348867105811afe18982c08d23071c67945e39dc2278477142cd859a2ba2184c78115cd06d60da85e306111a0675f89bd1d7919e67b982ac8ce30a5c149465584d6098227fc15709fe136a287c50f0a02289a02bc1d500ae153a31cc16102c62892306c8470e16089a2ffc50f0a0228b22fbc2b5076e18222e6c3f507d5167610e854d0e120f0a0a8c21d0b2e1bb40a841378eea2baa09ac137026a17322aecab70f79147e15b862b070d) (q (ReplayFast.packedGroup 6 0x299e20989428c170ad416a42ad8142182a054c0a90559297e0748a5e94cb27dc6aa4a6386de012a530c82b0d95297e37a86fb86de1bec2f5837486af3a7c1ab4a5d82ae22521a7c8911c71023e225808f069e20aa402cb7d10091f9e64980211921190e3b087e6865f0cbc321430b90b20bd209acae30c7e271c09a830a8fb726dc2ea87da94b709fc29946c99c721ac672789988d0b0fc41f04335866a0d6e77a8f031e32161c256832f06b6190a2d2c5910b49168657186c90ec217ac2d044f79d3e1a1478b435b89ee0d6c7898f15097e3bb43584a599c320c3a00bc017042d2956460879494a73a3c7514a5180a20242526c4131325269e15f802a9327029406f430f861e16bc4f946f782e6153a2e8c65f01f61742069caeb167a034a329c8510ded120e4708659134d0d16575858109050cce3298332859f0b3c1994313859e0c4a054c0a906890cbe054832e8cdb264c3364a49932639ea4ccc9931cf10a5e14b899885270a4c4cc43039b320c0a4cbcd2b132d21b6514886c9207201c481496592ca2baa171c2e315d51b3e3678aea9397272c57546618cc22b8a4e8ca4b13a1228e4518aea91b7138c46d461381f6184a446c3bb0ab20cdc207809d057a0eca086c10d11191906086810f0c8128f6219814f09ca0df2221ca3d15d507be22181ee86d7187c1b5421f886e087a3afc75f15cd1e564ac87948dbf0ce436f496586820fd43a042ab85560a52303c9650c0d291e3d6878500c2108c06b49f593ea3c42521caeb0692272a171c34105c526c646389b094830fd41b287408c6b18d42fc45278a4e162251fcf130c43161c1ad8620833306641ab499b8afa266a51ec3490afa20924dac2c5136928de2dd8d7e946b2bac19b885f87e20f9a27ecac3146a217c27e43098cde3a3418445c181521702517cc9301f23242515c40515ed28a657685ed164a118a4dacacb13690b5e57482d7050e181250fc6f50e1e08b23a1c5850afa2a7454540d3881e1d0c0694a1b96f60a420f7c14903dd284e20983e68fbb104c3ee4a0f814a09d406b49cb88260f924e1c58b1e0d266e20782d9139511fe3cd89c308fd20964128aea8d0b3c1c1ab8826828b0514342477f8efe266a503ce3513e5280e19b82810c150ec619b82810761040e08181009403176c16243099d46178c43c8827061127f66cb830293f32bac2c2841304de166a4fbcd29132d1b863ad86e093e7392c4cd49f1953a2a2a4f5ce751d1127a619082d48b4f26dc2d349e58a4e355a4f1c5270c892096209859a8b8320941ad84f78b8213da4edc33707cd275e00281b085eb364c17a40c9876223bc06449d5814a1712330c0a101ad169e1b785a688bb1174575430b8cc208742f8830a93a3274c565895d8e721eda0f7c1ef12b90abe15782d6939f1bbc30349cd80ea11824e5c34907f20faa3e4c6f915d11a964e98acb15661f22350c6a10d49272646189a893831bcc30349bf8fd6047a4daca9d151526c606a8378935f35d44088d76935b099c11c473d91721cf24d5c98b04391ede46f87b6931708bc22d48a78bbe28e40d344658bda119429f898a8d1309cc11c4145828a1a22310c4ad0b82229a2edc62106d517462f3831b0ba208722d3c72f0bb6169a416c41310591dee328877a917f2ad43de404b917e08b200bc017009523661b788d8935324ac5b9892e88f3218423c49a78be21c1a4d0c247133f097411e49658de6119212fc24704bd229e05484f7104916ce2d984f681d703ac575430992ca0c22395cd3718ae1caa352c8a70d4919b6453866c8a0f229c28341b598ae06d227dcc571a6e13ea2b2cc570ac90cc662b8d37066109fe62b827e8a4f34dc293439b9a6e315c1cd464b9a6e192a160cd370582351c6af40a992ca02a227bc96509ed266e4538e60933334dc6a149979a6e34fa4c9c8a71cc922fe45f86fb16e624aa1bcc9c70be2249216bc2d706f211aa025c04b005d263e20b846c8ec3202c3b045f5823617d24c5c6f30bb103ae20980d281b3119406c846101d61192462c559118925de03082c8804f009c023854e8d5f1abc71649659eb6156c7ae45b19ade16c24b1cae30122019420384190eed074e574893312720dbc312846f0f2d073e0e781d305011e5e3448b6d0d190766575865b0f2e0f8a0d5c1d9035511be2ec846f0c09257608d86da92a72bac1fc83e08f0f161c2c5878692a3104c571469d904e3c1a179c69d05e5020e051833d0105252e3548334929322fc49543af875e2c7c1d84947810e0e0a4a2c58100e5250e57583e7169e0f924a0c58100e50c5e62b8ae318fa1b0c18b430d98ae0c3249ec88f1c71239647288e704390c36186827f0d8631fa163cae304ce0b1a205caed044e0a9420547e38fc60ea449e8226927f0eec04d860a927b024416a493185ea35fc6c940b18162089a494c0331239249e036822683f307e4226491d875217dc1d6809b044d06a62de81a89153046c230406b870201ac1c4412f825e185217ac8a905e90bce45482f2860722a418146539152194a167c8a9059d0b1e5718413066e029430582c70751246611383a905420e1a489c09108a52446405880d0459242e4e98a4b1459240e1d683ab08460afc497476b95d218ac3b5490184ca08e247fc059005d23ee2bd807291ef02940aa48f582621272479c0610591) (ReplayFast.packedGroup 6 0x2bb451e85970dda1052070caeb1e3e16044b08ba10ca2257c09a873f03223c7c3288aeb026a1cfc473822f17420ba426684d9098a134c1bc85d5027a018409d85e7115a2b9c135875f059202042a786cb026603841418aeb1e3e160409a82e9027a2b9c1358b0f0ca22554117873f09b2131426985d5027601843af86cb1742239c1bc88ad099a02042a782c902660384574885b0272282450c8a7115da132c0e9879300a6016c06b853508460f4449784c90a2601bc247809103b90a0e1418acb12b90a0e78f858104d62ba442d8793047a016c06b8423080e106449785130ffe18dc3c588a7049a05b417f88a0832304dc1f0898f07c626f42118ae704d6058478f8ae70a0217442ea88e7047a2ba4430850900c224b42278665126a24e449b8a17140a293c343806110c22ba478f85010322203c14187710f8e10342d188148d0f1ee439486868a1317544738f1f10a23c7c2808ae9142e28144838509115a0b2449c85130d0d214649281390276179c0c5878b114e28f457648158c4a16f2407ca3d15d91a1e09987ff0c6e10344538a3d15d917462ea88e701fa3c7c2e8865f10122b9c3438a3d15d91a1e4288a3903160a0c284878a83bb1bcc22941d395d213f4576884303ba21dc4338ae900a6016c06b842307a224bc2648935126e144c0e9899d0356098a265c1c315b90776576824503ba1bcc0b6841c83bb114c0488087012617ba070cf1f140a24542848909137a26cc4dd851515d23c7c5278a4504d60bb4328885b0f361ffc05380e1099629d42c881dd0c09132e78f8a11142a2a44265808706e5077615b85ee827b04d478f8aeb09b20bb4117858112c2257c4048b11130e3c7c3288aeb026a1cfc47382e9161e175457384d90b02257c4b0880915d21994135823d10c208bc17687930b222e844008815141a287450b8a21027a203c4928a91126a24dc4e288810b4626f40ee8686902b3c7c26c84cd026a2e843288aeb0e7e239c17485d515ce16044af896110122ba433287ff02661ee4400822f05da1e4c2c8826b047a134c2628b1310c23c7c575873f0b0228545088a05149e2a4429f8a9b152e203c23581db0ee205b412682ff08c2205428a88a507c92c4e4c08924914b26f4482480f925a241c4de88809013239c18d88a48ccb3c7c2898809101e1eb45028a45149e19944834b1184ce1f9411c4b0f8ca22bac78f858107ea272c09a44cb9e3e134c2628a151422106e548853f08150de65758f1f05d2239c1bc8a17090504d611780fd15d63c7c2c089611742257c571863f0996238c17482ed09b20de42f889c7148a293c50b8a1514222b9c4968135126624d449c841b04722ba42c887e50ec22a44400886f0b45132e5758f1f0b02132c5718f1f161e285c241441b95c6271c13982650836068c2064b0f95c62c3c2078aea961f23ac1bc49b1949626c2586c1b900520b224a6c94d144d2c2e5568b09965e06ca583c3bb07092c16044882a934b1fd424748178e72205a4c7c98f15d506f60ab85010dae09ac09680510379026604c8490933b26744d28af896070afc46383aa87fb0ff429e82a7071115e62bc8aea8807100c0dc802902812b5656a822687370e6c17a4aa9844e02445544b019d4211323e2c7c515d12bfe0c5836e95fb2b9c36b8227024e1ee257dc13104ea083257ac061124922a64548aec819306fc0e186d7056a0322579c8750ff9253e20084ee929b2e8c51242cb929e2534165405d8f120172562cae702962b12061c2cd15ce342c68980c2904335546b7882080cf0064008809b07520eb2031c06300ce0e0a578c1cd15cd182647183e286730ce415d8608946f108c1f248c58ab20eca064c0c900550e6e18682cd1a2627dc6ab839b146e2ba2223c2bb088e2312577c5d70ed12b96571841711a91f3e43a87ce90fb24e443e4ae1866e272a40ac419080e2282350c8150d8d18c670c86a08b9f18c42e74ab9888a206a314cd1f1a422b9c3148ab88d4f029c35380d695af237c5258ad695bf0eb4211892495bb07543b84adb838601542884ad98fca240256bc8c7138e2492277c4ef08b10b462b7857715ed09c61a088b284c7168c13840f595c602443bb805104c603d416841d995d60ba40ec44ff89ca13fa4a7c79b129e0b2a56ac0910566126a569c9b70bbe1a0a568c5df0ee12b3e1b888b68c871bbc32145a584d61692566c13307ed2ab61398aac8cfb21d433e44f79d1213dc2c34ac98a0e19ba190c2b306420c7a562c8a103712b0642988cd04591d1612e8744957f1bcc36d4a659a2629923e3c7c70f712aee2ac82bd11e919f6428867c903304c440c44db82c2160426d4ab9839a089a191c2270646015418f4ab184ea100a324ceff097e1922138c27115f105760b2815c955b04cc16440c381861a444fb4aa9824e20620bfc10500f1030e2b3817f132d030606080c3063d20e609384a5107127d64fa8f0e82bb057410b4aa580be105c49d831e8f7724e43dd477593b21dd2370c6e1042d1b2644786c895472b8c13586608fb7197c3ed413595c621d409a4aa18c7e200254fc3ef080a250a54cce4f0cd92a5617985bb15d11a8671685af0d412a0e02d83a695032bac1f7840707c929fe57586cb01d529f61f7877694f70fe44454a7785ea21666aa88588d7f2ad435f4a6b8cc2085a534c8df0b4d))) (q (q (ReplayFast.packedGroup 6 0x165212bcaeb082628d2111cae9153a18ac30240b18162049c11341ef87ea0f1a0eccaed054a128c23241bd8e2e0dba0d1c3a90559059e0108ae682af021c04985ee827f0bbc176813f0d95027e01984c0806f14fc29c887e80432bb4010809f147a238c21980370a0220dc42083010cb6197c32e81d915c62bac1358413058a07bc0ab8ae308260cdc12c893f00ca26144c08987130601840d181bc82af059c2ad851b098200540ab41ef8cbe2bb4010809f0cba28f457582c50cb62b8c209833705de0bb4420871302ce019c3aa85910dc106f61b7892c82cf10cc0168ae3082609ac5548157837a014433086ca82ab0144147413f825a10f204fc58115d500f616f84da806f00dc11a81e903d62bac3658a3d15d900de01b858115d500de57680210cb62b8c575827902ae09941228247049a00dc0988615086628f4365809f02aa1ddc42b40378262055c5768615006e16045754037947a2bac1778364804300842bd803d03da2bac09f82ef02ce0d4c5768551006d05565758ae3080e250c0668154830b101c1f6894282cf07bc576413f804215ec32d80eb15c500f632d802115c600f40f981f11011023e49c8374807b197c32e854d007a20dc55e802115c609ac57487170e1e2bac32f865d15da023c174836f11c604fc38487fd014e292c523413f807a2af4010857b118e10ec2728841043a22bc1a0852f08ee190423985ec811f15ec51e403d804200f429c8aec807b008432d8ae315d615ec07582ed02ae0bbc2d282470b220cec4a7813f05de0fb419d83b906c60d7c530808f0a5e152401e88a8827f2bac209833b0af604fc225854b0a5d04fe40480a10a960eb2010c9d30042196c5714021941204fc1328aeb02ae0084122816703d61b2c20983e28043196c1118a09027e2ba4575882f1082104c05288d50f061bf438c8061004204fc32d8aeb082609942e788410ac20cdc0c240218aaa095c137894f08da238c53082b706c61b141d7835113762a6c54b898112f2261c1ba8925126e295c01082af06f617e42fa46c584ae104c3c1826f04ca173c0c245f58dd60dba0c2caed09ca15642198928827f2ba441e8837141221043628ab5152222cc32d8ae304d6197c09f8aeb07ea272a09fc73f030a2bac41780e9116e04fc10e81e3129e104c4de85f50a2602ba2fac6f1014e0374057836f0c4a1b5430086830ec910f610b843d0be922de38488b70faa200a08ec1bf023a0632504c58115d5275629f851d15211dce49c87728ba3174457549c58866025a242c485059126ee5598a8893631a9c3ff444d889a148474f499d8dde0dba4c9c7370e0113065768227012213024bfc13302621ff24bbc8b5121d254656582c5102d243657684e5006515ce2b989468e232b9c28087108323064448643af857e231c1d7494f8cb625444a1494788220c12470c495042d234e23b820e914b053c1be470791c21c1a370c579006d14261f88508852f0a5c68f8293051233cc59b8d2083a709bc370405d8216074a007c00f00b90e6e07e8ace86630cc41cd48098af629fa2d0c10f0b4103ee07d89b08d4303ec4044215842a1a82451cab115cd226656d8ae690a3143455d4815953e2baa402c87511a51a964aa86a486a32a445d08a8a810b0d440f9808484ab09544a7478f900a200a353c2730d4d0bae175878e8eeb25643ba44fd953613f2253c4a71d290ec651583b08ac304240878ab30ac1203e00a80110c511f2e00d80190c51080615b8a9d04011f1e573814b0e511e0e4ea8ae287af1fdc525855907ad1bf64c98ae28dd32b8c13a85ce8d0f1564016404795ce01440dd804701c518661b7892c80fb0ea41d74025817e009403e45cf95c6029444c449b8c32173a058c1b9161a02c224bc49b165a125a332c2ef0fc917ee2c08a5c8ba31b2c45145039472177c28145a18b2e28e40cd45358f961dc2284c849137a0fd40cd85df0aaa2bfc48344ff87e60fb43bb44c1854a28a2253ce9707921e0a205caeb0b0204da1e8caed056e022c1bcc09108c90bfe40a8ae8850701541cb41f795ce09ac2af410390161682080c101020603fc04840639306018a0fac515121107760fa81f71211066e376872c830f0184496413d95c6105c02f8064826b2bb4219877708a5038678f84c5098204da031c06315cd02ce219858105d213fa031cae901c211dc0ee86fd0336018c289836f10b61894300406381c211dc0ee819b033a04cc5758f1f026a0b7c17482570d96134c26288e302c214044b082c50b0225545d0865100c63c7c2808161026a238c57582e903ba04cc07084770dfa0a0c0cd8709033a095c36584d312c20b144aa8ba10ca2018416481b704d61f7c0c38ae30ec226a40028a15140a215c059897905fe145457688af0e5a04f436e894685ff2bb425385fa80c724b43d68423138e220450a8a0515c626f4135890d0e5a2c3428a8aed0ac622bc2058063010e0374037838285870fd40448380850718fc31b897f15c60dbc135897712590776070847712c20b141e141d582da114a09acaeb1e3e16044b080e108ee257c1f1813504e609ac1328ae307ee06740cd81d515d63c7c2c08a3d15d9075620a885b15d104d65758f1f0b02058409a841315d504d657181350ca5074e37e86e883232db4484413d844e1b5c0ea82c2826b3c7c11e8ae910c2) (ReplayFast.packedGroup 6 0x2baa087c33b0245003e16d800e80bb043c02e4303867a2c120a4c1490c290ac647189648543255c30b428d8fee0c72110c34b105504ae4ad85da8027004c57340fd85620a8207dc0fd01f5042608486a08217042c2d040cb82261df2061c5b113f900ee1a2803a81631da43a140478b0a2baa01dcd0b052e0c0c39c8d8b01860c0c39c83671b16342c14b8a6b059e27f419f885b1a160a5c6a58d591042125c1468ae70e721cec39a8aeb007609ac1fc8285044216142bb856f0196194423b80a50826020c12b875b0eba04ac12180470492156449f8a030bee2bec27c80b081972b9c39d873915d60a1413583f90886095c3ae82430196172c1b582c515150cfe3998d4b1ab1030e63e827f018629f46ad82cf13fa352c41042218e720a1421d853116221d7419f8220892f1d4c3a68cf31a420a244ca43679b16342c14b8c7f14d609fc16780c313fa356c6a588208607342c14b83031b16195c46f830306ce2bac2c28497018609fc63e857b15d50d9e1b38a39144a0dac4c5465798fe09fc0618a7d1ab60b3c4fe8d4b10410dee2098a0e86cf0c0c51c83670cae196457582c5111628921b3c30314722bac445894d15ce2bac1fc86511472130c3fb83031b16342c14b82c1144a2bb44f089df06f6342c14b82c115ce0d9c4c58b73123e2454129829d1a961e246ac864d059e27f4399826505510dee38082c50ed2094c14e88471a961e246ac864d059e27f439982650ab20dea445c6511116125c061827f082631f2445c5850b35125e6c58d0b052e29f46ad82cf13fa352c410437b826205021b3c3f90ca2222a181c6531a160a5c63f827f018629f41818d0b052e31fc13f80c31ab6352c410430386660c0c53f89d315962b9c51c8ae313c2237c2878aed18fe09fc06183671596274c5738a3913c2237c2878c7f04fe030c15a8aed0946125c1bd436795360c041b3463d92c218f254dcaeb11ee0dea53fcacb0da51ae632686b891ff27f416746b98d720b3a475c8eb14fd00ee01d815f05c223fa54ac27f059929fe2f88612925304c443d47339ac216ec494439b82161ccc376839a94fb0b046ad864c823b13c408e4a7b88ee1d52535c2c10c9a352c6ac414d95c6104c2af8051029205345354a67943611ca30ac12d0c291f16574828d8c561f12108c21102020a323dbc76b12b603544ac85970ed22a1c5428b9f15d21edc4ad89590ed208bc221845b15c51ede2eb8a390f6e09f43978a4f055e298408f4215842a226a530c96712d6166227dc4fb152928be7168e350efd25963fb84cd098521b62ef886c8d372b9c1398133161515c62be89648a9329ec57543058d361bea13dc27b0a9215c418245b590c628bc2da81b094bb28ec2ef848094af2bac209859e94a3141418248459372290a2f7c853119a045a04ac087012a0d0c0f585ee86d30d241b4447d908a11f226dc63f09b528ae2ef818a9433071c573484d8af22132506c55b0a962a32504c9dd096d281e573805f0a1a0d8243ec9b710f9236615b811e8ebf238c1748ae706de0dd403088d9123e1bec57184130ebe2a8c36548d991c60ba41b78a4b125d1d7e47182e906de0dd403088d90ebd006e1e683cb1141004e0a7801b0032004c2808afc8dbf0bb436f412f8fca04bc10b468b8b021732276c4ed0d15160e197858301510806100820c93d31dac22d477d82521df24ecc9b71105275e58482c880e301c403483869317277416289df1315275655b8aa0934f160432a457b87ea15ea1a3c413068e11b2363c14b08491ae641089fc824b2b9c0a58124897b14fc4ea84bd0f791a064de8740863b018418e844e894b2b8c25184a506ce104c147868114a119a615984a3092d199e33386690d5e38e2299c30d0a6515ae31f89c70d71118628a8460842b24dc49a82150ad61b1a072c0e50136038a1b0cae702620d821d7cd8b075e0bd24cacd1313ed261e575875b07f20f824c2c2810ff5046621c8118818b089c1d482b5071203140154141961a05040dc42a180360054150497994ce2baa4a7c3fb14f923de571841311ed250e454875a9107177c44149299ada360a492ca3915a1219e71685af140d12160fb8afc88fb219c421407d866e01f2225c47d09090a861d482a113d1049609281bf089522f646f86fa916f1f0c0dc48a3880a10c2047c5eb011d20be4178ae690ff286450e880490b32b9c02f885595ce04b4417c50d059118d62ef876c8c4f189c31a47b18266112a3b2c0610fee0b2238fc2b7078d19064ec88c30c811c6631287968e171c8411646fd952e0072378c2c50bfd048e29c83688233046409146eb90c6214c4eb86288c77258431d46e193be0b1423b863a8d8b14fc29c83508aa33bbc413452f8a720cec2a8852e8d130a9c2d442ab866e1c2a0cdc73303350a6614c82aa8c6b1aec4ca86348087010c42a460581162c1a2fac92d06ea269a122c24f0489172e29f85cb06fd100e57381310a02111c04e815d080517b62ac87b082cb2b9c0b2805911451656113802d15d90da62a5836887af2b9c15d83d68313200c0c487fc8af72b845754561825a10aa2a6c71f10b618ac5bf8ad28a3722f442b44db95e61a243fe44738dea1c3c254804a801f00ec007444b95ce06e458a81ba887b2bac1a4878c88771ce4142890115cd0ebe0f6837b95d2352c42c4353849e)) (q (ReplayFast.packedGroup 6 0x3cc06e427784ee15ca4a8cae304ea1292400c4330ab20ad4251880081cf029407380510826038a364ce191c5a16bc36448cd9a9635520c1c12d0305232671088668c0b1964302487d90a6233446446b79d021ada428c09110a105fe195817e8d6f1adc2e58e8c8d5f3a04290866e8b97162435785ca828b26dc43e81448f4b1e94562494995c6029420985c490670dbc4a4822c81f32b8c02880f91065252e20983e4810b15f41a48953010a1d6a46ec0510a9d236e716834f11b521de5098aea8d072c0c56f45b78dfe1eaa2b0c10912a111f621c8560851f2b2c14789d31496237c44e428f91ba2b2c42587390ca62b8c135894b13c21ecc37c847d10ee24a430f88df0d062bac2db8ae3066e104c49f825315da0a741538789051e02442328a3b0a1e10ac096875b146916de2ef84fd147219842db494b95961b4a494c9df058a03542e9428f95c60144013828e86132bb425f8eef1c5a3c7c2bd834f11b6141c184492386920d34545477f9c4638d43bf411d8496011408e491f866e104c48e491b957e123a482c2b50946124a46ecacb0e72015c37c87b3147212da178c76905161bb41e187ed05e105e60bc8452819735dc0658d7491b716bc35848c9919218a2469ce6d0a42252a468ca830fe518161798630818b181406248b185861d6a321c91b124628b209dcd4b14ed04e609d8139108504a608981290c8521f643e88b10aa920e6679885312ad20ce571826b051d20b654e895512e90dee1bd8ae28fd32b2c37c42e9881e0ba23b0cab508e50ba617483e28e4b018409981b68e1f26f41c440938a4e1772043cae308261a82037cae30126021c03784c88d73344c35c46eb957a1c3a350cae304ea20ca1cdcc7d14b6352c4f1437186e20e6c35046dd8e92234a06bcae3082e035c3f941918a2a0a9c0c84661936624d448340d780b6035a2f4c73914722b2c51345098fd217a227ac06b013d0ece16f83b289130b1453d417190722b520b5c17102d6153a213c6a70e490c961a78324846f3884416415d93ca1bac19f414389121234164405790ea015a032c06d084d015e4258aeb11be2b8c2098143159609cc03085df0e7228e403288d10a1e0cdc0ae8771046e015a1b0c559125103de571809101ee03d20a1c875028501de2668076828701841398aeb15da050c0aec8df15962b8c20983370e7228e4032850f02962bb42a7855f02f205c436e86d701220ad4152845309ea117c4f088ae8287237c5658aeb00c209cc57184130cc20cdc42585030bbe1ce451c877100ca143c468805702ba282428483e480af050c139806100ae0d8455680810752089c00282b50ec213d43ff48d188261a9a032cae308260192416c567123d206e0cd821c8aa31544783415d8dbe0572342caeb066e1a1236ac09101d91a0e5228a33144d176e0d389988af333cc13f8d4b1aa915a6153853907011116573814b0dba153a1d9c8e31496288a1bec28b0f6e2a4a192c6b1064a176a1b4c3a9066e0eca18ec8630c5101e60e1805500f109ee3998d4d10410916571826b11a1079e2b4824482330464016822681d71b54312868281bf20b457140358a7203ac573831d03ce00d428a857911ba00042ef8a39120a11442bc827b06d100d6075844515ce1404180800103ce237401a83a90af20da406f80010af20da41778590863b15e41b488b10a9611142bc8001136e0c740f9815d06fa1e5436582bf025a206a13dc2ef0b21037e0f98ae702ba12542c840358af20da41a487fb07060e2415b8053137a0fcc1f689ff14760c7446d85df01be119c4838ae31272104c236850115c609ec20980df088a1b2c0d485b900ea00d41b7825901e927fe0ae84450af20df4177859093af1b2c51e40df90b62ba2037c06f01bd079e1a081e682df05841be40eb81d6230c46e816f149626a20b7c0eb15da2ba40b78937126a24cc49c8ab50a26287c4438b7b10de0a442d1836f0c4a047a075c0eb15d52666515853681d72b8c2bc800101d60bbc57685790b22043a4b2c70313fe27ba47ac27310ea08e228fc3a90a3d1cae286872a9003140447a43218a1a017c20b83208d37200434d87fe8eab257c3aa45a195321abc2d0466d8cda2baa4abca5b13c5247e35885db0d5f1abc71a484d868e0bca25acaf7042612d42c7416f83da21320aacae301ce0552063c6d702de0a94063845e922b238c40b48ff850a06da186c30d132e342c299489184d608e20bfc6d702fe089a447c9d715cd177657485bb126114d62ee853491171604259482b85e61df631489e28e572b9c02f826b01011c065718c7d0d86159235cc9f70d2209fa350c47713751a2e47183e68ccf0fd4333466d881e0b6451a4667937a0cb232cc9e30d220d1a32bc3370c19191657381cf0f710b9602f82e484ff09fc4cb8d0b14b5185e19f89e5143233ca30ac64b0d7114761b384030c9a1ccc47f44bd8a3a12f20daca950369176e72889988b97394452445a19ca219b22c4ce4f149115ee44886668acf224471d4497911e199a17acd8105e90a5e14b8d5885830a5c160429385263562201c2931ab50d9e14982c086971cac2c443478e56191219fc72b1aad0c361868566859b0c34166427f84fe159a0a6c14d15cd054e0518402827f053c09f412f82a604ba13dc42104f50c762718a5c85b70ba43454123868e) (ReplayFast.packedGroup 6 0xf3c736852114ae0fd42e8850718fa19bc54a82930e6627f4364879910f20d6429585231a16079c4ca83af0cfe39d474487b513861a5419a863105e6278c52d8cf30296092c442800b14ea2a1454384b70eb21d5c3a985d9091e0adc28981f50701021604c87b7079e18fc01b8aeb0afa02ec11d80990692237c51c80af156e2a742c681df001609cc47a87e902c2058c2618aed0fee0c04575854b138e1e8c00181a9010a165205dc0990f6e2bac1a4878d147202640d48aeb079e271c31f83490f1a026454e8ab70b1a1e8c427897312e2177c24040af886a2bb204ccaeb0afa0d2439183930132257c4608aed0a7204343fd409995d60d242be86cf0e460e7c26d809910262bac2be834907ea1064391409995d615f404c81ed1055026601b8aeb0afa0264129882b15d615f41a4872307260e7c20884050d9e238c2a5852b0a4600ac00587fb04e602ec3c483bf0e3a093c3bb8aec81332bac2be8597105607c40f985d10132165c51c820715d615f41a48723073e1b3c471854b079e25ec4be80c50b2e00dc575857d079e0e1457583490afa1c8c1c9839f0a961e3451c863f15d615f436788e30a56148c5d384df05622b1c248800b0ff61354099886f0a2a0a3c57c846b041202ba1c2c10f15d9031636088070a1e1244099863f0ffe144c2e985f10589026651c83cf0c7e2bac2be83490e460e4c1cf83f5146e1b3c471854b0a56148c55b82b1092202641c280c50f4204cc15b80030c6608b4414884e902715f40878aec88332a1420c44db806e15f42a583cf02c2204c55c82ed05de2adc099859109b520ae0878aec904f05840b1894c903b21bc4438af890330bcc52c419590c2077c0ca431d93c60c7432c481383da23ea19aceab1dfe39b42e886a91e3e0cd220cc52311be106454389610d8106a646f881c832b08b40ca81a8900f10d457647e982b607c411c47a99016273a210c5af0b1106062d78a9882b305640c043cd88421ea21e5c3cb079a2bda3c3c7b50f0d0f3e5718aeb0afa0d041fa89ca879339b43da8b011d2a3a5c1e486a9079e20ac31847378bc61cda27bce7509ed05fe113805502fd19ee286867a8f9f006c409478b8a4219d4529869386321a4a341c68f0d0519f62b6867c8edb19d43b2ca530ced1a4634889948ebf09fc34881b48dd72bb415386eb05f62732326c6950c99192e779858b0bca1d8c2b6864a8c3b1a7430e47378f321a4a395c3e5065e12b625686dd897e179a366cef30bc91a6671685af0cd515ce70c85728d271a3c43c86838ada1a7433ec0a90c3b3c5c30e46778bc621e4327c68f0d3a19362b68f170c970cbc30ec58707c9186668989968b17162c349460d8b163c222f3c8270d2517964138f088b833a3c75245bd9d1a19da1b3c3670c9d0b06160864e8b67192c32745a586ce19322b6cf490d31155e7a4861c87cb3d242d94353937a16141f240f181e217920bbc35315d1031e0bb80c68a23201c34144bd808e12f21cbc511072d154e5c886dc82a72c7c0a942778aae09da13ac55315d5039e13a80e6823b052c08e454592962baa0aec27f02b90ba61748aea86971cac573432185b20c8207cc56d01f10b9632f82e4801f0cfc1a5400d801a003a252c585113d0c9619288da867f0c3419f437b82622b8c13a837b094a26344c4828d085504e63bb8544806f194c01b89d0825310cc01ec501007900de5768aeb15c603d409c887107ea0cdc423897910ee00dc571805f08262b2c57680f5122a09ac3ce89e102aa04a201bcae301ea04e44388aeb066e237c1fa8979139609ac0aa803682530e940b8403795da0cdc1fa884701ea2adc56588490e7228e440b850f13c20c040f7860d044e0adc29f8037097a001409481a90b7a260c4c085e70c310c267a483090616352c6aa4571949619c22b5cf170b0e3bcc25686490b8105c62868170898b139436588a48833257c20c42078ae22baa09ccaeb0afa04e457586cd01ea081c57583f514862b8a20cc8c1021a0e4c1c4413995d615f409c41e7901e1f2c062413991be2b2c39c8aed086a2bac1a083f50d9e0f9420e867d0de62b8c540841904d604e417782ed09b213142d2859103ce114c1248776827303d440b81390ad506d60da89f68dd70be4458467f9c3223222f5c7730f15174e4e3892c86eb0dd43b2892e8a8b151440c41bd957a1bac0de4575957a1bac38b875e8ae738844338e74872f06dc1cb813304e61ff2147caab115506060c0876c840f271c32d835d10961f3c55b863f10ea19fc38b828f12be277446088e9045a264410385fc8ad71ecc31e82c48aa70b6442f428f8bd61af42b541399096042402b813881eb03d4147843315d914f62ef8451120d137626e84ec890f23b4016440183ee247a1a9ca9d0eea232c10e41a38fea226a07cc4e10a7a10041a940f581f2196c07c883d051e00844208aed15d61604280803d14720cdc4248ae304d6252c20989bd07e60fb42a9893f0bbe066c2aa848101ea121c0f28515087e21b207cc28f15da2744280830101f221d43f440f9851e2bac36f83370b021404571826b14ae252c20989bd07e60fb41f18553127e177c07a82ef09da11f410b80f90345154e2a9857485cb1cdc2e940e5883e017c07240a181420b92271c1d9044d03ce2c8810e807b138c01e40dd8eee11f204dcae30136))))) (q (q (q (ReplayFast.packedGroup 6 0x1354476802d0c5226546aa830b11b61e6443c83590d1e15b405483e50b0e3c5c777869c87230fe4545853f153a3bbc32b8e6d101e14842838d4b132a19bc14988211aaa178c4fe839089bf0cdc42344db88ba1d7448044d585261ccc4fe85211cda14fc1558eef065718a42f189950d1e0caa1c8c30b0d1e236c1c84459849e11621cdc4bf1dfe33cc1448c7d04fe100c39989fd0b7635847168e6d108e14842838d4b0cde355418588db0f3221e41ac864d13861ed47448e750efe0bcc42d82ff10fa0e6a1fec345010a21c419b8303156e237c51c83f9006e0f24023859f081210142088393074216a43f084c907fa14ec546808915ee25844af89870b2e04b42b88726894b025411341f583ea085a24cc26b10b110f667981d704fd10d655b83511166022433c44318aa2193220cc96112be239436044098492267a1e7c1e912010f2e586809109310f2655b8a89116625844af873f0d810e8e0af8b33053a08043c4437f9c421abc35b86768403028c444855902621f94100432b8ada3554054830b06560f92181c2a715d9074e779860d0ec6161c39541cd8cde1cda037c8df15da28e4575806f039a16141188639043e1e241298303058a23ac57141cd82b6057c1bf806f947200dc0b18161010a130c0ad815f15d609bc7558f1f19e60a246c58e2d0b5e292c6858eff097e01bc0e98d61039a16ec438858504620d9c31c83d313be3bbc1d18a3902c605841e9815f053a1e24129830308b62b8a1d1ce19062619ac11284030e6627f449e83850616352c6aa43918ada1e6405488790c390e1670c8e810cfe388421085a10d6e16f4349438186321a0a112ccf305121ae4104812b18fd082667982890d72116c63f41d382be2ccc1eb855902621e243f28611014608020e6c06f147200dc0b18161010a130c52584bf1dfe16bc7168eab1e3e33cc1448d8b0a42082452b8c7d10e209fc74084030a3a1ccc33589fd039a00dc6c58a3902c6058404284c3041233cc1448a5718fa09fc201873313fa16bc716851d0cd601bc4388e811a16296c2dd8ae31ac2148454e8a4b097e3bfc0ad815f15d63aac78f82a703a6094c6a5858d1aaa0c2c1a781810cde3bbc2f1864d0d3a21e43cc84210efe0bcc4f1876b08b62b0445c8794839b386449e8eef153219bc2f1864d0d3a21e43cc85890cfe0c2c6a58d5480df28e401b816302c202142618a4b097e3bfc2d78e2d15d63aac78f8cf30512362c7368521041235842dd8367039a161431c8eef07023bbc01b822504622bac2c283f50a4239b425f8161010a342c2d78e2d02b6057c1378eab1e3e33cc1448d8b06b6186446684030a3a16c4185866b13fa0d3c0c083250cea178c347856d01520f942c38f170d3a21e45298e750cfe0a9c0e9806f0c1e0e8c1f343819d020e04112823115d60fd40ad815f04de0a9c0e9806f0c1e013c1f383910e9d0e0670c83130cd6141c33785e30d1e15b405483e50b0e3c5c34e88790f321b244fe87331a960a4a0e6c0371472058c0b080850986082457583f50a4239b452584bf1dfe16bc716815b02be09bc7558f1f19e60a246c5872314ae2b8c63e827f0806147446687330cd60c2c4fe8507064a19d41c084231472058c0b084c30412211c3fb8a4b06022adc1d0839f072618fc01684910992089c099897f056e022400187ff0c66202c20685f10d3e1b8431d81cc87033a043cc887906b21934777869c86ff2904575435b99e6296c0ebc2fd18fd074668f8d2103ae18a40e883ca869339b414482930e6627f43648d6104fe296c6aa830b0cfe39d474485c1079221e44e183590c990bf61ae898a80df15bc2bb815b02be0d941fc816305fa1d6c17d83db04a6022442d841513160344379806f01ee114a19dc4230b3d08e634a835a840f023c53386fa810b00dc1038085147207b447d8aeb0afa274c21d8570840f08e40428a9d156a16341038037047202145758a9d0b1a0d2455a89d306fa15fc1e7843d13360fe42cd823b094a108c0ef8a4b0df5081e0d488df079e081c5258a6714c508e611c843515d9039635c899518fa18a413580e484732bb411c81ed0a5e15f4575423995da081c46f8a39010a292c55a859d06760f3c01b8aeb0afa0fd43918423085a1eec3b0827316f61fa414888bd06fe242c41385d103e608e21bfc539067629bc5428335023e0adc264837f071e190414f879f0da10cd6406861b023d0cae2c388db112d0a0e0e7828307510a3e24f87770502102419584308413020c1eb878883eb1d6c41d41cd82c21e24338800105761fdc10e84910dda22ea062c127039a06e205dc691061902be3f985cc810b2bac042857d021e2bb204ccf1f0b0d021646f8a3901321edc5758349006e1e342be80d311be28e404c80af035238646c581ed0b76352c6b085b3062638b42d7866b03e607c40428e811d563bfc005827304c2342c67982970e6627f449e8a99153a16345768eef017612fc1d7867f1c421abc35b85e310f21a3c34e8f1703ea00dc575858d0b76352c2be8d8b018907d677986490c423c7c0b086cb077e11740ef89b9022d0316755852114ae1ed463e8e891cee18c417988390b4d02ee144827f132a31f442285ee81332bac1a480370f1a38646c581ed0b76352c6b085b30626034c71685af0cd607cc0f880851d0215f4755854b1dfe) (q (ReplayFast.packedGroup 6 0x2143d5802b01da0e7c2648e810112342c10b8349025a215c78f403d897e1ddc07c8f1f0861004620884051dfe12fc19b83f50a4202141d0838f1d02132474480890f6a270c3268f1f0d9603e428080dc801b0fe405889d301ce2a74008840f001a0b640a083e6802301bc00880b101ce021401b8265153a0a744ef8ba7007a2a3c3b4822f04021f9410b82430db621842e44141869a09bc4118182823304c42ac8265153a277c5d3803d151e1da411782010fca085c121820d0db6218440889c0807b099454e87f511360adc311888905f20b1200cca9d0e76165c3b4862303461ef2008c08501ce02c401e81410022006454e89df13ba2e9c0aa882310e2247c08c414181ce02c401e89df13ba2e9c0aa81408257277c4ee8cf305121864191822f025505564ad80d50b2e1da451c85d70852293c13e896912da25bc10a890e828300dc6c58cf30512021405889d301ce2a74411802d0c5200f4685899508061ccc4fe8e2d007616bc33588df14723aac4388e810b76358478f84bf1dde3bfc5d385210282143c39d812b13ca0c2c1a781810cde178c347856d01520f942c38f170d3a21e43cc84210efe0bcc6a589e2828302c44e980e713be277403783010b2a0464135825705c205040aa812d0eb6094c22d412b94b6280463f411995c603f6095898a81cf02c44e983f909be039c20782d901f9039e03780850162274c01b820904ca0fe426f85590262092434386291a961484736803d097e3bbc77f89df174e00ec6c58eab01ce31f434c8507032633cc144829304fe20844fe8d551e3e10a4685873b14b611dc0498e810231064e7368085007600dc6c58d4b19e60a24149806f0162274c10480e718fa09fc41089fd0d32141c6aa830303263aac13283f909be156409882490d0e18a40418521007a3c7c25f8eef1dfe2e9c685814114b6024c3de88db03ea19d474087368233236c0e640e7810615641fc84df04ae039c3ae81190eb507d646f8265053a0dec4c48aa7155e26343b9828d055207d44998937126a07a4488837712350c8e679827f18fe0dac22d420986463aac7368085007600dc6c58cf30512352c149873313fa1a64283852107f2137c05889d3007a3c7c25f8eef1dfe2e9c685832b147229c467982891a960a4c39989fd0a42274c25f8eef1dfe277c4ee8ba705c20bdc1048cf305120a4c39989fd0b763584716852113a612fc7778eff13be2e9c23b843d06b61cec6aa82b106160c0446d86750bc61a3c2b680a907ca161c78b869d10f2294c73a877f05e6278c40782b50c510826740866f0bc61a3c2b680a907ca161c78b869d10f21e6446d830b1aaa2654104833510f90cae12b8ae318fa09fc6aa830b11b619d42f1868f0ada02a41f285871e2e1a7443c879905fa3a0215ac2b50fc50c8e7558e6d010a00ec01b8d8b19e60a246a582930e6627f434c85070a420fe426f80b113a600f478f84bf1dde3bfc5d3806f1a160cac7558e6d010a00ec01b8d8b1a960a4c39989fd0d32141c19b852107f2137c01e8f1f097e3bfc29f87e105560ee41da8629132a355418588db0cea1354740839507260e64015859f085e127c2bb856f0dd60c8a195c55d10463a04016866f06550c8e3a287d1048502c633680b081fb0af428683010646128c07e41e79cda00dc6c582930e6627f449e86b1097e3bfc042852115121c4c21f8ab71dde079c74089950f32355418c830b0d1e38842b68e35015227cc27b83e48723099454e8a8b15221fd43fc889b07860adc3b4888905f308bc3f2821704861b6c43086f3134909263fb8140832715640988727006e0fe426d856f0aee099419b84df053a14fc3f089850492090c3ae87e507ce125436a418f85261ccc4fe893d097e3bfc68585af132a1ac46aa8799061621e471083591c6a1a3c4f9856d1cea02a4744878707c9036626a839a816301bc06c803704ca237c51c83f9068a136c4458585144a17fc2ac81310e761cd40a080b109bd03661a280851a163c7c03783fd1d0238b401d85af0cd6237c51c83f919e60a2401b8d8b1d560e44755806f07fa3a0446f8a3907f200dc023845d08120be417d83b1069a29e4536862f0b362b8c21184050822063c52585710b3a1eec103842d0e7611cc319876904e608f419a811f10c2093c43582b70326230c3a786f3089e073c06c8724831f00dc6c58ae305f60bdc17c806f081202146858f1f1c5a00ec2d7866b11be28e41cd895b12b2165c15883c104e611643bb842b0266063c1e188030a321da42898af70be2150c2fa43c191be28e411e8861049e077c2c6877706de10ac232813312ce25ac1e18aef121d0ec601b83f9010a011c22e88df00de0ec445f853f153a1a245a98a5700161bac47a8ae2876300dc1fc8085008e117417d806f07fa237c2978469153a283454683b104e60cdc00543b1953a00dc1fc845d05f60bdc17c82e1081208f4430824f03be16341b783b1165604b44a3826f0b36002c20287eb0eee181a1d8c037047a093c204872707821fdc28589a9057e12841d843c1928e10ac0a081010eee0f044514469806e102404283f9066e167c0058405082209cc11e824f0eee03b423484c9151a0adc4df452f808e295c57143919216289444e8eff0e761cd43fb84bf06020e441a68769108e39b429085071a9619bc149873313fa) (ReplayFast.packedGroup 6 0x20c15887890dfe008c164412b9cda33cc1448d4b05261ccc6b085bb06ce27f419986990a0e3aac5758a570a42060c63e899514b635544f1830b05e6236c7118a2f0cea39d43b2411995d60fd47368f1f1d560a2426f859f14ae1484155862918fa09fc201851d1a161ccc52d89fd13ca1a64185850711b619d42f1864d0d3a21e43cc8a531d0239d41c986890cfd0036576800d15d502be1e8891880df3bcc78b86490aae00f627383e50b05003600680af007a02144e98a9d147222fc55a859d0ed20a2c46f85d7042a2b1c561872f0596226a01ec06f015e00f42e384bf1dfe00347558d0b1472237c05882010256160478f85851c3200dc6c58cf3051235842dd83670626100c39989fd092e02144388eef153a28e46a5858d1aaa0c2c71085670b421abc2f1868f0ada02a41f285871e2e1a7443c86b714b20bcc4f1885314d103e646f8a3912b61da42cb85d70852245c39740b18b0a16043a180e1144901be01e840f0b3d00f6057800d006e01bc01e80b111160f3c480853103d6218407c86cb07ea1172058cd0b016103e63ba89d311be2a7451c890b0ae22b1c561873b0e6a165c0bb86230ea2047c157872e81c31cec39a8768816300342d78e2d1c3200dc6c58cf3051201bc01e8d4b05261694189866b015e237c0428a9d0b1a065441089fd127a3554438855902621c9c25f86871dfe3bbc75580b10b02161478f80e1070a27744ef8201012600643148429013a0f5c08c40e18b0a05041eb8390816300dc073403d815e003446f8085153a28e401e88bf0b3a1da42eb872f0a26085444d403d9a1602140fa8ba71d5612fc77f800d0b5e38b470c80371b1633cc1448d610b760d9c189866b015e21c4777803d0b023c7c09584030e6627f449e838501620c2a01ec03700de102400680af010a07d45d3827d1d5612fc77f85af1c5a38646c58cf3051235842dd8367062619ac4388e8111be3bbc51c8337026e295c2cf8c7d080a104413f840301621ccc18589fd0cfe38841a783850b12168435b8f1f01c216f418c8879143a140407c8135007a1bcc42b847d02661b2c12982c50a8e175c397876f0a26145c23c421594722982104ca3912d225b42cc420199e6296c0fec0fd18fd04ae4ef89dd02560894117876883eb021400688df015e2a7401b806f03ea00dc0378085008e102475584bf1dfe00342d78e2d1c32362c67982891ac216ec1b383130cd602bc4388eef14720cdc52b859f18fa1014208827f08061ccc4fe893d153202c4185867f06fe3c7c07080f9144204d4379872c83eb2a2c491895b12b21b042c088150812079e2c08a390b3e25a44b680f9082216643bb851b0ed106566798289132a26dc2f7415582aa39d206ec30b0cfd02c66a58d54815f00dc03780b101ba171c041888b079e02ba06ec19513a602c4286830113ba2e9c006806f07ea0cdc3a0856f0aee103c2178eab0a1a0af477f82db09be33cc18a830701ca03743f1842904ba165c12987f308fa040414741a390b624920cac00d19e602c41fa8337081e1a2c0378eab0e8210bc44581411dfe1fdc18080e4832709ac02f80dc81cb0af425f8d0b0fee00dc2b785770b0a38646c582891ac216ec1b3831305b63c7c1fa84df0a4239b40428315060e1f8c00a880f01ca100c39989fd092e141c06e826b18fa296c6a5818f8b76358470c8d550616388411b867513c60bcc52c8e7514a621e41ac868f0ada02a41f285871e2e3bbc34e40dd866e0fd41418855099202243f940b181ba274c058800d097e352c1fa84df0d0e18a404289d3066e148473680371b163aac0c789410816111c332418f8b5e38b470c8cf305120a4c2d283130cd6141c77789d31dfe2e9c78f8d0b132a355441089fd0d9219d42f1868f0ada02a41f285871e2e1a7443c879914a63a0473a835b012619fa0c1c3f509be203c3e5887d0cae07bc406853f11b102c606e800d010a00dc6c58eab016216040c140b181ba274c006806f19e6352c05841839cda12fc2908f1f1a9616bc7168e1919e60a246b085bb06ce0c4c33585071dde274c77f8ba705261ccc4fe86c90cea178c347856d01520f942c38f170d3a21e43cc8a531d0239d421e815594ee19fa06ec03700de037446f81551116292c204859f082214c412784050eee04c42ac8901066e039c10184f90e5207f424e81cf00c20e7c2884155806e01bc06e826511be0fd426f85590262092439380e7028316042c2889c81cf1564204859f120214c4202841103f6093c30187d081bb021446f803700de039c55a888b1496295c2cf8ae308461eec21682070ec20484319827310de221c09989ed13ce08f41ba8937126a168c548819501b9039e6a58eff097e3aac736800d0b5e38b470c80371b1633cc1448d610b760d9c189866b0a0e021446f83f509be0cdc2908a3900de0a4c39989fd0d9219d405885810b0a3c7c5128d0b03ce1cec39a84771d02063c26a84870c5103765618262816339b42d78e2d1c3200dc6c582891ac216ec1b383130cd6141c29082930e6627f436486751dfe12fc755833707ea021422e840914ae167c63e8405082209fc6aa830b0cfe39d4529887906b2004401e802b01620e7c1778e811e3e342c1a440b19cda16bc7168e19006e362c1448d610b760d9c189866b0a0e1484149873313fa1b2433a8eff097e))) (q (q (ReplayFast.packedGroup 6 0x3404280470caa31f454a83671b16036470c83131c5a16bc3358eff1d56071c00884d31e3e342c4ca84030e6627f449e8a99026e21c45768eef097e04ac1858d4b1aa9004606c8037001a011c13082730caa2b8c47180ed002104de01b865518fa2a540e38d0b132a16bc2dd8d61006e195463e8a9506ce362c70c83131c5a19ac201873313fa24f454c8e6d0d92148433a8f1f010a352c6aa830b0cfe39d4529887906b204d677f813481db28e45758ba7008e0cdc0058a7912d2082427488cf00ba1da2008c5bb1ac200dc0068085008e195463e8a9506ce362c06c8e19062638b42d7866b1dfe2bac130826d04e6052c4d08ae31d56238c0e38e6d0a420cdc2cf8507001610145368a7915da3bbc25f825502061ddc15b80ed109e352c25482930e66342c4fe89950d92355433a830b0bc619fc73a8a5310f21a74008864d00563c7c031839d142a240a081c405066e09543a7877701d9036606c8037010a2bac023800d04960fe4022862b11362a74170826104e6052c2c9865515c62e9c47183370676040c5758037008e0b84006865515c6256c4ac89e882072a3400587f10fda0a6c1e182530112116c068873d020503660428037008e0034290803b1b16195463e8a951a960a4c39989fd1cda036474083451d56071c6858995061104d65768eef097e193a072c08b07760e1a06cc085060600dc0238aeb0b3e0cdc1fc82e1001a0984139814b0b26195457183a1073e2adc31f839312fe1f841c3855d056e02244b0895f0ece0a6c2cb82b1092102fe4e385ea81072a7455a837c801b237c0064025808e04dc19b8aea80332bac19b8aeb07ea222c3a0400d804a006400689e1149622742698aeb066e102a012c04715d60fd401283370e81009657583f5006e011c00c800d01b20994041845d017e009456c80230895036600c8a4b008e295c5718aeb0b3e108c00683f508ba134c55a89e114721eec2b8820708e60a143198273089627b4030836c80332bb404280e5153a003421980d900322784545837d12b625642ad887b02661b041e188e481cb2bac06c836111be003400c8433066e036420789e1113a10e42868eff19e63aac336859f085e15dc2b783150fe628e4044863901ca1d3c09381cf036d0366576808501b200344f08019086628e425b873b0e6a1da44f840d995d62bb451c8019001a278446f863901b209942ff813103722c341648b5f07ea04c42ac808309be0cdc48284930dfe089c01181cb039204dc1f385770ade10141c684b481cf0d3c0c040d9803200344f0808511be036454e8a8b15da256c4ac84330d81036667980371b160364042800d00323bfc5768e2d051235842dd83671c320c4c2d7866b1cda141c46f80e71d0214843378433097e3c7c08c873313fa1b243cc8eab10f23bbc1c041199a960a4a073c9e1156e2bb4544843312c2257c36040d9810a006400689e101b22a74545895b12b20d142cb8a39096d03665758aed010a003400c80d909a2039c2908e81006e3c7c736803b1dfe33cc6c584bf1a96060c34c85070cde3bbc14482930e6627f42908eab0bc61a3c2b680a907ca161c78b869d10f21e6446d830b1aaa265468540e787fe278421a8ab715da28e437f8a89096e08bc27940d995d62bb401b8085001a00640738e810076362c2198f1f1a96342c34c85211cda141c33783ff09be12fc19b8eff19e60a247558a5701b1039e1ff89e1086a2adc5768aeb0dfe22cc17081368033011c575801907ea0cdc3a04019806e021407381191dfe2bb4777800d097e10cc78f8d0b0276011c09a82850a622a744f0873b0e6a1da454688610e6a28e40d48a9d0b1a00640ef89a50ea2131a09aceff15da3bbc00684bf08663c7c07381191a1604ec1328a39026904ee7168cf3051200dc0428047027616946c58e19062616bc33588df153a3aac399887113fa24f454c812b0616352c2c681951aa904ae7168e19127a19fc1bf411981ce2bb401b8aeb008e0fe408c83a309b504660738aeb008e33cc0068aed08720fe422e82e113f231f4571875b04a6342c52d811912b227a208cc00d13c200dc0428aeb008e0fe422e88e315da10cc07388711d02362c6a58cf3027610e417089f918fa09fc41089fd1c5a3554185834f00761a640c08a9d0b1a2b8c3ad82531e3e12fc7778eab1dfe046421085bd0bc6193434e88790a421e6208cc5bb1a9609fc6aa830b1ac21dfc17989e30ed6116c39e8ac081cf00dc0238aeb001a2bb421b84331e3e12fc7778eff07ea046432883e10256099409880830f121bfc01182c909f2039a095c085006e011c6c58d0b025504ee1448d4b052504660428aeb07ea003457684331e3e12fc5af84371dde00dc0238eff13c233cc08c8a8d0ab604ec1328131066e11742cf8083082210143c486ff047a008c127854f0592073c27c874f0fa20adc2c78219023d04ee73680851d5600dc02382891b1615747408a570a4231f413f84030a3a1ccc4fe86990a0e19bc2f1864d0d3a21e43cc813b11b50466042800d15da10cc78f84bf1dde00dc0238eff1b1604641328d0b025504660068aeb15da0fd421b8037008e04640988177050a2b6422e8023059213e40734177801a2bb451c8134823333cc042800d15da14fc21984bf1dde00dc0238eff1b16046209ac13115d60fd421b804708ba) (ReplayFast.packedGroup 6 0x24143724019810a006419b83f510e2211a00cc08510e200dc005800d0296225451c83f5066e237c2ac85770ade09941258243002200644f086870dca12e403f80230fca1eac17e8950805b1d5c3a988cb0b2d00660a585ff0d8a1ca43e786d6802300dc0058265001a011c130400b8022002c00c401195da002c042801110e2022443d8127025a0af4286800d0496052c57582eb081e09bc47783a700f2278435a8171005a00ac064803f00aa127c0bf804f07f61d1425c404f95d61d041f3856f0aee1fcc080804f01a101e600580850022003457580b300f22a74545895b12b228e42cb84b6811301e40088a9d00160034476882313ba277c3288aeb0166152407c407995da00dc0068085008e2e9c008887100162bac130826d029626842c982eb153a143403c8543141a19443bd874107f60fbc4a788a10e8a13ac183851880f32bac20782bd10f604b413788d107bd0096571826b02790046576800d0016004457583f50a1a052c15e840f066e211c217859f062a0c1c2b78577004a278418086b50fc6070c01f8079020a12e4080874509d61e9a012caeb0016103c2cf85770ade10bc183831507ea0cdc42382bd001a02cc33688df0a1a052c51c81410c86289433d8921122e1d640c987e3120e00fc03c81070ce60c42008c00b008e2bac1fa83370e81002e005801111be292c4e98025010a2ad4459840b1139014e0e18042802b052c1358563080100465758e2d0112386401b8d8b010a00540088a9d001a002c576804511be28e406c80531a16071c4ca84030e6627f449e88710b5e38b470c80371b1616ec6b08aed008a021468582c1062619ac78f84bf1dde3bfc75583850616352c6aa408987f20054005833711be28e4044887701fa2b8a044c0b108b9005657680891d0239b4006800b0b5e38b42dd8d61010a00dc0228d0b0582362c00a8e19062619ac28385210cde0cdc78f84bf07ea004477f81c71d5621dc63e8a95132a046439989fd0d921e6443c83590d1e15b405483e50b0e3c5c4e187b51d1239d433f830b1a963552044c00d0016021402288df00222adc01d807f866e0fd443b82fd15c5010e13588dc807728e45128a890e6a106200ac00d0016021401b80451a163c7c2d784bf1cda004477f8e2d038e362c01d866b0a0e00546a58eef008501162c08a3c80870a5c39989fd1cda3aac12b80af18fa236c54a8a650615005646f800b002202141e4825705fa2b8a008c02500172bac01b80850022002c4e98a4b156a22cc471800d113a05044d381e10e462b8c139842314bd002e5768aeb00163aac01b80430b5e386425f8085002a21c426b8f1f1dfe00444718e2d0b76358400681c71b1628e47778d0b01620b040298313132a19ac201873313fa24f41c2830b1a963552021caeb001a00543158085153a0044021876701b9010e00a800b001a0f542bb856f0496011431584f102960a9c42d85c908ca010c08083d101a1014e0fe8a94802b2bb403f801513c23bbc029407f802a002c006824b0296047457582a709e210e41ee875b01120b0c0f78455008500565768e6d002a16bc7168e19006e362c2dd8d61010a002c26b8d0b05820c4c3358507097e3c7c77f80111d563bbc029852101c2148401b8e6d0b5e38b470c8d8b0b76358416083130cd6141c25f8eff001a071c042807f0232265439989fd0d9219d42f1868f0ada02a41f285871e2e1a7443c8a531cea19fc1858d4b1aa90386740866f0bc61a3c2b680a907ca161c78b869d10f21e6436489fd0e66352c14b40af9d0214840e6407f83ae2a52029c00b1d5639b42d78e2d1c3200dc6c585bb1ac2021426b8d0b05820c4c3358507147212fc78f8eff0022238c512873b0e6a010474085210cde178c347856d01520f942c38f170d3a21e43cc86c913fa1ccc6a5829680832adc23b8a88802b2bac153800d09e200dc08e83ff0016135c77f8011010a092c0a581c71b160f741708eab1a96014c4ee89df10b6039403f80150086046c3ad82530112116c0208ae280ff0ffc07280ae80a73bbc15383ff007612fc7368f1f11c622743fb8d0b052e1ccc4fe86990a0e014c15384f107fe10d4362894280a73a0429080e50cde178c347856d01520f942c38f170d3a21e43cc88db061635544ca82f7152a31f424284a3076e182a005caeb0022021451c807f153a037403f80530022238c5768037001a0984139814b13420cdc2cf800b080a256c1048959058a079c36040dd91c6278426980d9944a0384545407f80a6003403f84d31d5604da03fcaed006e167c2028eab0a4239b4029800d04c209b40a589a10caa31f454a8085038e362c12a81030eee02246a5807f099a11f4262407f8b7635841b38e19062638b42d7866b0a0e0a4c39989fd0d9219d477785e31e3e04d46858879132a0554529407581ba39d2029c037001a052c2c9865518fa2a545718011010a071c6c582e105be0fe46a582930e6627f403a89e100fe0a6c02984350b5a3a044758d0b15160bc44ca803b1cda1484755830880eb00dc006865500ea09841398ae305c2238c19b800b12b625644f44075806e0034130826d029626842c9824b0b3e2bb4202804509e20954081877701121d6c03a847d032e0632008c037001a011c32a8ae304c209cc00886f514962ad4471833b040d00462dd8d61006e)) (q (ReplayFast.packedGroup 6 0x2b9a09fc85b114e18243408260812b2b9c1328aeb0262143404a888d0872056c586885082572b9c132823e80bb1a344de84aa80973a046c58e1918d20b345738d0b0176100c2d283131dde3aac57682490e6627f424b81d31c5a16bc46f893d153204fc679885b0bbe28e4299812b02c21e4c5718c7d0d8623ac2a686171cda0c2c29082370cfe1abc3cc81f90bc621e4779860d04fe03a455a8a4b04320dbc4d4804b11861af40a8805d051504ae6858c69027e33cc2998a3910b6074c2d78d8b1c320b3457380bb08061694189873313fa125c716893d1532237c7778eab15d62bb41248f1f05122244209816302be18e40ad88a7039609bc77f8353097e220c130812b036231fc30b830a8517187c34642898b5e386463482cd08061694189873313fa125c716893d15323a045718c7d0d86153430b8e6d0616148411b867f0f3239d443c8e89032904fe75581d315ce2bac0a5889103c63c7c70c8d8b18d20b3468580bb15c61b0c0708c7d0c2e0c2c71084030e6627f4716893d0cfe1adc43c8eef0b5e1694189849715321abc2f188df04922bb447a80a31de6183413f80e9156a292c25489a9118601144f6813f05de0f0c129845a84ff3bfc25f868f00dd078e6c58eef04922bb46a5812483a72b9c576824903a6078c1748f1e83c7362c573814b112209247778eab15da352c09241d3838a060c1748f1e838b216c575833711be224408c868102c6056c45387f304c202820c1ccf31b16386463482cd15ce342c05d84030b4a0c4c39989fd092e16ec6b08ae318fa1b0c2a6833f1cda0c2c28382371c423aac2908e810f3221e457186c31a162b9c6c584bf006e3a246a58e7503922062097ca390bbe216c57586090e821a0413089070cce21cc0f0873b0c3e05440ac81e30fb222fa092cc69059a2b9c68580bb08061ccc4fe81c701c227941858e190b4a0c4c24b8e210ace168435785e315c61b0c2dd8d6103920bcc18786b710f2074c051ce8103f2153204acaeb066e103c15e818301461d02046cae704ca0494098821f04d21ca409781c5012a089c04882b3054a006c16a8493064e023213ec2f31a961962108c33d055906d60da89e51b1617741988cf3038e084213bc3370a3d07fe31286bb0e8d05a60ff816884eb292c41942639442229a130ca3910b61c840f040a39112028c1b188c48317202c31f87ff1472067a0b4c18b02d208b2100c62b06aa080203fc62500fd07862ef885b1106078207fc87301fe0cb212ec3f3049a13ba124c24915d5095638287070439093e38a88df00ae28e44c9881a849726f4044424995da15f408740ef92660dbc077871881d32ad450d80e88227044c46f8ab51496299a112c10b1355086647a86f4842b2b9c63482cd1a1602ec6a58d548423352c29340538296014a104c26b047d066674085210331080645a882c83fb0c6c40241f591be242a0f7cae700be09ac222881e83cf05ec0be846110e50786116862508cd073607581cc83bf1ab422641c38a42294a0dbc5210ce9015657381c300aa06da0ebcae30d8631f46348d550ebe2b9a0e6c8830e15072e51c8570839331a463e80e10cb106e63ad88e0832f141413b4195897e00da0c9c689072604da0c6c961151106262b9878a8307103c3f983e2806f3bbc01b8aec827b0a7c15c8294810b33cc6348839010900ae571841304d62b9415e813d10ca0e9407b802a83032b8c050817f88261fcc28682bd08822a94483405d889223d4384805d03120c143fe417791c611b207cc40701f105c62ef85da824f33cc63486c3001e24c43298d8a820f049c08341558bbe1cc209dc327114100e6023803881170c94045413787e2276a08ec74b0aa504665758337131d041e57881b2819709fc6aa8c691ad224c417a80cb010904165758103882e09d2050cae304d60282080c2930b49022e71087991c6a21e44f989eb011503fe28a82b712e60e0a07ec41707c503e61f683ea813b39b404e40ed8fce1592072c69d0ad5022e33a87b50bc6022a070cc690e0103763bf8e7481173bcc04540d99d021abc35485e31602192a068cae304ce173a064c8791dde19d43da8319009902a61b78977045901be5768eef097e01ba04ece750059022e306858b0cf9022657583370a8902160d8834680ff1aec3cb403d8aae3c4c01e40798b1628fa027ceef15da3bfc25f878a809b3bbc5768ef30c1a1d8c2c383e5095a160a01fc4130c5900e67558676806f19d43da85e30c9500b6290876c801b39b434c800c80330ad41134011956e235a005caed00162baa006c8db0a0e02ba005c00d0032004452589d3006e002c2fd88df1139006600c800b0ab204c401b8265001a092c0a5824303d622542bb856f066e0fd4016809d01160eec1d583ad057e0aec211840507b604bc3718039051a0344562806d01fe03c2016c00b0ab204c401b8265001a052c2fd8011007e2a74016803f11be002c01b800d029617ec44a80110e86256c4ac86c0805b27844ee8249005a10a201fc00d001600dc008814b0bf6099401f89e10d0e1b5c09885590492277421484b90eae1d4c2cb861f001a002c34386d7066e00dc132824b0296090c0f588950aee15bc2ec86010a7e01342ac81310e4e0a7c3d5821113090136097804d098220440a3403f87ea0cdc46f85590262052c51c85ff0e52) (ReplayFast.packedGroup 6 0x1246c58c69059a2b9c68580bb08061ccc4fe82491dde38642d28313005638b42d7866b15da01540458781061501560088aed15ce05240a589e11d562bac44881e31e3e131450e825309060b12024c22510b6177c51c854d0c3e01fc3cb8e6d0d7a1b240348f1f143a2844453822d01de07744d4402b80aa2bac573804900222bb44e989e1011a15bc2bb802a811b2b9c5768aeb0092015400889e10a1a2b8c02f8ae5014e009455b81c515ce052c02980950d8d01560248ae700222bb457589d30a1a27744ef89e106ba0b1447285d500aa15bc2bb80af04ca04c433480b315ce14340a588990f8e070404640b390b628e42cb86130ee20184479821f020e06cc3c484cb094902be008804906ba2774112801115da2b9c5758049043e18fc55b835d058a08bc28689e10296052410b8365015e017c0fb86c702ae0252057c24915da2b9c57580110092274c4388d8b1c3231a41668d0b0176100c2d283130e6627f424b8e6d0a0e16ec6b080550b023c7c36184bf1dfe3bbc5d38eab18fa038430b830b1c4208dc3c58e75061e0bcc6a580ae812b0e5c0b9809103a9015604a8ae715d60044024835d058a08bc4ee89e1016a362c70c8c69059a2b9c68580bb08061694189873313fa125c1248aed15d601244388e6d0a0e00444e9863f156e143425f8eff174e3aac059814b038e082478f88f501c227544bf8d4b102201540c78147094d02d651c85970e5a1bcc2588365081e04fa024cae700222bb457589d30a1a278420785c7057a0c040e986b50ade15dc0248aeb002209245768ae713a627842e381d30b023c7c77f8eef174e0542024cae310ca0094050805f066e03dc23e87f307ce0c7c0668049044e0a64194878915ee02d4212404b82962402008caeb0492012c00880470b02237c55b803a815f2b9c0a58d0b039209ac363805f0a9e05d2008cae715d6004446f80af10b6177c51c80c3015e012c57582490a9a03fa061cae3135a058c453824b039a23da047c10b11d611dc1ae82251182237c2fe89c71472177c42d8ab31496023c3c288f103c2067c0d789ee815f2b9c0088265047d027677f84bf10e2027204ac09515d900460258d8b1c3231a41668ae71a1602ec20185a506263bbc7558aeb15da0924399801113fa39b424b850702be09240258ab709fa2b9c057810b10b6177c51c815b15c60d7431f88e501863c7c0318161031615741698a89152e1cb40d18261158e1f544d987df0ffe00743d8415f8d9201bc6798a390a6603fc5718c7f0f2622440ae8163061615c433f8eff1cea12fc78f802c81ff042c46f8ab706ba18fc4e388eb044a11dc460855d066e2644086853f077a1c3c07f406f9d563bbc6c58e1918d20b3405d84030b4a0c4c39989fd092e141c36481b70bc616ec6b08aed0492052c4488ae318fa038436189c70c2e0c2c33f8e75038621e403788df01d2086452586fa80df3bfc09a84bf0d1e1a7478f806f03be352c30240c395d6103c124804b00220cdc057815b15c6342c5738eef15da12fc0618eff01d204ba0adca390bbe216c124804b156e2b9c57587931122105c304803b02c6057c0ad88a706ca0d4c09f88830e422194075822c818731a467985331b16386416680bb08061694189873313fa125c73685070b7635847558249038a2b8c63e86c30c2e0c2c7108237005a39d413e8a58815f02bc1748f1e815f362c63482cd15ce342c05d84030e6627f470c8249009600447368aeb0296224457186c301c231f430b830b046e388431f85a50626125c2838ab70b7635847778eab15da12fc059850d047623d44bf8d4b0cb20bcc1878e75005a3bfc19b82a3039605d447f404b9b16386463482cd15ce342c05d84030b4a0c4c7778eab15d62bb4124804b008e16042b785771e3e05fc0cb8e2d0b5e237c33580af1b162b9c0cb817f04ca2bac02585811e3e09240238eef1d562bb40a582431a96222c70c8e2d18d20b345738d0b0176100c41089fd127a35540e385a5062616bc33588df02a604c41068092815f33cc51c84b3028214cc31c8eff0fee12fc2ac8729048a39b419b81cf0a0e1f740578c7d0d92057406142459472237c058420d81c228e40ba85ff0f71065e573817f15d6012c5768361111505fe02582491b16386463482cd15ce342c05d84030b4a0c4c7778aed0e6627f424b817f15d6012c2c08f1f0aee15bc124804715ce3bbc576840f0bbe28e42598eff0a1a0544122802501ee11f446f818082ff022c1858d4b1aa9022e2d78e191c5a24f454c8aeb0b023c7c0238e811d56054c35f8e6d0a4212fc04541539dfe12fc1c24151897e362c70c8c69059a2b9c68580bb08061694189873313fa125c755854d1cda141c05782370616352c6aa407391be05fa034ceff097e02ba025cae7009601cc025812b1472177c42d8ae715d6237c034815111be012c095885b19e62b9c7558d8b02a631f44d6824b02c6229c13041539dde15342908e811c3231a41668ae71a1602ec20185a5062616bc716866b1cda141c33785e30d863c7c29982490c2e16c44fe86c90f3221e409a843b039501a657189ad0826058c0af815b0c7223dc453826f06a603ac29b402995ce065c0b0826502a622b428081310ab21c440148301138a215c10680b709fe01a41e3415180962b9c576836102a2058c0e541519202)))) (q (q (ReplayFast.packedGroup 6 0x4ac57380cf15d6013c08380fd05ce004420b860900be09ac09280a08257067c0d689b10a810496574885b1472177c0b48907065a078435181590fa62752083cae915d603fc57140cf95d62b9c0618aed009e033c02f826b1cda362c70c8c69059a342c05d84030b4a0c4c13d89fd092e141c74085210cde28e4574885b0bbe3aac6a58d55061608dc066887906b2041c0cf88a7035a06bc37782850be61f0c2a7410795ce030c027833701fa0b9c008840f00be09ac0508f1f15d204bc09a40cf9e3e060c57440a18142035c3c48858809f00440278aeb03d207ac3f98337081e11b2027cae702962ba40278ab7019e09ac02f8aeb082e041c405850d105e1a6c09986a70f1d041e0678aeb0496041c573804f019e017c1358ae902962bac07e88e3047a216c57485df147205d40b481bb0d462b32083cae7019e09ac0a5801115ca016c42c8892819f041c0678aeb066e1a02083cd8b15ce31a41668d0b0176100c13d89fd1c3239b45748ae30d86038463e8617061608dc7108aed1d56169418984970a0e16ec6b08eef01863c7c07484bf1dfe00b473a830f05e6352c05a40cf95d22b8c575840f0c12177c51c81e1120e04441b7404f9cda38646348eef15da030c78f8ae9019e12fc5758ae71b160b3468580bb08061694189827b13fa125c2838e810a4219bc19b804f1a9635541858237019a3aac33b40cf9b163bbc5748aed01863c7c6a58eab024902e610f80b8809f013c77f40c381862baa066ce810a421e62061c58105d102e659d82690fc902d66858ae715c61b0c0e4408d9d02234a008c01115d2023407a8ae6811b0044574884b15962b9c05a8011011a2b2c36940ad95ce212c56580b315c6105c02f80b515ce02cc57180ad156e2b2c1a8818d0eaa0c6c135879d0b86029c3fb888f0266082c3ff87fd0faa015c084850914f502d63d989df13ba18f410e831b0212015c42140b3959620141ae87490e961222056cacb02161ce451c83d30aaa02b437c8961084d02b6565810b0df2239402b8560811b2bac2c08011015a2bac0468ae910962bb42198ae7029213141a181570a02053c272848503b20adc11040af95ce03d455b8acb0df21ce402980571252106a056caeb0b020044565824915d2004457380f5156e177c42580ad0cbe02bc124801115d22b9c07a80ad0cb6197432f83710a022bb4219808d15d60c0403688010dd2249c52640af906e237c51c87170a82066c1b78555008202560f2890880132b9c07a8095001102b6008824915d22b9c07a85df011a18f41278a390eaa0794125848080132b9c28085df01ea212c27e87b311be002439c8a39124a0d4433081610dfa1ca204ac831106a177c42587b311be28e44ae892506a219845228a4f03b6168a046c24900222ba4573807f95c603d41ae8acb10fe01fa045ca390e22069c29a840c80ff1d540fe406f95d616041f1406d814a156457d40698ab2247a008c01115d101564738612809f2b9c02f826b083e052c1a5805302862472024c201045900ae6348317051100a673686b100d100466c58e1918d20b345738d0b0176100c2d28313005638b42d7866b002227847558aeb15da09245d389d31dde3bfc25f80290092013c679835b05fa31fc4a2815d1e3e16c44fe893d153221c473686c90f1639d433f85dd15c6156434380a5149a2bec0368d4b0c52149a027cae7009209940148aed049200444e984bf1dfe3bbc5d38d8b1c3231a41668d0b0176100c2d28313005638b42d7866b13c23aac575814b038e090c6a588211aaa27f449e8a9905fa2b8c63f894500a63c7c027824910e1013e73686c90f1639d433f80930aca218c0be817b1225012601482490022274c5d38d8b1c3231a41668ae71a1602ec20185a5062600ac71685af0cd63aac575873310e227f473685070d9201545718c7f009e2bac6c58c69059a2b9c68580bb08061ccc4fe802b049200a44388e6d0d9238642d283131c5a16bc335850715da00444e984bf1dfe3bbc5d38eab00de16046a58f1f1aaa0122027ccf306b60574185867f1cea013c78f85810f250156014801105f901261858188805300444e98ae713c22bac576802915c6104c02481310ab20344350868711ee02943c1872715f601b405c8091044e10ac3d580ad0426069458886db05a209bc06787dc80930924573801113a600a45718c7f1dde2e9c6c58e1918d20b3468580bb08061694189802b1c5a16bc3358eab15da1ccc4fe893d009233cc299815d0616022c0a987931e3d01261358d8b047e352c53b808a805300441248eef005627744e98ba71b16386463482cd15ce342c05d84030b4a0c4c71685af0cd627847558aeb15da1b0c0248029049200444e98ae7009204c457689e10ab21c9c1328eef174e362c70c8c69059a342c05d84030b4a0c4c0158e2d0b5e19ac7558aeb0256052c0e385810ade15dc1218d4b1e3e091c4108d5513fa24f40a9809301c2104c0528a02805333cc112854d0c3e39b419685070052160478f80690d9227f46a588208053362c70c8c69059a2b9c68580bb080616941898e2d0b5e19ac73685070492092c63e833f0b6227f436480691e3e00a41204049849200444ef89dd08923bbc01588df13a62e9c6c58e1918d20b345738d0b0176100c2d283131c5a16bc3358eab15da1ccc4fe893d1532) (q (ReplayFast.packedGroup 6 0x2b5c3d68a9718fe24dc076405580b6136403b403d804e00ac5738aed0866006c7368d8b18d20b3468580bb080609ec4fe86c915d2352c6aa830b0cfe39d40e18eab10f216bc7168e191ac216ec1b383130cd6141c0db8eef0632052c135823d11be04d4031855d0a7e092c0f3402f84b21894271402b804e2ba457180ff15c6009c00d802b0022362c78f802f1a963bbc5748aed1c5a39b42d78e1918d20b3408083130cd6141c7558c7d0526075c2d889fd0d92342c0708ae70d86071c0da867f013a2b5c030814b167604c4225854f111e11c40b58178805f3bbc5718eab0036237c57484fd138e1b0c63e8e6d0b5e38b470c8c69059a35842dd8ab70c7e0d9c5738d0b06261d7c070866b080609ec30b850713fa0c2c364867f036e39d42f181c310f204d45258785040e06f449b85130c4a1aec2fc886f110e02aa015c027007a0044015802e807b2ba407f8ae2805f07a40f58aed13ae2b9a015c02715d2006c5718eef15da14847368d8b18d20b3463e86c315ce1d7c201827b13fa1b2468580e10c2e0c2c33f8e75038616bc7168e191ac216ec1b383130cd6141c0db8eab10f20d6407f88df138e01146a581c905e618c435681df01923bcc031860d0aba09fc54b8ad70aea044c3c2869f110e0a1c0774027805e00ac5738337082605dc052824b00222ba442d85df1472241c01e85df0496104c51c8ae7014a00440f58b3b15d2216c19688eb006e187c12d898b004e1bbc39a80a10785009e10e80010fca1e2402c80e3004e01a201eca4d01a2171407587e506de096c03e80bd024500de46f8a390bbe2ba4483893903c100be57685211d02006c7368d8b18d20b34008802b1a960a4c63e8ae30d862b9c3af882113fa1b243cc85af1c5a386408083130cd6141c685805519e6003c2ee867f1cea066474481eb03d23aac0fc802f007a0cdc36584ce805f3bbc779860d15da1d8c00d88df0a423a043cc8e6d0b5e38b46c58e1918d20b3408083130cd6141c337835915c61b0c63e8ae9065a220c3128ac109f612fc3188037011a3c7c359802e80ab006c0158c7d18d22b8c3618d0b0aca00446a58ae70ebe35546c581c7012619fc57685211d0239b41668293104227f436487990b5e38b470c8101062619ac2838e7503323a240f581e9097e3aac01b89d71e3d00f678f81948057342c2908e81003639b46c58c69059a00f4679830d080609ec4fe86c90f3216bc7168e191ac22ba42dd8367062619ac283866f11be00ac125888315da3bbc18c8eab10f201542908e81003639b46c58c69059a33cc186840304f627f4364879911be2bb475588790b5e38b470c8d6115d216ec1b383130cd6141c3378eef0632220c6858d4b1aaa0c2c33f81f91de618343b1827f009e31fc04282f30c62023435984bf005d015678f8135009e352c63f80cb010a19fc1798e750c623a2425f80d8805700f46798c691a1614cc2908e81003639b46c582cd061a100c13d89fd0d921e642d78e2d1c32358457485bb06ce0c4c33585070cde31f40ae8eab061621e433f835903f22bb4777802b1de63c7c30687631a9602d41798631011a1acc25f802e809f006c2ef8a3911be241c49c8ae90226078201ec5211d0239b400d85af1c5a362c70c8d6118d20b3457485bb06ce0c4c335850715ce342c05d840304f627f43648799007a3c7c5768eab10f2352c6aa830b0cfe39d474484bf006d00f6573814b15d2216c2ef8a3911be00f4209824b04d601bc483823d09a6144c0f3853f091e0bfc4ce403d8a423a0400d8e6d1b1631a41668ae71a1602ec201827b13fa1b243cc8eab10f216bc7168e191ac22ba42dd8367062619ac283866f06b22bb42ef88df1472198427e81c715c603844f2830b0cfe07e46a580b505e618c40468ef50c1a1d8c777827f0d66044c55a8a4b005e3c3c78889f513f6207423984a904361dca017c58b0079006e575802f0bbe006c574854d002208a41188a3915c62b9c42c88df030100be00d8ae9153a153442d862b15a62bac5738ae3082e219408c86d911c62764237401b809e004411a80b90022006c0278231140d006e5758ae70172017c0278011167a011c118822901862ba42b785770036042c2ef8a3906961264417813300e6030455b835d07ee1aac4728055005d030646f818080e72b9c286841705060844039402f858a00ea00dc04f00222cf40678ab7008e15bc2bb8aed0172105c573805f046208a4029850d093220bc2a7821f0266070400d8ab715d20d7431f83f70d361a8c35586970bbe216c02a868d058a1f5c1a8401b91aa009406b896300b6121410b80c100360acc16a822f005e12f4063405d95d2177c42d805d09d9033e02780110ade15dc57680b9082e08c4114833715ce017c1a580530a1a07bc49f82bd0a9e150c242813b0fc502e65758011019e02e457640cf95d6352c6c58c69059a2b9c68580bb08062b8c3618c7d01c2185c2d889fd1c3239b4574830b046e38842dd8d6103920bcc52c8e75009e169418984970a0e004459e804701863c7c7558aed1dde222c056ceff097e1e2a027c04f01a60042027c04f01862ba457380f5015a2baa050c1a10ef1013e02780d30021013e5758011009e02e4576404f8142092c02780cf15d22bac07f8ae28143013c0678ae915d62adc5738a3910b6177c083805f082e) (ReplayFast.packedGroup 6 0xa42098cf300ce14cc3be40298022004c2928aeb003f2b9c59e826b079a052c0298015123e097c01884f9037e09342a7828100b20ce42c8401d8022004c0f881f3003a2024571401d8022004c0f981f100362bac3658ae9167a2b9c576803513ae08942ef861f08e9004e0098aeb003a1604259401d8052007c009804715d2237c27e801d136e18ac54e895514aa0d441e287bd155e2a9c16b802b15d213f400d835d08920b142ea85e109b900ae00d8aeb00562b9a00ec01b0b5e38b46c58e1918d20b3400880291a960404189866b1cda141c1498ae71a1602ec41089fd0d9235540098047003e2bac2c0802d18fe2b8c7778aed1e3e3aac0568e750cfe00746a58ae718d20b3468580bb1aaa31fc57181eb1b16014c0e380930aca218c04889490ab216dc3f2401d99e614cc00e403781be260457a402d95d20d7446f898b156e00ea014c01315d61604259801b0b5e38b46c58e1915d216ec63482cd1ac20d9c189866b003e004c0238aeb0b0221c473685071d563bbc5768f1f15ce342c05d840304f627f436480ad1cea19fc1858ae718d20b3468580bb1a96355200fc011005a07ac0f4802915d62ba4573801f0a9900b6014801315d200b402389d3010500b65748ae718d20b3468580bb1b1600b478f801b00262bb40238eab1c3238b4201827b13fa24f42d785bb1ac20d9c189866b1dde054c1858d4b1aa900b6009858115d500a601680130966386400d8e2d1b1631a41668d4b05262b9c68580bb104227f449e8e6d0b5e0404189866b0a0e00b478f8013008e3aac5768eef005100b6009858115d500ae4c4898d030e021a009cae900262a7431589b70bbe216c128811f07160dbc013c8df02a9007e5718949082602942f6401d8bba024c00787cb10a616d2009caeb1cda006c2d78e2d1b16386463482cd002633cc18684030b4a0c4c33585070bbe00ac0138ae909fa237c0858a390cc200b44e98ab31d56023c63f80370022009c0098aed086600b452588df0056352c00e81e903d6059445686cb042e0d940308647027900764e98ae90216216c00e88a704c61cec020401d9d56006c7368d8b18d20b34679830d080620844fe86c915d2274c0478c7f1a1614cc0ae830b0cfe39d40e188790b76358477785af1c5a38642d283130cd6141c0db85e315ce0584280826b0bbe237c51c8661003a257c0318961009a165c0ef81a30c62031417985b50cb1007657381610a0209ac57684331566237c27e885b117e083c169853f152e2b1c20a81a3003a007c37980c50a9e010c3c8806104b209d201bcf1f03ea072c6858ac70e7614cc23b8aed1dde352c0ae87bd097e208454b89fd10d21b2429381b70bba178c33f8e75038621e42f3856d065e0f942c38f170bca3bcc0ef863109f61f9c12584ae805b004c2ef88df14721984574885b19e6009c6c58c691dfe00f40088aed086600ac573826b0a02058411e802d03d207ac13c81650e521b2c1b280b702de03e4270813900f500b6736801b0b5e38b46c58e1918d20b340098cf3061a100c2d283130cd6141c0158ae71a9620844fe86c9036e35540b0850104d62ba40138aed097e3bbc77f885b1ac20c2c2dd8ab701fe19fc63f8eab1cea178c0e1802d10f2018c34e82d304fe229c0d181df018a00dc318403d9e3e2b9c685853315da3bbc25f803d00aa229c0d781ad033e1bbc142873b0be6123c30087c30f7e1f042d1861f0e522b1c3784055803639b46c58c69059a004c679830d0806009c574802b1dde352c41089fd0d9235542d78e2d1c321694189866b0a0e3aac0168e750cfe024c2ee87cb01fe16d463f800e807b39b400d85af1c5a386463482cd19e60c3420185a5062619ac2838ae904f603fc4fe8c7f1d561b240ae8075005900de2da884c8027004c57381310056014c0088ae90036009c0a58531049a268459d885b03d607ec101820500aa00dc77f805b04b62bb45738053082602241e683a906d20fb4078848b158900de0098011040a07ec57381310056014c0a58531049a268459d803704b62bb404483cd07520fb407887a4806f006c7558011002607ec573802b1a9631a41668d0b017635547368d8b052620844fe86c90b5e38b470c8101062619ac283803d1e3e071c5768eef097e051c01685b51cea19fc049824b0aca00dc63f405b9496237c1b780bf148d015657382590c4a0bfc406853f0c022bb4379814701221e4411386ff054a016437b845e807b07ac0f486cb082601ba009cae90036009c7558eef15da39b42d78e2d1b1638646b08c69059a16ec1b383130cd6141c0158ae71a1609ac0a580bb047a352c201827b1aaa27f418586c90cfe06dc73a81c3063221e402d8ae7029600ac135823d13422ba442d801b004e237c576825d156e139400980530866140451e803d05de274c4638a4b02260a443818965014e27bc2298a470356046c0b6893b0a7e0d942a787b90976027c514818500c2123442e841314a2220438d8af706be0192009caed09ca2ba40158ae704d6216c00d88df004e00440298013086628f4017836f007a231c525892b017e018402a8a4680b73c7c09a801b1496274c78f8ae7038e342c5748eab11be13f455b85bb1cda31a425f85e70ada0cbc1f285871e2e179477981df0c620bcc4f1859d0076072c0ba8ac70e76153c23b80610aba))) (q (q (ReplayFast.packedGroup 6 0x4da003c93f15f900060088001046a2b9c0008007001200440098ae904ca04c446f82331096177c37785e90e7228e43fb88b70ef10026573801300022bac003850315da28f417680110a0204c4132888f00461f92003c013002207b400480011596237c0038ae9109626dc31587db12aa2a7454589b5078a1ecc0a282a1009100265738009000e0004574801c80130044009800115d2212c5658ae704ca001c57684fd0036237c57584330a020024573850115d2001c0008aed0866004c4258acb04ca04c400d88df15d613940a7890d111e1c445868061038200bc1b787ad140a285c50881910d8a21b457686c509ca10cc55b807f116609e427f84f48013107408580090bbe1ce451c86f302c21be44cc86610346045411a81eb0e52015c0ed86cb0f9a042422b8647099e11dc04588b309360b12009c0070002004c5748ae7003e015c46f8561106e18f200fc00100262b2c36987b30f91004e0088ae90002004c573801b000e2bac5768035003e15540b3810a803f2bac31e852903e607c44eb8acb049d004e0008011046a00040038ae915ce007400985df156e212c00f865f107a20dc42087171472066c0d388df0aaa29ec1b78094803f2ba45738001000e0074009884b1472237c00f883f02e2092c03f401f95ce2ba40008007003a004c31e824f13ba1d5200ecab71596237c51c873900760f4c3d989df0c7a1be402b82548027001c0008aeb066e2ba457380210c7a00441158aed09ca10cc36f8501006602cc0a683a915c60174209809b015d001e574800101ea2b9a000c8df15d2004400981ed003e202c00e8ab709fa00040088ae90026007400f80270a5614b42918ae702962bb457588df1016177c42d8a390b721bbc33082b70c3e123c5398a7514de2274360870d149e230408685a314520dcc00389bd09fe079c13683be8003177c42d8a390b721bbc24788a70cc2150430f8635152e2b9c142859704e61f0c3e0881d0002153c3d78ae2804f2bb457581f103e62cf44eb8ae6803f2bb4777801f19e628e40148011002607b400e863715d22034576801f10b60bfc55b87ff02662b9c38b827304b228e400d88df03e207cc292852b14e629bc31c8027011e242c4048ae280530dbc534801b11be00440098b3d15d60d0451c85df120e26f4634830d075e19fc7368e751d5607c40f9802915d61b2c1f040299e3e092c016402795ce17fc1e5401f803e0dbc0138aeb003600440098b3d03e607c4576801f068200a478f8d8b15d207b47368eef1d560dbc10a830b0cfe39d4016801315ce00c4008852b0a72237c0298a39008605f40c889bd09e900b600d8d8b15d2004400981ed18d20b346a582930e6627f473686c9038621e42d78e2d1c320404189866b127a2a640db85e311be00742dd8d61167a2b8c05a89c705e61e1425f86311dfe1a3c0ef80e4803f2ba4009801d003e20343138ae30446218401e402993ae2b9a00fcaed003a04441ec81210362007c78f801b0b5e38b46c58e1918d20b3400880131a960404189866b15d207b4149873313fa24f454c8e6d0d9206dc00e8637101a3bbc46f85bb1ac22cf455b87170ffe2b9c6858215038e0c2c33f8e7503860c640148ae318fe00f42b2886113c60bfc1798a7314de18c435683571d56077c779860d0ec61b74310864914962272014c4fd0c6e237c4e3835d03fe21bc44389a3015611ac5188a450f5a24bc261819d0cc5007e008801303e207cc57586cb008a2b9a00ec011002607b459e801b15d214b400e8a6f150a00b427e88df158e0134008801315d600a4292801e809b177c42d8a390cc20bfc0268a4b11be03a41b5836f13920892026cae30a8a26f425789070f360dbc377848e8087237c0f3803d80622b9a014ceab0026006c2d78e2d1b16386463482cd0022352c08083130cd62ba40f682930e6627f449e8a990b76358457181d7061602d4710867f0d5e0bcc35b80a30c6221e41ac854d0022004c0148eab1e3e2cf40468ef50c1a2bb43b1803d1dde1aca01ec4bf00f100a60168011002607c40f98aeb10121b2c0148ae2805b004c00e8a6f00223a0400d85af1c5a362c70c8c69059a352c08083130cd62ba40f682930e6627f449e8a99167a3bfc0168cf310b60c3417f83af1c4219fc35786b7007a2ba40088013005a0074537885b05fe07c40f98b3d10b6237c505826315d60dbc365853c807b3c7c51c8eab10f20d645768eef097e1a743478f170c42192477981f90f5229a2016caeb005a004c0088525003d00b60168eab1dfe2ba4571854d0036362c5748011002607b463482cd1a960a4c39989fd1cda1b240668e810b5e38b470c8101062619ac49e8a990a4219bc43c83591e3e16ec6b08b3d03ae0c2c33f81f9138608e4046863105e602d2016c013002207c40f98aeb0d962bb40228ae6803b007401681f5147100b6009801103e207cc4048011002600740f881f315c62bac3658028800b0214002831c8057014406d40298022004c0f68b3d08a2013a00ecae911be00744db8a9d10b606a42c687a9022d007600e8f1f1dfe004c008852d0a4a3a0400d85af1c5a362c70c8c69059a352c08083130cd62ba40f682930e6627f449e8a990b76358459e8e6d0a421b2433780cd15d63aac43c835915ce342c05d83af0cfe07e44e18239011a18c417980b50bee) (ReplayFast.packedGroup 6 0x23f43c2400d80022bac1f88089000d002600384430001001e000866d000a001c00189d315c62bac07d80090b0a01042ce4009800a2b8c003887115d6000400180fb15da0a9c2ce8477117e14fc007400780022bb4575834107e215f400b801b000100160008aeb07e2000c52580050112237c4e98140800b3aac57580010cda2b8c00c80031496237c51c84c312162b1c5768eef0a9a39b42908e8118d20b3463e86c30022100c2d2800915d600043368ae30032000c5768eef1a16038419b83f11116005c2a68e6d15ce31a41668c7d0d86004420185a50a423a0475585bb1b16071c006800713fa001446d8ac9019a178c43c80130f6a3a2400a82f3003a35846a580b4801333cc0048d8b13fa001456485e31a160c0c44584fd10b60fc42dd8d4b024e236c066887900261ed4744801509f6347c690880f0f961f343a6827708fe180200cc00115d619b457188eb0a9a237c0018a4b066e0fc45768569056e0cb447c89a9118621ac1b58a85003100760a5829d15b1006e2be829d01e500660018a4b13a6227200bcaeb05c20f8200ace2d01b9004e36686dd00260cbc1f284bf1e2e0262009cf1f0ad9002619f85b0800f27942d8400395d6000c000857d15da0a7407982e105c50016199869880072ba40028ae7000e011c001801311c600543d989df0df2015c1728008802b001c00984d711c6011c00288168027004c12b80008027001400180b315c5001e0008007007e2baa004c63d058a0102003c00515c602cc0014005800e00140238aeb00020fc4044400795c62ba42a680050006001c0008ae906062b8c4758aeb174e216c02380090a7e003e00083370b520e4c2cd400995d2157400484770dda123a004c55d0fde0f0c23b400780062ba44388d8b15c61b0c6348c7d0022001c68580e10c2e2ba418585bb1ac2352c05a82f31c460b34201827b13fa38b41a780010efe172c2d283330d32002457380051dfe39b40db8e7503862bb477784bf00722bac0948f1e800f19b4000400595d200144388002800b2bac19b8ae900062adc0038a8905fa2bb400086e713c2157415383f106e601ac15b8ae70002004c0028ae910b62bb415380030dd2024423186f30c022044036875d0325001e0018961000e277c06a89e10002004c328810315d22b9c57680050262099c15383f105fa095c2e789830eba00dc03687f700e2025a003c00115da000c4b0895f15ce04a42cb8a39096d00160098aed15d200040018ae70252005413582fd000a143410f805f064200940818343001d00167558d8b00262bb47778ae90002000c5738129002a0bf463f885b13c239b463482cd1a1602ec201827b13fa14746a58d55061615ec2838f1f0b76358425f8eff1c5a236c3c58e750efe0bcc0028d0b15ce000457682a718d2071c4f1856510c6001a002c35b000900560018ab71512257c4b08597147212da007c789001d004e5748ae3000600045738aed02522adc1ae82fd15121b144af819311c61b02008c75f15cd000e0018ae701ea2ba2001c00315d1003e57382c9010204b4113875b002d002671680e680070004001804715d6002419b882480132b8c2a68008801b2b9c68581b480132b9c0008aed0006011c57581291e3e3aac25f8eef1b1631a41668d0b0176100c7408eff1cda14841f483f11a9602246aa88210c2a2b8c63e89fd00121a64283866f0cee033446d830b009626bc09340098a4239b425f8d8b1d023bfc5758eab07d204a41f883370d323c7c283866f0cee033446d830b0eba0f82003caed07e22b9c2788053000e00cc38f400795da2b9c278805306f1000e5758d0b18d2001c67985331472216c0008aed054e002446f8ae7066e003c209893f0022000c28585ff0a1e27844ee85970c3e095c41282fb0ade119404880f70055000e004800700020cdc0078413127e28e442d85df15da237c573800d136e18ac54e801313c20c0412b82f7003209442df80030151004e0588824801b362c63482cd15ce342c05d84030b4a001c679853300120004007801118fe05742d889fd059e2bb40948f1f097e3bbc77f801313c20c04163830b1d560032009c0091b1631a41668ae71a1602ec20185a5000e33cc2998001066e003c0088c7f02ba16c44fe82cf15da04a478f8a39097e3bbc46f8eff0c723aac412800d0ade15dc1858559026219143ee4011866e104c49f8ae700022bb40948f1f097e3bbc6c58c69059a342c05d84031dfe153475588251a9615bc2bb8d55104218544fe800d0616156404981d10fb9003e573800115da04a478f8d0b18d233cc25f8eef1b160b3405d84031dfe2b8c63e86c30a9a15e475585b11a9627f430a800f0bba0032003caeb1472216c0008aed09e22b9c0a588df066e004c4f080110c561f142a681d90ea62b8c287826b0826157c003401180022bb4278801313c200cc4ee829d1472216c573814b054e237c008850f0ea6165c129861f0bb214fc2d588a903710046573800115da04a478f8d8b18d20b3468580bb0806352c41089fd0c2a12fc77780091dfe0044755800c80272b9c0008aed02523c7c51c885b1b1631a41668d0b0176100c6a5882113fa185425f8eef0012237c77f85ff144a1d4c3e280111d560032008cae718d20b3468580bb1aaa071c6c5830b0ab2024c00a80e080132bac00082d9081e)) (q (ReplayFast.packedGroup 2 0x40018aeb05be1a12001cae9000a00245658003000e04744e98ab315d6000435283f115da22bc13882a707120ecc1c983e680132bac000857d07e20d04171801705ba16442be810f15d9001e00280f515cd001600280090006274c5758007157a00040068585137622cc0828a4b11be11ec4c080030002) (ReplayFast.packedGroup 0 0xae90002002c5734001800600042c08aea8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808100400a00000846000200000000000008000a000000810000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808100400a00000846000200000000000008000a000000810000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808100400a00000846000200000000000008000a000000810000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 52, 59, 85, 87, 103, 157, 173, 174, 178, 183, 205, 207, 218, 228, 235, 243] 0x808100400a00000846000200000000000008000a000000810000004000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
