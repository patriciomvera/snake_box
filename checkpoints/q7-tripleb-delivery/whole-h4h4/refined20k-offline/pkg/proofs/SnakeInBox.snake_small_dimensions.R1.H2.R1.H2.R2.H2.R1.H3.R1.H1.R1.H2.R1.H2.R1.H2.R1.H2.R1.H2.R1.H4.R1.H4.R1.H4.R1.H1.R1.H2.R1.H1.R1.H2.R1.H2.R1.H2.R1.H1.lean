import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2bb)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1d239c718a7)) (.fork (leaf 0x13224444809) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xe21b435865) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1762b4558a3) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d232463889)) (.fork (leaf 0x1be17c2b81f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1422644b889) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b634c6585b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x7a0d416825)) (.fork (leaf 0x1822c457891) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x19631461883)) (.fork (leaf 0x1b616c2984b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x11318f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1be35c63857)) (.fork (leaf 0x10c16f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x79072)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12589a))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16629c51883) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023846f8dd)) (.fork (leaf 0x1021e434859) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x2023e440879)) (.fork (leaf 0x17a2d44a835) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(start h 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1822fc5d89f)) (.fork (leaf 0xf21642b819) (leaf 0x11a804))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1e23a4738c9)) (.fork (leaf 0x19a2344580d) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba35462895)) (.fork (leaf 0xfa1b42682d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x2023f470881)) (.fork (leaf 0x1da2f4568ab) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b633c658c3)) (.fork (leaf 0xea19431845) (leaf 0x123816))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227c4d897) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1151dd)) (.fork (leaf 0xfa1d432835) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xda19426845)) (.fork (leaf 0x1762d459833) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x10e1c5)) (.fork (leaf 0xba1542681d) (leaf 0xc4581300))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1aa25449815) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1f23646a899)) (.fork (leaf 0xf61dc39853) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xba1340e80d)) (.fork (leaf 0x1de2bc4782f) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1d639c718c3)) (.fork (leaf 0x1021f43d83d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xf21642b855) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13623c45883) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1b635c69853)) (.fork (leaf 0xda1ac2682d) (leaf 0x129822))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1762bc5588b) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b633c668cb)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x122814))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1de39c6786f)) (.fork (leaf 0x1b627c4d893) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfa1d439835) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1622bc1882f)) (.fork (leaf 0x1622b448831) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ca334628c3)) (.fork (leaf 0xba16c2a84d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16625449883) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021c434831) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x12620c09803)) (.fork (leaf 0x1de2c45782f) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1de37c6784f)) (.fork (leaf 0x1d21e434865) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ce394718c3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1b61742d853) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1da3ac658ab)) (.fork (leaf 0x13e23c4580f) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x7)) (.fork (leaf 0x17a2b45282d) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1da3346584d)) (.fork (leaf 0x1ca1b432825) (leaf 0x124818))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1e638c698b3)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be36c6789f)) (.fork (leaf 0xfe1dc39857) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xea1cc2a853)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ce33c638c3)) (.fork (leaf 0xc217c2781f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1161ed)) (.fork (leaf 0x16e27c4b893) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1e61ec39833) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622bc568a9) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e234467851)) (.fork (leaf 0xf61ac3182b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1722c454889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x2022043c841) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x17e2f45d89b) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x19226444809) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1e635469893)) (.fork (leaf 0xda1ac3284d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x10ea1b)) (.fork (leaf 0x1762b45582b) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1d234464889)) (.fork (leaf 0x1021842f851) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1de3ac678af)) (.fork (leaf 0x1b22644a889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf21d439855) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e22c457831) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1b616c2581b) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1a224447889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021c437831) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x640a813024043084)) (.fork (leaf 0x17e2c45788f) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1be3446788f)) (.fork (leaf 0xe21a432829) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x2023846e8a1)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17e2e45b897) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17e2ec5789f)) (.fork (leaf 0xf21642a819) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1d239c64869)) (.fork (leaf 0x15e27c4888f) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ea35462855)) (.fork (leaf 0xfe1bc3584f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023c470881)) (.fork (leaf 0x1da2f4588ad) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1d633c6588b)) (.fork (leaf 0xea1a432845) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1ea1d432835) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xda1ac2684b)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xfa1742681d) (leaf 0xc658523e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1da394668ad)) (.fork (leaf 0x117195) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1181d9)) (.fork (leaf 0xf61cc31833) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xde13c1780f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1a233c66891)) (.fork (leaf 0xf61bc3582b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ce2bc53827) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021fc3d83f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1722dc54839) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(bitC h 43 1 5 (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0xc21642b819) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1962ac45883) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e636c69893)) (.fork (leaf 0xfa1b43284d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x2023fc778bf)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d6334658c3)) (.fork (leaf 0xe619431843) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2023c4768d1)) (.fork (leaf 0x1b627c4d81b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xea1cc2a835) (leaf 0x105603262))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1722d41c835)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1aa334648c5)) (.fork (leaf 0xfa1742d81d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1f23646b859)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1322240c809)) (.fork (leaf 0x1de2fc578a7) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d61bc3686b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d6394718a3)) (.fork (leaf 0x102a03) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x1de39c578a7)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2023045f8bd)) (.fork (leaf 0x1b617c2d853) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1de3ac5586b)) (.fork (leaf 0x19e2bc4780f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x10416f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x5b036)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a23346284d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14227c48821) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x133836))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xda1ac32863)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ce33c63847)) (.fork (leaf 0xfe17c2b84f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x16e27c4b817) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be36c6985b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x4207c0e81b)) (.fork (leaf 0x1622bc56831) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d61ec3584b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea3a472865)) (.fork (leaf 0x18622c41803) (leaf 0x13683c))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x1a233c668cb)) (.fork (leaf 0x1762cc5589b) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2bf)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x19224444809) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1b635469853)) (.fork (leaf 0xe21b43582d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1762b45588b) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b232462889)) (.fork (leaf 0x1be17c2781f) (leaf 0x121892))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1b22644b889) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x15a29416825)) (.fork (leaf 0x1e22c457891) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x19631c61883)) (.fork (leaf 0x1b616c2981b) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x14224447889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1021c437869) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x610a212422843084)) (.fork (leaf 0x1622bc558a7) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1a233c6588f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f23d4798e5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x2023846e8d9)) (.fork (leaf 0x1021e42c839) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023fc4087f)) (.fork (leaf 0x16a2944a835) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(start h 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1b21642b819) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15e2444788b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ea3746a895)) (.fork (leaf 0xe21bc3582f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x2023e470881)) (.fork (leaf 0x1da2c4568a5) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1d636c678cb)) (.fork (leaf 0x1ca19431845) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xea1942a835) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xbe15c27847)) (.fork (leaf 0x1762dc598a3) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x19e324638c3)) (.fork (leaf 0xfa1742a81d) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b23544c859)) (.fork (leaf 0x1e61dc39863) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d61bc35863) (leaf 0x12781e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1d639c71863)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13583a))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1b21642b855) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19623c45883) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e635c69893)) (.fork (leaf 0xe21b43282d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xa213425845) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1762bc5582b) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x19e3346588b)) (.fork (leaf 0xd619431843) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x114a27)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c23746d8d5)) (.fork (leaf 0xea1cc32835) (leaf 0x131832))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xea1cc1a833)) (.fork (leaf 0x16e2d4598a3) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ca354628c3)) (.fork (leaf 0xba16c2a81d) (leaf 0x11e80c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1a625c49883) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x18620c21803)) (.fork (leaf 0x17e2bc5588f) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d21a432829) (leaf 0x12689c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf61cc3585b) (leaf 0x110619268))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1be36c4f89b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1de3ac718cb)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x4f01e)) (.fork (leaf 0x1da2f45688d) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1da344668c5)) (.fork (leaf 0x1ca1d432845) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1e638c59873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1be35c6789f)) (.fork (leaf 0xee1cc2b837) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xf61cc2d853)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ce35c638c3)) (.fork (leaf 0xbe16c2b81f) (leaf 0x120810))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be36c698cb)) (.fork (leaf 0x1e61cc31833) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc214426849) (leaf 0x13e25c0f817)) (.fork (leaf 0x1622bc56891) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1d22e454889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x1da3a4728a5)) (.fork (leaf 0x12622c41803) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x1de39c678c7)) (.fork (leaf 0x17e2ec5989b) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc21642b855) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x11e23445883) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfa1b43584d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023f4768dd)) (.fork (leaf 0x1762bc558a3) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1021842e851) (leaf 0xced96242))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1b22844c889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfa1d439865) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xda1ac1682b)) (.fork (leaf 0x1822c456891) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1aa324628c3)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1a228448889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021c436851) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17e2c45782f) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1be33c6388f)) (.fork (leaf 0xf21a432849) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1d639c728e3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1de33c5788f)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x17e2ec5783f)) (.fork (leaf 0x108159) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1de3b47586b)) (.fork (leaf 0x15e27c4788b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xde1ac2782f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x5)) (.fork (leaf 0x1da2c45688d) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1d636c6588b)) (.fork (leaf 0xd219422825) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1be36c6b89f)) (.fork (leaf 0xf21dc39837) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ce35c648c7)) (.fork (leaf 0xc217c2b84f) (leaf 0xc758723e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x10e1ed)) (.fork (leaf 0x16e27c4c897) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1be3746d85b)) (.fork (leaf 0xf61cc29833) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc214427849) (leaf 0xba1540e815)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1a233c64851)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d22a453889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1021fc3783f) (leaf 0x11462126a))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1722dc4c839) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(bitC h 43 0 3 (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xf21642b849) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1d239c728a9)) (.fork (leaf 0x19a2444688b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xda1942682d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xba14426845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b63346588b)) (.fork (leaf 0xe61ac31843) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x2023c4748d1)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xf21d432835) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x20230440841)) (.fork (leaf 0x1762d459893) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0xc21742a81d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c23646a859)) (.fork (leaf 0x1e61d439853) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x19222424809)) (.fork (leaf 0x15e29c4782f) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf61b43584b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e6394718a3)) (.fork (leaf 0x104a07) (leaf 0x11161b268))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1622bc568ab)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2023045e8a1)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1d638c5586b)) (.fork (leaf 0x10d18f) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b235c4b857)) (.fork (leaf 0x10716f) (leaf 0x12c828))) (.fork (.fork (leaf 0xde14427847) (leaf 0x6704e)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba3446688d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16629451883) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1141df)) (.fork (leaf 0x1021e43b869) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xf61cc35863)) (.fork (leaf 0x17a2d452895) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1a232463889)) (.fork (leaf 0x1be17c2b84f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1e23bc678af)) (.fork (leaf 0x111197) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be36c4d85b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ae35469853)) (.fork (leaf 0x1d61ac2582b) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023e47b8f5)) (.fork (leaf 0x15e2b45588b) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1da39452865)) (.fork (leaf 0x18624c41803) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x1da3ac668cb)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2bd)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x15224444809) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1b635469893)) (.fork (leaf 0xe21b43584d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1a232462889)) (.fork (leaf 0xfe17c2781f) (leaf 0x121812))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x1de3ac738af)) (.fork (leaf 0x1722644b889) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b634c4d85b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xda19416825)) (.fork (leaf 0x1822c457831) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1c631461883)) (.fork (leaf 0x1b61ec2d853) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x12223c46889) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1021c43786d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x2102202402803004)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a233c658c7)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1c62cc51883) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x2023846f8d9)) (.fork (leaf 0x1021e434839) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023f44087d)) (.fork (leaf 0x1ea2d452895) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(start h 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1b21e42c857) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e23a473869)) (.fork (leaf 0x19a2b44888d) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ba35462855)) (.fork (leaf 0xe21bc3584f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x2023e478881)) (.fork (leaf 0x17a2c4568a5) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1d633c658c3)) (.fork (leaf 0xca18c22825) (leaf 0x123896))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ee3d479873)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfa1d42a835) (leaf 0x107607262))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xea1942a845)) (.fork (leaf 0x1e62d4598a3) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1151c5)) (.fork (leaf 0x1ba1742a84d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1f23646a859)) (.fork (leaf 0x1e61ec3b873) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xda1341680d)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d61b43582b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1d639c718a3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1722dc5a899) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xb215c2a819) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15623c45883) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21b43284d) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1d633c668cb)) (.fork (leaf 0xe61ac32863) (leaf 0x122894))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1de39c5786f)) (.fork (leaf 0x17627c4d88b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xea1cc32855) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xe615429813) (leaf 0x720dc1a833)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19a31461845)) (.fork (leaf 0xfa1742d855) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16625c49883) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1c23646b859)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x14620c11803)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1be33c4784f)) (.fork (leaf 0x1d21a432849) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ce394718a3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1b61742d84b) (leaf 0xb8569236))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1da3ac6586b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x87)) (.fork (leaf 0x1da2b45282d) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x19a32c4684d)) (.fork (leaf 0xea19422825) (leaf 0x124898))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e638c69873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfe1dc39837) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xee1cc2b853)) (.fork (leaf 0x1e62ec59893) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x19e31c61847)) (.fork (leaf 0xbe16c2b84f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1e61cc31853) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe214427811) (leaf 0xbe15c0f817)) (.fork (leaf 0x1822c4578ad) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1a233c48851)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d22c454889) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1da3a4728c5)) (.fork (leaf 0x20220438841) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x1be35c678c7)) (.fork (leaf 0x17a2ec5989b) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 93 [94, 89, 77] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1922a444809) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b635c698c3)) (.fork (leaf 0xda1ac3282d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1d62b45588b) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d236464889)) (.fork (leaf 0x1021842e859) (leaf 0xce595242))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1722844c889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf21d439835) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xae15429813) (leaf 0x620bc1682b)) (.fork (leaf 0x1622b454831) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x19a324628c3)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x16228448889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021c436869) (leaf 0x12d82a))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1de2fc588af) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1de37c678c7)) (.fork (leaf 0x1d21c434865) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfa1ec3985b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1be33c4f88f)) (.fork (leaf 0x16e2cc53837) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1d239c54869)) (.fork (leaf 0x19e2bc4888f) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1bc3582f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x2023c460881)) (.fork (leaf 0x17a2c45682d) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1d636c658c3)) (.fork (leaf 0xea1a432825) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xf21dc39857) (leaf 0x10960b414))) (.fork (.fork (leaf 0xba15429845) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762dc59833) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ce33c648c7)) (.fork (leaf 0xc217c2d857) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x16e2644b893) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1e61ec39863) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7a0d40e815)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1a233c66851)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1622a453889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1021fc3b86f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1f22e45b899) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x10e1bd)) (.fork (leaf 0x1b21842c857) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1d239c728c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba3646a895)) (.fork (leaf 0xfa1b43282d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1d636c668cb)) (.fork (leaf 0xe619431823) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023c4768b1)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf21d432855) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762d4598a3) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ba1742d81d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1aa2644a893) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1c23646a899)) (.fork (leaf 0x1e61d439863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x15222414809)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d61b435863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x107147) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e6394718c3)) (.fork (leaf 0x10317b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(bitC h 29 1 0 (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2023045e8b1)) (.fork (leaf 0x1b617c2d84b) (leaf 0xba56d236))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1d638c6586b)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1be3646b857)) (.fork (leaf 0x10616f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x5d03a)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1da374688cd)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14e29451883) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x106a0b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xea1cc32863)) (.fork (leaf 0x17a2e45a835) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x19231c62889)) (.fork (leaf 0xbe15c2781f) (leaf 0xca58d240))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1e23bc738af)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be36c6589b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc214426811) (leaf 0xba16c0e81b)) (.fork (leaf 0x1822c4578a9) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ae35469893)) (.fork (leaf 0x1d61ec3582b) (leaf 0x128820))) (.fork (.fork (leaf 0xb613425843) (leaf 0x112a23)) (.fork (leaf 0x1762bc568ab) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x14624c41803) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x1ba36c668cb)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x63e)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee39c638a7)) (.fork (leaf 0x15226444809) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1b435865) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d232462889)) (.fork (leaf 0x1021842f859) (leaf 0xcd593242))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1422644a889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xf21d439865) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xae15429843) (leaf 0xea1941a825)) (.fork (leaf 0x1622bc48831) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1c632c61883)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x16224447889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021c437851) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x2402803004003004)) (.fork (leaf 0x17e2c4578a7) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1be344678c7)) (.fork (leaf 0xe21a432849) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x2023846e8d1)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1da3345688d)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(finish h)⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xf21642a849) (leaf 0xb5563234))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f23a473869)) (.fork (leaf 0x19e2444788b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ea3746a855)) (.fork (leaf 0xe21bc2782f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x2023e460881)) (.fork (leaf 0x17a2c45688d) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b633c6588b)) (.fork (leaf 0xda1a432825) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ea3cc71873)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1ea1d432855) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xb215429845) (leaf 0xa213c2684b)) (.fork (leaf 0x1762dc59893) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ba1742a81d) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1e61dc39853) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e2344678cd)) (.fork (leaf 0xf61bc3584b) (leaf 0x12789e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021fc3d85f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1722dc5a839) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xc21642b849) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19626c45883) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e636c698c3)) (.fork (leaf 0xe21b42682d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xba13425845) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b6334658c3)) (.fork (leaf 0xd619431823) (leaf 0xd159b244))) (.fork (.fork (leaf 0x10813f) (leaf 0x2023c4778d1)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1ea1d439865) (leaf 0x1318b2))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xee1cc1b833)) (.fork (leaf 0x16e2d459893) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1ca31461845)) (.fork (leaf 0xba16c2681d) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16626c49883) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f23646b899)) (.fork (leaf 0xf61d439853) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x12222408809)) (.fork (leaf 0x15e2ac4782f) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf61bc3686b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1111a5) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d6394718c3)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x110619430))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x17e2dc578a7)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x118a2f)) (.fork (leaf 0x1b61742d81b) (leaf 0xb956b236))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1de3ac6586b)) (.fork (leaf 0x15e27c4780f) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x10116f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x5602c)) (.fork (leaf 0x1da2f45682d) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a23346288d)) (.fork (leaf 0x1ca19422825) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1e634c59873)) (.fork (leaf 0x14227c4c821) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x20238440861)) (.fork (leaf 0x17a2e45a895) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ce35c678c7)) (.fork (leaf 0xbe16c2781f) (leaf 0x120890))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be36c6989b)) (.fork (leaf 0x1e61cc29833) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xe214426849) (leaf 0xee15c1b817)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ae354698c3)) (.fork (leaf 0xf61ac2582b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1da3a472865)) (.fork (leaf 0x14622c41803) (leaf 0x115623444))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x17e2ec5589b) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xb215c2a849) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13623445883) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1b43582d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023f4768bd)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x19e334658c3)) (.fork (leaf 0x1021842c851) (leaf 0xcf597242))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de39c678af)) (.fork (leaf 0x17627c4d893) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfa1d439855) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1622b41882d)) (.fork (leaf 0x1e22c456891) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1aa334628c3)) (.fork (leaf 0xc21742d81d) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1a22c448889) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021c434851) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x11620c05803)) (.fork (leaf 0x1622bc4782f) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1be33c6384f)) (.fork (leaf 0xf21a432829) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca29451825) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1e639c728e3)) (.fork (leaf 0xfe1ec3986b) (leaf 0x134838))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1b617c2e85b) (leaf 0x11b806))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1da3ac7186b)) (.fork (leaf 0x19e27c4788b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1de1bc3584f) (leaf 0x12b826))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x85)) (.fork (leaf 0x1da2f4568a5) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d636c6584b)) (.fork (leaf 0x1ca1d436865) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xf21dc2b837) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xb215c2a853)) (.fork (leaf 0x1e62dc59893) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xc217c2b81f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1121ed)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1e61ec39853) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xe214427849) (leaf 0xea1541a815)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c234467851)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1622a452889) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1da39471865)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x114621440))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1ba354668c5)) (.fork (leaf 0x17e2f45d8b3) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 93 [94, 95, 89] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1b21642b849) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1d239c72869)) (.fork (leaf 0x19a2b44688b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1da1b43284d) (leaf 0x12a824))) (.fork (.fork (leaf 0xda14426845) (leaf 0x2023fc7e881)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1d63346588b)) (.fork (leaf 0xe61ac31823) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x2023c4748b1)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xf21d42a835) (leaf 0x106605262))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xba15426845)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xc21742681d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16a25449815) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b235464859)) (.fork (leaf 0x1e61d439833) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1de2fc5782f) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf61b43582b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e63ac738e3)) (.fork (leaf 0x10817b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x18e31461883)) (.fork (leaf 0x1b617c2d81b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1d632c5586b)) (.fork (leaf 0x11218f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x108a0f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x6a054)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1da3746684d)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12581a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15629c51883) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x116a2b)) (.fork (leaf 0x1021e43a869) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x2023c440871)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b232463889)) (.fork (leaf 0xfe17c2b81f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x13225c4a889) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b634c6589b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x130830))) (.fork (.fork (leaf 0xe214426811) (leaf 0x14227c1081f)) (.fork (leaf 0x1622bc54831) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b6354698c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1d62bc568ab) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x18628c41803) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1be36c678cb)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x123e37d881f0ee61daa246c7730eee2d32245cb370e921d5439d44899f8a169c7e3448783f61612242cfd505563f5a235c7b30f620a1a233c7071491117637f8a4c88a71d8c5ee876488a32d040fd85950b01112e41487fe88932ce43d44447922e0a1a1aec35d167911163d48b4088830aac2e3443f8afa2d0221dc2f905e60a0a17ec30305f910de209840f052910b64f389e9050d10ae4d189ab16990fb64a583ec8853266c4ca8b4c884f0e8c1d2828287fb2b9c4368a2514150fb64a7829685fb0bf414143e78eda2f643b343e58242048c14a43e395c62b4c2c043e18b6a15e21efc57907bb0e7c1ce828287b70e4c1c8828287b311dc24288f513190f561b1836905290f067fb900685970b2c71843bf859638ba1dec2cb1c590eee1658e2a87730b2c714410b821635221dbc10b1a8d0ed60858d44875f042c6a143ab82163502157c2af1a750e861578d3887370abc69b438b855e34d21c0c2af1a650ac61588d1c86fb0ac468d4351856234621a7c2b11a2d0d261588d14868f0ba465d434385d232e218ac2e9196d0c4e1748cb48623064464c42e385c63222182c2e3190d0b961728c7a85db0b9463c42d998d60bb416c8c5c86030bb462c42ef965e199a030cb3100c10bae59a80a908f6044a173c39905050b8636e876a85bf045c59a42db9c8a391c16bc2d716790b2e71280011c4d00ee59a8113007604620d4c1a90e810b1e1978063066d02b633c80ad16710ac6688829f1a250abe69786e91a61067e68f8b851a41042e69e82a31a7d03fe67280ff19cd002e0058cf719ca339c0cf800b05ba0ba467b810b195632ec666800b19f2335466f419f997e2df4660410b99ce33946508b751945002e177810b05d232f416e8caf05ce327c1718c8f033e0ac416382cb05b60abc00590052006307a005c00b18590abe1578c3a85b70b7c62242cb85b6314a163c2cb18c50ac61588c72833f0b84640410b85d20b740c882e305ca33446698cbf198232ec6558cad1942328c64d8c8918f6042c16c82c718b6317462b8c4b033e3122085cc6b18ca319c08582ea85df335467142ed85da311c14d8c4885db0b1c62542eb8d462cd2174ccb1054232ca16ec19105ce32720c8c2e905d60b7416c82c718da31bc6338c5b18ba315c625819118910bae1728c7c85d30b8c64542e785ce0b941708c7e85cf0b8c64642e598ea000c63b42e399060a7464242e185620b7463842b185960ac463042cb85b60b2c62842db85be0b6c62142df85be0b84801900118390b860058c2a85bf0abc61c42dd85620b6462f42b185960ac462742cb85b60b2c62042db85b60b748008fff18350b760058c2885b70abc61b42d985620b1c62642b185960ac461f42cb85960b647ff8ffd18310b660058c2685970abc61a42c7856230f416382cb1ff63fe460a42cb8016308a163c2af18610ac615882c71ffa3fec60b42c780163092158cc33055f2cc4617400b965a3082004c009178a002a156c0091786002a155c0091782002a154c009177e002a152c009176e002a003c009173a002a002c00516ba001a151c00516b6001a150c00516b2001a001c00516ae001a000c00116aa000a14fc00116a6000a14ec00116a2000a14dc001169e000a14bcb33165e2d2214acb31165a2d1a143cb2f16662d12141cb2d16622d0a138cb010015099e54f800a84bf2704005423f9116001a11ec889000d08864438006843f2204003421d90fe001a10dc87d000d085e43d8006842b211c0014213908a000a107c84100050836375800684171a3400342098d16001a103c689000d07d6343800683e71a1400341f18d02001a0f2c67f000d073e3288002839b192c00341c38c8a001a0dfc6190005069e30b800283431854001419f8c1e000a0c8c60d0005062600386090009061e00386070009061600386050009060e00386010009060600185ff000105fe00185fd000105f600185f9000105ee00185f7000105e600185f5000105de00485f3001505d600485f1001505ce2f6800882e317ac004416f8bca00220b6c5c50011052e2e180088293170400441478aa200220a2c5490011050e2a380088283150c0044137891e0022099c48d001104c62458008825f121c004412d85de0012095c2ed00090436175800482130ba4002410785ce0012082c2e50009040e170800482030b7c00240ed85ba0012075c2b100010396154800081c70a9400440df8542002206cc29f0011034e14e800881a30a6c00440c1830e001205fc185000902f60c180048177060400240b982fe001205bc17d000902d60bd8004816705e400240b182ee0012057c175000902660a38000812b050c000408982820002040c0c1000901f605e800480f302ec00240778172001203ac0b7000901ce05a800480e302cc002406f81620012036c0af000901ae03c800480d301dc002406780ea0012031c0730009017e038800480af01bc002404d80da0012024c06b000900ee03480048063019c002402f80620002016c02f000100ae0168000805300ac000402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x26245ea89908363041409584be835f2cdc0d78b81036115f65a08581176a15f2056c0ad02351b563ff8b3a81870a8406146d18b022d022bcc5791681160e2c18b408d9f1f4c59c46cd8e822cda1e2c3c5167d1b2e00088488d930aa455046c785562c1a2f1c00511190ab615685e28d8b24cc59f46c3925e2cfa360c00105651afe4988b3e89230a7c0a643c387862cfa1e3c3c7167d0f261e48b3e879b0f3459f42a5854a12421e5c3cb167d1af615186f68d770a7403f46b3853600ca178c00505e1154e1548552836b06d459b46b1835e2cda03dc00300f506ae0d58b368d5f06c459b41b383662cda123c247167109261248b38848b091459c42a7800e0a9a125c24b16710d5e1ab8b3c8d5b1cfc59b46ab8e722cda353c2ad16250d7e1af8b3c86ab0d5459e46a380122c72350cac11681045608a8b348227044c59a457b8af62d02346c6b116691a2e3598b348bdf1ab459a43518ffe2cea18ac0090bdd0b961a883151a0a341c67e8cfb19aa04a459a8ce519d633641728675997e1a646604315862a339433a8cd519b20b9465f80cb198106b60d68b368d130c2418782828d0f2d043d44685930e2fec4c646839afe1de46c04681892e0a0a08cc11916690b863b882e08cff0f9c1068775052d19f603482948cf72a0c5248bfd148118e631c8c68862b0c54677448989123f2a33cc4891f9119d618a8cf08c47188c64a46178c2e3292339c193032a0b9a336ca73149119ae020806b066117e61298251052a0b142fc83368ccf08a45c3822c8ccb216c49a46639f4a2a147d3466182be1982192c32507aa0c740af84b90cc30304115465f9d320dac74d465b9b9e1f9c6e846599dd625447764481881a120432bc6ab0229083e4c4820f0b85195619781050661194e3c381ef052e001414a46519c161034704464f9bba377c6e78dd11b862e6c6dd464d81e22de4077464b933a266417b832e8c9322bc4c3452f8a5e2cf2323c3370c8b2d84199464388522632320c2c90b4a12ea31fc94d12922d3231ec0f916c203d231dc2c90b2612ea30dcb39049e092a26dc52d031e13fa208c7030e160a1a206c82d16750d6e33b86ac8687136c5a043118dce1d8a174c1630ae90b7631b82b186b62cf2157c71b0e3a0a1a0cfc4930a1212ea0c8c29b0c35047638b870f050d042e48188ff050d03fe59a82df16e6047207ec411081a2d2a06ac98b1806261a005c19f0c76042c15782e31a5a0ac41a183110016064416e82e91a1a33ec6878cbf19aa03f465f8cfb01aa324207ecc99195a03fc6608cbf19fa33ec6508ca301fa1a8459a40ff997632a465c8ccf19be03fc67943118622332466a8cdc868733541a18cdf19ea002c687463b8c42355a0cfcd6b1ad218ec6ac819f1ab518ee1718d2907420edc1bec6211aa90b8e1be863b062a33d4171834319c118ee685831519de33946738d0919fa2dfc67d431585c6335466e42e585b23312171c2d90622332a16cc3150c7618f417182e50c720b6231ec623192d18ee30b8ca68c7318e459a8c670c6e319231ccc6500ba319a31ace17000e3862319ce53000a3952317ce61115e398a315cf2508fa3c9a2cbcf9b0a3e3e72244c4891f8e165c7e2448989122d02313cfe7055a3fa21a3cfef00123fc21a1c311199e0d1c30b82dd19550c461a186270c460c42313c6171951188e6488093192518866a58b3b0e3e353230cc253011608a2121c2431671185e65080ab1945185616a83090565184e5a089010be9184636e876887072cfc1c18c0512650e0e4958b3e841b1d8c106876686f30e0c1bc829484bb2ce4125824301420a5412e82591695183e59c85bf0c1b028414a460b83de06aa173c39505cd09361268b388c1301b403882268c0f020403c82268aff15fc5a04605966a1a5c301c8290d5918061ff8103080917fe4eb89d9050d17f639d8b368bf71c2459d45f9849e094412a829506ea179c5a545f783ee07e414145f3866e0b1c26184bb025617ca2facacf139e2b022f9c0bb052909f640a827d166d17c608082948bdb140c2868b4a8bd72cdc0ad81d7036517a6128815b0459167e2cf82550451179e2818377066d17960fc807e8bc309440fb81510459127e24f849d0505176659e835f08f9174659f885b1332240456785c28b8f00140b6814b05e107c659a86af03e21ab22e2c3d50661170e4968b3e8b83164c24985848b7f090c12480b30b7b094c14a45bb902a118404880f08b4f3de450f8f7a8b470fb4200859b92be259414b458993ca29022bbc95f12ba259414b8781169915d61138b6b045512be1c484ae80bb017459e44878b6a121a2afc0b10529111e48c84468ab71e9c3d28555912e0a1a2a7c9170a9d15467e685b91f9d153e44b898889133f147e3848915aa2cfa2a6c8530b4a0f122a5c9e313c20a1a2a4c3591679151e6c28d9a8a8b373c12b8dd08237046c59a4543926a2cfa29dc2d7141914de2ce822a8a673ebc1548fb0882b3bac20a8eec8a573de47bd8a2914560a5a08bc11d166902b659a8b71022d02ae05580ad1669149675e8ed28a2f3ccc1528f3489c73f4427145058b2a15f227ecbb10b0113d659e852d06b112162428fda89c712147ec44dd9432285c5a6447d88fa2cf226dc583172a15e2259caeb105e2c72257c5930af912ae59e852d06b512a62cc81fb0afd)) (q (ReplayFast.packedGroup 6 0x1b2a094ccfd025233ea10fc21f14211a463488695050d200e02a8801806e1aca3ffc68d038617ba3efca570fbd1ff652f845c843f087c50447fb8a022d2a3fcc771052d1fde7c38f651ed91fc642686ca8fcf02443eb43c19d963b7c77a42d999aa0b62176c3c1008a0bb23f2ce771d191e2e6bf878b1b01077e6bf81df1b011f8e77584251dd91f867ac8f6c8fbf297c28f87cf166d1f7604582650ccd1f6e6bf87871b011f666d28dac8faf058411247d58b2a16123e9c12316691f466e787ed1ba1166e775859b1dd907960f981e50d7d1f3e0b084c08f9b150c10385c2826b04d415347cb813a030a3e4ce33059a38d23e3c04501e504fe67e8cfb027204fc14a47c59dc63be23e1c0590e911f065298a5d16991efe54183108f7b297c37f8a8314891eee6d68dc28f73187c14347b794be291230ec61d0321136e28584da8f6b148c27f47af828e2d2a3d6c5790b6a2ce2066c0cd019e0a0a3d1c51100860cba3cbc247171209223cac2870e1a06423c7cb370d622e0c0da4343968216d41a1478d966e14440b0878d032a06b23c6cb370a22058415e878103591e2659c825102d20932386c7110e1a0a1a3c0c193050515362a68b3e8edb11d4064844c8e031c1438082868ecb187c0c845e5873203342f2476186622e8419a475f9672094c05082468ebb2cfc42d86ee8eb727444e982868eb32144365475784fe2d2a3aaca1b143a0a5a3a9cb3703b601040d7424d9672092c5bb824c8ea31c1c52c8a4c8e9f0bfc06786f68d031254340474d9042202c36a4749806e033c0c686b2895312a45a04745840a080c141474382d612423a0cb370a3a05840d58b8b0359075e0eb81db05291cfe164851d065d179605380850bc91cf659b827902aa06b237bc03903321aca37ac091167d1bce4ed89dd050d1bc6456898688c726742318b3e842b26744cc851100860cc2109c213042a2822160c2bf05821bbe59f89990b851bb67aa8f6e8dd73d547b443bd9e8e3c6c1de46e59de23c12370cec71dc119a67638eda8ca73a7c75a46519ce63a2231ace731d1d18be31a862e8c7337546f446339baa37ba313c3591b7d18866d48dbe8bbb36a46e241118222366a1a4c3491aed165e6af8d7687730d246b8439b9abe35c2189c2db0dee3bca16dc2db0dea3b7216dc2db0de63b2216dc2db0de23ada16dc2db0ca23a8216dc2db0c663a2a16dc2db06260e6c1dc8e3a85b70b6c73a43138b2e0c4c3778e008b2f14fc3768dea8a7f14f43758dd68a7b0d643728dc086b30d643708daa86b3044431c8d9c82230eac3108d86821f031c0878b3d018a0444141830906b10eae1a483ab1ae50d261c083491ac100ce007800d0536015421d80328a731dfc0f38652853320dc334406585320192299c53f0a790c062ee853885b30b6467583010c4e340a1c0c2d90702165c67644898a66122237cc6f909111cee7ba8f8a8e733dd47c447379e9e3d8a39acf4f1ec11cce78886168e5f3b9c77f47279dd23bf2392cee71df91c8e75e8ed48e433a54755471f9d2e3ab238ec3bb1cfd0b2e6fa82ca8e2f37dc165470f9b9a3782385cdcb1bc11c266e68de2876f368c6da400b8016364a1d0c00b1b210b661d082d9198d0e866618cda868f3f7c1a3437d9fbe3f8a171c2e31af50c161718d7880170b8c0058d7c85cb0c146b142e38e120df41db83a105ca0b8c6954709860a359a381c3051ac90d1e7f08346890b3f4c24244899f82122233ccfbd0cf114ce7cc85328df33e5c29946239f2a188a315cf930c45185e7918616877f3c841df45179e3e145c3158f2c8a2f145c79d46f79db21bd676286f39d661bc674e86519d0e18ce16d8e70877739041dd43b59c7e0ed21d7ce3d075d18be71c839a85b70ee431786331c6e0b6c72446338c66395a317c62f1cc90b2e70382ca871738141c5434f9c060d3a31acdff06250ee637783b90c6a37f43288e0c8c6b18d470d46ef9bce1bb66e986eb9b7a1b966d386e19b3218e66c186219ade0eae1a48d5c8703340418043498c4e18841d583811a4633fc1a446218c42353a313cce90b2f330c66b42ed98ae0bb21e0cc5505d90d1e1e083470c4e3fb21a3c3471fe90f061e085970c4e3faa2cbc3471fe514ce2998fad0b2e3e8a299c5331f6d188e3118fab0b2e3e82311c5331f69185e30b862b1e61185e28b8f3e877f0efc3158f2e877f145c79e43bd877a18ac79543bd8a2e3ce21ddc3bb077a0b6c72843bd8c66397a1ddc62f1cd90ed61da83bb05b6393a1ddc6331cb90ed63178e6a875f0ebc1da82db1c990ed63198e5a875f18bc734439b87360ebc16d8e4a875f18cc72c439b8c5e399a165c2cb0736194470a439b8c6a388a1c5c3bf07161944709438b8c6a38821a7c3bd069e1944708434f8c6a387a189c3bb0626194470743138c6a3872182c305076a0b94693839a860b18846a9430186020ebc1c5834f1a490c063108d5085db0c4c30b8623060a0bb418086388be33c5c78a85f11e2a118c78b45f1933a2cfa159c001066e0b1c2f882b28aef258c2bb45bf8b7e2ce21efcb410b6a0f7a0a6c29f032e05ac0a646118ee2184203fc29d010a01fa30ac0010c291b7e14e80c5014601fa257c4af168117d659b80410c15179614e85e4896717d45a04009801212ca36dc00916391b6617b8b3c8daf10245b984028b03) (q (ReplayFast.packedGroup 6 0x2cfc2e485cf0ab2118c4cc857501be05b43d48b391176093c14a803f066204dc1bf8b4a8bf717540688b3f1202038c59d8b3d131a11f44c4856b0ae212440cb88890bf613a426f813b0f522aac23588bb107e06841ea84f70a92040c14a8031009e0ccc59a82cd1052221c4d9854307ce204c3b8826689ef26342ec413b81c617540688b3f0ab215ac2b8813b115613da45dcb390ab215c40a845c5967e2b3c4808b3b142e286445d85c50a861b0c2888b370126222437d887f06a2207c41584288b8b2cfc45d854308c6037c2e248bb92ca1d5445cc0031107107c14a44f790aa05f40bf86f31202261c4c486cb08c626644418b3b09ee13a444482d7167a1764224815107a9220e441899908c62cf417b88b8910714242488b3b167a0bdc06f88830b8922e625884b702a60f5419b48b7808606b2441c167089104ee2ac888313ce22ac07185d501a22cfc48085590ad615c44c389890d96118c4cc850902761424044819f0982041c05a8295007e04c459e413b967a0bdc06f85f3116e2cf417b84ad092213a4444857505ae030409d48b78982054c2e2488382b21eba2e2c883026104ee1ea85d882630bdc2e240e39676158c2b780e302621ba434e869b085a0a7c14386970d3e22e443a8aed15062822098cb390f51038e2ac80d1167e240459d869d053e1a6c143842d0ade15c42b1856b0d3e1a5c45d8b3d166a17242e780e310aa1ea459c8151015222dc4a888750275038e0ac85750922137c260812d01820a541f2804f018204b414a816d007e0f5441d807b0262038a3d7c2cd033d05460a882510ae9038e07187ae91772cec3cf48b9966a02a40b38b3d116f2cd4449847b02060a541f288b5809e046a09dc13b12de1b2a454c03f1075229e0ac8224914b000c14b489390f2112209dcb3f10aa2b3c2a140df820e043432340d181a213a40488b3b0ab215ac2b8889301a2037c04884e70b92173c230803f027603f40a182c90671228e16485f2914321d436548938f3e224c21b413b827609d407740d181be02442ea85c90b9e15642b585630ae2034417b8b3c912b2cec3d4824b9672092c5b882468903013c240489382a21244059822691230554447c2790449223623087a28eb3056425d46b1912e1d6231dc4610d61186e4c386f10c35034659d80d10c7622340c98095166e1c544448225102a221c4458350911b18ec0ac84909117140459a488996761e7a43eca83076518ee43e8089044a18ec13c8b3690fb2cec3cf463b81122cec55a8a830c761d4441ac8ad0c3722ac23543b391361ff2068c29f16761a7434d828701a202244f588ab0f3e089c112827904ea02cc59b80fd086e2a0c3fe861a81a32cec34e829f0d360a1c34b869f0d32222404a8b35081e2ad43cf87a901a2089c59c80fd04a210dc1f2861b112e0ecc59a829507ca018c026883487670ecc44b875905ae21f21d9c4bb059a0ecc36580f705ae00c4158488982b2124243fc2810449186e1bf8461007e0cc2280c40d1046186a06fc091167617242e785590ac615c406f80d10a0203f230dc87f167103463cf87a91672186c12780d10451212659d828f1091037e04480df16761e7a06fc227044a037c28080fc910f2cec442c6fb0895220e01f829491030a1c2168875112e1b2a43fc0a9048521f659e82b106be17645b386850d2e2cd23e9c6970fa51a6634e84468197032c34c8b3490f72cd4090809f023103c6078807501e51ed628087b483df35fc6c081e703de0a5243cc47b01520ffa358c2c90a120cba05bc1ad016e1ac243bc225017208a2439c2c3066d21c60928127169521be096829487030b641c0812919c9212e59f8091109616945d783c4906b02b441d842f88c611f4217899088971a5c225473385460a5a2f8c5f10e650ef641a85f10779145e2f885168e0720cc381462f8f9218ba1d7c7c9075d14fe41982ed0a7e37ba1dac7c907691c763e4871c860b20cc18242e590660b921a4c2ed10660d22171c83305c5189e41982ed0c4d14f641982ed0a790b6e17687c910660b6a1dcc2ed10660ee237cc2ed106614fc6f4411190660bb408843ab90660bb41d5438190660bb41c042d990660bb416c435990660bb41ac8dc4876f002c1db46638cc61be2244c6630911188e33186228c57198c3154737906a1cda39ac8350e690efe2f883be8c2f17c4789861690d720d47a54869906a3d3207cc123007a03e202fc1ad00be06ca430cb3f050e218442785c290cb15146ee42138f4a1e9c41186e704260a1c38681a10621218e3618bef0d7d21864838909050d217e59a80c902311d0659b804304f21d0242ec0390ec121666e7826f1ba1215e20c84211695214e1b4803f066921465418a4890972cfc04885a5078521263d48b3887832cfc76184150781211e59d87a8908b0bb441983ab0d06151a421c36506ce2d2a420c0910126170a41fc89d107b26644c4483b81e62dac07b48398116094c11647e78b4a1f9a2bbc4850cf2138c416426784ce15da413c47d06a90e8616b85d8801720cc1d088391ada20dc413800a90730c14005483783be356241acf4113ca3d0a419cd1f02c63482416cfe5068d209e17282e290431a543168764903b1a0c6ad481b966e00dc285881982c206b2408c287023a201a404c47d135a1022403c6950c5a0642402c84b10ce) (ReplayFast.packedGroup 6 0x2cec45588f290d7031c0c688008c7b0eac088854703be35b208bcb3502322d9c08b406d80da01c41144517811618f213ecef5043321ac784851680f32cec010801906a210345f685bf013a2ce2037c07904f900964858077004a08642b085570ada2cec383806f11da23f459c490f87ea3b5a485c02500ee08642b085570ada2cec383827c8f2f1e5c59c40258aae15b4484856d0aae01d40458024921301e4040822880eb01d403e82288ff31dd43fc4025976a239c0128989115622b447e8b39167623ca483c05506b9009603b81590ada155c231808b004a241c3838b3a920f022c2b085570ada09f403788ed11fa2ce2012c22900fa03bc07a802507b923f601080190b7a028406148f38f4e1e94143427d96760204039827c80df2cec03e806f04fb08a413e88e491e3008400f80190b7a1f2a304c021003e04fa03bcb3b0ada155c478860900ee2cdc59c88d90e0e23b2478c5570ada008400c85bd0ae923be56e86a691db2cec13e869f86a22fb2304c5570ada15d42ab856d0c1201f459d86970d3e01dc1298b39166a2cdc38388ed16761a5c59a847b167923b608c811b081a01745b287be8bff17fc42a86ca8dcb1b941de43eb87d63b5a475cb3508f6016c08d40778aae15b42ba807704f20892473c90511cd23a606a88e787122cfa472cb3b06a210345f682488aab22742aa48e3968215ec5d986d091c31a7434d854a8e371c6c4f18a4091bf233c14388ab130d2376541811d1481236e77587e3021a0a5246cc22500ee08aa46bcb391b72196c46acdc31bb10e0666a838091a700f40ed81b68f970f943e545bd84a216f2468c04304f203ba467c90b121e0a1a466c8ab12162622465c039065d231659d846a91171a5c44547fb8a0e1fea327cddf0c9e36e46e148bd9332240441f854f050d22961c485b50b81222e48689ad0d0920f659e82b1174a152237acaed09651b6e480883c8d3305540db46498502112e2258b3a8bf30ccc5cf83308bcf266437a456b8a1204c2268c5090bf1018e031806901dd05b60f481ed1695054605286ba825f0314063828281a315bc2b885630ad615642e785c916761754068812f02a219242f3816c8997134c14a8a29114905b6284879f0f5205b459c8b3d02b20bdc1ea84c10aea17e426584d1049e19ae22f8b4a8c932adc2848b3b0f3e1ea40b688cb167205640cf84c10aea0b1426584d1049e0a545a5803f08be0dec09e82a5066211f43244151825e19ac0a846438caa190a335cc0b0cd62cec5418751115a22ac235466b82aa2cda321c66b0529157e231898c890321a47ae41518ade1564068829f1676158c2b8856b02a21a6434e869b0abe1bcc1438b3d0f3e1ea42ba8b3909f6124411c840310ea22ac3654151825e03442ea856f0ab215ac2b18571155e2adc24084fb02a1120659b82791029054659d86fb0f522ce43cf857502da05442488239142e286436d8351103e20ac321888b14ce1a9c240899b1189190e4c6864311791b6e3cf87ef10fe202c4098091167e222c3218a8d0db5222e23e888a902b2cdc0c988c28bcf2cec34d829f0d3a0a1c44b8697166a15bc2b1855901a2157c34c85e7102a2cea2f3c5e70d95232e55a8ab71196232434b869d0abe2cd423588970bce1b2a465c9990dea1eba464c54f1312227423548c781221742462cb3f079a0b0c14a4151959e054245ec463167e02441e448bb973e0f22445c42b0809221e34e869b050d205634e869b0859045604880930ddd044e0898b7902291ebe231899907911b5e1ec835c825f277c09746458ef20f9a097c56f0ac6156459d80d1053e04bc34c8697166a1a7434d855f053e0a1c2f388ab0d95179e43a82d70dad157e34e829f0d360a1c16683cd10aa05643d7453b8a120bdc1ea86450be5100e2028ba5080514be0d9805f0abd0f3659f83cd16da0f1a0b6c79f0f5214ba0a8cb3f08c202441e4412f96761e7c2ea85590ad615c45578ab716761ea459c815102b22cec3d48b39167a0f54097861a8277016c27a413788c62622097cb3d05ee179c27485d905ae038e5098bd9141903462ea8b3b0b9e15642b585630ae20344071813b026e2ad43cf87a9155e2aac2358b3902a22cec59f8901107e2cf417b83d502b215d40b6824f0e22205426f84d70bda124409786e90a760d7a40acb3f167a0bdc0a883d502b2240459d80df052a00fc1998131059a118c420898d112221fc2f38b37110e0d4404c888a8bcf2cf424886e902ce284450683d515260b5c2ec4481967a2cec2488823111220a459c8575166a08e409184808b8b013c056452f82a22ce2133c0a9166904de55a88bd0db2034459f813704ce118c4cc8089167617242e785590ae21e7c3d48575167205b4059824f167a0f543b0803f052a041c08185e701be2d2c26b88ba84cf15c42ea8b3b01c604dc04486e90276034459f89010ab2158c2b78989131a11f459e87b30f3e1ea45578aab08d61c0459c883f0342059c0b583d50a5e17141a883e70ec620544098771151a089413380930d7d230e59b8511116d22f659b81930086144439e45f98ec200fc2fc48bb825e0d7a2e2caab16761fbc414881f166a013c14a81070206067c4498a17143217144f986a7085514be2a4835d0a5e0b5c50445fb809e0a5209bc1590bf62cec2b5857102b2124444484df01a2)))) (q (q (ReplayFast.packedGroup 6 0x219437c41119372219408843ab93720eaa16cc9b905b1151e432854686b321944dc8358876f21941db400b90ca002c6d18db6890b154424244e38aa2138a54dc38d1d712a664328da0952f21946cf4a95871a3aea06cc84306c603640f1860e952701740564a91866e0b1c09585bc898b05842ca84c4951f011c3594a8b868a02b2544c15709212a1e0b0859509752a160b384908f47115c3d145778aa212242bb4a818a8a36e253ec0bd045529e63148787139129d66ed8da50c4122de28f8a59116e2cda538cacf01222cfa319c633069d29be374876294db2cdc0ab8a6b8a3a06b2534c12d01820a52533c3d50ec1299623c83149473216c4ed414f829e12424dfc51d0659193e0b089be8aa315447e68af91f9d15462a88b3884df3724327413b82762cf2135c26f04d60a523a1c1570e8521966ca81fc8f572ce46dd8dc710c907f659d87ab03fa2ce24eec9dd0e1d1d2e59d835114721d2a519c4c3170e12fa50ac5bd0ccd27fe0338294905b28cc7c68da5076e151438582cb0e3a1c8429287250e060b8c6d08db11b8e37746f8838b11ba3a447538ebb1d9e3b8c77c83bf0c2e1ce43318485105a138c33c862b1f0a3dc424083bb1ea2086452c8ef503be3b7c6cf8ecb142a27fc75c4a638b6a27ca3a5c82916691d1e0208130843f1d1c3a5821e94c312047b84a479682124c51fcb410b6a12ba51ec045065d28e62808350919711844654a318e2619ea50cc461143128b6164819e8f0306543c04a258c7218ba510c295007e15aa50fc2c90b26130a50ec2f710862d2c291835e94370b2419b4a19807e0ce211ec40716ee102210dc21b047a038a50bc43707120f3a50acda50a8a36b446a4a138b2a08aa508c1611419283e24985950f9d08fe10e823f01c5283613c8838909711844254a0b93722cd46738129075505360ac814c87030e044dcccbf01963302110cdaf1b8626e210bc2170442038a4ffcded1d460d3c3f249fd9332042c2c049fb91ba3a423e7c50b0f9d27e64158a8d0d45227e44c889f050d27d60b0895c895316d41c48599087e2ef425449f3892617541cb87d493e31e6c3ce828693df124c38749dd8f562cea132c3d504ca210a4edcb3f1332150a37ec89d0df9276604980910d85257e4558750884f283c5fb8a1080d306540c9842680af015c034833280630134018833290972cfc164884a8e67107c4af873293af2cdc01e80490355275659d879e86f33a641bc8e9a93a70d3c6ec8dec93970ffc5d7840080fb01f414a434f90d20d3a317c8690c5d0e2e434838a8e2f21a438b42cb90d20b2a399c7330529272638988290ecd0e1e1c389c785a21b024e2c6810a1213fa2c7c58f0559156e1ee843e848322742ad4239848208e433349c3935a0352039c40900e60ffa03fc201073e029403f49c18cb23b5a3eccddd0c9e196c3ec49bf8b4a08924dec51f13de279425d49bb88c6115c230898912022cfa3c8cd7f0f2236024dcc5451bb126de2c882ac936b3e047c185a71ea21baa265cf791ef628ac26549b191921ec444346ad8d9a2f1c35649af8dce1daa4d4c46313321e8a3b9c7730eee10aa28bc005052d01d603a8516934b022c07d499f833e14244cf49a184a208aa4cfc0bb0985263e59d87a880df01bc478c08b11e10c463168310930701f412440ef8242022c07744ab967a0f54255498184aa093c5a5497f813a045a4becb3d06be2d9c158497b8242145a335c4690cd51b6e44d86da92ef0934128860e92e702a423a83fe90d337ec1408df885c721a4171896f1ae90b8e1718d8c92df35fc6c08b911ad90e367588eaf071a241459f44cb9ef2132c7bd49638b522b3c1e446b9967a0b4c204810d06b91ade35b86b9052d258637d864892bb024413c822512b72e4c11141b5966e011413c81b4929719dc3ff49459332118c3d781070789187644e861c9287226c4e68a8314ae29324a0c1950f5924fe23080430c991a3e3478693050d077659e805b08ee0d52061c1dd03b22d2a036c075121201b4061493d94962f84520403b966a11d401d41df9ab6165c59b8d891b16077c6b6839a9273213c08586ca926f086449acef51dee196476b86688c6f2a0c229405d8c6e017459a49338dce2a0c504493181220892497c38d12022cfa318c6310a910c464188310925b373c1358dd08e1f2d042ca88e28e131c3c3848dcf1ba2371c6dd8b9b1b711cde4cc890113251cd6008801705ce0b5423983fe8ceb2cd4672867505b1185e30b8736875f185c39a434f869e0eba182c3051b1921a61718d8e8e6f21a439b43bb90d23d7a1dac3b50f920eec7404915876a39f246ec3b51cf506a602281a88bff05fc2ff482182fa05e445688dc8f9700843e540f7824604bc07b47fd9506277c3fe480382fe245237ec6fd10411eb606388028a9b213c2a647a18f3e2d043d087930f591d363a68b3a8def0c0c37b486b80a621aa265c4d5099524ae24a8387057e1852431c863167d24a63d38b3885df024c17745978e06165a493c3870815249645688ab050d248e57686a09243050c5a5491f82c22cda1dfcf0d077d247601c80f69237275456786a09233277c5a0491582fa23dc43a85fe9227015408d46a795be1a9a488c4bd0986058c28f86aa8be3126424d828280ef17c439a402580ee00940b08b3692172cec45688f291fb) (ReplayFast.packedGroup 6 0xd8c17840a5814a0ffa122cb930489134e2698f7a9593089c5c08228958b151c6d749bd937a2912561c5470c412afe21b860c957b02d41234abb8426290255cceeb1dda1f8c39947438b6a1d0a399c9650e6529be537824695633a3476f8aa39d462a6c7654233846608d41ff4a8f959e2a3a53acb3d05a60d8c1ae49b59b5e36e446b8dc314e9258676f827c8c1b102420282d30c19257e6f6834e90df0a541ea82f08d77151c6d78dc28107020c35d4867881201cc437486585aa0ffa117c5bd045d068e0d1815b136a0cca42bc04106d20cca419c51f149115a610085690eae0a0a282c9e513be1412416c5a11695018602e80608eaf0b54360409b90ae026c20341498b560524204427b84f626da19ac33716c60cd23a1c5f10fa91bde2d580728beb17d43b5464b93ca27342f0c51d150d16265208a450b12273429dc51f150d134e26984d50529139642d8acf0f990d0e13a8756858f3b3476f893510ca3bd2029c053018e1bda101c2030e85001e59d800709ca13642758343058d13b6419828286871c4c4a1889b150e165459b87fd11c607f2163cb3b058e2ce427284eb068500ce01c803286871ea44ee41138152044a163c2c7000e2cec27284eb03f61c3c3cf42c7858e09e4277834309da0b1c3d189a916762a0c26c84e5000e2a1c3a888ad1476257c0fd84eb08d61c3a1a1c16111850b1e00381fb0b6a1364276864716760b1c206882310522cd4054824904a609441ea8b3c858f001c59d82c701961a5c59e84eb166a136431281fb09da191c0a1852906820da41b183450b7a02b41f288710b16057c2ba42c7967a2cec38984eb09de219c1a8828101522cdc1a184d9000e18940fd84ed0c8e13945418341067a0d14325853b0226178414582c71059219e59a8b3d0c9713ac27684d909ca001c59b8343167625843238341067a14ec1a28a8303f613bc38785e183f616d45518a33157e1654330886700721aca29dc5b50c8e0e5c01884570bca18540398039089a0a0c1ea8abb0bc10d0e00381fb0b6a1364276864716760d0c206882310522cd4054824904a609441ea8b3c868713ac26c80070c4a16d42768647167613941a180cb0d2e2b0c59e4343800e2cec55c84eb09b218940fd84ed0c8e050c38984e515062cf42948341068a0d9455884d909da191c0038b3b15722cf4294814309ca13ac4d68961130e263445688ab08c6192c01c836906c616f40fd85b50c3623cc1a183df07ea14ec123808b15792ac659a80a902260d44145880b16960aac16389df15612b0e59a81fb028614a41a0836906c60d142de80ad07ca21c42c582c70aea02bc44a4abf8eb20f743ea4abd82ce0f5255cc1fb14c528ee51d88e11311189613f8469136d1876312861c8917187c24587648eb316543ac46539332226c4c945f390522fa41a8453b86ca26dc4c08666885f116415642c78b5a162c368412b8ca2194a02bc84f114100c622b832e800f001c59b827909de0584461400796762a440fe8b4113be1a1c59c870709ca13642768a830f661ec455c8647157a24943a88a33000e09d413f8b3d025614a4421859d099e14ea003c2c709b213b45418b4113be1c1c3d987b11572191c2728abd124a1d44519812b0d0e2ce400386a10b5201d433085f3052a118c2178057006216040564ab382262cd2548cb410f3d219e06586db0c8e2aec333825307aa2cf2003c4d909da191c2728a830ea228cc38389df149a294c59c8aeb15ca16e459e812b16720da42de866701160a5433080b5099e1684125882d166a001c2148580858f1c1c5418b4113be1ecc3d884eb15722af449284d909ca1d443438b3909da13bc163828104ea09fc59e84d909da2a0c4ef8ab90c8e14a443383f78b3a210a163c457065e00e45198b3915220b1c2f286470256199c559808b0b520a5435080b50b722a9c12382e7050611341fb86c0957b2a0c5a089df0e0e1ecc3d88ab90d0e2ce427284d909da032c55d89250ea226ec519832f152203743334abb81b6035c197453b8a760d041a280750c922cd41f280ac90cf139426c84ed10ce191c559845706820d1419780e9089602b255cca5f113e2932559c45700ea17ca558c7b10f661c1c30d89251356268c3e08a4c8d4720ac35142ed96761ea216dc2ed05b63b5c32c86e4955b1e243074aa995ca1a82553c1590921087e10f87f890cf227c3fe47f190ce1fc2551c9df0ea2257c456846a87c30e5c1f04a298dba28ac2134751939a1d422f1ca290bc52a766b683b9153915de311857695431f8c14a8a9f9dd6107c7764a9d8a8e207418948b99dd63bb43f188b90b35053e0b3814e951f216c2e144b38b7216d42594a2793020932511c77f0f0e0a5a0e6cdcf04d637420e1c1c3039a1d9a4dcc161077926d61ea833d00e5248601a8a8e90d3288c5138b4c90cb1054760483387ba185233ccf651eda26d2271c67909c504ce197833302662482416c52910851f265a085870b5a1b4231ec5870b1a2d2a2a8c5a915c212ea1dec5a9159e12ea1c6c38d10ca1544416431390ca26e431e42ed871a26e44328869077a1f24176883306263c12422c86513722112329c38d0ca514fe4dc88650a7d1c8e1c687228a4b0e34292434993720d22313c9b910ca189a29ec9b910ca14f216dc38d10ca26e443482da877326e41dc46f99372)) (q (ReplayFast.packedGroup 6 0x200e24f84ec800f001c06c45918b22200a10ec21d052d21be2cc8389090d21ae34e869b110e1d6c3d1c85511411df617f87a28ef7235c4af46b799fa1adc67d44bf8ef61df45a641c3966a070c25f486985b20e6a428cea70e6520462cc80910451200e2c5887086830d0454547d780fe13b23e5c6e1126d1efe59c87bf0b7a2af414a47bf825a1d4e16984008e932104112471d809e01ea1ebcda51b5a17741eb47179dca3be2227c44f0549109e6d2853d144a2a04213437b9332276c5e786c484cb26b434b898c83c7078c153414393020dec0a1426384ca098c42141af835e35fa0c0c897030224e21dac71707690b2e16583b4890b0b2c38e437d890a0df2391ca950e451d0e54a8ed08e672a547674305860a2a62171c2e315310e2e6f9838a8e37362c54b45b995f216e459c46f9943a2cf237bc1fb0e85116622c89108d83249440845698ad22d02357ca8f167d17ce2f98b3a89cb139459f44a989522d02317c1fb14c517fe455890a8b9705f42ff459b803e1f2a0c5c49b03150ab62e582ac8067031c019407f818a01fa1c3c2b7070d12e63c98b3a8353058c0d443c1897226d2163c2c7078108860408a68829308844da40d980e62a0c59d81490b3603622b6c56d0c5d133e26684cf07c9166e44d88e10d3a1a6c38d859a8c73208c3df40d9966e18e44f289df168216540b089e3167605241c68a8301b2227c33a81fb0b6a15f2351cb3510e2217a33acb390f4d171659a81230b89196e10080850449192e04286de8c732cec51881488c4f09e42eb45eb90d23dea29fc5950af5134e16786c085bf0f9416f41498e82052204bcae7128d020e04b8082884f1be4317434589a63de2109caf30d4505764c08ac882932cec541871302922d044ef88351481052659d8073029223840658b370e2614740218a83148221444578333167a1a5c455836306820d1459a88870dc6109c10980ad07ca27dc0ae4149967a2cdc3258b3716761474021814908ae01cc4ce8989115e0ccc1b18857150614fc2f58457133a262446688ad13e117ae13c81fb0b7a0cba109cb3915ee084a29fcb3915ee17aa25cc4b90441050e0a185bc869f14fc1a745eb8e262ce455d45df8b6a2ab22edc9ad0ca5175e2ca87d68b37227c02b82868b13151c2ee456d8c4e151431c456995961a822a0c8ab100514ce57b887513c224ca295c1b316be1aba0efc1df152d146e7528a9a89ab1a6c49244b989723762262c457067112fe314868a814b11ec052445989862e0c25e42ad8a36163422c8285055912e632d8dba8407295c4e68a488227044c59a418b8316080a032c0650a810eee1dd8f7082bb057426a8425897e2eec25c412b9cde2cf4742865f0255108e2d5843e88373a340b843d7936a15146ec438d9332226c4c4434d8836108c5a5434b966e010c535433d8a3e28ca19dcdf107150cd62128732865f058450943019156242a0eccd89152d05260a4832e839329146068a40838b0f5c12340a5873e02920e0c09f084a10020d7c5391b01068e28e84c4831b00941ea41719d462a6a039c07316762a0c59b80431682277c28e81710e32290445588ad08d505ce04583d482e32cdc13c81610359052619d832c828b07ec2da8504826f00c409b832e82870dd44c041358736151a099c1ff04020a0a06cc713137a28c2039c07316762cdc541889b0e261622061c0710102100a04dc47d087a2642039cb371506192c0a1871902662cdc0a187190136192c0218b3d167609e454185891492147c3128333068201cc29881c51716062c0c681ab07ba056c0d183d50b56099409a884280e72cdc021851f04f2030c45688ab0e32066c4798b3903f601ca061c161035501ce59e80430a3e0ccc1b18857115622b44798b390b7a0cbc2308ec100623c043128073176605142c580d902e60522039cde5167a147c1998341067a22b4455865f1cde3a147b28ed7150605c42da887900e62cd433a83d50d2e29e415180bf11fa17cc235859b1ef2030a0b8cb3911e505264bb80b10c1d05162ba89f08287026c59d8f650e822cdc3258a830e2604cc3898b370c96010c59e82791dae2a0c52485890a3e02dc0d788570c4a0ccc46d83d5067a0a840a180430a3e00c478088ab0e262cf432f8e6f1d0a2a0c14d87ad166a19d434b88cb14f23b046f285f311fa14ac23580c31671050e39e834107ba01cc2da85ab167205c441189ae826722bc52040c39b763eec1c6409b966e192c0218a8302de026c38c8a41149222bc28f8031065e0ccc23481430bae177c29981c90a69026e0b78b370c96010c59e8b3b04f22a0c0a2852702660704457834b06760d34525851f0bd61cf40d78753065a0f7421d81d908d2117c5a5809b0186052420e886e83832cf40b78b3b028a04cc0e0851f16762a0c59b864b0e2629220f5c1ff0ada15a20e0cb3700861cf40d7832f06660f74234845f067a0d8c1a080c383ae1bdc061413383fa2cf417c8b3b028a2da459b87491002032c19a8a7510d62cd414d816f008607ac28f81af065e07040de81d903ae118c234813304da160412688ab11e507ae59d8b370c962a0c3898a48828b05bc59b864b00862a0c38988511482147c45781af00620cbc0a284690a6a0c042ed85d682e30ccc19e834103ce07ac1ea813302e201ca19ac47d06822634231833485e3) (q (ReplayFast.packedGroup 6 0x210c4388275051a04fc5358ab28a07140c1b386468a1b172428644ad88fa11dc06a41e186c60da40f044a38b7a0dc44c041d5831e075c0ea449192820a0a20dc4ab0c3e0dac46041e183c2098a1fbc2d306bd0e862d9848306290c8e4e887a285bf0a0416f40d3908617b419b407585ee14b403a80d306460b1425184a115222ce40fe857514ae16f21b0c9250ea10d0e2db8a64864701d434340d38646034c0a4432b96821e7a069c32b0d2e01d45a08901064614b40fe879f0f52295c0698059029a0b1415e8707050616f405380850f2e199c2dc85b70b5e0a0413a827f06a21d34421840d105e093437489df0c3615a435089a707422b1c5a68a731411034e29680751682295c3d4879f03fa0c8c069883d06ce0d943838289052316f43c482950c1e022c2db85af0686199a144c697081a0a4414486d505020d842d083f686c314b45458a5700db16f4036829486570c8c0a682bd064d05360fb814c86530a0c2fb814c864f17943a78282864701d459c8686827b16f409e8980864309441298a20863b1a5c4d685550e6d0b7e4ad887e85632d0447c86f4854b246c5a042699696260413a822884b30344344423781860a52100c259108506ee4d686970d0905964d6869701aa1e6c49240758926271403a820109f21c3a03ac075166a06ec06380cb02922ce403f847b0b2a124c02d852d06c20af438382a5025e04cc4768aa702b2059411b8323107908de5f680cb06a21e4c43f88d901b628820ddc493138a06ec10084f90e1d06ee03a8b3500fe11ec249805b0a5a0d8415e8053054a04cc1418aa702ca0b7c1f281bb11d608dc134809f14420a54193807a854b0664509426d901a21fa134c31d064220ea11bc329065620ea0f0c26d04d20a520a4cb3500b60a3c534413f84c60784421413b824e0a92069c0ed020a0ac2036c08b00d901d624980750baa2714248407589262714248813b01a623fc481870111ea3b5c4828f01138a13e403a413b81a604ec481869701aa1e94492413b9672271448284930b2a0f42069c49301a5043e2d88b4a81df118c30c8a8b1441034e4e28491138a1a5c08782c50aee1c1c206862506a223b40fe880d0f4a1e9c20d85c90b9e0b142ca82f71e0214b423e89ad1dae295c492898908c6034c11b84ac81a736e407784b7029215d446c885d01a60a54134884281df14b417b8a5719aa379432f80ef027e04ec672457785ee14b43838595081a2ce40fd8b890b6a1d7c1a8880d14ae16f45058294821f124c08744ab8eca0b1e02e883c821f2714087820109f21c3a087c2c7138a3c0448288ff11ea3b5c481870100ea16541e88b390d2e03543d2892480eb16541e88b391b721a5c296847d12ea0a9c24885cf0b9237940fe88ed087e1e4c47985ab0536197c5d08a5719aa052454782950fba236403a884302b2043c3188ce50eca04fa248c1fd0e1d0f460fd85b5087d0c7e1e883d306a90b1e24982f70e0e0b1a100c1ff04021a22163c31f058e1a5c06a87a50f4e249220dc69701aa1e943d38924858f0b1c20d8023004203b4255441b883614b452b441b967207ec20d431f89222094163847d135a14b441382d71dae15241b08f010d2e27141a88de511da07f440687a50f4e18941b4831f101a23b42de859509590c7e6dc89250b2a03bc0a485cb053623ca077c321063a0c7c1b4865f19aa04fc5478ce501de0f52256c5750c32057c14a44918a5a0b1c23e8361167207ec52b841a858f1c1c163441b8bbe2ce2163c1fd15322ce4163805d0d2e016c41285ef0ce203543d28924858f26b476b8a99167220946dc805b19ca01640288f010d2e27141a888ed1bca20343128cd50cbe052409f42a781da04142ec41cd9b5a23544af41498b2a12dc15e82c50aea236432d8295050602cc0cb8490827f3a1416c870305c6002c6d28db10e1239bc24287211b8e3eec7a8859517420b241628a8f1d8207342928aa1052a04fc6ee872511b20cec03b8161095a23747b28d591ef23a4439c82a7108a3a9c0a486210e66257c5128ee31cee04ac77c841b0cd20b1c1df86e5043212047ac8f710fee19e42bb46258f4a1a5c41f824113f914362868624953301644e28a96854f165c34181d883c307841534a9783f616540a6855b8b6a156a4e2c49313892a564cc855501350b7e59a836105bd2a3e0af8575018213021b0c0ed020a0d824bfcb35024225fa545c251141529e6076810512f929ae04f83d494d32cd423d8112938b27142b185590ae2211c53449c585ee14b44e24a69858a298e59c82f70a5a295c2de879701420a540af879f0ae9295e0288a1d86d220f24e2c595174213fc0cc8197138a211c10085851671271615e89c51427065c1414a0b82be15d23a7c0590e9d0e2e6ec838a93ef1fa428b826a937b279452044238b16108a4dac8d9052910be76f8e79085d26be66a8a0a92ef3a9c391493990b62a1a29dc1c9148229144f2853a926f26f452048c190b62302461cb3704f2230a183c3070ead1e163e88859035d106e59e8e850cbe106a1f6c3ed0f0a18fa40cc279103124ce73b8ab0885f3a34551437d8b4210ba1a3c37d068d244644d8a449217213c37748fd813e046a2c2c5b507ba161246dc1fd0f3e15e2262c5110086131246bc9151d211b7e22f8980840b081436f458f850a163a0a8c3dd02a1) (ReplayFast.packedGroup 6 0x2b40f5837709d203a42bb4229966a19241fb82f70452167c131846109a10846063809108c20d4c01c8033123a084426f8121049602bc09843cd96760a2459e87b1156e17542358887107e0bdc14d8b3b00fa2cdc37d87a916721e7c2ac85710b92173c048846106fe2cd432482290b3e098c268437f96761ea459c856f0ac615c4325828301a20224129824a86ef21dc59e85c509222afa1a9c46100721932144c2bf002e004400a8bbd09da2cf20aec09108c20f1203ec5710ab218940b0807d0ce22cfa03ec6250ab215c40b2862500fa283c5de850b150e04242ef85590ae22a3c0458295010a1e042ef801901a20a245de807d0a162a1c1668303006a05842858279036e01ac0ae4289810a0a0a0aec901042a2104555414384a2094c0a1837706fe0a5203ec07d0bbe057431285590ae20344045889082bb057403f878082bb01f42ef815d00fa00cc59e415d80fe0a0a03ec6b10a2218942ac8571167617242e78b35079a139c144801d008201f4020801b003214442318131167901f603e851112022b3c59e86f50a46215c22f82cd0f5221040ae8b3880fb2cfc2fc8461012201f2144cb35079a139c27485d50d621444312856f0ab2158c2b883d716761a5c02182890caa037c2308b3f1202263459e847d135a0d4a144c04304f20a240368b39108d0d4e40483530d710f5e59a83cd09ce13a435885110c4a15642b8846300861954198807d04f2022c1448294879b2cec2ea86970d62144431285590ae20f3459d87b30f6224921e6cab70f52160459c8463167a0bdc1e686f50b7a0f5c045829502b615d237ac5110032006c3a343cd86c60b4c2ec80d513162cfc2318872820729e41e6810d020625f21b6c36d13011ace03584228d6318942ac85710d6215c431282790fcd1ac62e8809302c919e620782d3101119c613c893089232434440425987aa0852053c0a7014209620eac689092105a60b481d48cb72cd409088fc8c67055c0cf463189722ce2312cb3b0f3d18162cd825b04c22d2a2f6c6e30aa9177e15e85de80fb09e443b8ac911a2018c03e45eb903e20ac31f427384e608aa2efc56f093a2cf22e5c2790b7a01b40ad857485870b0c50b413f920204fc5a045b19822290a24ec49d0c2915ee5418a48878f2cfc45d83c68ad336b43d58dc90fb10f3e37486e704850f0659b850b02c2075c0c784aa86b30b241e7414d87021c0c6ba81d91b5e0d641e0814c8a8f02ac05486048a7b024c04388628a572cdc0ed803d0f1d141e2f58f78895714ac59b4497810a0592213cb3519ce04a41dc43298d020ca2211cb3d06ae2eac1ae41ef83de1a0c59b441b96821ea21ebc1fd0f3e2b221bec819166d0d3e59b827910350c9e0488279127d0a4666a8b3519ce04a4213428982b629f40db425d933623ba0a6c3810e0635d40ec839b0a8e0f5c6d2853d069e2a04319409b8f02144427f407585ee026c195814d01362d0403a8b351092016c534414d81362ce434340758e0e026c03a814d0a12140c323868703fa0da41b2836316720a24148414d829a1a5c04d8b4112020e320a6c09b029a125424b8687064e2ce20a6c09b00ea1a1c59c814d060e0c9a0cbca8b00d9063628385cd04fe0df20b2c161111d04fe482890107a1030e3d888bc8137030c04d879302922ce204dc0c30136052459c409b81862cd42ca819703fa124c03a852d031a1e943d481650b2a030c59a805b03fa124c03a852d1332090409f890513120974284805307ba1d6451d809a84bb124c471413f8f52165406181fd092615ec09f418d8a12014c286864709fe173c0f0857502b21f5a0b9c1590ae905960cb84930a5a175428484fe8187065c0fe849300ea14b406189050d2e0e5c0b2880d0f261e6c3ce8b3907ee140c28487070c8e13fc492836506d20d8c2e785c90ac204dc1a88039081a09741ee41658d2e030c0cb81fd092601d4296859502ca165429680c3072e1a5c482819703fa124c03a86250a12143438384ff0b9e23b40b9416596722a2c0b285090c8e063427f425d82d609721fbc9990aaa16020b2c3970d2e24141c640c383fa124c03a83f7101a1e4c3cd879d0ad22ce434b87a10baa1724061855513fa0a6c38285ec8187140c28487070c8e05941a8836506d20d8c20685b504ba05a41ea80a1018609221fbc19703fa124c03a852d0b2a1a5c1fb86970b2a124c4cc85cb0bbe1a5c2e5852d0926297c4cc859503fa1ea431282410f4a1e9c21f857b084623fc08585b10b921c0425588ed0a12106c4218a8f0fba0f522efcb390bbe0f421fbc3f70a12143413a87070c8e13fc47683630b9e2ce442185ad14c610fa30fc12b0cd115a63c98b390b9e16cc46d43f78a1a165428481fd092605cc1fb85cf16721ea42bd4197832e06641ee85688bdb1a5c34f8b390d2e266424985cb152e177e55b88c88ad313ec2ca81fd092615a42bd45cb8b2a07f424985d50af61ea43178b38884b02d4057842481070a0c099812f010515a6249852d0ad1026e34d888713321554358809b03d70b5c1aa413f966a014c2e485cf00b6124c03a852d03d6108c09f883c82e7191c0f085750cce057c0b94577818e1aca2b4c56903fa16542498199032e211c2c28b388ad3142427f43f795161424323836906c601b2183c395060d0a361b183f6827f0d9c59a847b00b6))))) (q (q (q (ReplayFast.packedGroup 6 0x15542fc46298c521dd41f3405793c2015a349c89b0d251ac602a8b3c817f02fc4ff466f8cde253c4a3469f83f615d2349c7070421104634f84110d2622b4108469f93c222ac52546938822152c524467d81e219f43b044cf899e21c233cc2ff013519c614186811511193e28880430ca9192e54182e08c4b147c2848210848b032441d408f967e0e140474243848a090a306c4151de9180e0fe879f0b5517e6382876480df1c4c03745e78dfe01ba2efc2cd1271176e239860c8bb3111c5a045ab84f21f9a087c5ab021d170616b89e70301030e1c080c2862721141898b368a7f04bc4bd41898a7e2d020c3c189030e04a435b8b348b6315143e88b388b3f0a1c31687948b1f0bdc51e457b806a1702182c3051afe0b8c1728d5b1ab22e3c6c040d385ee034a088c8f510d503de08880f68ab7156c5a0457991ea176a047c08f167d03f607e8b34851b0a3459e450385ee140a2bbc7a716750f461e88b408ae3295c59e446588ca163a262c2ff0989084e54682128adf1e4c59d405791ee015a2b1ca39167d14d6541853489fb2d0427e8578845308a459d455f95822d02043c393010d12761ce849c83d711f40f545598d3e2cea186c30d0f8515363f689f683f307e4325430f861e25020c0c17d030113b64918b4089cf007400c81ee89c3010c39e4009936629fc004437b86f62cfa26fc2f516790f361af804d06a900ee59a80a90075010602083cc85670acc59f44db939e248a26bc2cd108112463d48b4088272cec4f843d793e22cea1e6c3690ec10f2656c8add16990dfe5418a4881872a74061437788d62d021a9cb3d06ba2da41af42cf8926136a15dc1610b4a256c32742b5966a18b4349860285670aec1e241dd967a0c2c29681dc851314442fc426383f62604115422986a22fa2113cb3704f205841be8b8b035508462d88a44811f023c20983c882bb07f43d4879f0bd22ce20a6ca5900862cda043c087040904d62848a1a821b005c00883dd0b6a0ffa081cb3d08fa17645b4835c81df076434181de81a31c5459d40c39ada2cdc6ac8683026901f64a98959169901be4e6857a80c72cd4093846f023100d659d85d500c62cd434b8ab70f661ec40618b3b108e1e7c59c85590ae22a2c03e85d5006a2cfc231806316762cd434b8b3d0f621ecc45e82f700de138459e83d5052a0b1419b40c3924a262203ec5d500fa2cdc0318b3b166a1a5c4238b3d006a2cfc37d879f0f621ecc45e8649167215642b8801d01dd00d655a803480df2224010801f003201f459b8b3b00c62cd44238b390ab215c437d844b050201b2031c5590ae22cec3cf87a91672018c007801701a20dfc081406396761ecc2b785590baa018c065812f00de030c59f82bf02b901be59e85710ac6156459d879f0f5201f459b86fb1672018c065806f177a15bc097864b0d120534057804f156a00d41b4803f167e20f459e84d70c8e098c19841038c0e23c2031cb3d0ae22cec3cf856f0f522ce43258689156a01f459b86fb0ab2158c5de810309d2135c0318b3d09d215c459d856f0f522ce432587b1110e0004019828280c701bc08685710ac6156459d807d166e1bec3cf87a9167201bc3d98ab5167a2adc2b785d5018611ec4648b3f0bce251403185c5015d043601a8033167e0a0c0a680af009e0da401f864704c60cc2081cb3d0ae22cec2b787a91672192c3d88103110e000414184fb0065040e59e857116761e7c2b787a91672192c34487b10f6601f459b86fb0ab2158c2ea8bbd00de040c59d87a916721ecc55a8b3d0baa013c08680c308f62cfc03185c4821b2ef42b7857116761e7c3d48b390c9608a459e868900fa2cdc37d85590ac60434324822706d220f2086cb3b0f521e7c03e8b370ae215bc37d85590ac62ef4108828100f20432108cb3d0ae22cec3cf856f0f522ce43258689156e15642b185d5177a0a2459c8b3d006600e426f8211044e006400d85c5026211f42af42898506053411380190219040e0578103117a08a2131c0e508c61b5c4494229967a1a2453c821109a6137c0198282844f2ce4057801f00d9084659e8a7906c6191a0ddca8313be0eca0a6c2b509a5043603f8b3d08f62ce405485c5015e0b4c086840a815f2ce42de82950aea02bc125410d967a1a2423d82d3020e043448384ec81ef05344af40e99dee086201ac0e9006a2cd403e8b370ab215c459d86fb08960244136403581d22cf42b8855916761e7c2ba803504a61ea459c4035967606ec068809108c2156455b856f0ae22cec2e485cf0baa2ef410280f7078a0aec01a8251044e1e7a0ddcb390f5103de17b879f0aea09440a180f70f620bdc23084e909ae00cc14182bb00020acc2358887107d03de23d897d0a92013c02a8295059e0a0a01ac20507920f141418107052a00d407b40fd851e25fa053c2c9133d018e2ea85630ade2cf459d8697156e1a140dd867908fa01f459b8847167215642b885c90b9e1bec44486fd089611ac14080911192204444b84630f5e093c2de854d01fa018c365852305ae272c05385d881d303a42b780910ab2118416483c481d30a2455b807d166e15642b88b3b0baa17242e7879f0f661ec43d48b39167a1bec1e6809104522cec3cf809102fa2cf43d48b390f621ecc55b856f0ab2158c2b885d506fe031c187805504220fdc54a884f0302) (ReplayFast.packedGroup 6 0x182a2c0c99d08ae16020b1c1630da6164c51644d18286134238dcb4103f60b2a2d9c59d10590e061c081d90e3625bc1cd45ad8b5a16cc42148cb807e1d82364c777097e1b22463ca2503de2b0a460c58913a61c2c2a288909177076441b82d8916f269c4cb8992914b2b0c41b8620913f16944ae44bf940628143b544a380b61d8a110c22104950fb64a684bf07d90dce1b683730b790db61b684a28bbb17743d5425b8516096c04e82488d8f1b1c4ab8955052d22661cd8ac28d7f11fc35f48938baa035235ec2570d7922466dc8ac28a6f2d2c4c0853685e30b1417844bd89822e8425e488f96761ea2441c9011682165409f42d985b2076438d896f10d121ce3568d750e3621146ad88688aff165c56286831ab50ede1db857e83e307c459e4855839213ec45b8a4c86931ab41a447339d521cca3a1cea90e851c8e75487228f872454749471f91ba1c7a3acc8dd1d251c2e6ed895e860b0c146d84705860a36ca005c30500150b8e1718db08bbb0b8c6d9431386261772310c3130c41165e1898dae87030e042cb470387021c0a16cc2d90b2d1b5e21d86d68b3f1a3c2cf46b990e6291a26dc4db16810f861f08b40814b21d405243c5959e0f12336c2f30d7117e622b87c2859727bc5a0417b82f617e2115c22b1681077e007870480af226402b40ef99aa03bc1c082cb03be203437d844a85970e0438182e31bca0b2c3c940ef9bca0e0438182e30cda03bc16587928ce32cfc37e810b12160a1a165c671059515fe384857e85970b2c385833a8aff15fc165470b9b661eaa370cb391b76151438546ad85b21c0a242cde5090a1b8400586ad0e1236c46d284b88dc30b8c1c08702880b2ce46dd854508091ac616286468d5b36ec59c800b0a8a1c2a338c00b1b661c22336cb3519ce04a41a445c38f4a1e9c3fe45738b5216542af455d924a2932281c6ad166d13fe285878109fd130e34d8887124a228224dc1fb1515120e24d8758862b120c2948314885b00540068133092d0ffe0ad829507ca170a191ca530cd9069e0d38697166903060608574834f069c3d442698dc224d20d3c1a71679094e3c08670834f1a5c0d3842d0196069c01a879f04a609a40d3869d05ee24341ff846b11560c8a129cb3903f611ec2e285b5092616543ea8253015d10b659f8389167216d40fd857a87ff124c03f847b0a120b143ac86d70d6229d2134c1a705ee032c5578b390d3a1a6c216847b0b8a02a42da81fd0f3e2aac55b846b07fe11ec59c85c5015216d42b983890aba2cfc12980af00460b4c44488830986100442a841f082e10742868503051a276413443ff87fe180416b85bd048e1ba45418a08834f277c3c481a70d361ff43d8425388f62ce42da82530ebe196c2ba805501120f72261c47b167202a42da82950f7e222428484c2910702a44198b3f1332213c2e0854308020704441488985a6041c20048858ed61da402e82ea9103042425d4047966a0a541f2804701591f560fd87d490330c3c40c487f806a0caa134c52904d1216e166885b0ef921de06586d48d57011402186aa8c1b3b0c59f86e10c1921ce01a88a48b072d041cb85d50b051f66473892f1681194600b800f00262d0424f87d88a37146c742865085672cfc1598132903311ec40c47e982fe05e459d88f28bd309e42f441bf96761ec20d0c1bf03420f9a12bc7e904ae2ce2435ce85167a197c3904865858a0a52425c59507a11afe14983148d3f056c34f42b388c20aca1b7c36f06d91ade04285e88d5f048c2e1c03d01f5077659f86af159e07721c1cb3f07061afc16689b889eb04844d241dd8d6e170a080cb3d03ba0c2c23b805b020213d232ac0430a22115c17f8654881f103c0838073167d212659d846a8587007416148459ada1a0c404457f8ad20cea21fc5d5131908ae2bf8bbd087d02e659b815b017208aa061c0c30c4120ce2da883280e32ce40508071049120ce1c48abe8f071e0c3b5456593ca16e42b2855e90631c4c417ca831499209e086874490371c4c4a1407d80fa3baa38fc71f1d0a3a4240cc28307ba2192086c47b01520b54086439b87020e6a362c2cd0d8920461cb897288132a0c3898832814b0b5c0528b3c81db03b40838408901335d40ec480793ca2a0c52647fd924a152c3c443e18baa0f823fbc88516750c0e18188ca8fdb24141cb85808cfb03cc32a867c8f2f1e5c53747e78126231a3eec9df14611b0e36188630d6d1a8e14586a28fb32d042ea874507c110166e38ddc86b72cd4418835a80e301c404084048faf2cf41ae8a830f5d0f1e59f83890b320f1a3e8c99b132a12323e1c461167e118c480898c878b16a453883c488cf296423342c788f22d2a0f8c2a103e20f5416347af915e0bdc0e441b3913a201a05cc0b9017a06ca1b0ca8306c11e8e29485b306290ace59f80910b320aca3d0c98b180e262203ec07d1dd91e560af89a08f1f02c40db434b966e05841a547898e261d965418a408d27297c3494325864a15223abc51f0a12292239fc46100861cfa15fc2bf060d134e15c84d28ea3227c3fe474f8572271a3a6c595114d054e0a98a848e8f0bdc59e46918d2215544c547258192032c4c3470582b2005c099859511b11c064258b3e85d720a4206882305d62ce236bc5f105060f7435cc2bd0ead13862708b368d6f0b343be45f982f2)) (q (ReplayFast.packedGroup 6 0x212c5a04151914a030a009c01302a11a9e52e86a68aff07642bf467b84921e5a1adc62d06b507660ec88168ccb3b5c20a87c48bc314a435f45b1967e2b3c3324119881a046228ac4150e2d130603a8d5a8977006459c80210ebe2e2455643ab82c2165446c867b0bc10c4e28a84bb098204242648294856736946ac83811b5a2cdc18983ab13a621646d288c113a616c41594273849e09ca41acedf0a2e2a8a3dbc7070f6d19ee432815f0cc212f22f1cb3b10690cde28482f7058a0d8c19b423f80ba19fa10dc54b0cf5085e11f821710da086c2f1484b958e2aa2422c40d0945047608e83108f0b35b43c2432d80f60cb2412c5ff0f1120763898a5114ee244212bcda50fc62a7c4638257125a22e23c2cb371ab21a0c44c45898f0a20942c4881d062520de52c86ff1491209619987859b72370c59c89d30f0a230240bc70310891eae38287aa901f0da450c47ef966a339c09483128edf12dc3f746f18c5a1cb43b745e794b2179a315cf8d0c550ade15b82948d2b1a5437847ef8962191a353c99b102e1a9a2c9c59311451f4e59a80c911a915be17d856f02922cf22b7c56f16711f0e01f836906591e5676f88eb1545076616c883703b11e467b2873a89033d6424046eb8dd63e0a240c4811ee51e3e7728efa8e5f3b8c39747099dc63bea005c00b0e1112267dc848889c73ee427146639f76198a3c5cfbb0911195e7dd84e284bf261c12f89888c6b11f420686568c6320a431a4151801a05421f6c94907d90dce3188b3e868714a41a1436f86de0dca232c5c908c90bee17d8b3a81ff03fc5a0424384862ce235fc5b70d7d096e12d8b388ef71e4c59d43138b2e0c4a0bdc69d02f50c961928b3c8b2f0e042cb473f84f20584117c08b045d17f63bc85fc8693203c52d86a6845f07ec2ca822e83b30d240ec473395061c4c52446e18a4a1c9a073c0e702311b4e34b80cb12fd130e34e88cf0985044626a811086070b2418146c980161b82213ccd5084d11be237813a88cb143c23246b98e8a1ae2100c20107a90ace3c5879105650bee389843281ab11f423980d480630bec018405187aa014414a40318086147415e803084af374412b8dce8a2f006400d83788567145c0f741ff967e07fc1ed82b28cfb0e2421b840284bb203c52a825c8c13182459a465d80861184164873f174e26fa318c65d11f6218a2ddc10b0da516262c483328ad7146c76544a99aea22ea246c79f16810bb66dd82ed167111fe17a836911b905a60b48294859f0c2c2ea82ce8687173c1a1436d82e21d0a192c8d70919050e73b814285db2b141b642bf958a16220ccc499057d050e3e1873281ff07ec254406790962d02017c04900ce02b2016cb3705061e041a7402b82b61e3a013c56b16760c944148b35081a06643188b3903f600b40158027005e14342da80a901fe044c124812308fe050c17685bc864b066424985bb0c622ce444181fb0b2a15ac2848b3b032a2cdc016802b004e00bc06883250332124c3188b3903f6165459d81a70d910c96277822906a22a2c14081db0cfa118c22b898d08fa0c9459e46c989f6238a318c1fd09f606642498595111e238a2ddc56b004e00bc31d8b3e8ad706642b58b3f0b760664447849309f627722ddcb3903f61ae2274c4e9107915ae0cc856b0b7607f22b5c56b03f9090612087a513f915ae31889990332124c59d88830ad6069c46446319672223c27d82ca8b77165424985d50c5e238c59c898e8ad713ec16545538b2a065a2a7c7ab0ad212e46d2448d8cbe21420e6c545039909a63418ac50d06379413484b90ef636ec1b6cdc3066715144e942699b4a230210cc26904310bb62848332841f2cdc3418de51ab22094318829083330a6c068802f004e00ac0168199041e2cf42258b3508f620b459d8b4108d61e7c0fe8b4116760bb459c844b015a142448b8b3513ce0bac36a87d30b7a0f940928a8b0b4216742b985b9112a29a405a80b1052621c41b5c8430aa5083e0ca8b3703762d020cccb3b1682065459b8199005a00ac013802f05360344140880d03fa11ac3f787f30f52245c59c85bb167e083c4cc88970a9e213c39b818d08fa2cf42e0835506ba148c294836d0cce022c08a85a90f2a0f52107cb39167a142459f8b41122e20344058813050220b44f388ef0b522e1c2b9883915d62b942b5801b142a024c1078031059a21044b8899508521b2c2468a7b140e2212107cae515d62cfc48b820f08c610a43b08a7b06d6294c36448ef901a0a045a0879503b615ae2b588ab137517ce32c8ed71dbd10ce59d86970be5092620688230491011e59a80c7008d076e010801f00320a04406806c80f722bc2318433131101460ed805100f51d6673b87588947017425148d3831e234a412cb35025233546738de5166e1a0c6ac82910ada12e46dd440788022ecc2034635881a208c4c1811684c32ce41ea8261108515ee1c484930af612ba310ce790c6918362858a8684d309a43064609904a252a0d7c621158618240d7405f966e142c02f48eb8cbe2cf2473c29507aa2372422c381108a356a46ec4571195236e3418869158521ce6b688728e671ccc7428e8c91ab2cd423b85c48aa7148c2a9482d8a1220b2358c3630d61234622f816c84c302842d78261049120b61b18333858a0cca369c5550fe20a1a305cb370a16) (q (ReplayFast.packedGroup 6 0xd0203ecb3d0cbe2cec2b786ed01de39bc6b68de5166e356434182e510121c1403e8ed707120e5c76082fb10b212e42a7817f0e7e2cd4673833b1ea22a8c09488a50e3e034c376807d07123b047378b3b01de37942b78d6d1ab20b9459b868310121c141cb854f06761c7c76b8b3d0cbe2cfc48282fb166a04a467388a50a4a05fc7a884b90e7e2a8c2f983af1e020efc389839d03fa11ec107885917660e7c3cd82f70bf6124c28482830d6204d459e8b3b05f62cd423d840d0a02044c0b3804f0c1d04d611480cb11c2221c26a85c50fe204d45418eeb1dda2a844b281530cfe13bc02e831e826b120409540d39eca132a03ecb37167615bc069866d1ea239bc0778de51ada3564172868310121dec3d5833b0e3e27543cd8a83167a197c38986ed0fb20bec41b821319ce08a4199881f0f3a07bc3ac8411124a0db45298a5d00fa04d41cb86ec826b097c28383891d822a8c7b2878e81a739bc59d80ef1bca15bc6b68d5905ca2cdc34188090ef61eac19d871f0dda058c482865901a60e5c37640d39e021a5439f82ed02fe083c3ac8f510a36162403b85b5167605fc59e880d0dda241434a8b350bf607f4780850909260bdc4ea877b0f36197c0c1850909260bdc23082c9026a0ec41d48a1f0b2613f41b2859b04b617242e7814b01a5060e7608aa30be6231c1008b3b0ade07f459a86a70dda24144ea879b15061c4c150809d02421e74492818301961c941148635081a01741e7876907fa1fe20c1cb3b0ade1e6c3898b3d166a0274150817f1ea2196454186ed0c6204ac32582290902130c44383eb109a060c14b42018f3a249410b84c3059a191c1ea899f084a155c2c3858d049608041498314842f1bb44828b3b167a1c4c4c484630ebe0f740b3874a82c714242498b3d05ee2cdc59d877b101a2a0c38986ed167e11845d882c902c618ec40783030b1e1aac0fe83db05f605fc3668459145e2cd451685930eea0224150808d042e0f0c2dc82208337356c0cd409b861e0bdc1c9839108ca026c3a285cf030907be1078620833b1e5c431886483370df42b78d6d1bca15b46bf84e703de06740cd822e830b0c3c288804305ee0e4c2308391111a0f6c1448781075a0e9c1b283670c0a053c0984183830a060c59a812112fe02b4206823e918f0efc1cb8f00830f19940c346ed96761bb459c87928e2f1b8438b8077077e1ce453086630e862192376cb3b06562cf459d82fb166a1c4c3cf88c716761bb441b48c784520bac03381f90be1212e11482eb00e3209c038472d96761c4c114840d15061e6c0fe879d079e1f8449287fd0ed21cb40c84791967620da376cb3b0656124c0338b3b0f3d120676f827d09021e4433486e50dda1e2c42583468bf7009c01940719676208c59a847b01522cec20682490a0229a403880b30bf5219632b83468e7f339c6b68de50666219207bc56f1ada2cd40948ce71bca03dc273873f03dd0d0659a845701920d0419848c184ee210a452cde50e16153c19d814304d233541dc4865841e18820c3ced7030d216659d879e82ff2cec3cd836102f205fc20942eb9676015406382ea8c8b0174322431196722a0c389892906211dce22b804305ea299a073c2050146039a1fec3fd0ee5214e0b3824a80c702a40314845966e356446d426591ea099241bc69d0d362192078c0f113110cb6021851d0d620b1419640f188c603c409846958d2e26b43ce879b0d2a237a41ac87d0fc723841c647c390a621643e147bd91361ef2176cd6d166e3564341839b05d91f1628f86b0866736ec59c88a506651e3e78086e10e2e1f1238ec1230e39132e76f8ec1167e3c04292878f00ee0efc3158a6104fa1cec7758eed0fc6198c4b284cb068d1f1603b88368e133b5c7608b3f0f8a1c2441a8ab8846f180411b471d807e0da438e47958ef21daa1fcc11b07f20d720d7c8451669061e76081430fca3b043848794818735b443480c3030e06ba422c65b108a21ea188c3110a9522ee76b841512c122964398d6d166e356434188690d7517ce38b85f30f1d212e32b884b0c45228e34088998f02054a12bcec104ae2cfa44ac72f0e7612241a384e30c463e042d386ea91232cf40278a1c885f053c14a42578f8a1c2412b842e8b4f169c7a8400b860a002a385c4a90e090afe15f833311221c2a412c82516750476541811c8c570efc31542139356084a30fc5b501522392074ce851dae39bc59c85451b76274c49980e8894b129442b40e99dae09f407482570c3d221620f85bc90cb1e6c3fe462b8c2e18aa1adc35b166921664578624906f1ce41df8836842f28a410b8296906f298433187430cae0d1a336ca83139a20da315c8591ea218aa24cc499073a19b2391c58913821c8a425cf650dd518ae24087910cc618ac1a344cb8996212a3f0ca49148a22b42a5462b8cae18ac7b287e08c2318445e482e090c73e04311485987761cec33183470cae169c3a143379b4a0cdc159484b8e86195a254c8730d5a12a2244cf8709111e2e7c3878a8c573e1c31546239f0e188a3cbcf850f151d0e7c2862a8e5f3d6c7b646ed9eb21bb2331cf8d0cc51c9e4bb872e8e471c8c39745258a4a1cba2cbc9770e4d1626391872684df165c137451b8a361d0a2bfc51b1d9905c60b88ecc866f15fc2c44321866e0c82261c8e109851d7e19b8a208d7f) (ReplayFast.packedGroup 6 0x58413c830b004e1eb41868037069e033c59a81b70df620044148644816b18bc5a085e50b5628442858279142a0a54049884110c20b3414d8681060e28cc05a825282ff199438440c1824a167c02280c082cf08444de87de82c705840c68536820f258c08383c482af2d2c335837508dd043e2ca82c5115e2cf416983d506a611e4236810f1696133420e85c70881054e48684da82870bdc59e413588da0b1a092c7b90b3d045e3fc82970dba1af2089c6fb14b220ba088c0a502be12f2085cb410f6503ee59f85d1039e0fda07bce6f0cbe121439040cd82aa033407d40bb87021eec35d8da501760e6a07ac123007a09e407c883b08b62102077c6fb01dd01a60228b3704f201a40da40ef8e2a230a073cb370a22010c0d540d38116048407a40c1966e142c1be40bb8ade35b2059c5950859029605d80c08137283c084860c810f069413140579676015c59c879280e32cdc13c80430f19015e0038b3b00ae1c4c17d8b35010e026c2da80a9167a11ec0388b3d013616d459d805705f62cd4389800710220e5c1698a3111c2212a038ca3111c20e3411487d905d61804038409b81362cec003805700c6021c47a89990692226c389881d14621ef410888e1166e147c11485eb0bbe0dea04dcb3b000e015c031808711ea0bec59a8713167a1f7451888e1071a029411440879676015c17d8b350e26001c59f808700c62cf43ee8a3111c228fc11482eb104d021e59d8057000e226c38980871462084447088bf0f41021e0438b3f1676015c17d8b35000e1c4c0318b3d013608a4052ca3f03320bac3a2409b9676015c00387130d361a7410d40879676001c02b87dc80c72794518405780ae0bec59a405796761c4c02b80a90b6a018c0038b3b04521a7459e810d08f6026c24981a711c2034c43e81fd0f3627c459b8a470216213c0c0830f010e0dec16b80a509f610040e080b30505021e59b8b3b0ade001c02b806304521a6c34e850b167a021c59f8999061e209c47081a71506124c2da83e307be0a7c0c981571512221c2dd84ab0dd2213c3b587cd1445034e2da8b3f0af607f2059c41f085d021e02b8087015216d4031830f021a11ec40c8827093e1e040a7867d013708a421980cb0b89015e59d871301362cfc00380631676015c11488870f35026e2da857b03f9022614987a280c7001c59d856f081a20a45f18b3d01362cfc044800701362cfc4cc8b3d167615bc414840d14d20174031879f0692034c073850b01dd022608685b5015211ec1758a690e8a0174027850104920f3c05982370fb20e5c1ee829f013202245418835071a034c3b486d3110e142c14a884f09560b4c1bd877f0f0e168a077c063167a0bac2da849301362cfc47a800716760dec166884f093a1d1428080ef01120a7c2a8888706e620fc14340ef893a1d141ee855b01de200a073c8f5133220ac40f8be30bd624ec1f68a7b0f3a26442f6876880c72cf4175847b015216d4249809b167e23d40038999081a020459d88290616175406483970eda217c03180e7024a1e7c1a486510b06200c31e82a9059a17ac1bd40ef840a16a429e409b967a0bac04d40d396762cdc4068be31136297c43e88e113c2122c209409b92561ae2040c5cf0a520e8203ecd6d108901a65c681aa800f2cec0348b3b000e2ce43c9406996821e7a003cb3b0e2601a40408069167615bc376800705f62cd40548bb3073a0e7c03e8043167a10341758a69104e0a0c02e85010132147404d8069167620da04dc72d0e790206114879080d3001c59e8b3b0dda0bec59a847b073a0e7c03e804315061c4c17b830f0f020754413849f105a2a240a986e907ca01a459d86ed000e0e5c17d8b35167a0bdc03e8043105a0e741cf8781061e127c0ea882702a60f94054847b07122cfc4828bb3081a0924534811701a6013c0658989052a0854040833f080d01a611484a3019602b2003cb3b0e261bb417d8b35022605fc0898b3b05f62cd437687d900fa2cf438982f7061e026c59f8493000e1bb459e807d167615bc17d8b3501362cfc32c8e6f01de37940898d5b025235b4673870b0f3e01a466a826f06761c7c76082f7008620b407b81430dc23c042498511061e10344118dbb033618842b585f3077e185c09581110dda2cf403e8b3b05f62cd404d8b3f0a820fcc09a88ad13e104467a8848107d60e7c1ce83dd14d20d0c3c08745009e054c5368295050a09dc43d826102c5001e114811102ce130c44382cd0002001c1cf83dd09fe155c319417f87e605fc114869b0d3a1ff40b3417f80fa1474376839d073e2cf459d82eb05061d14280809909c1059e59d879a82231e6c088416381c20cc209acb3b0f361bb459e807d05f62cd404d8b3f0a82221c12e89cd103e1f643cf80690926144417b804315061c4c41888e9131204dc527842b042a12d425b82ab03fa1b442e485cf11822152034cb35061e0e8c3a2806881370c3c1c9839108ca127c3a281850a52026a089cb3b0ade0bec59a807d167a1c4c376865d167e034c089807d167a0bec25c8b350dda010c17b882d03fa04d42068a6907ea0fcc02785be826b2cec03e817f09261c4c3cd822909860b343064113906e08a425683f507e61034089805d0e59034e45688ab07ad01a624982f70a3a2cd40218bb5074a0e8c15680690cf21f243da852910e2)))) (q (q (ReplayFast.packedGroup 6 0x34e07980f5019e034c56780bc81a7033c05f80f3019a03ac43f81f90f0200c44cc816104f213c406885cd087a174c21a850b019201340558185020e1a7444e89930d52034c0fe80f9023601743e38190820f03cc05f81f90f02000423540f98246049c1f28197142a14dc2d4809309920b0451940f396721ea2075c0bf05fe115c3b640d382ee05d435140bf8f3e0584285827901ea033c06480cd009a02ac17f80fd01f20e6405f89e501d61a042488781006e2004490834f150606dc02e86fb0ef21da43b386e9081a090c2dc861303fa15cc0c28196817f0bfc06480cf01ea10c422180f902c2142c13c8439020e06143398395017a16a43e780f303ee17dc092803701a602fc0db4125819211341738037048903ce547819707ca00f4079410781ea033c56780bc81f32ce424840f582d2223a067c2ff167e115408385d5071e1db2066c0cd12022adc07a40cd968217540fe82ca809b063c5a0804d0f6203344bc82b5088d03360c78b410f3e09e43d48b390f661ec40fe804d167a2cd4414869705fe03e459f80cd0036008c0ae825102b602142ba85a9019e063c5a0879f04f203340ae809301f2056c0fe87a9167209442ba85a90d860a8c59f87b3009a2cd4414869710b607744b8896d056a1ffc346846b0de6082c10e86ca819f04944b68999135217bc01884a100ba1e040a780cf0505049642082cd016a1df2066c0f9167e063c5a0879f0f522ce43d987b1009a2cd434b80cd024a001432a8185133215542e885b109ca22dc20f82a504e2259c4b4829905dd04960c78b410f522ce43cf80f9167e17940268b3d08e609e43d987b103fa2cd417f811f1332284414a81250b522b3c0c0850b02ca05840c680c10d02024c2ba8273079a0e0c291852902c60dbc09e834d089d049607e804d167a11cc01e8003031e2d043d887b30aaa1ea459c85e501f22cfc13c8b351052142c0b080c102722a0c37d812505c2279c3f88671109e0a5c10389da818315542e082d50f02030209cc1ab13ae1aca08fcb410f522ce43cf81fd0a22115c0218a11026103360c78b410f3e09e43d48b390f661ec40fe804d167a2cd44148697135a0c7415a868d08d6144422b8043000204c40458a0d0272033207cc18f0c062d02026c18f1682013459c87a8809b01340c780bd01eb2cfc3018b40817b179407c878104f203245a082ff120207f43d480bd168211d42f280f912020cac0fe811f0f661ec413c80a90192155408a80f513ce228459e86a103aa17042dc8155080225cc4e5822d0862276c357888481eb2d0448084750bca03e419581fd023e045413c80a908d60a6c1418155045a05ec06480f482f716f40c282b1096618041c289db083e1d4c59e40bd8a22115c02184f5017a010c28881fd1682279c3508b3d0b720754098825110a502f6235829b05061a6432180b1017a053c2b2824a823f1ecc3d8878104f20324166885b0efa06142aa884f0a1605840608a1108d60a6c14182530306053c29783e5152605ea07ccb4103fa047c48080f9012602440d28395059a125430a8b3c834b1bbc018411f872a09e40648b41167e115404886af02ba10dc47882b7079503e6480800104f2032417f879f0f621ecc0ae846b110e1c3407c8279015211d406484550d5e10dc4788295070e0b442b2892681f303e413c8475142a24041ca8655030a0b444cc85550c3a16c439b8335127608f2026c4750192063c5a082ff0b520694054808f0a16041c4808ad3030a179408f818f16820694047810715a6061413c85a9009a065c0fe411f819e1a044dc81c1072a00c4072899903fa058413c89f50152065c2ba81650246024c08f8383046a06c411941c182c209e42fb81970aea094c0918231023d00ee0c2827901921034414803b032e07f20dac16104f2142c3c0802d036e1bec0f383e683632544205404d80ba05842f282790a160bfc01e804d0092275c46e81b702f61e0400088c4820f2d0459f8602811f16a40648ad114e22b3c59f827908aa0e144ae808f020e0ffa0d2c18f08922d020ccc7cf02c209e427a8313099e20ea089c9cd0225063e0c787a90baa07f4165418f967207ec2da89f282d32ce42da81fb13e5033e0ca80cf100103f607e8b410baa07f416541018a1e09ea07ec56f0f522ce40d28b3f03fa06c42b787a9167207f407e815b0bd21f9c0cc40fd8f522ce40d28b3f120207f425984bb031e1ea459c80fd0202069459f8901096605a42d4801d0caa158c20f85db1679063e14a818f00ea2cf20d8c18514220f0403a8b3c831f09e40c7852a82d31ea459c8169020215bc2f284df04f2058428583290d02234c3a781fd032d06b60b08222834b1ea459c856f04f2024415d4169861a2cf2080c101061a2cf2080c385167e09e40c782e702aa2cf42858075008606b207ec0fd16820b3c59e40fd81fa2ce43d440fd834a2cf42968b350fa60324080805b051e03f40b441a58ade1a5c0b0889f033215e459f415382a62d0200fc019003e066e010806c8333010c32a800704f214440c781b703ae07f441c4185967606140c18181167906162858161167606c459e8181098a2cf413c8b3b01362d040c285a5167e220c19581fd0caa26642d482cd1082199c15c85e504a608e411d89df09da11cc44441858a16058444087ce8307179434041818a16) (q (ReplayFast.packedGroup 6 0x277c013810b0f6224940fe868716722a442b98a8b0182142438380cb0d2e1fd44438b350fe202a459e807505ee1ac423d803107ca0a5454180cd023502764dd8b3d15160bdc3af8321054202740ed80a10aea239413f827506a216dc2d7821f108606a43b04009967a24044ef802715d607f43438b390f3e15cc54587b30f6203043a8892500121fcc0ed89bb0ebd002601380c113be2bac3d987b100ea1d4417b870714fe1d5c35881fd0d0e2ce43cf85731516002459a83e5124a27e423e882b06a221dc44385c5015a1fc414a80cd80ba0a8433f40c193be2a0c49e87b30f62249202fcb3d0d622a0c3ab403d8a1600f409c805f05aa1e0204ec0190335026e0ef853e812b00fc1b487610c8e2674362408f859a12dc3a44027804e2cea044c9df0ec901e638c86ff0695009e01385e3156a1e22013c0271672211a013c62f004e2cf2023ca75051a017454185230cf6093c12a8981082e055a01ac1fb011e02bc03c8b36805f07ec1b48363011d009e02b81fb1676009c01a84930b2a1c4c24d886f090e2cfc49782f7159e00bc3d8844b0c9203ec28486b1032e00641b4875f0c8e118c16684b710820b7a017c035092621bc59f8595090e24bc59d81a7005e2664464402f966a015c2ca849b03f62cec01381a70a120bdc28686b1005e00644788a11032e181c59b8275096e01e42d68646805f0bdc28486b1166a1d7c1ea829508c611842fc86470e3a2cfc23e82cd096e00bc567884101c20892013cb3b008e2cd4013805703fa1c4c2ca80838c921862013c047166a009c59d81a70c5e222c02b89ad0bf2165424d875f1679011e59d87130106124c023860d03762cda023c62f004e2cec041888b00ae00d448681a70d0a11f459e80890b2a126c0fd8aed0926026c0828095003217141b88047013a056401d824f04aa0dbc3fd827f013226da04ec59503f6161204dc057004e026c166862f00ae009c59d8083111624340d38685167a11f42ca849b0032007402781230b8a011c21180c501ca0a0c0ac80a90c6a1b54555811505bd026e0418aed0926025404d81bb166d026606d8224812b165424d81fb1676069c0478197052a16f459b828105420ba436a8ab5043e140a041c59500ae126c59d81fb004e069c36c8509167a1ac438983e5013a11f44d6808301320f5414a86470b8a0af406d80e1114e04ba041cb3b167a1c4c2fd8509034e1b64286859500ae126c0fd875f06422844478890900762cdc13a80790ace16b404a8082813b2cec31781a7004e243430d4099813a23c4484828101c2046436a4095857a191a013cb3d0c5e2cec24980350b6a1f544378b3f012a009c0d385e105ee1ed436d80570b2a14342fd806900760f7204ac0270b6a124c59d81a7006a2cd404a8b3b0f3d02560fd85950c5e21bc3ea849b167e24bc59e87130c92112c3d887b3117a0d2c2f181db0b021d7a013c0cf01a216d42498b3b034e00d40608b3d0c5e015c01388270b2a21bc03f87d50b0a2cfc3c0892f053e026404a803b166e1d2c1368aab0f6622f406640cf966a03442da84931676069c01a81fb0b2a18bc43787d5167e24bc1ce839f00ae009c141829f012a00ec324822515561ecc45e8b3d019b0c840cf846309ad030601a801500220e7437b40bf87aa20f203ccb3b03b601e205ec4570ebd02d659d87a9049501a636f84d0806300c459a404d88d62d02022c057091900ee0fb8172806f048c4544031824622d2015cb3b006e2cf422b86f5000e195401d80cd168200c420d8b390b7a273c13c80430a22013405581fd0b9616a40a986a10b72179439a82470f0200ac08f4031806e001c13c82ff08ae2cf437a865500762d040c0803103fa1ea459c8a150306284404288e711320a0a01bc03b1682180c01d8b41019a2cfc19589991036058413c8b3d01fa00dc59a882900d227a405e81790e2218b437e81b307ce263c0228b3903fa2a943058185016902f65a089e708d501a601d8b41019a2cfc4cc881b02c2142c59e818104f203f401b8b3510521a5c0268491167206140c185e50f6202f4049808b070607cc03480bf0002225c2fb878104a61cdc374852f0d4a18da05fcb4108d502f601b8b3500762d0440d8b3d09222ce43d885e5030a11cc59f832b02c2142c13c80bd02f205f444e86fd0182167c0fe80450272285205ec0cd00762d042488b390bca206c59e8185030200dc59a804d01fa02f40008848817b124459c8b3f065626640b0850b04f220a42fb878104a6199c0b28a11142a14bc2d4857300061bec3fb872b0e6207941bb84bf022e225c4024069905205e40be87110c5a227437e859f07ce14e4034403b967a015c13c85d5006e2cd44148697019a02f4507850b0b2a124c0b08713150e0b341cb803b0f522aac36a81fd16720b7c46c8661022a1dca05ec05704f217542ca849303fa175c471816104f207f446c85ab0f5202f45458b38817b024c59f80cd05fe09640ee408f8b7a09e434f806c8077124c0c481fc806f00dc5a085d509260e5c0c481fc806f033c075887f04f203cc21a80f5017a16a40478185020e16f401b808b035900de06780eb10fe03cc07a80bd011e06142d4803b017e07e413c80d30b9a174c21a80c905fe03f40cb829503ee03e424a8681006e200402e81b4820f00f4091824481f316a406480430331) (ReplayFast.packedGroup 6 0x1d8206cc0cb1075035647a8725006d034e002808c81a3118c32640bb8d0636ec6f280bb13a503360158f00817f3b0c59f84150dc102f659c8dbb039902c63dd8064815716ac0fe409d8a3e089a039c0d3019a221c003405f8e0e16d402f88af148213cc27c80da80bf0ecc38386970196017c59e85b503f616f412580a90b7e027402b847b0cb616540574061835606dc2338193032a13ec068403b8b6a001a011c005011a001c02b87130c920222010c7130c7100160108b3d01620d8c07d80f9167e001400385b505a6008c030871300e6001c01180b111362cdc0218b3d05a616d41b180fb01f22cfc23e847308f62cd40558023167a11e423680b111362cdc1b180fb017a00ec0a086b0817b001c02b8023166e09e40fd832e81570b742a3851d06c6037c198846302fa2634482840280e70d7c1ae8a8300ba01cc44d8b3711ea05e2039c07305a616d40548879017a101a039cb351052083405f80ab0a8e1a2c0e1897512d60a5c039820b03ea1b1205fc4070c0202f63ec840e80cb37944e9406180461d0201dc04304aa093c4c0866b0a420cc2011c707167a0b4c01080b111360d8c07d800700ae07ec2ca86b10a26146405e89e5004603d423d897d00fe0d740b780550dae00ec05f8255049e04b40ab4023816203ec0108023166a018444d870713c602f2030c925053a226c59e86b10a32144c00380570b2a1c1c169836303f6279451a80f500c2001c2da805703f6165407280f500ce14642898b3d05a60d8c231845f131a13dc23e810302de0d744c0805d105215d43b184a70dd21b9c0e282f080c3217436b803b04aa093c087813506be0d740b7853500ca018205ecb3d0d62147c1bf40238e0e2cf401080b1113603ec07c8b3f0d62220c28f89e506fd008607c8b3f000e07ec01089050b6a165409c40218162226c59e80d9016203ec05e828d01f203ec05880bd167a2cfc03a8a37000a0084011847d009a11ec02e8b35139220a406a40d982f22cda06ac1f10ff102f659e889b09b21ac2023c0a9008d02c607d80f9167e2cf40108023000e02c405e80b101f22cfc00381fb01aa24142da85950271035600381fb071a00ac59b870714be201c09340bd817a2cf41b1890511ea16d406a828d01da136432340bd817a2cf401080231312118c3af40b181f603e459f8007016204f454180fd0d2603642ca81090e26059a07eca83167a1c4c07e413d81f22cfc07d8b3d150604f405880070ca60a9c0a787130a75053e3db8b36827b1c4c07ec7c5148902c659e8023000e240c48288ff11ea0abc2da82d301aa219c0768a83016103ee59e88af05ee2a0c38989bd000e22bc59e81fb05ee0be454185950e260b140e486250906045a07cc00708c202442cc8164817f27944e68159097902c652281c9137a0cf2046c713000e015c2de8b3501120a040c6408983f6154a003c007011200ac59b80a10e01022648c878902b9001e0038b3701421c02026cb3d05ee02fa003c41b1672001c2b781610e82227c0508b3e800f001c389891901122084455804c800f001c07d8b3f016203e413c808d091a0aea07ccb390889001e00380b108362ce40fe8a10816f010c288813111a20a52058c0b101f62cfc0a740b1831e06442888043167a03f400382790a22010c59e82f702b6094405b80e709de065405881e701f204f416a87810bee1ada09ec71303322cf402e835508fa11ec59a815d027a18b42ec898683330f9c206824d03f903f609880fd115a22ac1bb4191967211120c7c0a10e01055659b827902aa20520bec99d08ae0992068c49f01a105d659b80710c19009e3978175004e169c3758622821f008c010810e82f30d8c196416580460b0a08ec17d02f20472013c02702ca1222074c00701d106360fe861e8187030c3c2418996761ec45a040638926018a0c2c505123105160a28918820317240804081852602020c1c0570f322d020c0c3b710d505ee6b683b9066d058e39c81630e86009e1a384e3004e195a050c0a1168100260048b40811302245a04177804e1c5a0bac027033905ce01384ca82d3009c3154165804e1e2a0b1c0270cc505762f18b4081ff009c07f4067804e019a0a9c0270e35053e3018b40827b06fc5a04139804e08aa093c02707c1049601382ca823f05745a04119804e0f4208bc0270ab504561de8b408217009c51f4107804e2772082c9b1168103f64dd8b4081f71b6c5a040f9931e2d0207ac0270e1d03ce45e8b4081d7009c25740e5804e15f206dc02708a1034e4f58b4081a3009c1ef40cf92022d02066c9ed1681030638185dd080a205c171856f1b4902d64148267049102b61b485bf05260a2c42140a19202002204ec40d0dd201740e58636801306ec0138a91013a16e45768009167a030428482f70d621fd406080751506009c343869701961c1c05081fc801302742dc802713be1afc00480c10d0e2ce43838b3d00ea2a0c05680c1167a009c28482f70d6202742dc8687167210344148a69166a013c05485bf03f902b61a8880b03fa1ecc3d8855d124a294c3e08729137610a43b5832113261ba44d380b51669028659c8b35015211ec01885bd0a1216fc33d824b05160a4c02e86e90cb602b43b580af0f7e049c3bc85a10b3a0dac2d9409d804e1a1c59c89df152203043838573021607f43d88925013a))) (q (ReplayFast.packedGroup 6 0xa5454181ae806f00dc38e81470cd501862e285bc80b32cd4001850909260b1451984c7025a133413a827f024a173c0ab4051800618bc02840278e76009a027cb390a66013a028c5d51672124c083404f967204744794023967a07f40118279010a125c08f86670b420134294806880831424358403b81de1bec48f4015967a00540088017057a200a01ac697138500c60458626804712342228a111671007e0fd801e8007000c02b80a480072cf400187131675000e0288b390a8a01646b6803119ca21cc3d58dbb1b4a1eec1c586c9076a0104737871f0cbe00ec78080a51eca165424d81fb166a2a0c3808649003e0f5459d8de50d2e013c05e8e8500463b5c3ac87e500060db4391817f02d2018476f88bb04fa3b0445c80350c22356a030cda5154605c4760807d0255013e4d6870111ea1a5c0be8987004622bc4654041913600c459a805900ce029201dc031166a0164052805116722cec59e8697004611fc44d8066806b3c043808e85167215144398dbb1b4a1eec0328e6f0fca2a8c3e5812b144a3354061403180a2029459c8a83167a2cec3898031139a00d401d806f0bce10243d7814d166e013c13c8b3d00fe07ec2ca86b102c20cbc0cb806104e60954448804103da05bc335404f950601440528b3d167600c44e6803500761c4c3d78b390bce2cdc13c840903f616d42ca86b1032e129406d403b80622cec3898a83040500d602b80a480632cec3898b3d014a014459c80570b2a00c40648477006a029459d8b3d00b2014459c8a311136019c2e280d8806b0bd401a80a500a22ce40fd89e511c200ec07240358f12102406b864901a900c60528b3b00a22ce4380803100c6220c05d4031967a030478080511672029402b85950936379402c8d6d16761c4c40b87ab06763a146d280bd11ae07ec3828181167a2a0c380865911ea084c05d8e6f0cbe1f941b68597006a1a7434d88e100621f843fe8789081235646ad86e3115e09e42eb85ab0646297424786b100da024c31f809480633d4403b8de500b235b40288b3b0e26205c3d5833b1d0a029402b8da5017a235c59e865f1cde1f941b68b390a8a3d946dd8a830e02032c34b869d0d36339c66a87fd01861b8c512812b0afe17cc1df8a6102c602a423d81af00620d1201acb3b0e02029402b85950e26014459c804f000a00ec01a40c188f63b5c78080511672029402b85950936379402c8d6d16761c4c40b87ab06763a146d280bd11ae1c140c08f651ea21c04737865f0fca0db4393818700ee0efc0b48a6102c63de47bd8a2b117209f476f8aa31d82118441982c90f8502ee38087e3146101f62d5807d1449016659e8b3b00a22ce40a480a500a203e40288b39014a07ec4f2859500b216d4072405980a22ce4052856f0b2a126c4f089e30d1e279438981fb0e02192409f801f071a0de41ea89cd0e82279405280511d0a03dc7378f651ea22ce40fd85450b6a0514085839f1d823794060833b13f6214402c818b02d6356455380bb038e1f941218aa3121e05ca02ccb3903f61b5c21d805910ba20f422f846901d903e651887890e6622bc28f8713167215bc0fd85950d62126c324801f032e0f5401f833108be11a42b880ed8a4e074c29881d1144d036647080d281af1f4c4c280d281ab1ac423f8088814b2cec48c815d0f11014602886871675027605289b480f71c4c411876a80a31fa47428b3d15062cec6f2871301f2060c06c80ed0fc22cd4673851f025203540fe8103115a07244de8f510b2a3d94088809d087605640ef84830c820b1418d8319062e0f9414a8e6f01ee01ec76b8cd51d82369435682e30cbe07642b4833b13f621440b98aa30fca0acc028817a813b060c59d87131506040c45681c903fa26f42ca811110460a6c3f487e10a3e03b407c8b3d0dce03ec07e86d70b2a147c541815903be1d3404c83d5052a035c19887bd013a17d207dc18316761c4c5418103115a07240fe89bd0b2a04444108b3d10461b9c3f480d9166a128c23d8a75035e0f541f280fb06ba046c1f7818482072cec2e140fd8d62018c00e86b107561ef459b40d596761c4c5418b3d10461b9c3f480d9166a128c0c180d506020bd423b80c9137a16540fe811101ca03ee59a8b3d14ea06bc1f283d507f103e63f480d900fe2cd2076c71311da1a742e140d996761c4c54187e110461b9c41285c30f4a278408e8741050e1bc436040d586022cec38981c880cf2cec38089990fda018c03383110f11031629289c10dc101ee380803f0246036459e82f5009f23d407d88af00f603543898007167a3a1447a838d01ee39bc4d68ce71356268c23e804f0e3a0da402b8517025222bc17b807b05f20bcc3d081331336335401b80c51bca04bc2f8815901f22cf4457800705e60be409982f70e262a0c07640f98fae0d5c7a880f9037206f455340fb800e2cf447a838d06d200fc3b0846302fa1e8446683d9115a03ec23187a1018e03142ca80fd02b21b5a07ec057013207ec2ff8b3881f7171459c88f28133038404c40f99d0a369435682e303b215a419d89fb0b2a19640bd87e506da3c045418f65148224dc1648ec1154605dc7bd85071402207c3c140ed94820fc41fd818481bf23d4091803f01b22cf4027836905ee037c23e854909b20cc4122838c81bf048c01f80d9167a0bdc47a83690ca6) (q (ReplayFast.packedGroup 6 0x21cc2b4833b0eb2121438f8b3d1d0a197c3f2836d0052009c1938b3d005e2cec00b8b3f00262a0c4e68541022622b401c88f3006e117c00c805f01a500de012805704f2000c17b864f0dea0222017c00302aa0c3c03f86d68033000c59f801b0102015c13c850d002e006438e81ed0b52021a013c021004a39bc74287e5167a197c02880571e022cdc6ac8683052204ac0b88037077e185c01e8ce7166e3564012868300a2015c148812b004239bc74287e5167a197c0b88cd502523c040138461012200ba013cec104322cec7b283bb004e01443418025167a197c7428e6f002e004c02b8da51e02150408988ad007223cc2a28dbb05b500f60fe803080732ce4479402f8006124c2cc8017071207f41ac83e901d500a639180be8043015c6d2802f0052356c01085451bca274c66a87ee804300bc67380291ab60b6402b8b391b7237944d780208067369459c8dbb0a8a02c2014c02f00522cec0178b35000600cc1938b3f00ea2cf2019c02f19ce21cc6b6842704d100be0178697167500c659f8091071200c2017c02f002e23d459f87d9012207f4018c003002e2cfc1e3859907d204e2017cb3d1bca005c02889ad00062cec01780571b4a2ce405e80ff00622cfa017c5ff130d009659d881b002500764ce89990ebd006e04082f700ae26744cc821502021bd41b18367005e078402182790b161644068884301160a2c0f182948033020428882f711ea015c0fd80130032162c12a8ac9012621043ae802480331c740f681e906d2007400d80190a1a23d4009816d016e19ac238856312a204ea018c3810982205a014cde51ab2339c16c8b370d06015c6d289af057d00961668856804336943dd8065057e373c6e884e70fb6153200bcb3b0026206c00180170e02008459a8697167a07f409285c90b9e1fdc40586fb0c92004c00f8b390aee1e941b0401f85ee1424249805100ae1654009849b1106007c3af83d508c6117c3b78647131a098c04789b3134e0aa41e4402180ae2cdc059804b1036004a00bc701002600a459c80170f4a1fa41b040178006005c02b8595166e09e428581fd024a13ec05c4017967a11ec03f8003002e008400180291672208c59e86e7002e1bec03a802480432cdc13c8020804b2cf438e8a830f29008659e8b3702c200f200bc1fd167a000c0148b390dce11ec03f801700522ce459e847b004a015c03f80030b2a004c04580310242027c59b86fb006600e459e8057006200a459c8003166e01d402e80208073196c065855911da09b40ef84b71005005e14a82d3007e005c026805d00b6015459b8781007101564118a8308a5013659e83d5084500fe59e847b00fe1a2401f805514e900fe40182b9050500ce063891280532cf423d80250006124c02b859503f6126c0a9811901021724014881b002500a628482f70d6200a414a819711e21064210827507a61be2014c2f70a12015c2ca849b03f6004c00c85c5007e0da4098876f0131009602b80030b2a013437d81fd0c920494012857511b200cc14f80590fb2158401487470006015c09285c90b9e165459e804100c6004c3d3836080c72ce405780690a462242019c0570b2a07f40128575000604942e485cf00fe2cf417e80330dad016600184930026165408c8b390f4e0d82019cb3d00aa078427480328053014434b838d0e01009638080510006015c34b81fd024a01fc009815f02b212c425b80290fb200941c682fd0c8e0f5459e4029802612dc258805702b2057c3808003009a1bec324807f0926165408c8b3900522cf417e84990c8e026c1ea404d80ae2cdc026807f0096000c59e82f700a2000c02b8b3702c201fc4cc8279167a11ec01e8829092616540fe832f00721e04000839d021a04e42698b390b7209ac37387a70f4a1b3c3548690809b2cfc055404b80062cdc285805702c209e4249859500e20d2c073815503461e040ca82fd07ba271c0fe864700d6027201ccb3702c2230a009c05700262cdc0598003092605d2009c00300262cf2014c6fd00c5004e24c82f700de1424249801300ae16542758029026604440258b3b00da1bec2258039167215dc37385ff150604742a5807b0e521172025cb3500fe1b5c0ef8483058a0a54448403980da2cec41480570926165424c80290266044403784eb09f6004c00f8117009a2a9c02e86e90c6d00a603784eb05ee2cec284849300b22cfc009805100ae16542fd8b350d2e07f4088804b00a2015c24985950bf62cd40fe81111676016459f869700720a6c03784eb05ee142400988f300c617fc47f80f1112604dc01482cd03d62784365404b9672007c09f804d071a012c033406f824a07f2036c059167e2cec03a8b3c80cf1ac4044406380a2090202cc003092602442ca850908c2029c1648b3d05ee203c50b4013802607f201bc5f30a2a2cfa009c0511676000c59e82f70026037407080cb00ae124c2ca81110a1209e459b8281006e016401b8b3b000609e400980cb09262cdc2ca85610df623b408c8b3880b304e43ec802507aa1d7c19c82c9058a2cfc14a87f713322cd44c486fb0e3a22cc45885fc806f000c24980f48027004c24c8b3c802709e459b82810fee015c13c8b3b0006124c2ca8111166e2dac13a8b3500b2049400985cf167a17ec23d82830df6056425e85750296018459c86e7006e) (ReplayFast.packedGroup 5 0x1676002c001802900561c040038005000200244cc80168013000c0028495167a0c240008031008a00a401d816104f2142c0158701000e00240208079057a00644d4885703fa008401282950b7a16e434e80b513120d440d081e70e56039a005cb39002500163808035001235b40028ce70006356c43481550e0200246b680451b4a002c18280070062009c20285451b76001467384a90f760e2c1da886b0052058444f8ec11d0a00cc19280c5166a00ec0018b3d001a00e41bc801d0bee09e401580cd050604bc04284970146199c2d48573003e16e476b847b1bca018412b82d3077e100430b841f0a86003c4278016801f2cf40028b3508f601146d28701000e009c6dd80091ada339c25487bb025200a401d8003001a00e41bc8161113e3b047b280cd003605e2002c0450052000c3808b3d001a17dc003816104f200ac34b8143005e001401b8700800b003c141829d010a0054333817901ce16f40f68049000a008a007c15500050036006800f002200dc0164029966e00d438040098e02001c3a080050011006e6dd8ed70006379400d8da50a8a032c34b8cd5084e339c2e2815101d228941dd8029025600d43348b370dca00e4550403b942207f201cc5f70bd202144518282806f00140504035800a0282018c00500e500be00281888053001444a4027800a1242012c00506ed0086002855e803f0014276401b800a0caa00cc0050229005e0028104802b00140794013800a1112003c0cf000b00140fe8030800b004c00b8005166a26b447a8b3b0d2e001c0fe8b3d000600ec0a980570b2a2a2c00b8005166a26b40018025087e118c041875e800f2ce4304835b0041001600a8007000a000c59e807516750056002800300a607fc0184007800a000c029807f02aa005414140059676001401881fc800b005c02888f500321a5c41489ad0026084c00d86fb0c522cf43fb898d1026202c4ca84dd000a006c00c87f71016005c34b86fb0c922cf40fe8003004a143433b8b390102007a002c0050ee21ddc3e883c915ce1b1c1f68026800b006400d8051002e23d434b89ad131a118c37d8035105218a400180130342008406f8713000e001402b808d0c920222013c01700a2084c47a8697135a26343e88ae7055611ec00182f703fa1bec414850d0026009c3f5894704122ce416b86b5010216d4054805d008e02b43eb402791ea1fe43e8886d012d008659c867515ee23cc3ad887501c619bc3aa401b967a006434b8b370036013c00b401b802e014447a89ad0006006c4c640199bca35b40128e6f0042015c6d2830519ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088008004000000880001000000000000060008020000420000020000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088008004000000880001000000000000060008020000420000020000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088008004000000880001000000000000060008020000420000020000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 53, 58, 77, 87, 101, 102, 156, 175, 179, 206, 219, 231, 235, 250] 0x400088008004000000880001000000000000060008020000420000020000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 89 ≠ false
    have hv : Q7.OrbitH7.ext p d 89 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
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
