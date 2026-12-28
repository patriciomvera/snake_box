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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb942e3448b8afa2d0217cc2f905e60aaa225c303089512263718762890f104c20782ae890b00245458aeb163911f646c8bf511b911e64f389e9055911c647488e3056111b64d189ab169911464a5845088d7266c4ca8b4c88bb0e8c1d282aa88a72b9c4368a25141511464a782b088970bf415544498eda2f643b3443f8242048c1574427967216d40538242883b2b8c5698580882f16d42bc43fd873e0e7415543fb87260e44155434f91ea0d3a1f8c36306d20aba1f7cff7200d0c5e18b8e3087d30c5c71743e7862e38b21f1c3171c550f7618b8e288217042c6a443d78216351a1e9c10b1a890f060858d42877f042c6a042e985d234ea1dec2e91a710eee1748d3687730ba469a43b785d234ca175c2eb1a390ece1758d1a87630bac68c43ab85d6345a1d4c2eb1a290e6e19e8cba86e70cf465c4371867a32da1b7c33d19690db60f18c9886470c8c644435f8646321a192c32518f50d2e1928c78862331ac1a5831118b90d761a58c5886b72cbc42e42d996620b6202fcb3100bd0d664c48bff13190d5e576835590ee28221a9cb35015211ec0894351921a0d3e4d48986869b1db45e6876a868f0e64155433b8dba1daa18fc11716690c6e7228e4710f10c5e71280011c4d00ee59a811300760462177c08700fd0bb64f589ed055901a61978069066d02b633c80ad16710bae68882d71a250ba669786e91a61079668f8b851a41042e69e82df1a7d03fe67280ff19cd002e0058cf719ca339c0f2800b06320cf467b810b195632ec666800b19f2335466f41e5997e2df4660410b99ce33946508b751945002e1a6810b067a32f418c8caf0676327c1918c8f03ca0bac17682ef062e0ba400590052006307a005c00b18590ba61748c3a862f0c6c62242ef862e314a176c2ef18c50bae1758c7283cb0c7c640410b867a0c640f18323064a33446698cbf198232ec6558cad1942328c64d8c8918f6042c18882ed18b6317462b8c4b03ca3122085cc6b18ca319c0858346869b3354671434b8696311c15a8c4886970bb462543478d462cd219eccb105ba32ca18cc1e3067632720f1c33d068e0c6418882ed18da31bc6338c5b18ba315c62581e318910d1e1928c7c867b0c8c645433b86760c9418f8c7e86770c8c646432598ea000c63b432399060b3c642431f85d60c6463842eb85de0bac63042ef862e0bbc628431786360c5c621431b86360c7c801900118390c7e0058c2a86370ba461c431985d60c4462f42eb85de0bac62742ef862e0bbc6204317862e0c648008fff18350c660058c28862f0ba461b431185d60bb462642eb85de0bac61f42ef85de0c447ff8ffd18310c460058c2685df0ba461a42ed85d630f417682ef1ff63fe460a42ef8016308a176c2e918610bae17582ed1ffa3fec60b42ed80163092175cc3305d32cc4617400b965a3082004c009178a002a173c0091786002a172c0091782002a171c009177e002a170c009176e002a003c009173a002a002c00516ba001a16fc00516b6001a16ec00516b2001a001c00516ae001a000c00116aa000a16bc00116a6000a167c00116a2000a15ac001169e000a158cb33165e2d22157cb31165a2d1a156cb2f16662d12155cb2d16622d0a154cb0d00150a9e582800a854b2bfc00542a39532002a150ca9700150a7e4e3800a853b2704005429b9116001a14cc889000d0a1e44380068507220c003427b90fe001a139c87d000d090643d8006845f210c0014221907e000a10fc6ed000d0876375800684371b0c00142158d82000a107c681000d083632b80028417194c00142098ca2000a103c64f000d07d6326800683e7192c00341f18c92001a0f5c645000d07a6308800283cb183c00141e38c1a000a0f0c0070c1600120e9c0070c1200120e8c0070c0e00120e4c0070c0600120e3c0070c0200120e2c0030bfe00020e1c0030bfa00020e0c0030bf600020dec0030bf200020dcc0030bee00020d4c0030bea00020d2c0090be6002a0d1c0090be2002a0cfc5ed001106762f58008833717a400441898bce00220c3c5e1001106162e280088307170c00441818b7a00220bfc551001105f62a7800882f7152c00441798a8e00220bbc48f001105d6244800882e30bbc002416f85da00120a5c2eb000905261748004828f0b9c002414585ca00120a1c2e300090506170800482730b7c002413785ba001209ac2b1000104461568000821f0aa4000410d85420022084c29b0011041e0c38004820b0614002410383060012080c181000903ae0bf800481cb05f400240c182f6001205fc179000902f60bb8004817705d400240b9828e000205bc143000102d60a080008167030400240b1817e0012057c0bd0009026e05d8004812b02e4002407d816e001203cc0b5000901de059800480eb02c40024073815e0012038c07d000101be03c800480db01dc002406b80ea0012034c0730009019e038800480cb01bc002406180da001202ec06b000900ee03480048063019c002402f80620002016c02f000100ae0168000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1abe3588b348d5b1ab459a45ef8d5e2cd21d8c7ff16750dc600485ee864b0ec41b88d051a0e33f467d8cd502522cd46728ceb19b20c9465f869919810dc61b88ce50d9a335466c8325197e032c66046f39bf609f46fc41ad835a2cda184c309061e0aaa069cb410f51034606980d105551bc64c38bfb13191bbe59a828f00a6044a376cd7f0ef23602375c385090e0f3a370c4970555046608c8b348c370ad444a86330c350cee3b8833a8dbf112410e877505611b664ad896116991b5e03682ae8dab2a0c368ca4917fa290233cc67918d10dc61b88cee8a6714cc7e546cf8a663f22366c37119e119a63348c948cbf197c65246cb832606541a346c9808201bc198460f84a6094415782c50c1e0cda363cb3901520a3c12146c584522e1c11646c390b624d2360cfa5150a3e9a35fc15f020e08aa35ece9906d63a6a35dcdcf0fce374235aceeb12a23bb2359c36d09021aae35581148d4f0cbc0a283308d4b1e1c0f782b1000a0aba351ce0b06da3822350cddd1bbe373c6e88dc3173636ea346ce9911d63a6a345c95d16991a260788b7901dd1a1e45789868d0b0cdc5b083328d072964328446788aa119c25783588d0311ac4c6467f8592169425d467d929a25245a6467b81f22d8407a45478592164c25d44119672093c125440d8a5a063c27f43738e061c2c156436d905a2cea19ec6770d590c662a38b4085d71b9c3b142e98e361c7415641e58926142425d41e3856a186a08ec7170e1e0ab2085c90311fe0ab207fcb35063e2dcc08e40fd882210345a540d59316300c4c3400b83ca19ec08582e9064634b4175837306da002c0f18319067a343467d8d0f197e335407e8cbf19f6035464840fd993232b407f8cc1197e33f467d8ca1194603f43508b3481ff32ec6548cb9199e337c07f8cf286db0db46648cd519b90dce66a837319be33d40058d0e8cf7199c6ab41e59ad635a433d8d5903ca356a33dc3231a520ef41eb83b38cce3552191c3b30cf60dc467a832306e6338233dcd0b06e233bc6728ce71a1233f45bf8cfa86e30c8c66a8cdc864b0c44662432386220db4665431186e219ec33e8323064a19e4188467d8cd2325a33dc65f194d19e6632863918cd001e70b80071c3119d672980051ca919ce73088af1cc519b63368b351e4e1204792466d9e4a26e479345979f36147c7ce45338a663f1c2cb8fc48a6714cc5a0466b9fce0b9c7f4439b9fde00247f8437386da333c1cd865f063232aa1b6c3730cd619a41b6466b8cbe32a2334cc910126324a333cd4b16761c7c6a6466584a6022c114424384862ce2330c4af055a22844c342719b9e09c46e8465f994202ac651465b8562196616e82ae8caf0b5418482b28cab2d0448086228ca71b743b4465194923004521464f9ef2132c7bd42078ece087410382b08c9b2cfc3258c051265192e4958b3e843b1d8c10e87668c930e0c1bc82ae8c8f2ce4125824301420abc12e82591695191659c85fb01420aba321ceeb1dda15dc4b18b3e868f0e541a3424d849a2ce2320c07300ee089a31fc0b30136089a31eca4317ca292a2bfc57f168118ee1ff8141080918de4eb89d9055918c639d8b368c1f093c1288255055e0dd43078b4a8c5307dc0fc82aa8c330cdc03484c3097605bc30c4627887e00fc0794623959e273c560461982020aba13ec81504fa2cda30bc139055d185659b818f166e056c0eb81b28c2709440ad822c8c2310fc157803f01f5183e2818377066d18360fc807e8c17228c45482ac8c13127c24e82aa8c0f2cfc42d899912022b3c3004605967e24c45f88932841f2cd4357820f0d59180e1f883308c0324b459f45ff8b26124c2c245fd84a2092a2fdc243049202fc2fcc253055d17de40a84610beb024407845f3951e1d8a2f8cf79143e3dea2f6c451080217ae4af8965056117a64f28a408bcf089c5b5822a8a870e242a145e5934a26bc5a6452f8b6a14ba2f0c9190d36261a2efc0bd055d12be48c84ae8bbb1e9c3d285db912e0ab22ebc9170bad17667e685b91f9d175e44b89888a673f147e3853315aa2cfa2a2c86b0a8a28845128b4c8b8f278c4f082ac8b8b36146cd45c39b9e095c6e845c18df212222dfc9b11325046e08d8b348b7b24d459f45bb892613722d8c877151e14122d3c59d0455168e2688b4a8b3f28345fa8a108b173ebc1718fb08b13124c2c145779dd6105477645759ef23dec5148a2b056115a659a828f0239159e08e8b34822f2cd45b88116815b1bfc52340ab815602b459a455f9d7a3b4a2adcf3305c23cd22aaca89149915367e8854c8aa316542be454f892615ea117c871045e283a16dc53f05b50b961728fda8a9b0b947ec453d8a7a2cfa2a5ca19142e2d322a4caeb15ca2d322a3c583172a15e22a2ca0b1826283a2a1c5930af915062cc81fb0afd05ce29f81728a7b0f245d183ca8a772a2452245398df6207c3b9876a8a6f1dcc3bb8b4c8a6b2cdc3a487550e7514ce7e285a71f8d14c646f8bcd11b914be0fd858485cb3f541728fd68a4f297c4498707148914863d987b10559146637f8a4c8a2f1d8c5ee87648a2723944738b4c89bb2d040fd84dc8a0b235c5fc88d489c712d45a044dd8b2a160226bc47906ad12d648689a9132112ce41487fe89632ce43d444af922e0ab2253ca5f0dfe129654488931489123e3d48b40891b) (ReplayFast.packedGroup 6 0xd6e13c85f485972cfc1658a6b06b614fc53848119042202c39c4809806e033c0c6870a900f2d042cc82010afd15062a08b40900b2d042da85791007081410182aa900305ac24847ff966e14740b087fd83562e2c0d647fb83ae076c15747f781220f123f8c2c90a3a0cba3f5c0a7010a1832341c7070d051f9e59b827902aa06b23f2c03903321c2a3f1c091167d1f864ed89dd05591f7e437872e8fbb22b44c34463933a118c59f47db933a2664288804306610b0615f82c10fb32cfc4cc86008cd33df433447619eaa3dba3afcf551ed10f9e7a38f1b07cd1d767788f048eb33b1c77047579d8e3b6a3aace9f1d691d4e0038e888ea339cc74446739ce63a3a1eec3dd0ce51d366ea8de88e9737546f747498cce36fa3a3cda91b7d1d166d48dc48b2f165c6cd43a9875235da3a1cd5f1aed1a8e1d48d708cdb357c6b843bb8cda0eec3b08f488cdb19b47ab43bb87760f9c3af8f1c87770eec3ae8f0687770eec3ac8ef287770eec3ab8edc87770eec3aa8ec887770dbc3a98eb686df0c6c3a88ea08637001c3518e8a800f0c6c1b783bb000e38ea18dc31b1ce90dbe3a1836f0e9a38023a1c6a50e9637aa352c66b0e92375a335c6670e8e3702333c6670e8a36aa333c5970e86367232dc00110e2237c45a88488b2f0efc3338d86877f0ea41df8d7285df0b3c00983fb05dd0ea61db83a91ac100ce007800d056a015417c803287070e0c47688f306f2196a2c5c77f03ce1a9229fc9bf10c50d764df89a080c714fc0314311862233ac1ae866b1a050ede18883b70b2e33b2299c58b0a651e562c587948f1b1e343ca47d79eee3e2a3eacf751f151f4e7bb8f888fa33dd47c447cf9e9e3d8a3e6cf4f1ec11f26788865e8f8f3ba477f47c59dce3bfa3e1cee91df91f067738efc8f7f3af476a47bd9d7e3b523ddce951d551ee674b8eaa8f6f3a5c75647b587c639fa33ac6751d010c5e6fa83168f5f37dc18b47ad9b9a37823d1cdcb1bc11e666e68de287af368c6da400b8016364a1dec00b1b210c461de8311198d0ef66618cda87373f7c1cd43b39fbe3f8a191c3231af50d7e1918d7880170c8c0058d7c864b0d7c6b143238f320ecc1eb83bd064a0c8c695479986be359a3cbc35f1ac90e6e7f0839a85cb3f4c17245339f8614ca3cacfc10a651b3e7df86ce8f1f3ef4367458b9f32162a3c6cf970b1519e67ca86788edb3e4c33c46699f2219a2336c7611e89197e791865e87d33c841f4455b9e3e156c3368f2c8ab7156c79d47618ebe1d8478c866d1e511d862ad8f368ebf3c0c3aeceef0eb33b643abcec50eab3acc3a9ce9d0ea33a1c351c31b1ce10f8e72083e28ceb390c1f143d39c7e0f4a1e0ce3d078119ce71c83ba8637001c33986751c6e0c6c72446758cea395a339c6731cc90c5e7038316877338141dc43ab9c060eaa1eecdff06dd001e3a683dd000e37f43518e0c800f001c70d474d9bce1d2e6e987499b7a1d1e6d387459b321d0e6c186679ade0efe1d48d5c876f34041ae43a98cd6199c1df83b71a4633fc1d446678cce353a335cce90b2f330c66b434b98ae0d2a1f7cc5506950e6e1f7839b0cd63fb21cdc39b1fe90fbe1f785970cd63faa2cbc39b1fe5162e2c58fad0b2e3e8a2c5c58b1f6d19e633c8fab0b2e3e8233cc58b1f6919a63348fa90b2e3e7a334c58b1f65197e32f866d1e61197e2ad8f3e87d30fa43368f2e87d3156c79e43e787ce19b479543e78ab63ce21f1c3e307ce0c6c72843e78cea397a1f1c6731cd90f4e1e983e30636393a1f1c6751cb90f4e3398e6a87830f041e9831b1c990f4e33a8e5a878319cc73443bb87760f0418d8e4a878319d472c43bb8ce6399a18bc31707761a8c70a43bb800e388a1dcc3e907721a8c70943b9800e38821d5c3e707561a8c70843ab800e387a1b7c3e306de1a8c707436f800e38721afc35f07a60c9469383ba86bf199c6a9435d86ba0f041dc83ab1a490d763338d5086970dbc32f866906be0d2c1ae86788c2f3c5c78a86171e2a118c78b4617933a2cfa240c9b909022cd2159c001066e01a430b82b28bf717ec59c414d85ae065c0b5814c8d173bac77686430d151d0600088a110e22122329c7710ca501fe167808500fd195e00086568e7f0b3c06280a300fd17ce02986390be516265a085930b11150e2a18b408e7b0b3c053807e8c1b0b3c30646238c462d022fecb3902d217f202bc05300ae2a243b1400980122c72182c2ff060a0d4214ac36d05290e865a083a1082d1cee2048b73080516064c48bd5132106c60a2816f097d06be59b81af170206c22becb410b022ed42be4117822e046a39cc7ff1675030e16e80c28e6716045a045798af22d022c1c58316811cc63a08b36878b0f1459f472f80022122394c2e31541178e002888c85cf0b9c2f1472592662cfa391c92f167d12164d7848482db1ba4598816c8e430004159471f92622cfa248c2d702990f0e1e18b3e878f0f1c59f43c987922cfa1e6c3cd167d0b86170849087970f2c59f470f859e01fa385c2b500650bc600282f08aa70b8c2a941b5836a2cda384c1af166d01ee001807a835706ac59b470383622cda0d9c1b3166d091e1238b388493092459c4245848a2ce2125c24b16711be639f8b368def1ce459b46f585ce2c4a366c00916391ac65608b40822b045459a411382262cd22bdc57b1681))) (q (ReplayFast.packedGroup 6 0x1c22084cb3b021227644f78193016e2cdc38a89dd044a20544e489e9076127be4ec8159092127a62088b3493bb2cec3cf49db950620724ecc9db016a08944ec8279166d276e59d879e93b302d459d8ab51506151c40c89c3915a22ac290481d91361462084c2d716761a7434d82ad021202d44f588ab0f3e089c112827904ea02fc59b80fd090e2a0c28c89c282132cec34e82d70d360ab44e089d9016e2ad43cf87a90212089c59c80fd04a2121c4e1881d09760b343a049d982b212424eaca5f1499272e140822493870dfc230803f066110461b68823082114060488b3b0b92173c2ac85630ae2272c084850101f910464e18b3882131e7c3d48b390822093c084822893a7205401f80ee92c32cec1478960939702d44e58b3b0f3d272e1138225021a140407e49c99676271e37d82d8938b03dc01f82ae938702a412140f98d3e231c07c46f98df61be2463c697118d270634e84ae8d3326f401d863b055d032e0658699166926fe7418ea31d4a1a347378750937b2cd4090809f023103c6078807d01e5218e2808862937735fc6c081e703de0aba4dcc0a907fd26de3cb83231b1e363449587428e130b24284832e81cb06b40728708936708940758228934f18d42f749a1824a049c5a5496382e20aba499c8a50965153e5a085930a9d19fe284867e900f2d04499849f100e1822499cb410b321ccc2c181ff07f5201e1fd88069263085c10984ba876f0c441db812919c91dc634987050a0b18bc41d4489951e12243b885048f932cfc3e483c2925b2cfc04889630b4a1f265d783c48c2f16641e244b393621a5c4c3442f822e24f416dc463090210bc4c842d98d2e12ca031c2df0561017e03182db00be004416c43bb859a24b4397434b8c2e24cc498834b11720eec7b446c18c2e1f221f3c9330c2e0f9a334c6c10cd1156e30b855a8f2f24c43cb43dd91720f72003c93111720d2c0038e8e878322e41e046a592620d2c3528dee87a722e41e947b591721ed21afc93106bd0c96498832487530d2c49883a8864724c4191431b926222e41a5831a8ea70d2c49888b90ea51d26498834b0e9119ae498834b0cd50dbe1a5893111720dbc75a46a3869624c43514997869624c43528de88b2f24c41a58596877f24c41a583be876f24c41a583b6862324c41a583108ccf24c41a586671b890f5e00583d68f1b1b043c645338d8214ca3cac6c10f2919e636086788edb1b043b647cf92661f3a3e6c9330f990fa630b83e88cbf185c789865e931f24cc7a5498592663d324c0c123007a03e2033c1ad00ce06ca4bfc5c31bb925ee07b8b5f01e9230643888c092eb1c8c5f7871e92e32cd4064811892df051c15747ff966e010c13c87fe87073a641c18e9a92db00e441b496b8c6a2a3c46a49699b9e09bc6e84421883210845a5496785f60c041554963967e02442d283c292c31ea459c495d96761ea24adc34b12620efc37685c492af09e4078495586ca0d9c5a5494b914e25164d489929287024404986009283227449fc999131124f60798b6b01ed24e604582530459244e0b08912921316944844913808614740db47d78d823dcc48987d70f2a1db4497c2e50f1e1534497492d911e225415643bd94ae292a005c931077a24e46b68935125a002a49cc35f001524d60ef8d5892673d044f28f429263347c0b18d20925f3f941cd492d864a0c8a495c6ed1ab5249e59b80370a1623a60b081ac8097012c01a870a90ff23a443f412999fa04a467d46918d221a54156492580aa2482491ca8911a9248601b870a809300d4024870a91bb295c46e451994be14623b8c87105591d963b886dd0ec9246e08282ae8db71dc436d834c8103026404049198a022d2a48ac7710561244e7c38f651ed92136426872e86bb0d7453849098122234247ecf6d1f01166e6e787e91ba112363768d8887df166c246431199aa0c421a5c3ef008a0d2a478ce771d191e2e6bf878b1b01077e6bf81df1b0123be77584251dd9239e59b82af0ff600f40da48e59eb23db2471cb350152044a46eca5f0a3e230c59b48d79b4a36b2468c1610449233e2ca8584919b046c31d843e918f048c59a47ed9b9e1fb46e845eb9dd617ac77648c382c21302460c84f0e5d22fe04e80c2917338cc1668e3491530114079488d8c6a2cd2445cee31df10206040870e91130164404488794a629745a6488595060baa441c8771502237a440cdad1b8521fe3158a8911b521f630f82ac8c3b18740f1487b8b3215ea434c50b0819218e29184fe90c31b1c3748a0890bf15e42da8b3890bb033406782aa90af215c3a048598a22010c1974853848e2e24124484b855a1c440f142a185420a8c52241b5966e1c245c181b490932d042da8318908f2a3c1754845966e14440b08845032a06b2422cb370a22058415e88430359093659c825102d20932388c7110e1a0ab2421c1930555210623a80c90899081e46a88d904e6081a41fc7050e020ab241ec4490eee1dcc2a4483b8c3e078a1adc03706b51fae1cc80cd0fd520e63898a89148120de1988ba1066920d659c82530142091a419c9d113a60ab2417c8510e5d20b642787408beb27442fa482784fe2d2a410c2ab0c52053240ec8510e81206e59b81db008206ba126cb3904962ddc12648198e0e296452646e185fe033c3f245f590aa1d0229fc4950dc1) (q (ReplayFast.packedGroup 6 0x1ef43e186c10f9e3f342b78fbb07ce2cec01c83fd05ae21c451843e78d3a1a6c53b8389167e3b043ab875d00720f9c1fe8a8505ae3e34518819b140e2a6a54ec11902360db431c8b6511090e0674c83811d352a6e2e3872e833718dc42a872e8313066c0c4811886fb3a6c1be8e9895332cdc59d869f08c603dc54a86f31bca25a46d28cbf19f6356466a869719ce256c3a3874d07ba1d4454c8a8b1d052a666ac8b371ada1bb418d4a979d322eb474d4a9588c639bc4cc832b078505d674c8e9b02ea0e045a54a938eba0f9a548c3eb1dad2a1e59d869d0d362a1a545cb3508f6016c08d4a87967622ac15687a4950b3d6c3eb4a7f8aae15b42f3809504f2089253bc90514ed29e606a8a7787122cfa538c8ab05d129be59d83b106da2fb41244a6d87122cfa2edc89d0bb5299e5a0857b17661cca46cc9b10c6a2362532c69d0d36171a356cb3513621ab2531c71b13c62902530ca1b055a22ac4c3435595020d5208eca83023a2902528c14b055d293e11280950455291e59c8db90d7628d66e18dd8876f33541db4a33807a076c0db48bf887e22fa2fcc2510bf10d6e22a80cf06b5286e485890f0559286601c832e942f2cec29049198a0e2462501c0e901da1a9c21f46a19bbe1a846dc8dc28baf266448089410bae0ab24e0c3890b6a17fa49fcaed0c451fbe480893e8dfb12044d8803a8b37166c3f682b08d931bf430d46b382aa06da343c28105b30b6459d45a39ef23dec32785a28c1f1acc4c3456b86662e7c19844df8a12180a265c50909bd04f6052870e81d7031406382aa801315bc2b885630ad615642e785c916761754075860f00122adc09e8a030d2e2cd434d82d70d3a0ab426544e989a60abc51484e889972ad4439417788be2d2a09ecab70a122cec3cf87a902ee286c59c815903ca13042f382c50996134412782af169600fc22f837b027a0b8419884810d0d002630786c900111a0635386808d93302c3648b3b1506206445688ab0a411b260aa8b368d031b241574239930a3d72004c56f0ab203ac16b8b3b0ac600244e086970d3a1a6c5018b350fc20ab443940098c1e03ac2ea856f0ab215ac2b18571155e2adc11c84fb001108e659b82791479002659d86fb0f522ce43cf85e70f660b5c2488239142e286400483b1103e20ac3408481080a27ca340c98d0d0228d2004c79f0fde272c405881301222cfc5198681151a0022519c481146528f659b819313a5286e55a8ab70fc628e434b869d14062cd4290889714361cba3f1c9990fc6288251cc5d7131222742904a378122181a51ac463167e02441e44a3388da1012518c69d0d360ab2163cb3f058e0f1a516c09101261f62512c11316f20452510c46313320f22307c9df0c1d287e3bc84488c1f15bc2b18559167603ac16b860f13821a5c59a869d0d36280c16b82ad143622ac3974a1b90ea1cee43c873a90e72284397886f10e61cea501c69d05ae1a6c15682cd078e21540ac8a068cc310145d284028c1f198430780eb1676158c2b78aaf0a42286c50184088bbf06cc03385de943b22842594a1b90ea28021e3cb3f079a2db41e346618902175459d82d70c1e1ecc33041778f3e1ea40bb4a15858e0aba307c0eb0baa158c2b78ab716760b5c3d48b390c1d28362318988940721e4500ca1317b22832307c1a913e6229c4c384b309022cd427bc0a908090d5e027811682ef280c59c410981522cd2075cab50c1e285450085d502122cfc4808b3b0ab215ac2b185710ade05dc45784f7130e26242408463060a12cc59a8357016a03ac3d44357892227742f386e912022cec3d48aaf0a422ce411c835682ef05dc05a86e9142a28042ea8109167e240459d85590ac615c42b7879f0f522abc29085e7167208e41ab49d3966e144450d460f966e064c02185110fcd03ae59d8b3913f602a4075863b0df61044157843f0762084c4e944df906e00fc3074357951e0d5c4538a09130e21e424083fe830b013c1574177943a2cec2b5857102b212444ee84df02122cfc2e485cf0ab2118c4cc85e7027606143d48b39143e093c157803f066205dc1bf8b4a943b17540848b3f120228041ac4a1582122cfc50a8a1c943f2ce42ac85711405000e001841f055d287642a81bd03861f8448087409437010c0d64a158ab228544f38109167e24043a04a1582b2281a301c2f70c0528062ac8109167e240459d869d05ae1a6c15684791401281e16681e49407054412885e6940317d43a082cd02b207924ffc04f023527d601f893c8a0302a425844e980060ac2273cb3f10aa2b3c2de413b828e052c3424109821213a40488b3b0ab215ac2b889f50212140404884e70b92173c230803f027603f40bc82c9067127f6164861893ef21d439749f58f3e27dc24349f386a226a4359c8a70cc104ee09d827501dd042628080910baa17242e785590ad6158c2b88109115e13dc4f98b3713ea121c59d89c908c200fc3598b3b02462cd42598ab68d67274c0778ab70966261c59a86fb16760ec455a87a9155e0db459c8275015203f412186b306fe1ba405a805d0a8e167c50f85528b6326a42d849c98d3e231c4e449fb9672092c5b8824693eb27d44fbc151092202fc11349f596761e7a4f9cb3b0f3e27c60aa89ef84f208924f4c46110b127660ac84ba905f225c41749c9807e118407b481588c2) (ReplayFast.packedGroup 6 0x2cfc4cc85bc96af1a2459a4b558cee251a5a9c8ab10312d465078bf714212d3e0ca819308b92d26032806d06652d1e0308031066524b659f82c91259018e20f895f00c52d1659b803d00ba06aa5a1c9df165d2cf659d879e96673a643248e9a96630eac6ec8dec95773a6455d8e9a965f20e459d44378196118c21b8358965b156c7ac4abf82ae12ea3d7c3c501360f321d5c8b907550f7645c83dc877322e41dc475391721eba18bc8b9062d0c6e45c831a86df22e43a942cb91720dba151caef157d0a0e15182830595018e03182ae870f0e1c1688720965726c4103458f8b1e0b9a594c491164f0ff424545dd913a1772592c201073e029403f4b238d6a3b5a46bcddd0d421aec46b4b218b4a089258fc46308ae11844c48901167d2a6e3158a9a963b1b743bd876a8f2335fc3c88d80843b18d4414821c91e73a644798e9a9637170c6ec45918b220b9a58cc8a70c66235258bca091816282a58ac99911222642274cf791ef628ac2744b139016204c5a644d78dc6135a588c62b0eea1d9a587c46313322162586c1b903521a744f94b0b8ee61ddc236498f800a0ac203ec07d131d2c2604580fa960f03a4076832e960b079428488318202130a1f3cb3b0f51095604583e6844f18b441840af815e092210cc253011608641f38229044e2cd2127c255049e2d2a581c09d136d23f67ac88fc960304844c7417788d205da57fc89b0fdd2bf645284b495f722941a74af5815211d41ff48b99bf60a046fc432391720c8c5788d7486470c8c6c64af19afe36045c88d6c871b3ac4757838d120a2cfa274cf7909d23dea35cc5a9159e0f2235bc6b70d720ac2113c6fb0d0d0436112810d044d2ba60488279044a2b9e5c98222889f113422c844f16952b8e28482bd065d187644e861c95bf226c4e68a8314ae2932349c195111d1a3e23080430d110bbe07582ee8b7716ec5a041dd8d1e1a4c15641d983ba07645a5407380fa1bcc03980c295af292c5f08a4095ab2cd423a803a959b356c3a18b371b12362c0ef8d6d0cd92b26427810b0e5d2b1677a8ef70d6a3b5c3ab4ac39506145a55fc6e71506282255ec091044926161c68901167d20c641882ea8f9f373c1358dd08f5b2d042ca8a668f331eb43cc8dcf1ba2371c6dd8b9b1b711f364cc89011325170654785c08cbf197c3e743c18cbe1f321d5c3ab07810d7e1af8d8c91730c8c6c747cf930a1f3a1f1c9851ebd0f4e1e988b907c63a02503c3d31cf91e061e98e7a8d1715dc59f85eb0f0a1e04345419b8386066a08ec1bd035222b408e4957838a27ac30582cd0e5d22fe01088be81ef048c07580f68a332a0c4ef8518924b118c54f4875838621d23fbcb3f0b4a1fda489c855140d230613c8912911f031c49246218c3e18844ab8b3690bf223c460485793a2215a416c5090a3a147c59b87070ca120463cf8b410f421e4c42f460d90222cea1c5c8ff105902261c587a90112029c59c40898f522ce4044860c8fcb0c0c3f242ef801a0bba542c05315092aee476864911e6018a364c61f0d9113a626a84e8957312541c382bf0cad25d64ba8b3e95671e9c59c45f591fe17d23a1c7970e852ac61c3840a955b2cd404e8118955322b445582ac954f2bb43584aa5968218242bd4aa382c22cda1f4cf0d07d12a8631a8762953f00e407b4a9d93be2d0243ac1bd11ee21d40cd4a9b8eea1da237acadf0de92a6625e84c302c6147c37b4a958932126c15546c1966a04645b2811a812b1b043e64027812a009c0b08b36950f1ba42fc89fa950b031c0c6892094ff0df41c08b4a94db0efc2cb85c503be35b24dbcb3502322d9c2b3407380e601dc114498f811619ea429c8a1114e19023dec9cd1502206233acef50ab7263c784855a84fb2cec010801907620db45f685fb013a2ce210cc09b04f901d60108019167217e404e8852804f1ef404a8027043215842ab856d16761c1c03a81870cea2ce248ac3f51dad1ef60138095043215842ab856d16761c1c13e475d90a62ce2013c5570ada1bcc2b6855700fa022c01346f3813602cc114407d80fa02bc114469f8eea2452013cbb514ee009c4c488ab115a19d459c8b3b0c81009e04a81590ada155c231808b004e1a7c3838b3a8d3f022c2b085570ada09f403a81870cea2ce2013c229015e03bc07a802707f919d601080190bf2028406146418f4e1e94156427d967602cc03c827c80eb2cec057807504fb08a413e8a6e87cf008400f80190bf222fa04acb3b0ada155c1f3809514fe2cdc59c8a4f0e0e061a246ca7706b2266453643e78aae15b401080190bf2179a0c4cadd0de9061e59d827d02eb0ec45f640958aae15b42f3856d0aae094c0578a7f0c822cec34b869f166a0254240811902360db431c8b65166e2ce459d86fb110902562ab856d0c8202bc59d86970d3e29fc1298b39166a2cdc3838a9d176a3c042b685570c7e3bac53b8eb116761bcc6f282531b7236946ca869f197e1a5c6738311136e36846d88dc714fe356459b8cd5015e33ec19283a9091a367c6d686a11be20ee41e989691b8637646f683ab078239f44ad87470e9a0f7473c8e93012a19041368265167208940c38a871322118c07b8a950ce63aa475d856115323a9475c8ed115223b8c77c8f0d07d226140c481750eaa3b3476f8ef51e12156c4c78f5f07ae1e8c18b86750f6e)))) (q (q (ReplayFast.packedGroup 6 0x3e622b832e8187030c59b827909de05844e940c3967618340fe8b4113be034c59c870709ca13642768a830f661ec444f8c2b1552305c5268b8714ba030c07c8b6b04ea09fc4998b35015205e459c8b35015209fc13a8b6b0b72067c23182db163e03b44c881170fea1b044d28639107905e635885a9158e22e40af8211140605e423182db163e264408b86c10fea26944d7863907ed05e65c3868502f22ce40cf8619033a108445f40f9818613642768a831682277c38387b30f62227c34284e518562aa460b8b8702de034c59c80f90d6216a403e86bf0c320abc23182db16922d1c2c081169263289459a460d96821e7a1fbc5370891067e59c80a90d0a05bc0bc806917de0fdc2fd801f117e067c21040f989b213b434284e51506305c5c3816f0e0e277c5268a5d14a62ce457285b912662cd458080a907ee118c5b08b1f1322179430685f9126203e2306c9fb0eba1ba429c43f7967201a45f782af018227ea061c70715062d044ef87b30f6213ac44f8c2b1552293452e8a5309b2139460b8b8701a62ce427684ef0fd6115c60d832f17de00e41fb8b6b01d2030c59c8aeb0b7230b434b860d180d030e3588c230b520d1c1558619089a1c8405083db0185301e2358c06985b2ce459a8475015227ec08b875d04921ba431c836d0ec530a62ce895487ef115c1978039170e2ce45f780690fd61a140b786c51852022c2d482af0d6203042dc8419048e0d1c155844d07ee1c82615ca831682277c38387b30f62227c0698b3909ca136427680cb18562aa460b8b1f170e0cbc5f780dd0d8930ae06d80d7065d227e52f889f149930a622b807d0c312f9e3058be6984f2d041c78b688d9b20ac3664c2596761ea2611c6b102b222e2610c24d0c89307e57286b086970d2c2a686690d9d170631a85c088330564248412d813e04b420c80c298372b945638c1a90cb2194426486790ce213260ec39708ae21024eac89313a9306e3d486b1177e2ce220bc397082d1b7636e8a2b16a1306622b8a18982f273440c45e39452178a604cd6d1811052e09c814a98131a8c6044c158c66078a3efc8550fbd24be33c892e98270e5c4244c0f91de0abc20fceeb083e3bb2605ca5711262932604c5c512561f5a603c5e51325000e7758eed11de000c2f5414f82ce053a0a5c14b0801301642d8600980716e42da862298031dfc3c382b084d7373c1358dd097ff055424841f395ee0d520f5c1eb03e61d9a43dcb41071e21ea5fec2dd05612fee0b088b897cb00d45f24b7586de1d52511ca23144e2d32476c8ed05612b861fe86568f1f1e3c2a64a6d9682161c2d6873292ff161c2c68b4a92b716a457084ba917316a456784ba8faf25fc5ba8a6c8bb317643eb438d92fe2dd44ad434b871a2dd44bf88b906951d561c68754800f25fc5ba88b9000d1a965ba897f0d491efe1c687be8abf0e342af43a996ea0ea21b7cb7512fe0dba3a4cb7512fe1d22335cb7512fe19aa351cb750d45265e5ba897f132d165e5ba897f0b2d0efe5ba83be86232dd418845c592fe1712333c97f16ea199a1ebc97f07ad002e4bf800b1b4636da172c5d905c915362ec854c97f30e3475c4bf792fe36825fac97f1b3d2fce1c68eba97e318e408b4bef866e01a40b785f897d70ba45264be7936a18bc46a45ab9682161c2d5858297cb011c3854b979682160c5cb857a868b0d1408b4be182ae12425efc1610b2a12ea095c28b02562ab25eec16709210c6e22b885883032d042c385830302130a165c97f071a2dd418d87550d420b2a497c5d90f2a24ba5edc5c31b7108ae081822a97b3376c6d2874697af2b3c0488b3e97ab18d4107820697a726c45e8c8a51315099e1338b4a8e971d2c1d54bcd8dd21d8a0d6c51d03592c860ac8b20934f2cd44d889a6979705c408382ae94a302c40368a5097930fc441b4b2b841e2caa5e3c85b16b1053e0a78490978b14741964bb982c22c82350ce83152d17662ec8fcd15f23f3a2ecc5d9167109be6e486a084d709bc13582ae9003055c400497f9b2a07f23d5cb391b76371c4bf41fd96761eac0fe8b388a9f2d042ea838f0a9d1c8e39187ac808301041984b9f96760ec45cf8bb896c72d045b18578970f130c5c384be978717e43624bc180d60aba596cf6d1dea2cb25dfc5b516c92ee64148b34976f01043014baf84723dc25d6c8a1114e0ab25d4cba916812eae5a08595091613040ac83fc9753124c5d2cb410b6a150a5d1c045065d2e7e20883b0973b118450c46d58e261b525bbc46116ed2e6e16481e4908706544214b998e9a0f725cac2af007e137a5c8c2c90b26130a5bbc03f0671280631988da8813101c5bb8408853309cc14c8a00971b121c1c483ce84bf373c12f8dd0970b16541154b8182c22e0214dc4930b2a230a13dc27b053628025c0c279127124b6230892c96ff056c0db4b7d96ea2cd46738129077d2dee2da86c6829b05640a643b7876e2dd665f80cb19810a1e6d78dc316350906120828714012dce31a89b511c12dc64cc810b0b012dbe3c08e9096db20ac5a64b698b26124c2a78b970b05230e28588c2913f226444f82ac96cf058457445418b6a0e242cc848b177a1502053c0a707fd2d9624985d5072e233a5b1cbbb0afd2d763cd879d05592d6e24987ac8e471eac59d426587e209944aa464b967e192c601872296b3) (q (ReplayFast.packedGroup 6 0x2bdc43b8b16979f013c03d4b599b4a36b43a28c4095933b9477c47b588ea1b0605486c08e4b1a6c61846a59b4a19ac5cc8bdb132d09c64cc8b59179e1c92132c24f06f61a92131c26504c62552133cdcf1ba209c4133458b8b1635fa02fc63910f2017a177c013002a0bba3a9c897038a2b221e9c75307a50c5e18b83d287670c5c3da42e585ca0eca3dfcbf30f7d2fde5f98ed097eb2fcc767435f86be2fda191c32317ed0ee66f983b895f3362c5fa45b995f216e459c4b2996522d02312c1fb0c492a6628d8a98926f1c7449b4bbf8f262cea565cacb1681116622c8b3e968f2d1c59f43f787ee2cea570ca8115c11f7e47b87de96f72dec59c4b6996d22d022a0c54116812c960fd8bbe833706f40cd49578386255a45fc01f117d0eee0e181c50775146624d851885cf172c1734033818e00ca575c0c516490e1e15b8386912b1e4c59d4771912a1dc2143c28715d52f2e0598bca8e9300f409181db009a01ea1eec74907b92b6e26684cf087d24de31988859046221245ac8b515b624da618c99912892c7659a89a112e10d5e59a812306ad288e40f8b1c8dcb021439f431f94463dea0f9c5950af5063621f831e812f1b940f94083812e020a0c5c18d03160aaa4cbc99707b921d643a82e8980b30147bc4af3914a2902508c3a514211b3657986cc9423117454a85188a4b2cec54187130a4a2d044ef89c31481149659b8b3b114a149441c412b82562cd2143ca11050d1a9661885f887571a941d54c4d9352220a5f3c87717cd312e4d6883c91a31654468474d8b8a1d123a4c7490b861d32624c99911362642565cacb0d612d7e02382ae8e0706cc5af8702959b2b345fa4bf99d4a2fe2621c69b15512e0e73b8c42942319646ec413399fa04cc67d451b89862e0c25e4471932a26944c842df966a02a4277863905bd1166331896512e90b7e1ff869910f20b7c23888da85cf146c2c68459050a0b9a368c5c70da1196635d8dba8aeb28441ee44d39ef23dec2ba84d509a61962623ca25166913be2778b348a33062c28c4c45851e044a512c0a9051e289258dcb1b167117661f482390bb12eee4528c0c87c70f8c7b84a1197de1d3225cc4bf177612e2479c54b142123b674c8e9b11e623b254bc87112d526fe5fc8a97137d310e7468c3698832bac2e18dd88847266444d89888837106c2118b4a835b2cdc02181ac987f147c5c34c3d9be20ee2031c42500c52e160b08b84987736245fa4c0d948a3034520458b8b163602053c39f014d30e601383f0986f3a8c5fc4c3581160fc22a8c1fb0b6a1542619c99914620d62506c0f9141a0cba618c375049d30be33685c4985b07fc10082aa8cc301dc05986609857120421e8990877b224c1de4b9397260912611cb3903ee306e0b586c6980b13647bd40d181a204f2600c5c51b5d2fbe2e2874697b3030412346cf9dd63bb447780628a9b1b3c2a646258b6a18923aac75115761d525e6ce791d19018e4b2806296c32f341234b539dbe2d267518bf91d9508ce119823507fd2d1e5678c0488572594215459b84d600142cd4b2f9afe36044dd82dd18012bae6d78db9148e370c5ec4a039dbe19d245ccded07551c3e2e28daf1b85020e041870e8ddf02a4377455193ca277c2a84827914a2cba400c5a116951b6e16a87208c4b2a54467452b8b2a058428e8a95097514964f289cd09cb14745ef44d989a6135415743bd939a2a041de43f990461b6a146c275104d08661b6882308222ce45c980a9048905e65188afa818718ac3b3405789ca136427684eb01862cec10c88b900ae08644cc88a5167614ac29280c309ca136427684eb15062b844008c1714ca189441e8397090226c459a80c902f20a34092897101fe0294029889f06320aac1fc872091732cdc5438999114a2a0c5ef89cd18161c6c518883d131226c460e8b34843313ac10c8b39167613945014615813e1b0210cc4d909da1a1402b88a51676030c27284eb150607ec2da821903f62efa10cc4b3166a02a414787e51172305c59b8859161e09e421b89910c2a08623f2c053018e1f92572c1dd055a18bc0f14ae193be2002543c9e110bd200638389d48a33080c40040579676030c27284d909d6146402b4a3b95c20aaa28cc71315be226c5ef8595166e146453381fc80af2cec02b8b3909ca13ac5014033807200ca501c7a90e4513be0548a2484332cd424089a9023210fc528821880af015c0618b3b09ca13ac0fd87ad0f3d015e02b827909de280c276805706362c3c59d8a8309b213940618bdf182e22b43128b5303f613ac29087ac940705844e942198272100202bc0c303f616d426c84ed0d0a2cec27284eb15062cdc02b836d104620a459a80a9049209444528c17170e22e40b78bef018e10fc5014057966e030c0fd85b509b213b43428b3b0e26139427784eb150608640658697166a229460b8b87117205bc01c870b0c722d1c02b8847150d086659b80c303f616d459d871309ca136427684eb1506229460b87ad0b2a2c7c10c861894070b6c08c49d980721c2a45cc89f07fa233a312ca3b14ca262230fc9a9114a26422c8c27f08d2164230ec6250c3914d630f85351075227e2ca89d8907b266444d8992889f0ab43ce43f790522fa41d8436f86de1af43aa419f88b20b9a0cec7510ea9060642789f682f30e5c23a8181089d) (ReplayFast.packedGroup 6 0x1b8459c430784c6012c0698b39029a0c1c37045078cf601ca0cfc5070b9a09fc0cf464782c227ba2c8c9051202319a2bdc7b10bad098e1318b350926012c28487e518e2227c627457982b2179a131c9a303fa124c025852d0af2241434b839704c620343c9879b0f3a2ce4330893f0a121c1c34284ff15520d941b483630b9e17242b08a0d076200e41b6864707f9098e34b8579134607f4249804b0a5a16542bd85950a5a15e41cb8697120a268c0fe849300961644284850d0e0e13fc2e7818704c515ee59c867b0af614243428c3909fd191e0b586468cc326642ed85808af70e5c34b8905084515e60fe8493009615ec40687930f361e742bc8b390d2e20442ea85c90cc2176c5b882b50e0a3102330c93f0a121c1c34280db07620d941b4836306da16d4323816907e2028433082488af7268c0fe8493009614b42ca86970af61a5c2ca8493133230a45f68c290b221e94085877097db2ce461a8c668af715ec284850d04ea1c1c34284ff030e17542e78b3912aa16b4635848a8af31e4c59c85cf0b6615e22bdc50d0b2a14240fe849304c62fb42e78b390f5215ea4d1c19703320ff44d14c418d2e05d459c86971332124c6148beb186b2adc51c49a389f616540fe8493134615ea614c59503fa124c2ea857b0f522c9459c44b9818202ec25c4831906212ea041c0830555305e47a8c40810730b407580829347124c2968c168a97268c2a542638d0a098c2f386c502be30d2385c0c70e15305e60b81fd0b2a124c0cc819712ba315c59c4c178a1213fa5f6c67b0a121a141b4836300e50c1e1ca83069517157c3e0493f8a060d9c342450d8b9214323b7c48108ee0352131c36306d2098a2d7c599012211841fd83ce813302643ae44a1831e1fec0ea44738d260aaa131c26904c50a362d9848306e1051634f876e82230a0449f407f985a07ca025c2f700fe012c0698c75167101665a0879e809701fc0258b410d2e1ec43d981ba80970a3425184a1092e11cc2d78b39022201fc29687eb10ba14fc1948059009605142fc82910bce07f2332caa9182d16be03f80d2851b2a2c1468c7485232d043cf428d97da1a5c03f8b410f621ecc0dd424d8bf209341578645011616dc2d7828d0d890a2634b836d05220a2439c82810cca168461446658d2e12cc1ac88910cc901ce2fc8073055d2fb6545814d057a1b820a6c1f702992d4e155862902991b863f586e105552a2e03f8b3901a528d612882531729272e2ad8b531de924fe57389ca91f32d0447c893e8657294c52643278cc20aba12cc25912a906ee4d88bad01a906365d6834e81b726b434b80d50f362aa203fc49300fe036c51a84f90f59036e6378b35031a031c06480cb18ea2ce4575847b0b2a124c02d852d028a0af4383832901d630b40c382d7083205640b280db0e0e266444d84231316042c469883a81b72fb406583b10f26272c52780db17290636249807f031a28d427c87ac831b31bc59a8aeb08f6124c02d852d028a0af43f28329185a0aac20c8165031a10fc0dd8a8b04da0c7404f8b95055e0c9c03d4329833231a2190c80d13950c7618e8321127909b6194832b127909a61368269055d31d659a805b051e31b2170c12705c1099e1c0826698e72aa44c94073811601ca637c49318dd31c645287bc98df31c42ea807f18dd31c64d8893318e2240c34b80d50f4a2aa2638cb3900fe2414249859518cd199623186650cf62e52637c1fd0f59319e0fd85b5091528d60ff8201061117766d68a35117116463d28697128217745b8440d8a221032286c50d0b212fae0fd8595029a2c9a19ec82506792c9e2da8b26831b2cd40a2818c86c3057c2f381070981051609b814506c12c0e59a8121160519ee1288bea80ff319c3d48b3512c22ce459a805b18d901c607582ab00fe01c44d9843f0cf531b659a847b09dd319e6338c6b920224ca634c1970555319e22b830b0baa319c0888573093e2174239844c98cf0c2c2ea86e10a5a2e8415e84ff032e257415587eb16712fae0af85e68dc301643704a579126295c4e68bea98cb1a5c5e94c6393ce217a556cb3502422ab2630cb3501922cd414780a908ea1a621dccdd907711b4617486d098bf27945204b7d99aa2df262ec01b003200744734c5b9d4e1efa35dcb990d761a92346c68d1cdd23a659b827913a50c1e18386da8b171fb44b4858a911b0bfc60e4785838e17aa228c4510f0a19f2356c27911d10e6e44686ac833f16840cf42e585ca0e6a625c6971895316604f811a98af16d41fe85848af307f43cf857884cf099c5cc4c1b872e306a32cc74b0cb20eaa62ac635041d306e23a84f68b7f1a5c2df4bf3890213da595cb35105226c45954a3b940e3a4239fc45f049d163e102873e850b0a142c7483387fa04f2292c6091475015e02b8524905f20cc41782ac90ab16641c4852e89ef16d427b47df967216d41018c1a85d71c4417582ac8bc326a458685e10fc21f7c15642eb8c66208c17548498d3a1a6c518883310aa27da18dc2ff06350c6618c88490b722ce43738b16948f1b9c5f940a78b6a029a0f5c1eb05611df652388b88d6f33f435b8cfa8ef71dec3be8b4c98a70c443364c519d4e2fd25c1cb831d950d162cc809104510d061a08344989f2bac51d4bd99672313c2fc8bd9055d313e0b882d3080131064d48b1497e7))) (q (ReplayFast.packedGroup 6 0x219209cc03f024603ca07ec63b16be233204dc287117101d603a85d516762adc2b7809b00021ecc3d887a9146227cc3078bf31671026e3f2813880eb1f9403a809b001208a415e8bbd0ade175459d8ab70ac615c407e846306b204f207ecb3b177a15bc2b18571027a01d42ea8b3b04422cfc5de8b6b0ade0bf4390814101362adc2b1857112c203f411582fd01ae2b8a115c7a90bfa189c1574229810a0aaa09ec2fd045101d62ea8b3b04422cfc5de8ab70ade15642b18571027a258407e835908c60a8c1158075057a098417e86f301ba2b8a130c2650f5217f203acb3b06b2118c4b082b3028e1ea403a826085670bf459d835908c625843908141056601d44ae42b38f520982151c7e5027109965de856f05fa175455b8221167e0d6423180fd0a120aca130c5fd087e2712115cb3b0f3d04e659d8bbd0ade15c43d4813916721b94410413d96761f942b785630ae21a74065813d0f52148403a800104c108a634b80cb057a1c841ed83e50f521a62110c0791569043677b855a81ef2eb4259407980f203dc59a806f166e15642b88b3b0df60b64048832081fb26641ac40f78ab201e45cd857116761e7c2f38091021a02442b78559167617542e485cf0f661ec43d48bad1672163c128807d04a6002422580f70bc208841da848701fa140c5bb42218ade163c2308ab70ab213dc1e78c2b057630e415540f788c20f1415d858f07920f141558147055e00d407b421188c60d6209dc2c91609027e13e82810de501e603c856f0122156423082c9078901e603c809e82732cec3d48b390ade158c2b886e50556002405a825313f5027e59d87a90f621ecc55b85d5175a12cc59a809f167215bc2ea8b3b156e12cc59a80910b1e158c2b881bd027208444fd8871016a1d4c155803906061184384409f8a4228c415a8b0d013d04e659d8ab70baa287459a8221027204ea110cb3b156e175450e8b35114215bc2ac872f059a118409c8b0f079d04ee59d8ab70baa287459a88a1038a088443788728273118401c868880f301e40378b3702760afc00085590ae22cec2e485cf0baa04e459d869d0002148209cc2fd0f3e1ecc3d4857b107e2ce41d8850905020244114807d0d0901e65de85d5167615c42b185590ade2adc09d836d057e005c008807916761fd203cc2fd06b21c8423189990e1200fc28483370272208c4ee8b390cf616bc2fd8079056504ee15f856f0ab2024423083c480e32cd407582ab00a603fa037c5710ab222fc0b0806f157a2cfa037c8bf0ab215c432388bf00e20a6c5de850b17be05244dc85590ae20d8404582af010a210c4dc8019001208ac5de80710a162f7c1668303006a05842858279036e01bc09d422b810a0aaa09dc9010fb6250c555407d84a2094c132837706fe0aba038cc77137201c445f85590ae2002404589f080e301c4575844a80e301c4575884280e331dc4dc80eb18f2175463780430a2201c42b888bf0ab209e4115807d055e1a9c231813b18ee171459f89010ade158c59d82b506b21a6c3f088a515fa0b6c39d84f705462ce263ccaeb055501c645f827918ee26e42b785590ae2006400e800900e203ac0ca830317c931de59a8b3b0baa31dc59d87b30f622aa263bcab709652ede288801900362eda637c8bf0ab215c46378571117e09e44844c6f8c0e024c3234abd84f22af2439c56f0ac62cec04f8b0f10e628c2635c63911a90bbe34e869b095d027e04f856f0ab2158c2b885d505de2c3c155840500121204046898b01aa118c1e444af88f20ab4257874088e70fc43ed4309861211ca052c50b157d027e04f80a504c123364668b3498b32cd40908c5898d3055c0f24c4f912a2ce2587c57105de104c13048bf96761e7a177c0a505dd098600482aa84b722fc12d8261169526e64dc8b3f01222c3a371c6e30bb52c3e4dc8b3f0ade156458782bf167d2c3e23083c493730af458741bb92021ecc3d887a913e606ec3078b39166a12044dc467d903e20ac33e4c458dd21da234ccb35167202a4147893f0d312c3e59d85d5002e0054225890100022c3c1ac869d0a41310613c85f900e6056c2f34c39807203ac230892501ee10fc1618b8c982322443e64591920216445a04a439822290a24ec49d0cad30d64f28a8315ad288644d898b011a288246bcdad0f56372446b4c298dd21b9c1214a47951e291a5f6c9a9114a21dc46a4bdb966e142c0b087fb031e1c0a5b8c2c9079d199e3058ae4850f0edc3cb8d75187636bc333828704c52d66049808712e9026659c86290bf2026232cc66b0cb1185659a81210c29265e6dd8996863f0c7c7bc4b53966a028c62247038e062cda4f7c0850c8d26ee59a8ce702521a8a4d1c53f16a509164dd86ed166d030608380c1048924fe59c81690d8d249e054863a8ee3121c1e3474b817a040c12246ad8d5a2cda347cb3704f2249a2e2c09104f21a3a1d5c35913220c1e4508a308513335459a8ce702521a92115c15b045606da0c4c99b0311098e1db87971aea30ec33685c516b2369433583ab17b61d2a126c8430a2213fa025c2f704c60a4412682631682012c59a896100b631b2126c2631672034a025c707060e098c5a0890100961dc4284893f0d0a034c0fe836906ca0d8c59c828904991dc6183869704c62d0448084228dc32244618430784c60c1c24a849701a6) (q (ReplayFast.packedGroup 6 0x2cfc2cc848b8afe2ef424544d789ae12ba5afc481136224c20ddc1bb0e8d028659c80a100ee09222b2c9e50b7215944394b1984c2200a56fc71315bd1ee643b8a8f163103f607e8eea8f6f1edc3dc86a11d211c3631a8a8f0e1a1c4416ac9b110e22eb446a426188f602a416a82608cdb0edc33645cb8b9617445a54af5872e2bd258dcb1b11712d366ba8c3a9657042c58a4403826e100a593caa90b8e2a32590c2fd0e41105e2ea8416938f271c59d4b1d8b4a19ea58bc3031739160648283970b0103c607986a701e11d763ae8b60946f024c51b4b0f85162c72586cb410baa200c20b4afd95122294522478995122eea202cdc71bb901de03b80b308091e0e6bf8d810f061e245a6440d8c12103236bc7910dad2b96304885490b30aec42c498d88c22cfc231890113192b762d48bd70789292e54088a514950bc632482f083e307c446f43459506199211fc23f068904fe09f80ee85870d8c161456b967e02442cc856a95b7229441c4ad996821eca07ec0fd1dd92b065408af2957b22944a54aa7966e05840d64a8d8e262a0c5204a858c6a2caa1ddc9e710e20eea4a3c80d01222c82437ca5f128d1fc623080430fe117be5a089df10dd087645283e482a7054c5ee41eb843a07aa1cdc0ab0152083e59a88290d2e0e6a0fac20f0bde07d41584335967205ac5bd42c385860cd2535c43508c60eaa52bc0c90196261a521c159002e30b42ca8a4e925b24b459f435390520db441183531671288e54a82ab07fa1b6e15e86da90a3214459b4a0b821630ca4a7c2cd06351c160d485db0e0906064f08180928f226c4e84105820a2f02337c66f129e251a4f9caf710ee282a4f8c1fb0bcd274638383768d5f20941b986af115a0dda412c9e11156292a357c3730b8e2922056c509150602b233bcb350cee26b441286970d5d1b5e3c58bfd048903c607886d7106d271656d89a0815b147428f80ad166d18de31b88188807103c20149b9935223d4624499f951218dc605496f809a03fa4b0c2ff049925661898a84828b1b9c0a24953855614fc5f0483b915e224428880430d4d155645285548e2f2a0c19d45718a3e14241bb409f921a26a4453883b1326277c04f4305819224f204fc83b013e229c38b894b060a118c43b89a91502293428f86330ae1252e4ef8a811481023e59f8385011d22f65c982428ae3235447081e306d615c241dc69d167520862bb8ef4813f2cec453890d0d3a252c410871d013e2cd459f846301222c3406486210c35027e43b81bd035206e457288bd013d1f8e0fe879f0fad1c16382883a882b10543f140df81ae037c1e2492f8b722c5a484c9b118210756147805b03a91f5e13c890883af2cdc0ae81d70e0506ee1db81ba871b0e343eb8b3683e707cc5a0491b8df60cec5118b6c8d6f074c0e881290d6e2cd23f6c5c30fda2ce2316c2ad0c5a212a483c2f7174517fe00485fe86bf0d7c6bf8323064a356c6ac8b8f1b01233659f8461133d196628f8a6a8133005404c42638cb2098a424cbeb16811c9647a88488ccf23ec392459785d2199a143c597050d026e2cb809a80ff01fc5a048bf964e2d022acc1a90ab1023e0478b3e8177274405d46e191ea1b82232cc6716810cf619e8b34881b0bdc206428588ca0a12366ca8d0d9922263c98b3a830323dc0c0487b978e2cfa1dac3b5167521ce5608b4085470e4c151449d873a12720a6c497029905d60ba8b3a861b0c3444446e5920e318a349c1f90dc90c3e187869290df2a9c5a04869803a0064122485180861f9a377c6ef16691b063608b34900b2cd414787fc8af72a0460544419502295a138c271167d06ce260857b03650c0617f88af08822cec41c8301088e0bec54487130bd2277c402482191ea30c23fecb3501522b523f0c7fd166d15ae2b58b3e8ea70b344a1473b8f522d02384cb3b16b91bce5ae8b3a8d332b6456e8b4c837730240dd4669858a1862313cb41185a21ea2fecf811f7224ba2f0c49310d116be0b085a515ce2ee22bdc067123515c602283308adf2cfc16487f68ad70aec1e244ab895a057425583c70f5e258a2b1cb3f08aa021c2b1897b079202c44b74563967e115404383c48ab32a045f345038a2215aa27bc8f5189512d601f832c87cb1a5c4d880d487b72a045328af2876b0ec45f4437f966e09e40b086ad171606aa1bbca431489023e047841307910ace0fe87a90f3e184c59c42a3810e163a132ca81114a2b5a130c01700220ff42da83fe8457120423a898a845330ec3768acc84431c5459d41bb9ada2cdc6ac86ed185d03f64a98959169902ee42889f6813f2a3c5b94079966a049c2378118801317540048b35156e24cc59d40759506277c40e406f967217e415785e7017627ea004c009167e2ad403c400980de2cdc03a89dd0baa2adc1ac846316761bec2b785590ac615c42e485cf13322bac55a8aaf0f661ec43d481bb031a183c59c8879090202a4202809f0012112c5478a090dd227ec03e84ca80eb2cec2808221156e17543d88a3118c617d42848bbd0ab20bbc1668b0500021a6c5d68697019615bc2b1807515d6227c22582ab0c32118c16d84b501f9088659d869d0d3611e403c8b3e827b1d7c334407585ba008400f801916761a6c34e806f166e01d437d8ab70ac615c46128645106a0db4374834d156a1ec4290869f175a) (ReplayFast.packedGroup 6 0x10ce457846308662622028c1db00a201ea44fce77144520862c98b968ec718e43b147f784f205842858673831e28ca2ffcb35025233546738de5166e1bb46ac828907ba22546dd440788022ecc20340af86da208c05789b68a870e2424985ff0a8514065fa8b3e87f31bec1fc44679cf219ca16ac50b17bd02b6233887113ce0b540e18b3b037a0714257838b0f5222842fa80ad014a2c7c28082cd09262a3c3fb86e9167216d40fe824313f62bac286889f052620823fbca09155d119e59d80a5038a06f459f84670712070c25782cd0fed208622584ca85ab2a3c0e18b350c6a0b5219ac335104130be7658ecd033a3b0c4cc8e6e8e7b17544c341f983f21cf2500ca8f1401304659b850b00cd206e59b818f0a22206a54dcc5b15361efa605c2af07e22fe25b6c3b716da356a5fcc45717f1302613c80430a3a03c2588cd6d16212fbe36b8bee95f331445428a9b8d423a3223bcb3508ee0d5a291c5230aa520e62848838899f0d8c54d43ef84ba133c1f7483986c60cce162833282c7058c369859317350bb61768838899701f42654af1968207ec2bd48018b3a20024b7cb35024625ba302cb3f02161812336c60b15ad0ede1db8c3b15f22bc43364bff96761c4c1fb4bfd8b5a16cc4aa4bf9807e20da5fbc36d105213ba5d0cb99048a2fba45cc74d166222e42e18ba097eb11543fb4bf3987624d41884beb97de24d43a3494d8b4a2ba23b1c05b0ec51dee5e589fa88a325343bd84508e572cec37d83b10e561daa36cc6d90d3d2dee23f8b7a97d3175406a4bc79352243c4c34ba19b722fba2d3c48108ea1bc2127cb4b049e169a25ec4c1174212f25c8cb3b0f51258e5c8883112c52d8659c8dbb0b86370c1dc4b5b985a15ea491c8a5124516464808b410b2a164244bcb350d2e225a188c31118762be45788c52962328646ba8af916da356c6294add8e8630043768d5a959b0f5c58843a994320ea2542cea917e9281e7548bf68f7f3aa43df47b7940e1eda521ca071d251e063c087b694471e0474948b99bb622e21afc35f1b6127de1af8db280170d7c0054323864636c242fc3231b651d16191800a871b0e343a24747871a1d1a3a1c38d1b5d0ede1db87428f2f0edc3cb431186221d0a06dc79d01b5051637d81448aff15fc5a042d5838a0b52175c7a70f4a0baa316c64116750a1e17c8a2283bb0774316409980320262131c28704c5199e4488666832f278442f4151832e05423f4c1930fd127064e08ba8882f105c5a049478502251a4c6c79f16811b6e5678adc85e70bcc36d470588ae26322bdcb5b1681122e4e6857a837306e43824205968216d4102839f091503461cc80d093df122c5a0452b802214aa44cc00f1485060644c81808ab306e42ac4897950a2cd218bc9ad1436264a114ccd504520edc18b8acd101a1bec16c4317876e1e5c1918de5062e1e4a114cde5076e1e5c19189ef04520c5c3c940bb912e242c05d49459122251218bc9f7062d22362ea888c944b11d45124b118f322d8218bc317162230f25b0cb61062d2c466d987aa8f131c4c3c44ac5967236ec2e187a294330c443cb43b39bca0ecc562800b14321e646d88da511292b1619183b70f2d101659c8dbb0b86101254dc2c50d0928666dd8b390016170c3d149f7801636cc3cc49ef966a339c09483a881f710fc07d48738ab2182c54085c7148119ae2d4859510e515ce335857282970b140a58332932f19245e248a3951e2a6a42fc8a313ed13fe285884309fd1c7e34d8a31155227da35dc1fb0cf50cee5478b1106760ac22c2c49b113d15ce35d899689072cd402d8b5286e3120c29483708abb00540068c2d13dd15360ad82af087e1c7a052c0a50d2e2cd2083c1070bcd0b1e1638b3e881f075c21f42c7881e0b1a052c0a50f51130e5ee81b2866b1d645624145951e208c0a242ef951e0baa052cb3914320cd45e38b3f15d616d434d869d08f207ec2c2839d0aba15cc4808697151e002406587b10fea1fe429082ef060e17d442f8867059a244c0528b0502b2142419d8b110556112c261854d05621a1416d82dd02de011a5f3c16f0d0916160048595092616124a9c84312a52f1e50c8389167216d40fd85fe866b286434b8be7066a2fa45758bc705552fa634e80010a412f9e0fd8b389433277c56d40a589262cdc02b80a5089609322a6c39f07fa112c50c413d827a15325eec1490975011e59a82af087e011c08b4bc78fca2cd2467c1fb119d0576078815d0fc12f060048290893f0b3442d831a82cb1a5c484415182a2059424f84908ee32cfc1c487708def011402186f690433b0c59f8759104107c60f888d4937f26fc61b49c1801227022c1cb41072e17542c14bbb80c201b408b4a7794ee26145a04b0d802e003c0098b410c122c325dcc8f50c3d1d4661b8bf90d421d422b5c56b167d2e8e5cc88690f22166a2b7cb3f08c215ba5c9c1c303522cec320452b802a14aa100c201185a14ae15e852a96ab2bdc5aa40d1802a004c06847e9893e2ffa309c2790c25095e3f4825716712e3e16282ae971716542324b7b85260dc22b5c4610ad52d1e091871f807a03ea300cb3f168e2b3c300464d967e193438f82cd17f52c2603e86c4929f04845844601929e18025b9c0430a22115c17f86a696db35b43768b4c96c3235c61e4911860230722bfc8f51222))))) (q (q (q (ReplayFast.packedGroup 6 0x103c2ea821c8a1f2cfc0fd89c0881f01dc5a08b350fca124c424879316710b865f78b98850b11bc1704071966a0a3c03841db8a1e0a120eac52d031e1d3c0b581d481b3175444883e480e32cfc1c48b35166e063c2858bed0b260b1c2078071057e1dc462e81db12de038406c478b854611842258859055516265a083890b111b4e40189c084b309641f843f78f161e4436940ed8e260fda028cb370a3a133c0eb804300a20fc447380ed106d1a0e4aa88368bd30e5c1c4821d167d01de3ff88f70f3e01dc59f8b4103f61e6c3ce84db13ca2e92124c9cd0d0501de3ff87070f3e2d04540880d11ee229456083db0bd20cd40fe879d0f2627841d885c706da0ad403b839700cd01de2da821d01aa2cd424080a90fbe24fc623824907fa013403b8927055d23ee06a869d165514ee389853a91ef222459c42fb85f603e2476ce831476234a028c3f100a20aba07cc0430a3a0af407c45c5966e11842e246b78d6e2aea238c8a508e1238e73c8e8d137d1f263468b7482bb2cdc22b80430602057212bcdd104ae373a0e9c02300422cca0e3c1c7039223b20dac1d303c223b206fc01900362cca06cc7c901be03640da48d398a21a341d0487596821e7a369c98f0489171602181d70592265a0c4c80f14aa06220f4c5c50da61e4c45285f516722cd431c8c47122207a2369c69717fd1786538887483d3120406a81e916b917162e28b370da6203459b8a590bc1171659f88d30b8a2cd2206c7e50819234e34b8bfe9193010c23082c90fe22e9c5e248c58d362f1a32ec65d11f625d20c8c5f703222cda42fca1116c51f2e5128b348e9b1d342ec47c78ea23b2a3d7cd7517e506460c883b48e9f0a8c18447458f3e2d021e6cb35051e238a1aacdbb079a2ce210fc8771502284c10f83548e330bd41b48bf88df30c34508466d8a322d4c155463d890226c447145f78e0e0ed22f0cb370e9e1be22b3cc0116c1150618585d50bc114f661b8a0689eb02c429e432b8e0e0caa08ac2c90b261eba043cb3f08c2021c08a43a19cee0e8226dca810cd9113e317844e87cf23dc0cb43cd980217da1e2cc010e990e865218af8869b29d45298a44866b2a0453142ed81d603fa10dc8c51192262a0f7c49b157d068659f82c90b260f32099c1fb0a81045659f82c90b260f12078cb35013a04842b3409b826e051c203406b8e26267a033cb8b16810196032803d166d0196452806b00ca019c54484e10a3e29143898b3a80cf019c27d8b4280cb01ac4528a89022a03c40358de500322cdc00e80650ff62a2445283e703de017459a8d5b0e3213ec7c68a41181a032c0648cd503fa0c94673831110be21a46b68c53180209bc61e87450f320f4c59a813301361edc26d8e7914862a6c7808f5116763eec544801b00322ccc5fb8ba5076a1d9c1a68b3f1d82369410d86330f962bec06a810b15f2170c6dd8ed711a626242118ee3000e3a0c73787c7186e30bc0ce8334822b019c270851f148a1c4c59d406b96760e8403288a503422cdc03387190032007403287fb1512229403581ef00ba03c459a82ed0c661d9c1b680a902290bb63d9852105da00040c980ea8743019445281a100ce03c459b8719003200743fd8a8907ce07bc02e8b35168202a45fb85b5069a07f439986e90f960e841238437042e1a2226dcde51ada1a941ee8bbf1b75068659b81a10a3e30445448a450e262cea1f3c9e50666019c26d851f0c790cce4f2871909ea29020d5c9e509b6147c328406580ca06aa078c02f006206ac032c51d166d00c602e806b022d00be0188065022d00b659b82ab10861a3a015cb5b168100a61f38b3b01e220a459a836d085e283459c81fb005a00ac014802f0a1a16d405480ff09de2fd4091847f00fa0ccc2fc40f1885e124c4f38a0d167216440fd859507ce14240168029005e0884078842f0926283459c81fb0b2a2cec0528b0681e30ed41d8867b050203c4231845706b12c1e27d8a66941b07f427d842f092616545c88a6693cf0f9c014802f102a2cfa1f3c42f07ce2cfc4f3842f1722124c27d872293cf2ce40fd89c087cf10bc4f383e703f9279e4f381fc8aeb2ce46dd85c30ae9279e5068999085e124c59d859113ce029451c4a0d96722e4427d857a87cf165424985d5164a299c59c83e693cf13ec2bd49178baa309a3f9c5950a0d1df63d588d7112a36922eec5c30bb917fe3768c010dda37942ad88950efa36ec2fbcdc30bb3170c598455b9b4a22e2199c50906650a2659b86ed1bca35642ff8c4f051111a659a847509dd10be15a8b4116761484110802f005200ac016855b184a1e7c16c8b390bb2228428489170f621ecc0fe8b35085e11a428482b505b60cbc16684ae88d3279c3a080a9059a044c1978685160e0a4c07384691611148e4aa85228bb3065459b807516810cd604a83348ab72cec5a08195166e00b4014802f056a14843d987b10fe617dc59f86e51682245c28488a1141a0b34257436b86d620da19acf51066a1d642ad8efb1eb2176258ac48108ea2c5261cc6b51dae3b7a618c11709610fde59d869707ed185e048861697eb0db44118248808f2cd4063804697db2cdc28581d697a72a045f64109890226c44d481090c75249e10e817901aa2cd42408926972f1a5c22a846317a5288e010801f00320a044068072887722bc240843b130d) (q (ReplayFast.packedGroup 6 0x187c52b80f114ca2674416816900a22cd4029815d00ee1f9447a89a9114a295c07c828f10ee2a04078805b053e124c025879317a618e43cd807715f629944168a8110ee2cd4147829f02f2036c00082cd100616d405482430ad21ba44638a0f09b22e1a0b4cb37031e010c0eb84df189a19243a48b8f1789057602880f900ee014c14f815d00962f4c31c87ca82bb2cdc2a08bd30c721f2a07ccb390f250146029807702f626b434b805101aa22ac4568b5c80a3014c03b817b09ee1a5c22b81970342147402182fb053e1e7c180851905ce03e4353883703020d9c18686f906ca0aac4018081181605a4028819700a601dc0bd84f70342147422b8043053e0c0435381810df20bec186880301f214641558081181605a434b87930bee0db4213405182ba01443c9827703222ff41b68811049609742e541a18342014c03b817b05ea2cdc22b870709ee229443b8a81066a0cbc56041a1966e1c1c03b817b0f3a229419a8872832f2ce43c9418b8b262dc20bdc07700a605ec63a8bd3114a0cd431c87cb15f6231434e8b2682f72ce43c940878b2627f2038cb35019211da029c07100a6124c3a24053810e2cdc59f8077053e164c0298697135a05ec0c588c911360a0c0cb8b3f00a61a5c03b829f135a021c59b818b1192226c141817b00e2126c24c845510ba06820cbc4131441062e0bd805300b601c414f849b0932021c59b8b3f032e2e5c1c7885d034105ee03b8053167e01c44f28087166e05ec36a88c882f71a5c4f28b370ab205ec540833514960c5c62683330a3e22ec2e24053810e01c414f849909362cd40758b37167e0b0c1518a950316014c49088af18ea01dc14f805b00e22a5415a89e5010e2cdc59f8197189a26a45408335149607bc50d865b117628c44c94197832e01da038c0ed043631d4038429f96821e7a141c38f14f1086e4448b3882f722bc44887f080e31e7c03b80710ab21a5c43b88a513522a0446f8087166e2cfc02d8b41050605ec34b88a51502021c59b8b3f00ee12cc3c88a63088e0c5c3f888bb104a2d720bdcc65118a065c53c85c70e362da452684f911761fc2038c79f010e01dc43b88a513522a0446f8bd30c722cdc59f805b1682086c0388b3516822cfc151859308aa0e3c17380c90f2207bc223843d0ba223ac40481170e9219b415f851b138a12ac0bd84ba80e301c40cb421b96721e4a0cbc877114a26a454088df17a6065c10d428396721e4a0cbc8a5118a2a0453188771352237c38e82e91436171c41281971322147c32d82a90505086e1ed83770542086c154829f117623341ae865883432cfc04684f512f5021e3cf808703422cfc5d481fc8343225459c4115926a2d32043cb3f16820e2402d8b3f10de11843838b4100ee068408a8087096a0be428f8377115a22ac5ae42f9859211842c982f8896b0b24230859310ee2a0445289a911be317c2b8883112c6192425a475f914a26a41ed8a7885f30be44b1803f06d20cb217cc2c909362a5417c8b9c8eb73b7c0e38b4885770c4449a82ba8e873d943ea46d19eb21b42392ce830f761a343c0471f8ebe3e0a11cc2390fa51b4611c8f728d573b9477d46659dc61f1232ecee31df50f5e1eb87a28017002c3cc46319f721e5230bcfb90f1d18467dd878c8c173eec3ca45e19f761e3a14ec987053a26222dbc48106da1aaa078cb0301e102be41480ae8b2f003441944519292114208ac115167d15fe32e8b3e8a97185c59f452d921a15fa04cc00d0131076e2e481da81db03b459d413382662d02259c9171681128645e8b38890716dc5bd444f8f262cea0a8c1ff02a10e361b5838c87cf07fc3f441b98d3a06e21b5c3b70e8503c655680f1090231aa197c9e10f3a182c4da8597089e01141b588e0830301dc3ce85591502171c1f3832f03021b421f3c79b09b50cbe22b8b3706021474021832f059a01dc2ac83e716b910a63bc8630881b203c52d86f48753021430842c396721e4a0f7c2c90b261fc428e81ef12cd0aee1d48c3a80b7016c45588ad16b903e628c80f910b9016e02d89cd151907a62af87c283b301143f040e781ce046202dc87500b62c9402d81d90baa21d20eccb3900ee26340f489a9067a016c446898c80b72b7c02d41898c720cf208ec69701962c0a02dc05b139a1e6c08e8b270f39036e34e8a1b0e3d016e02d8b390f25016e25987df00ee1e7c5a0866501b6173c2e4805b167e06242f0879c831301dc3cf8b41096619943ef80db0b9e172402d8b3f139a1e6c0ea8a830f36062403b83b50f3a207c415875b15522d442a580d483ab310c392405b851e016c3f2804305ee14b423089e90586140c3c582bb06ce0d940b581d509420764046842904b5036e33287df00ee1e7c5a084b3081a0a8c59f80db00ee1f7c3cf8b410cca12cc20682a3167e0314167848309021e6c554872501a91f7e0768b348e371a5c4d6871b147e1c7450d89868ccb2cdc3cd8a830cca1e72259c077148e208459f8c71166e1e7c5a08b3909661f943ef878a89671e6c03b8b35114a12cc2ac8a1a904301dc2fa879b02f10cf659a8697067911b62368c729023217c5a0479196820e3c410474f85922c5a287c00b158901de03b879e80e32cdc59a8519054601c2207ccd5137501de5a080770926143c20785e91021143e03b8b410f262ce428780771682) (ReplayFast.packedGroup 6 0x19e62f082e48cbb339c6b68de50a2a1972337cb491d320c54272466d96923a641c0829b09ca271418e4341966a115c0648341066119966f2837d0efa30f41d085ff19aa1a8a32ec28908cd196e59d89a914ae229c4508b5c826323c476b81308cb32cec3cf4651933a115c1ac435396761e7a063cb3b0f360d140d481c30e11015659d8055018e0d4a26fca9309bd18f65e686bd16910dae7378e831ada090c10d8c3d16de36ec59c825f18a21adc1b545eb8c72287a113cb3915061c4c559822681cf115c02182f51791030e2f5868b0185028e2c780a301cd15de4cc890d14622512229c453161511f6045812112f50dce2bb88e483930b6c07941318c7a072409842459dae222c32e88ef083e3b7c122837280f302a403c425d936218d454b896b10d61a4423e825d03e90ac634e869b0561182e1ed8afa81e31a5c4d6879d0f3603c453045d993b6299421143e391ca15642cb83e289d33b7c7a884f70d56025427445159b762ce430585d887ef14c41fb88da84833c040f48ac90481098e091865082d33b7c7608b3f1e0213dc355809507d205a45d786750faa3bac77688ef0a2a259413182e48483025412041319dae3b0459f888b0cba04c436743278c760c9a328c03f06d22f3a327c44b0d01192653e872885970b2c59a463d9d820e844788ec1167e222c32e875b0bd5130e28581610986230a1b5c2431ada1a8c1b5463191ea264230bcce7162235b44dd836b86d624ac3874611966a26c462a42cb98b20b2c4de4227844e171a2bbced70aee280a305cb111ada2cdc6ac86ed18a61c3a2b3cac918721aaa2adc09f08f106d63dd878103a606d436b856687ff17841ff855a8bfb14fc2b4c84302a5137e3688f650ad10b867418a3b09bd095e12b89cb03a606d42fe82e08b172d242fe8b98832f2a040cb45698a361f542b4858b05c9097e61e825e821b3b041518edf0219162e30b855b1f02162c38f45f1914a26bc06a409b813617ea15bc5e102bb19d447e815c84bf23b412f82b68b1717c47a8400b86be002a1bec58b13ed099e29e837d04cd17f60e980df04d517de44c82ae84cf14f4133849a82d30fa40b4410d9d8204322f1c9ab0d9917462da80a914dd0ac63cd8b26843f087c15841698cbe05a227ac9a90f71137e74184df09ea171634688f089373a0c5e6849a8a8308e4368854084831f441f485c4838b1b7412082b0834327340e281a08b8b2ebc2a0c5150a820f8e2f082e485432a0c4e682a082d30f8c0b4450593be209a24cc4670f8d05a67a8816885e712641ce82f286e70dcc5a444e987d205a226dc4db164614121ffcf650e3d074676082a31dbe19741f48169021b17140e8810c82d31b443a1851502d20b92131c4e904c50a8e74182a28227044c1ff863910f2248a2e5cc290ed117167608b3f0cea1e14086ce830219168e5248a45115a171a0b4c5e102d23d94472449b8a7a1a34268436f86de1a3424d40418bf201f402045979f02156a1f1c3e30faa145417285e10be215022b9ce6f1705092e6d2824b062d098e2a085e0800f098c2b98e79000d04563cb81150485162e5888a190f5d15a67c386308abf3e1c30545339f0e14ca0b4cf8702d1156e7c386788ab33e1430545419f0a05a228dcf5b1ed914667ac87608a2b3e3430845058f7e199227bc55f0cc913d662d87c089bf1efc3e044db8f7e1f0a137cc0104dd13463a88a0689371d44766436f986e3b3214fc36f053d092e24d824a84f709ec51a41df8936077a06dca6501b512d613d8b9489671ed459a42e985d22d0203bc89d00ed12ae5f581ba8027004c2cb405b94ba016a04cc0210131126e15d8adc88ef0f4c3924447987a2b34392442797ea1d720d0ca590341105e3b987770db10aee15d824285870b0c1ee441390360aba1fbc6390c79097e12f8b30877f3b5c2bb888a825f2cd42d1812b051604bc08c41df8ab6077c18b438d8a52120a1bbcb3f159e1b0a134c1d304d10dae1b58dc286e70d54478435d80320d721b1cda51ab236e43a38b39166e2e8c352435d9672008441a8b8918410be60b08595149e0be427241c5838a136a19bc44b0c3109a606f826914fd0cd628a84bb0982052426482ae865f29cc19543179b4a35641db8dad166e0e341df8b3112d2369445c8b310fda0fda098cedf01be2d22097cf791ef6193c60284d1025e04c217ccb8f02be1afc25e42999676270a13dc50905ee0b141b18336848309ec120886d0532178a174cac7183d04c60988b4a85970db43b142579b4a23bc20f8ba104ae1f3c00142c383a606d459742b79d0630f45b788d318a22cc412b83828547238c765425d951e1d920ebcf8503ad092e125825d0e9a24ac1c642a194b21bfc524429f9d061f24165428397aa2cd212ec5d90495043633a810d11de1d543ab424b9b72370c59c8b310b1622e2121c79716d9086e4fb87aa83df0fa461b8baf1d963e1476f8b2d03af08e42fe41a186e619420cbc37313a906461b48b7683032cd467381290719014e47a805282f7278c04b405395ee014a08ac115076d05a67c6876c82bb3e1433c40f9856e0aba078c6950fb901de34a850480b7266c40b86f480a721dc4d4866e80a30a44029805b043a014424980770f3e1e8420b40778f262ce202dc15d166a03e4147805100ee014c47a89a9114a21dc5408afb1372))) (q (ReplayFast.packedGroup 6 0xcc24985090556133c046812f167603b459a847b06da10442778167009e1912046c3b50196310c1ab808d17b22eaa043cf6502d1016e59b8b3b00a2016c1508f511cde08a46f28d6d1ab20c943768b4d089e086c61e8781167a1e6c541812f0d7a1c4c3458a7701da0ac42f18ce7076a145440f879d02ba227c3578aa90a7a294c52e80fd010e0e5c3454087853a0c7c1c48ec116923d94120405b966e021c02d83970d15016e2da8b3b018e04bc406868b120a03c459a803303fa142424982f7089e1e6c0578b3b00a207f459a805b0d1624143cd8a830e260b7404e81210f3a2aa40b180cb14ae0ed42db836d0c7230a43b484530d3d058e59d80510f3604bc3ce8aa9011902be3ce8aa9015e036c166868507e22c1425c85570b0e16344fd825905260dc2057c68b120a2cec09787131312118c25a83fd02ce2e7a046c0ed166a2cec3cd871305ba027405783b5067629944328a30810f1424249812f05ee2cdc59d844f101a2a0c389868b167e11845d882c902c620540c8874f120e1bdc0fe83fb01da031c3988a99145e2cd45cd80870eea02d416e808d038a0f0c2dc877a834f0c3c17b83930722076c12688030b9e096a0aec28908cd04be09780ed166904be59d8291025e2efc59c412f977e2cec0288cd5048604a409781c715123a0c389868b045239bc6b68de51b76086c61e878102ba0e5c345415d9e021d7c53b80ed114a0f6c579878915fa2af476b8ce70c2e0ed41ac829d13c23d441c48b1b103e20ac154831f0b963b0447883a10262356c27b83e907820b0c2a081d11dbe0f7433a86430f0504be0978b3916761e4a097cb3b025e2d043cf41578b2e19e2097c68b038e04bc0ca819307f904be09781c700861444356412f875a0d9c76b83651d822cfc59d880d00a21bb40e3851115123a0c389868b045239bc6b68de5120a17a41cf839d17660e5c59a8ce710863c0409480a916220df4452877d112a016c66a86a308e230f46dd84930c2e06d41aa825f11e204c427b83e90cbe1e6c1a980c71ea23d945d787d5025e0c0c27684f90cde112c401895309063b7c0ab8153083a1ccc3748539114605744528a890e26118c219899114ca28c44d785550e8221c4443822f054a28220aec15d01962de452b83b10be216dc18f86390ab2194c1728003056d057659d8b3f0d16071c2c685e9166a010c0ae8b3b00a21a2c1cb80c71ea20d4c5d981c71e0217a459a80430e260c541d381b1097e19d421f817d11ca03cc2af827705ca25fc2f0837b0a3105765e282cd058a12a421f897b01e6024c13b81a70c96154c4bf841b050904be59d868b06ca2cfc40685e9166a071c482851100861c4c1c085c90b9e15b409780cb086e174403e8330825f1a2c1c0856d0b9e17247b283651d822cec02883670bd2339c5888e831cde08a46b6837d072e1df444a8b3f19aa2cd409486a3036a3b5c6f28dbb0c2e097c27b8c3d0dda0d540988f0107d2197c0638f51175e1f541a9879b11e22ecc0e388a50152241428880430e2619b476f83af08be194416d8a65146204bc3a08559059a0b9434285e1074e05721d7cedf175e1f543898331074e19d4472855f05ca17842cb8f791ef6135460443ad8cb22d021d3cb3501523bac77683d112ca257c5dd833b181e104405f8bf487031a2c1a98bb30b750d9e1c08365167e2cec0e38a8909260d9c57d88a50d361a7431b879b01b60b342724381968227721b3c3970d150d963458b3b07122d043cf41c781da071c5a089dc838f0d947418e6f1bca2cec0288d6d1ab20c9459b86ed169a27dc6738c5304de30f45b782290f021a2c2ff88f10512134426d8b3d06ce3d441d38f01012a071c76b83891d820434098849907d21b443a182390ab20b942f085971eca239211cce831ef23dec51584d500060e0c0ce83fe838f0e9c1b28b3b0e262bec1ed868b06ca2cec0288d6d05123a0c7378de51ab20c9459b86ed169a27dc6738c5304de30f45b785ff11e213440e383891d8212642b386b50d2a2a4448a83a715f62cd4482865b167a0d9c7a882290f02136c7808095112a2ce42498bd30f3618e431580db09de316408d82cd05260a2c091812709a608e47b28baf0ab20b942f0859711ca19d43ac819d07022ccc4bf8b04838f2cec1d383650d6a2cdc59e83671ea201446b682891d0639bc6f28d59064a1bb45a689f719ce314c1378c3d16de17fc47884d104521e0426d8f01012a222c1f481c716760e9c1b28afb06ce1a2c38983af07b61a2c1c883930a121d3c2c282aa838f3b0408684990da20ffc3a1819d01be071c7b284d307c50e9e1cb868a86cf031c59b436596760d945a0879e86cb2cfc1c4868a84b70c3c288804305ee0e4c230839113d20fec2818843075a0e9c1b2836704b6053c301466d892619b234ac3e9072e3c02161cb4905861f1a1dfc3bf02611a2e59d868b16721e4a345cb3b05221a2a348c3b500aa028658c80a08b472cec38983b506da2a0c3cd81fd0f3a30a42d18aa9164e1da439681e28d1b2cec158468b96761a2c2a88ada8b970ed41b686f303fa18cc60a872d015216d42e5468b96760a44249806716761e7a28cc4d30b2d0ffe76f86750da21d0c3ab8a930a32157c1ff82e4806700a40194185807200a438540a19676208c59a847b01522cec1b68bf5082231b405080bf0309) (q (ReplayFast.packedGroup 6 0xae40a389430d8a16fc1dd8577166a28c42d380d10152100411d8952836b142c0b08bdd118506be3f5853e834f142c0b08279061600a4447830d006e1a3c0678b35036e1bec49088290bd5044e6d2825681a30214068409d82260774022809c833302442308b8c83232cfc1fd856a82c7317c46e415f8d72051c36d415d828e152a0abcb4b02ee0dd4142415388ae0aac4b380390d4d051659f859907120f220a0c9991122264209fcb410d6207f42dc8aef06b904be4eb8818824b014c19d411d935218c2089c87d03b9041e5448282810f021c0af84bc82032d043d940fd98a22a1435085c481eb235c22340f1975a0972076cb3f0c0e082433040e5966e144442840c7967e0afc28040c190a2112a024c3130332012205fcb1302e902d601e813e815f048c01e8279130224f422d894281471bec38a88e88143022c09080f4813b2cdc28586ac81372cdc13c80430a222144072864f035d02362ca855c810f040408340059732124c2e187ed04d62ce4002805f0b362cdc315814480bf0a6c0a482d480a3014459d405b975e016a01dcb3b00762ce43c94055966e09e402188448077015c59d805f0e2603b459a808d010e16d4054803b08f6015401d80870b6a2cec02f80ed166a1c4c02b8af5072e0b4c36a8a650d21015636a8a6508460ed453b80550c76028201dcb3b00be015c046889b15b62a244f2803b14c627842c88c328077017c59d8a8900ae226c29d8adb01da2cd404380a90b6a02344cc840d0e26032457a8c1b072e11d443c887f14ca0ed41b6881f1056044c01d82df07ee144c4bc80630cc622d2043c057011a021c370408d967e0e2459d805f0aa22b6a043c05f16761c4c1ed407993ca1b5202fc05f01da2cd202fcb3b0e262cec02b805f076a1a7403c879b02162a1c5ae40798b6a2cfc2a181fc80bf015c59d805106da20a45f1805f011a2cfc0518057011a2cfc4cc805f16760144414836d18da18e403c879f081a026c043850b0139028e13085b5015211ec02a8c6d100618e4027841117ea30a405f832714ee0e5c1fe82d7017202d454185d90846026c3b4811d1462142c157884f0e060b4c138877f0f0e17b204ec07900be01542da8493011a2cfc47a8057167609c4166884f093a200c208809d016a0b5c4ad8a310afe2504156409d893a200c1fe88bf013a1492043c8f5133220ac40f8be30cfa24ec2288a7b0f3a2644371876880f3017c02a847b015216d4249808d167e23d402b899906da021c59d8829061617540648397108225c403c80a3024a1e7c2068b0d0b0614944bf82e3059a19f4138409d8b1e16a45ac408d80be0154046409b96762cdc4068be31136297c4ed8a6513c214d4384408d95721b4a043c5cf0a520a3202fc05711222cec5478087011a02bc1b68829013a017c59f84930152208c0338a77091a2c5459d805711222cfc4cc899101961bf406084930b6a07ec04d82d48183176459b405f967e124c05485b516760144414836d00ae17540648af5183611d41cb846915aa16ac03c814100be0b7c4de842d0855027602b8b3f133216d459d8a8f112202944808ad3013a08ac0648c1b072e116416f40af83f6270204ec0a50fdd023659d8adf00ad021e59d8a8f00ae2244411882906da16c427a89a910ee18e429888eb0b6a02a423484ef182e0fac1ef847f08de2cfc2c989c1078e0b1c10182cd057e231407584d701fe1624092843f0b9203043a583ef13422464275855280b71564472815680af2cec02d8b3b00ae2ce43c9405b96821e7a02bcb3b0e26021c046808716760144345805701da2cd40548bb3073a0e7c02d8043025e0db402a8c6d16320aac31c84110172147404e808716760ac204ec5a30fcd02361da868c810f015c0978b3b0d1603b459a847b073a0e7c02d804315061c4c17b830f10860c2458c860910722f840a986e9087e021c59d868b00ae0e5c0768b35025e0bdc02d804310720e741cf8843061e18241848b1902a610fc054847b07122cfc4828bb306da2fd463689b7011a013c0658989055e1f6c059833f080d021e1da87630196045a02bcb3b0e261a2c0768b35013a03f404e8b3b01da2cd43458a7700b604bc38982f7061e02bc59f849300ae1a2c097805b167603b459a80af167e1e7c043836d025e0bdc0768b350d1629dc30f87db06920d0c054893080af0ed406380f101b628c4166800100ae0e7c1fe84ff0aae31a207ec3f301fa0ed434d869d164e03c207ec05b0a3a1a2c1ce839f025e2cec02a82ab1006104405c885081e32cec3cd40c78f360752043cb35061e0e8c4018086815f0c3c1c9839103b61824401825b0a52069a04ecb3b00a203b459a805b025e1c4c34588c9167e023404e805b025e03b444a8b350d16010c17b883903fa02bc1b68c6d07ea0fcc02785fa815f2cec02d80c709261c4c3cd83b501b60b3416a409d85620ed43b783f507e60db427786390b45023645688ab0de5021e24982f70a3a2cd40218bb5074a0e8c1738b4f12c229b4431852913420d0202dc12f0d7a2cec028868b045239bc6b68de5166e35643768325169a27dc02d8ed707120e5c76080ed06a622543be80c70cba2cd46738c3d1ea22d2409486650f02021c345805b07122cec0288b37025e2cfc48280ed166a031c44a8713073a07f4054847b06a62ecc1cf879b05ee) (ReplayFast.packedGroup 6 0xdc04580b4806f02740578bc1017a025c031808f01a216a409b809f0d2609e405085cd0ba610d406482ff0092141c15781f70156125429f8037124218e406b40bb807a048c18240ab8b52032402180ba814302f404b809d01422b3c03140a1813a027c05e8077015e2f04349884305f626640b0827909e208842e6843d0ba610d428580c900c202ac06880cd0d3a22744c986a9014207f4063811b0c7222a40f140cd817a027c349884300021482063c123024e10fc2838bc3049e16a404984c905822e1a05ecb390f5102be04f82ff08ae2102050c1a503462c3a04fc79f02c2142c13c8097013a032403b806101560bfc024809f073202844f281350a7e1cec421803712422f943478a83036e18e437d87790ed21d9c374836d094216e432a81fd0cd6034428340a185fe032404e80970862110c04f81610a1609e421c80af01a21b2c1ca80630b52230c05e81f70c52031c01b80a1020a06da063c0c9089a0d1c01b8304817b0d84283843f007a03ca057c097013a2b3c031409f96721cea04bc0971721027617f8b3f08aa03342ea838f108101de04e8901156e01da04ecb410baa07f42bd4061841e027c5a0806116721ea2030c061013e018c03bcb3f0fc62d02031c7eb00c6210c13c847501922d0417f8901052207f43d487b10f6601dc04e8b410dca2d0448084750fd6018c14881fd00ee28b43d987b104f202a4064852114621c4415a82ab02aa08b405e80c9015d02f62fc80d111f2300c31d84310c42186a04ec51108ae010c4a7809d168206f4257409d8a420ad415586b30d0202f4081814f0aca27ea03bc7b30f62210c13c80c9059a127c18d80d10bb6213c2858161013a2e0429082b50556254c0d7814f0bbe10fc5f881b880c72d0400081fd00ee24043d887b30a42018c0498091018e00043888a31072a0bfc166831b0bb61254390865710f2280445b861a818f1f6417d4077872a09e40648b41167e11540488b470566121c12a80f90795018e480800104f2032417f879f0f621ecc159852114621c440318279015211d40648455168e121c12a82af070e0b442b28ab080c7260413c8475178624041ca8b7301a20b444cc85db0c3a0ddc3e6806312761022030c4750192027c5a082ff0b52031c054808f0a1603344808ad301a21fac03b809f1682031c04780cd15a6034413c85a900c2141c0fe407780ee14fc5fd8139072a0bec087899903fa058413c8b670152141c2f386470246024c08f864d046a033c119413982c209e431485070bce254c0918231023d04de068827901920db441487fd0a0e07f206bc16104f2142c421802d036e1bec0f38448819f254420540618c7205843f582790a160bfc01e806100ba2d145fc81b70372210c0008a16819b2d0459f87e2811f16a40648ad117ae2b3c59f827908aa0e14574808f02be1532063c09f09622d0205dc8c302c209e44a78335138a24f204fc09f0f5217540fe857a813f2ce40fd85b516c9025e59c85b503f62d9203bc195019e2482039c82915121c4c0f5404980922d042ea81fd0af501260288279031e01cc3d48b3903fa01dc02887a9167207f4024815b0c2628dc09b40498f522ce404b809f167e2404601804918c205940b0813680ef034405d81610a162e045ed87fb00020bec33981b70f6614845e180d701c620fc03b84b2816b0584111409f8f522ce40288279012216ba039c959166a01440b087a9167204dc0b2894d167d0126028827914ee10e42228397070a2d0459f89df0e762ce404f80490dde1a5c4848b7303fa04dc0ad8073055e16a409f409f94ee0e5c5a0873b16720e1459f8395068e18a40b581550176300c3638b35026e059204bc05104f2063c0a38b41016a05842858595092628cc0da89a9019a025c22e81510bed025e0a38b41016a26a4066849302c2142c2ca84bb059a175404f8b3900fe0bec0638a65012e036a066c09f16720c4c4ac8189101102d60a3809f1672014413c81c514ee23d459f809108aa02d40e2890b121e032409c8440816b19dc05a835b03fa2d0459f85990122175413c8aa5136603342b141c5838a051c5a0809f1672071c59a89ad03aa25143708877167e2d541cb85990829075604f81c706362ce459a89ad067a215c3178640838f051c4468b40818f2d042ea84930dc22cfc1c780c70c4d07160a38b410baa2cec34b8b3505fe307209cc279031e2dcc288845700862c0409c87fb16fe0aba0a3c09f16721ea204fc09f03f902ee028827901a2058428589a30ce602145e1409f817617545a0890d013e2bb40a3866b0f66156a04fc8771682243404f87b10f6614844178857063502ee02880bb028e05844a685950b522cfc47a85ee817722940e287bd03aa02ec22081c7059e2b6459f81db06b618220edc1c70176110459f885515b1075613c818f03aa056c4e941d596e6104a0e3c5f50cce11020e2c0511701007e00c801f004201ca0a3c05104f203440b0850b0ce6141a09bc04316e6015c13c8511031e06dc3fd81fd127103465b98b3b01a2124c0d78b4100521a3c57040d196e62cec02f8b41036a1ecc3d885db0b4a2cfc2c889990a1616fc3728577166a148451885a701520ad40688b87028605c420085b913be19aa068cb731676017c5a081b50f661ec42ed81fd0b4a2cfc2c88291133216a413c82cd026e)))) (q (q (ReplayFast.packedGroup 6 0x37944ef860d1b4a1a5c6738a1906462cd40948cd50576235c61e878101a62ce42e18dbb11022cc405780251e021ec451880010fea032c05a8ed702022aa40fe866b0cf6188c7a886b10e0e3a0c54088710e82255c48f8929123a0eac7608eed090223b45458131012a0fa405b87e5051e25bc30a89a310c20f3450982af010a07e41f683d50c72136417888da817b301c405881f076102de7608e8305762204598871703760e0c5cc810d033a02da05ac9df000e04043d88aa9065e034c59c86b1159602bc17480a1016a009406d891f177102d638380b51016207c1d840bb8c720b7436f40b78eae137a05ac46b08d902be4ef8a8315ae1ecc3d88aa8815b2cdc0a48bde8103117404082aa81070aac04183a8814b03ac07d408f966e00f41bf40079676001c14c8ab51519001e0038b3912b900c60ae83c8801316542498899166e064c0474007964a2adc59d80310142029400380ad073616d454781fb139e00241ac8463155e1ea43d987b10a4203dc3078bad0e220ad43198b35134a212c2138aeb15ca2cfc4cd80af06da207c61488f2815f2bac30480450b6a07ec59d80a500121ce41408689042e084c62b8c23015e28f2050c82b090900c601d81fb1676001c00484930b2a1c4c35d88550a5e2cfc4c282f7159e00c43d882d90d0e03b428484cf0a0e00641b484b50d0a118c16684b712860442018c0090926215459f85950a5e261459d80a50062266451c4031966a00ec2ca86bb03f62cec00380a50a120bdc28684cf0062006412a8b810a0e18fc59b8275096e02845fe868480630bdc28484cf166a12d41f882af08c61184382868504c62cfc24082cd096e00c4567894301c20892055c0510b2a07ec24982790a16017c0b086731881023e59b82790985001e59d80a5000e2c944528350800f02d4094808f0b6a3b5c2498f51167602946f28f65001207ec2e18595164a215457588cf1e022cfc76089850076369435d80b71d0612341ac821d1cde33544cd899519ce1424540879705760c8c46b8447015622bc22580c1087629e40a6841902b2018c2c289af1ada1ba40518253046208f416286ed0d4614e42a28b3306d613bc6dd806f048a0c7c27b863900ba0fa41e087d10ca61da44608baf000614dc20b8d59158e001a055c4930012023c59d80a5164a16d4467848d1502142442a8b3f130a0d644ca899b08c6087401d80b515d616540fd80ab13be229453c84810176053420c815901ca1ba4260832b0a7217942a48a270b3d02ee05485b507fa03ac01c8be5029601ca05bcb251676124c00485b5119e215459f80b5011e02941c682f710c62bfc01d85950a1a00cc04f806307f902d62498b3b00122cd45928855167e0872047c08f044216d42498b3b014a002405580b5164a00ec0148b190b2a215457588cf18ae2cfc421898505ae02e405b8063166e2e7c1908aab0f66175c05d40b5815608842da84931676029400480ad03f616545758329108600a459b8c57017208645cf8a17114e02d2047cb35044216d42498b3b014a00240fd8595164a21544678b3f130a0e741cf803b00520ca442182ab166e0b5c05b806310521a1c1128aab0f66175c04780bb84f607942318752816b18cc60a80af8e4e1122055c009002a00441ce862481432cec511827c800f001c7608b491dbe19d414f87571526146c7c085970a660b9409e834b1ea221ec737409f8e7e132a02bc0571669023e59a85c101e101de03b8b25167101de59d87a900e32d042ea857b03f900960128697167500be16283790d09009659a830108ea2cec3fc87f50d3a08344be80cb004a201446380711776045c5fc86390911009604b845701962cd423a869d164a067c3f587f90fea00bc180820d130625cc012804916821a742908001167e023c28482c502a61a142fa849702b206c2012cb410a4200043d48b3503fa17e403985a90b3a01dc59f8b350116048412a812d084a2ab462c812b127a139c2de829312320094166884f084214fc5c3817d0d0901de157807713f61ba40b382ab085e17cc3858c3101d2038c5e1409d8a422d0204bc03b0e89023e5a08075166d01de2dc84790cd501ce2fc8b350cf6018c157843f05563164012893c805f07f422a854f16761e7c58e80910b4a00bc24386eb04aa2852017c0cb08aa2cec34b88c7166a24f423a802e80c707dc2bc4061824627d202bc12313fd012659d806300ae09e417f845700922edc5b980611682069c17d81fd0f522ce45e181af1702021460585690555018e0308b410fc600dc59a806116822cfc0b24049806e2cd441486971512018c01b8b35009220a434b8611134e07840394063914a2cd431a89b111b2235413981f480c3012401b8b3510521a5c03085d500c6184403b8493011e2a2431a89b110521c341038aa1175a085203bc049006e018c0308713166a26c4414869704161ec45d6810680c700ec13c85d5006e2cd4414869700ee025c14d850b0b2a124c0b0871317be0b341cb80630f522aac39c81fd1672044452786bf145a039a04bc03b04f217542ca849303fa2344533816104f207f452787d70f52025c33d8b38812f024c59f807705fe11cc300408f8ce2304c59c4063892607cc0fe4037806e2d042ea8493072e07cc0fe4037813a02bc5e08279017a10d404b80630b52023c06880bb0bf2) (q (ReplayFast.packedGroup 6 0x8746738b35114a138427d84f900b2170c6f285c90b9e2ef47808da51d0623fc4f0887103360e2c0948f51007a39bc66a8d59062e1c4c5b7874711e2099c5cc84db012a00bc76b83bf021e027a00dc03103820b3c481869b1866008c5f482110032006c00e803f090201a42da809b008e0cc43de80d700fa12a425689f080632cec10e8b35114a13ec54080a7182e2bec08e80cb14ca2674575806100622cdc23e809a814f01640878ec11b4a170c6dd83d7167608746738a19064610146f28c3d08ee2cd44528bbd1e023b5c09480a700b22cec27084fb09f217242e78bbd04f200f46388aa6814f2cdc6ac87bd06223d44044859111da33545be84f7095602545cc82a30ace0fa4003842314ca065a04fc3e9000d00be01780cc800f3d945d787d51d820a8c7808e6f021a016c0038238807b09e40fd805f02c216542838591170a2e040d9803d0bb206dc0f6809e80b32cec02c408b80923c02044cb391b76177203bc881020900de05d80af006d015e24089b1188d00de518803680631c1c2da8031115e290427984f9017900c640e80310e0e2294638857101620b145f38b86806316d40fd803b015217e42fd89fb00ae229456d81850b2a018c05883fd00cd008e01180d1006e00ec3898687019d008e0118037006203cc04480f3114a00dc2ca84930b2214240da80770042120421d82db107a19a203bc651166e029c2ec800700ed00c659f8599006203942da839b0ee20e242014031967e02442cc838f08aa00c2044c0370e26122c45281fb0116022406a408b806e16d4010810914ee0e7c1ce865118e2022c59b40a78a1200dc24982c5170e050c2ca85850042186417f844b0166029a079ca890e26229401b81fb0f1214ec62f851f0b2a164405682c50ca203ec2c2816f065a00e407640ad8b2a2a2462f84a7015a03ca08fc713110904166f28b3081f729146068c5f187d03ce0b18a4481cb00dc45289a915f62f4453c8b3f08c61664048803081a31c4c01b803b0bf22cd406782810279033e0fd87f2817f1c1c1a680be814b029459a40c7966e09e40aa8a3c806f00dc45280d10e2624b405a806f0ae203cc59b804304f2058402486ad147a24cc27e8b3515c61a24042802c806f039459b8037167e041201bc8a5018e033c0728b37006e047a067cb3501f62cfc0728b37020902e64528a89112d02ce4d488a515f629e42b740658e0e09e459b405d9502229403285b5007607ec13c859501620be407880c114f226c4240839b0b6a00ec2ca81fb02c2179c0468b810a5619ec00e804705562a5402e88430172274439b8b9e80bb2304067805d04622d7a032c03b03f616544528b3702c209e40d6833305f216d407885e9018229e424080648163124c61a408b9086026a017c03b03f62bec5dc80cb08c616d4017808b016202cc54f860b0b2a124c03180ec805f2bec0658bb908c6087459a89a911ea0504030802e819b24cc59a89a9114a264423189870196095406681450b6a16640fd83890202182a0a2c8a51352264423180910289033659f814100c216d4017c9a9007607ec452860b110615c42ca80cd0cf613e401782ae828f2cdc02a82d481fb14f407e88f11d86012c741413f8022005c0c8408381d6020a09ec1fd0ba104e62498007109104be455812e80f3124c03c413783be04aa09ac551153904ce31e82a280b300ec02c413185fa2b8a096c0dd04ea09fc341412b9ada1a8c1254089800e0222037c06f168100960128b4080e3001c038405b800e016a093c00707fd048e00384e88243001c0b4411f8a0a2d0208dc00703a1044614c8b40821f001c0994067800e019a083c00715e104163f18b408057001c0154103800e0812080c00713dd03ee0b28b4081f3001c2bd40f392962d0203fc00700fd03c6003846481db001c45f40e98dca2d02073c007063103965708b4081c7001c5d240d7800e2eaa069c0070e45034658f8b40819f001c59440cd800e16ea064c0070f59031e3f78b408187001c40340c1800e15f205ec00709b902ee4f58b40816f1ecc5a040b592022d02057c9ed168102863d88b4081132d042ea857a80ef01dc5a0407590862302037c9010049015e1b686e90c72072c561402580ea001c0698b3913be18342e18da505d202840578dbb0e0e379473783b3016a16e45768ed70176032c34b80250d3a2cd46738cd51e0204a40548a1905760c8c46b8881187a2cc43c0889f00de02bc28482f7099e1fd4057804b1506001c069869701961c1c02b81fc80df3a0c54088a518e211c4478832f149a3d4452e8887103e07f4290800100de07f474188f1113e0ecc3c08b351dae2ce400387e5051e24fc4b7835d13463d946078b33180a0224170853d1d8204c404a81ee80df06ec48d85391732030c3748a051eca126c17082471ef6222c04a825107d20e0c05b8baf033a075c1b7837280af2ce459a80a908f6015c2fc85090bf6109c4fd828b052618e43748c59022e1dac0378bd9024e1de42d0859d0a46200205dc00713be0ba40508707150222941958a4d14ba301c405881f076102d600389df05d202843838acb02021ec4554832f017a277c00381010f622aa40fe80d316721834335867b015e142438380cb0d2e1fd45188b3510ce02a405a804b05ee133c23d8057087e0abc54180bb023502d673780070766) (ReplayFast.packedGroup 6 0x2dac13a8b3500e203e400985cf000a00cc23d82ab0df6056425e85e7030601cc59c86e700c20abc54182ca800b018c59d801b007601c42498595010e2cd421f80f90b9e2dac0098279166e09d40048b390052018c01d8da519ce09e46ac8b7d19aa2cd40948b3b003601c42498595010e10fc07c80091b7212ac59c8de5062e0c9419183b711ae30f47418a3b0b9e2dac0098acd0f6e142459b827504fe3d4478087e505560b5c0ac85850bce151c166826d04d23b0473780fd00d2015c2b3809507d2019459d801b1bca00ec0028019007e013402f406580ca001c0c380db1dad00a637d8823108e18e407f8295052e05cc0b68029092613ec20c40298556112c01489d880f32cfc2b784610cfe0b241c9815907860aac22580390672294454f406180c2098c0bf817680e70d5c2fc4071966a006c2848493058a2e1c2638171099a09d413f80f90b9e055a034cda5095604dc478858b0265018e00d8b250baa2ce424980d280b3028c37d8aa280a3229400d807107ca006c038869d00a2142401787e5092601642ca80cb03fa19041b0800105560ca42c28419058a073c0e6843f01fd017e28484930b2a1f94616836105560ca42c28419058a06fc157843f063a01ea02ec4930fee080417c40518bea1902020c35911fe18b201eced7181e222a011c16104f22b9c323401b807a2cd4496801b043a2cea00dc03d166a006c034805f16722cec38980b90d2e008c38c889b00b900f659d812900be006c6b6850f00d236ec59c8a83125a1c4c3c48f51007a182c10e803b15b60f6c45280231eca3b5c6738da518be090c43485c303f604d410d888101c612341dc8ec119aa39bc1e987810d4604146f283a10aea1264090403d8e2601a402f8b391506229462f81fb0b2a16d4060401b807a2cec034805f167207ec2ca87ff00be2ce4034892d0036229461a85b5018100f659d871300d2017c59c805103f6165403183bd008200f4449851f00e62cda031c0690b2a017c59c807903f6018c389806900be2ce40d585b50181018e17a806280e7023c0568c4080c7115c38c8b3900a2165435d81fb099e01cc60585f904ea09fc4f8806300fa16cc2d68bfd025a1a144b682bd010101f62ca8b3903f6030404c8a950946306203cc92d043a31d2039c4cf0e32033a034cb3b153a044454640678e26208c3b5405f914a017c37f8b3b104614ec56d83db13c20ec431687351829017e59b8279114a2cec5c987130a762b6c1ed85c700be147c60a816103b1017e4528a831482278c59d8b93126e2c9a02ecb3b125a26642c0807900ce089c546405789ee2c8c0f4404788c61a22020c713094900f65408526806b006c018c49303f60024064401b80b207ec2e1801f1e023694741886f03420994452821d0e0e39bc7a889e514ca03541a78ce700ba0ecc2c885f10046269476b8a191ab221a406f80e306462df418887bb1bca3b041e2826f0036097c47884f71692025476f8123023619d42ba8643017d007e0178f0100b2369474181c10352070c481869b1416335473783b302521e5c191821d19ce0aec46b806f0062092413288a515f61c1c7a889e501aa3b5c01e85c303f6008c02e80e301be356476087bb1bca060412f801b09ee025408d8035003d00f65c98b38806b013402b403180de00c4004810680632e4c59c402f843a2cd2010c707005d007e6b68288803b066c465812e80372cec66a8d59076e379402c8da5166202240c08a1d0039002659d8bbd00ce0e742ca81030012006c00f8b3b05ae05345c982ee803f0aac15a8640803b2cec1f288a70c81002600480591b4a00c40878b3f1676010466a879706463b0476b801b1eca07ec6f28bbd1e02000445085f5143a3d4459a8ce70b2a19ec0948aeb01520aec07a88d7187a00f418b88ed09ee025400e8059177a006c2ca81fb00c6056411e84fb0921007615580eb003e2dac01a8e83003a00840e98046806b10fc4928c2b0d82045c08c863906da1bec423401f80b217d42ca81fb0cf63d4445080011e023a0c00f8b33006a0074023c41f180a222c3e883e900b619d476f8a870ae500d62ca81fb003e19ec0678b35087e0aac07580350392011a01ec0590b2a07ec33d8b3504f2017c0b0850b170a17e421f8237047a2a3c41186e7007a18e40268517168900f61f382ec801301640878b3f177a2cdc01e85f5011a002201ecb3b003600f2020c10f167e2ef42c8403d807a008c40d89370c8100f634e8640806301a40188b37167623d401e8701005d00f602c8b3b182e0104284801b11ea16544d481fb177a29ac01e80cb0d2e28c459a800100c22bac03383eb07b201cc12a82c50b0a0cda034c10f167d00f659d89a911ea00f2020c9a900362cec3d2804111ea17d4518803c8083043c59f403d8e7a214a018cb3b0062006c02c81fb151e1bec41186e7148e27cc055829b14521f5c0928b3e8063016400d827903f62cec5de803101961a5c59a803d04a208dc523805f02c2142c067843f168a03fa01ec05904f22e12018c059003609e401889a903f617242e786f104221cf4457883b0a2201045c2403183f623d4296823f167d006e00d810f167d002659b82790012019c1ce802c803701646d285c31b760f5c0fd8de5167617242e78bbd09f213ec270821d114a339c50c8323080a30f423b801b1676))) (q (q (ReplayFast.packedGroup 5 0xb5c496849300062ce42c88005042229ac518830700390016031803b0b2a07fc0ac85e704f60022001c03b00062cdc046801b0926051a001c01b00c6004c0028009114a004c27c84fb16722cec001869d0196005459a8aeb000e004459f8595023e299431c89d90f4a1904085800110e21cbc15581591225000e0088b3f00c6007c59c80031cde2664010400380c63c046f2803b1b4a001c6b6835f1676090c46b8c3d00223b04002801519ce2cd4094801f1672335409588ed167e208c3d387a5031a3b5c1fc84930b2a07f4043800311160fa47a880f505c202541c189bb1b723a0c0348a89024e0674373872b06c500863648040803f00140318030802b2cec0318011043a2cfa002c2f300262cec00386fb0a12124c002803b0b2a13ec00a8c2d010e007c59a8aeb050e226420c85850dd20b14157804f04c62a243bc876b00ce0db46368b38803f2cec0318011167e087200acb3b00222cfc0318033166a0872009c0f903f9001e0138de500c600ec6d2802119ce28641918005166a1f9402e8d590622235c61e8011167e2cec02580f515d604e46dc8b3902523b047a88f01003e33545be831711da015c04a88a515021c4c00980150be22fa40ba89a51016204c18f800713aa1b242e340079eca1f4476b80111d8223b47418b3f1ea2018c01d8f011cde23c41df83e900b6044c003402781f207f200ac011167e2ce40288b3a80272a0403188f51352005443b8053069e004c0f88a65109a087a010c011167e2cec031821c802b018c57b80351671004659d801b092619fc0ac82c90a122e1c2ca813b08c224b4048800500420054008830300721d3c19c80d902de029200acb3b003624b4249867f02b20b242848b870b2a04ec2308091000a0fec0c58171004e00540418018804f1184048801b092619fc0ac82c90b2a04ec28480050896066401f8b7700da03ba010c01b092619fc0ac82c908c202440108063000a00e410e8b5680430fec03f80c303160f84590400583fa018c59d801b00420bdc00280dd01c2032c01d84930b2a021c2848279166e0a04014802700522cec00d8279000a032c2498b370b2a158437d818701e22ce2013c10114ee009c1f884b506720b241628b3f055e271c4cc8b3513121bec13188b3116210a2014c01b09260322010c279000a032c00d84930192018c59d801b166e002459c8707030d0066031802e800b018c59d801b092600142ca813f002e00440008279166e0bcc076801f167220fc0c3869d0c81004e03188f5004205e40bd8b38800b00ec00d84930b2a021c2848b6b00f209e459b8281138e00ec13c8b3b0036124c2ca8087166e) (ReplayFast.packedGroup 4 0x12413c81fd001e001c00980f7175a1c445188c33056a30543198b35042201143448131010a210c03a895301361de4622401196720042012cb37004224b200bc8e5002d000e49680090ffe000c0124029970207f2013c6290c2602142fe82aa8043000c037401f800603a200ec00309c500660018036802f000c0eb401580061cea009c00301390046001848e801f000c05b4009800602d2003c0a1000500166d28b391b76170c03b40039676000c00c892c80072bac00d84930b2a0014001800f001100163ff80c7005a00041ce80f116722a3c175400380c60014448892d1332006c24985950006001c0fd859101da262416b85f51461001e0318aeb0022006c01d80590a12124c2ca8091021e0e2423082c916720f3c411800703fe05644a385e7098a0ec44e48bca80230014448892d1332165459c800705ae07fc0ac88fb0022202c40983210042024c4d789a5000629a44cc885b0d3a25dc3028943054e27e434c85130a6e1922008c01b00b20014411800307621a7434d806a800b0014004c01b15d6000c4528a890f7a112c2498003166e01540168279073a1c84553887909f6039a003c01b0896124c2ca800305560ff415e872110f22a3c373892f03fa0402002c01b018e00143d382d7068a000a002c0630036003c00b802b018e)) (q (ReplayFast.packedGroup 2 0xee41e980070002007c45085f5143a39bc7a88b3519ce103c0218781025202a400284ab0742015c04a800f001a021406280270046011c4c08689055e19ac00e8c0505b63d942dc8ed7007a052c6f283e905ee2e645d7810d002d003e0b08279108600840d64007812e0094008802900062a3c49680090036) (ReplayFast.packedGroup 1 0x2cec04b8da5000635b41af892d0012006c012804919aa045446b816104f2142c045800b0022170c4a680291d82006400a8dbb1102))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088008008000000880001000000000000060008020000420000020000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088008008000000880001000000000000060008020000420000020000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088008008000000880001000000000000060008020000420000020000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 53, 58, 77, 87, 101, 102, 156, 175, 179, 207, 219, 231, 235, 250] 0x400088008008000000880001000000000000060008020000420000020000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
