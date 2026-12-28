import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1616bb296)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1aa1d42a815) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee35c63857)) (.fork (leaf 0x1ea1d432855) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b6334658c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x18bf102ae)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xf617c2d81b) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ce394718a3)) (.fork (leaf 0x18628c41803) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1b43282d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15a2944682d) (leaf 0x14267d4f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x172ede2a0)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1ec3585b) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21a432829) (leaf 0x122814))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1de33c5786f)) (.fork (leaf 0x1722a453889) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1aa324628c3)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x10413f) (leaf 0x1ee39c63867)) (.fork (leaf 0x16626c49883) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1aa34c62855)) (.fork (leaf 0xf61dc39853) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1468dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 50 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(inc h 62 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 55 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1686c9590)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xee1642b817) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1f23646a859)) (.fork (leaf 0xfe1dc2b837) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x19a32c4684d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1161ed)) (.fork (leaf 0x1111a5) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x17e2ec5789f)) (.fork (leaf 0xc21742a81d) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ca38c52865)) (.fork (leaf 0x15e2444788b) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ae35469853)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17e2c45782f) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e6f52a6)) (leaf 0x1f22e45b839)) (.fork (leaf 0xc21642a849) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021fc3783f) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1de33c6388f)) (.fork (leaf 0x1d61bc3582b) (leaf 0x124818))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1de3b47586b)) (.fork (leaf 0x13225c4a889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1be3646b857)) (.fork (leaf 0xf21d439865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x85)) (.fork (leaf 0x1622bc48831) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 52 5 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 58 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1646c1298)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xbe1642b853) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1dc39867) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1b633c6588b)) (.fork (leaf 0xde1a433847) (leaf 0xc4581300))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x2bd)) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1d639c718a3)) (.fork (leaf 0x13623445883) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1a233464851)) (.fork (leaf 0xe21bc3382f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x145683504)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1776e75cc)) (leaf 0x1722dc5a839)) (.fork (leaf 0xc21642b849) (leaf 0xda19426845))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x10817b) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1be3446788f)) (.fork (leaf 0xf61b43584b) (leaf 0x123816))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1ee3d479873)) (.fork (leaf 0x1d62b4558a3) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ca354668c5)) (.fork (leaf 0x1be17c2781f) (leaf 0x11a804))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f23a473869)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e61ec39833) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1e22c4578ad) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 51 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(start h 6 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(prev h 56 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x16c6d129c)) (leaf 0x16e2cc4b837)) (.fork (leaf 0x1ae15c29817) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021e43a859) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1da3346288d)) (.fork (leaf 0xd219c32829) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x12223c46889) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021c434831) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1857032aa)) (leaf 0x17e2ec5589b)) (.fork (leaf 0xf61742d84b) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023846f8dd)) (.fork (leaf 0x2022043c841) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21b43582d) (leaf 0x12589a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1da2b45582d) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1a232463889)) (.fork (leaf 0x1ca1a432845) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x17627c4d88b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee35c69857)) (.fork (leaf 0x1ea1d439865) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x6a054)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(inc h 53 6 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 60 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1626bd296)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12222408809))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21dc39837) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1d63346588b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x2b5)) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1b616c2981b) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e6394718c3)) (.fork (leaf 0x15226444809) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e234467851)) (.fork (leaf 0xe21bc35867) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1da2f45682d) (leaf 0x144681286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1518f2)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xb215c2a849) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf61cc3585b) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1a233c6588f)) (.fork (leaf 0x1d21a432829) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023c4768b1)) (.fork (leaf 0x1762bc568ab) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x19a31461845)) (.fork (leaf 0xbe15c2781f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba35462855)) (.fork (leaf 0x1e61dc39853) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023f4768dd)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 50 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(start h 2 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1696cb594)) (leaf 0x17a2d44a835)) (.fork (leaf 0x1ae17c2b853) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ba3446688d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1e23bc738af)) (.fork (leaf 0x16e2bc548a7) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x17e2dc5789f)) (.fork (leaf 0xfa1742a81d) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea3b472865)) (.fork (leaf 0x19e27c4788b) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b635469853)) (.fork (leaf 0x108a0f) (leaf 0x128820))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x181efc2a8)) (leaf 0x17e2f45d89b)) (.fork (leaf 0xf21642a819) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x2022043e879) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d61ac2582b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1e634c59873)) (.fork (leaf 0x1d62ec558a3) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ca1b434865) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1b22644a889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1b235c4b857)) (.fork (leaf 0xfa1d439855) (leaf 0x12c828))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x5602c)) (.fork (leaf 0x1622b454831) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(prev h 52 7 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 59 7 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x165ec4298)) (leaf 0x16a2cc4a835)) (.fork (leaf 0xbe1642b847) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1c23646a859)) (.fork (leaf 0xee1cc33837) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d636c6588b)) (.fork (leaf 0xd219c23827) (leaf 0xc658523e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1da394668ad)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1822fc5b8af)) (.fork (leaf 0xba16c2a81d) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19a2b44688b) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1de1bc35867) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f23dc798e7)) (.fork (leaf 0x17e2c4578a7) (leaf 0x146685508)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17aeee2a4)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1b21642b849) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021f43a83d) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1de33c6584f)) (.fork (leaf 0xf61bc3584b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1d62b45588b) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x19e324638c3)) (.fork (leaf 0x1021842e851) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f23a4728a9)) (.fork (leaf 0x16e27c4b893) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x2023f478881)) (.fork (leaf 0x1622bc54831) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 51 7 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 57 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x16fed829e)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1021e42c839) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1da3344684d)) (.fork (leaf 0xf21a433849) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c631c61883)) (.fork (leaf 0xc217c2b81f) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1de39c71867)) (.fork (leaf 0x1a22c448889) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x112a23)) (.fork (leaf 0x1de2fc5782f) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1887092ac)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xbe16c2984b) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x14622c41803) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c2344678cd)) (.fork (leaf 0xfa1b43584d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x17a2c45682d) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x19e334658c3)) (.fork (leaf 0x1ca1b432825) (leaf 0x11d88a))) (.fork (.fork (leaf 0x103145) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee37c6b897)) (.fork (leaf 0xfa1d432855) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x2402803004003004)) (.fork (leaf 0x1762d4598a3) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 54 6 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 61 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x161ebc296)) (leaf 0x1762dc598a3)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee35c4b857)) (.fork (leaf 0xf21dc39867) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d636c668cb)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11e80c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1c629c51883) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x18ff1862e)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1b616c2984b) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1d6394718c3)) (.fork (leaf 0x15224444809) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1a233c64851)) (.fork (leaf 0x1da1b43284d) (leaf 0x12689c))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1da2f45688d) (leaf 0x142e7e4fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x173ee02a0)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfe1ec3985b) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf21a432829) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023c4778d1)) (.fork (leaf 0x1722c454889) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1aa334628c3)) (.fork (leaf 0xfe17c2d81f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16a2644a893) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1e61ec3b873) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x10ea1b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 50 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(prev h 63 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 55 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x168eca592)) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0x1ae1642b817) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1be3746d89b)) (.fork (leaf 0x1ee1dc33857) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1da344668c5)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x120810))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x17e2ec5783f)) (.fork (leaf 0xba1542681d) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xde19c2782f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1de2c45782f) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1548f8)) (leaf 0x1722d454839)) (.fork (leaf 0xf21642a849) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x2022043f879) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1de37c6784f)) (.fork (leaf 0x1d61ec3584b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1e638c69873)) (.fork (leaf 0x1d62bc5588b) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ce35c648c7)) (.fork (leaf 0xda1a432845) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1b22644b889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1ee3646b897)) (.fork (leaf 0xf21d439835) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x87)) (.fork (leaf 0x1822c4568a9) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(prev h 52 6 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1656c3298)) (leaf 0x16a2cc52895)) (.fork (leaf 0xb215c29817) (leaf 0xda1341680d))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1dc39837) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1d633c6584b)) (.fork (leaf 0x1ce1bc34867) (leaf 0x11f80e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ca29451825) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x63e)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xba16c2a84d) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1e639c718a3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e234466891)) (.fork (leaf 0xde1ac3384f) (leaf 0x12789e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x145e84506)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1528f4)) (leaf 0x1822e45b899)) (.fork (leaf 0x1b21842c857) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x1021f43d85d) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de3446788f)) (.fork (leaf 0x1d61ec3686b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1d62ec568ab) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0x1021842f851) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16e27c4c897) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x2023fc78881)) (.fork (leaf 0x1822c4578a9) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 51 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(finish h)⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x14f8ee)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xee15c23817) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1021e434859) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1da3746684d)) (.fork (leaf 0xe21a433849) (leaf 0x121892))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x19631461883)) (.fork (leaf 0xc217c2d857) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1a224447889) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1b635c69853)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x15687c)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023846f8d1)) (.fork (leaf 0x20220430841) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xda1ac3284d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17a2c45688d) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b232462889)) (.fork (leaf 0xda19422825) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xf21d432835) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb215422815) (leaf 0x2102202402803004)) (.fork (leaf 0x16e2d459893) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(pinD h 61 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x14c868)) (leaf 0x1e62dc598a3)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x15222414809))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21dc33837) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1da3ac6686d)) (.fork (leaf 0x16a2a4528a3) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x2b9)) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1b616c2581b) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1922a444809) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c2344668c9)) (.fork (leaf 0xe21bc3582f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x176ee65ca)) (leaf 0x1722dc5a899)) (.fork (leaf 0xb215c2a819) (leaf 0x20230440841))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x10317b) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1de344678c7)) (.fork (leaf 0xde1b43582b) (leaf 0xd259d338))) (.fork (.fork (leaf 0xba13425845) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1d62bc568ab) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ca31461845)) (.fork (leaf 0x1be17c2b81f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1d239c728a9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba3544a855)) (.fork (leaf 0xf61cc29833) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822c4578ad) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(start h 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(prev h 56 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x14e8ec)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1ae15c29847) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1be36c6989b)) (.fork (leaf 0x1021e43b839) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1da3446688d)) (.fork (leaf 0xf21a433865) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x2023045e8b1)) (.fork (leaf 0xfa1742681d) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1da39452865)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1e635469893)) (.fork (leaf 0x1021c436851) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17e2bc5388f) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1558fa)) (leaf 0x17a2ec5589b)) (.fork (leaf 0x1b617c2e85b) (leaf 0x20238440861))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1be35c6789f)) (.fork (leaf 0x2022043c871) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe21b435865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1d62ec5582b) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ce35c638c3)) (.fork (leaf 0xea1a432825) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1d638c5586b)) (.fork (leaf 0x17627c4d893) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1ae34c63897)) (.fork (leaf 0xea1cc32855) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x5d03a)) (.fork (leaf 0x1e22c456891) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(pinD h 53 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x14d86a)) (leaf 0x17a2e45a895)) (.fork (leaf 0xb215c23817) (leaf 0xba1540e815))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1b235464859)) (.fork (leaf 0xfe1dc33857) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da374668cb)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xc758723e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1ca2b452825) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xfa1742d81d) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ea39471865)) (.fork (leaf 0x19a2b44888d) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17e2c45788f) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1538f6)) (leaf 0x1f22e45b899)) (.fork (leaf 0x1b21e42c857) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021fc3d85f) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be33c6388f)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1d62bc558a3) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ce324638c3)) (.fork (leaf 0x1021842c821) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1d239464869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023c460881)) (.fork (leaf 0x1822c457831) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x150870)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfa1ec3986b) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d21a433829) (leaf 0xced96242))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1de39c678af)) (.fork (leaf 0x15229c52889) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3bc73867)) (.fork (leaf 0x13625c49883) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61ec3a873) (leaf 0x129822))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x15787e)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xf617c2d84b) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1e639c728e3)) (.fork (leaf 0x14624c41803) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1a233c66891)) (.fork (leaf 0xda1ac2682d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x17a2b45288d) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1d633c668cb)) (.fork (leaf 0x1ca1d432845) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1be35c4b857)) (.fork (leaf 0xfa1d42a835) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 55 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1616bb574)) (leaf 0x1e62d459893)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12620c09803))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1ea1d432835) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d6334658c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x18c7112ae)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e63ac728e3)) (.fork (leaf 0x13224444809) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1e2344678c9)) (.fork (leaf 0xda1942682d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1da2b45282d) (leaf 0x142e7e284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1736df2a0)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf21a432849) (leaf 0x122894))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023c4778ed)) (.fork (leaf 0x1622a452889) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ca324628c3)) (.fork (leaf 0xbe16c2781f) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x10813f) (leaf 0x1ee39c53867)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xf61dc39833) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb615429843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14f69728c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 50 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(inc h 62 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 55 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x168eca29a)) (leaf 0x17a2d452895)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1b23544c859)) (.fork (leaf 0xee19c2b837) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ba344668c5)) (.fork (leaf 0x398370680ce18823026) (leaf 0xc8589310))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xc21742681d) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3a472865)) (.fork (leaf 0x19e27c4888f) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b6354698c3)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1622bc4782f) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x154878)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xc21642a819) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de37c6788f)) (.fork (leaf 0xf61ac2582b) (leaf 0x124898))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1e638c698b3)) (.fork (leaf 0x1762bc5582b) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1ce33c648c7)) (.fork (leaf 0xea1b434865) (leaf 0xb8569236))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1722644b889) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1b235c63857)) (.fork (leaf 0xf21d439855) (leaf 0xf15db256))) (.fork (.fork (leaf 0xba15429845) (leaf 0x7)) (.fork (leaf 0x1e22c457831) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 52 6 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x164ec2298)) (leaf 0x1e62ec59893)) (.fork (leaf 0xb215c29847) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1dc39857) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1d633c6588b)) (.fork (leaf 0xde1a433827) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x2bf)) (leaf 0x1121bd)) (.fork (leaf 0xc21742d81d) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1e639c718c3)) (.fork (leaf 0x13623c45883) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c234466891)) (.fork (leaf 0xfe1bc35867) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x152874)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xc21642b819) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021f43d875) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1be3446784f)) (.fork (leaf 0xf61b43582b) (leaf 0x123896))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1762b45588b) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1aa33462845)) (.fork (leaf 0x1021842f859) (leaf 0xb4561234))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1d239c64869)) (.fork (leaf 0x16e2644b893) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61cc29833) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1622bc56831) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 51 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(start h 7 (by decide))⟩,(bitC h 29 1 2 (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x16ced229c)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1ae17c2b847) (leaf 0xda19416825))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1021e43a839) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da3746688d)) (.fork (leaf 0x1d21a433865) (leaf 0x121812))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x18e31461883)) (.fork (leaf 0x10615d) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1d239c718a7)) (.fork (leaf 0x16224447889) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1b635c69893)) (.fork (leaf 0x1021c428831) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15e29c4782f) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x185703604)) (leaf 0x1762cc5589b)) (.fork (leaf 0x1b61742d84b) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023846f8d9)) (.fork (leaf 0x20220438841) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1b435865) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1a232462889)) (.fork (leaf 0x1ca1a432825) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1b627c4d88b) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ae34c4b857)) (.fork (leaf 0xea1cc2a835) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x79072)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 53 7 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(prev h 60 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1626bd578)) (leaf 0x1762dc59833)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1322240c809))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21dc33857) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1b633c658c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1da3ac668ad)) (.fork (leaf 0x15a2a4528a3) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x2b7)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e6394718a3)) (.fork (leaf 0x19226444809) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1a233c48851)) (.fork (leaf 0xe21bc3584f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1da2b44682d) (leaf 0x144e82286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x176ee62a2)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xf21642b855) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1be344678c7)) (.fork (leaf 0xf61bc3686b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15e2b45588b) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ca354628c3)) (.fork (leaf 0xfe17c2b81f) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1d239c728c9)) (.fork (leaf 0x1aa25449815) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3746a855)) (.fork (leaf 0x1e61dc39833) (leaf 0x12a824))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023f4768bd)) (.fork (leaf 0x1622bc568a9) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 50 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(start h 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 56 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x14e86c)) (leaf 0x1ea2f45a835)) (.fork (leaf 0xae14c23817) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x106a0b) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba3446684d)) (.fork (leaf 0xe21a433865) (leaf 0xca58d240))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1da39462865)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021c437869) (leaf 0x1288a0))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1de2bc5582f) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x15587a)) (leaf 0x17a2ec5989b)) (.fork (leaf 0xf617c2e85b) (leaf 0x1b235c2c857))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x2022043e841) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1d62ec5588b) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x19e31c61847)) (.fork (leaf 0xea1a432845) (leaf 0xba56d236))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1d638c6586b)) (.fork (leaf 0x1b22e44c889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1ee35c698c7)) (.fork (leaf 0xfa1d439835) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xea15429815) (leaf 0x5b036)) (.fork (leaf 0x1822c456891) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x165ec4586)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0x1ae17c2c857) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1f23646a8c9)) (.fork (leaf 0xee1cc2b837) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1d636c6584b)) (.fork (leaf 0x1ce1bc33847) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xba16c2681d) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1da39471865)) (.fork (leaf 0x19a2344580d) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1622bc5388f) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x153876)) (leaf 0x1722dc54839)) (.fork (leaf 0xf21642b819) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1de37c678c7)) (.fork (leaf 0xf61bc3582b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1762bc558a3) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ae324638c3)) (.fork (leaf 0x1021842c851) (leaf 0xb6565234))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f23a472869)) (.fork (leaf 0x1ae27c4b893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12b826))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023e478881)) (.fork (leaf 0x1822c457891) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(prev h 51 7 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1706d929e)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf21a433829) (leaf 0xce595242))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x10d1a7) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1c632c61883)) (.fork (leaf 0xc217c2781f) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ce38c53867)) (.fork (leaf 0x12e25449883) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1e636c698c3)) (.fork (leaf 0xf61d439853) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x188f0a2ac)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1b617c2d853) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1d639c728e3)) (.fork (leaf 0x18622c41803) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e2344678cd)) (.fork (leaf 0xfa1b43582d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1da2c45688d) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b633c668cb)) (.fork (leaf 0xea19422825) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x105145) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfa1d432835) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x640a813024043084)) (.fork (leaf 0x1762d459893) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 54 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 61 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x161ebc576)) (leaf 0x1762dc59893)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf21dc39857) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b63346588b)) (.fork (leaf 0x390360680ca18822024) (leaf 0x11e88c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1c62cc51883) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x2b3)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1b61ec2d853) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d6394718a3)) (.fork (leaf 0x19224444809) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c234467851)) (.fork (leaf 0xfa1b42682d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x17a2b44682d) (leaf 0x1438d6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x151872)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xc21642b855) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfe1ec3585b) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d21a432849) (leaf 0xd159b244))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023c4768d1)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ca334628c3)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1aa2644a893) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba35462895)) (.fork (leaf 0xee1cc29833) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb615429813) (leaf 0x2023f47a8ed)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 50 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(start h 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 56 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1696cb29a)) (leaf 0x17a2d452835)) (.fork (leaf 0xbe15c29847) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1ee1dc33837) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1da374688cd)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x120890))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x15e27c4788b) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b635469893)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17e2bc5588f) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1816fb2a8)) (leaf 0x1722d44c839)) (.fork (leaf 0x1b21642a849) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1be36c6789f)) (.fork (leaf 0x2022043f841) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1be33c4784f)) (.fork (leaf 0x1d61ec3582b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1e638c59873)) (.fork (leaf 0x1d62bc5582b) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1ae33c638c3)) (.fork (leaf 0xda1a432825) (leaf 0xb956b236))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1722644a889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1d439865) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x4e01c)) (.fork (leaf 0x1e22c4568a9) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 52 7 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(inc h 59 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1656c3584)) (leaf 0x1ea2d4598a5)) (.fork (leaf 0x1ae1642b853) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1c23646a899)) (.fork (leaf 0xee1cc33857) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1d636c658c3)) (.fork (leaf 0xee1a433847) (leaf 0x11f88e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16a2b4548a5) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1822fc5d8af)) (.fork (leaf 0xfa1742d855) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19a2444688b) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1a233448851)) (.fork (leaf 0xde1ac3382f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ea3545a875)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17a6ed2a4)) (leaf 0x1822e45b839)) (.fork (leaf 0xf21642b849) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1151dd)) (.fork (leaf 0x1021f43d83d) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de3446784f)) (.fork (leaf 0x1d61b43582b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1762b45582b) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1151c5)) (.fork (leaf 0x1021842e859) (leaf 0xb5563234))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1e23a472869)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x2023fc60881)) (.fork (leaf 0x1e22c4578a9) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 51 6 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 57 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x16f6d729e)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1ae15c23817) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1021e434839) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ba3344684d)) (.fork (leaf 0xe21a433829) (leaf 0xcd593242))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1de3ac678af)) (.fork (leaf 0x16e2bc53827) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1c631461883)) (.fork (leaf 0xc217c2d81f) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1a224446889) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1e635c698c3)) (.fork (leaf 0xee1d439833) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1568fc)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1b61742d81b) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023846e8d1)) (.fork (leaf 0x12622c41803) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1a233c668c9)) (.fork (leaf 0xda1ac3282d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b234464889)) (.fork (leaf 0x1ca1b432845) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1be35c63897)) (.fork (leaf 0xf21d42a835) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x610a212422843084)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 54 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 61 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x14c8e8)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x19222424809))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21dc2b837) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1d636c678cb)) (.fork (leaf 0xee1bc34867) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1da3ac5686d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x2bb)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1d639c718c3)) (.fork (leaf 0x11e23445883) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e2344668c9)) (.fork (leaf 0xe21bc3384f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1776e72a2)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1b21642b855) (leaf 0xba15426845))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ba36c6685d)) (.fork (leaf 0x104a07) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1de37c688cf)) (.fork (leaf 0x1d61bc3686b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1762b4558a3) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1aa334648c5)) (.fork (leaf 0xfe17c2781f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e23a473869)) (.fork (leaf 0x1aa2644a815) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea35462855)) (.fork (leaf 0x1e61ec39853) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1622bc56891) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(start h 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(inc h 56 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 74 [76, 106, 10] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x16bed029c)) (leaf 0x16e2cc53837)) (.fork (leaf 0x1ae1dc2b853) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1be36c6589b)) (.fork (leaf 0x1021e43a869) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1da3446684d)) (.fork (leaf 0xd219c32849) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x2023045c8b1)) (.fork (leaf 0x1ba1742681d) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ea39462865)) (.fork (leaf 0x19e2bc4780f) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021c434851) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1de2fc578a7) (leaf 0x14585a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x184f022aa)) (leaf 0x17e2ec5989b)) (.fork (leaf 0x1b61742d853) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x116a2b)) (.fork (leaf 0x2022043c861) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe21b43584d) (leaf 0x12581a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1da2f4568ab) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ce35c678c7)) (.fork (leaf 0xd219422825) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b627c4d893) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ae34c63857)) (.fork (leaf 0xea1cc32835) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x6604c)) (.fork (leaf 0x1622b448831) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 53 5 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 46 [38, 14, 110] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 60 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1686c929a)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x1ae1642b847) (leaf 0xea1541a815))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1dc33837) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ba3346584d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc758730c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x10e1ed)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1ba1742d81d) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ca38c62865)) (.fork (leaf 0x19a2b44680d) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ae35469893)) (.fork (leaf 0xde1ac2782f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1de2fc588af) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17def42a6)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1b21642b819) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1021fc3d83f) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be33c6384f)) (.fork (leaf 0x1d61bc3584b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1762bc5588b) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x19231c61847)) (.fork (leaf 0x10218428821) (leaf 0x11b806))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1d239454869)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb215429845) (leaf 0x5)) (.fork (leaf 0x1e22c457891) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 52 5 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 58 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 99 [100, 97, 35] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1508f0)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfa1ec3985b) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21a432849) (leaf 0xcf597242))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1622a453889) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x19a324628c3)) (.fork (leaf 0xfe17c2d857) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x1de39c63867)) (.fork (leaf 0x1a625c49883) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ba35469855)) (.fork (leaf 0x1e61d439853) (leaf 0x1298a2))) (.fork (.fork (leaf 0xae15429813) (leaf 0x2023e47b8d9)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1578fe)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b617c2d84b) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ce394718c3)) (.fork (leaf 0x18624c41803) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1a233c66851)) (.fork (leaf 0xe21b43282d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1da2f4568a5) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x19e3346588b)) (.fork (leaf 0x1ca19422825) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1be27c4b81f) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee35c63897)) (.fork (leaf 0xea1942a835) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762d459833) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 55 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(pinD h 62 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb3e2b6852b0b1216d2166d0530c024152165c97318f625c2164c2150bbd0b1e83181b320c90b161228b6a85872ea45ff42c191f60a7215fc74d15f10ae63de8c8f0f7d0ac64bc897b17fd0abe5cd8ba717fd0ab62838c530a110a8e5f9821505450a9e4b58cab12d10a965f6875510f908ee11d8bf0854717bc2ed42a18a463164292429d9362297c51f428f8ede1ddc0e6428d914221e2145cbeb175a20ea144c9bb03350a16585874d166e23f45794281920a2bca139c1b30c75099e2ec8bf284c70cc4195819884c3140c28580770a5e0672119c33b046509760d2870f0e11096e5c28b6c84b3069438787510e11095622684490339091e0048b39174a2f4a122ca93152a066a120c97d12ee067a11aca0b046908f65248a4317fd08ee0b989d9046b283c0cf4233866a0662117c731152a1c22115c12b025a0672113c5d504430f5c1ea8198842f2fac1398c3d04dd05ce5f889d502e62762107c3c707860662106c3cb079206620e9c99903a5082e1c98399033908268429094837b06f47704207837a3b7a102c1bd1db9080e0de8eda840306f476c4119823237d20ffc1191be507f608c8df083f704646f741f9823237b20c0c1811bcd07de0c08de483eb06046f141f3830237820f8c1811bbd06de0db8dc883df06dc6e341ed836e37120f5c1b71b8507a60db8dc083cf073c6b541e5839e35a20f1c1cf1acd07860e78d6483bf05346a441c9839234e20eec1c91a6d072e0e58d2a83a3072c69441bf9a3607440df8d0c83b7074468441d9947232c451e41d7816a132408e41d59362074e52f8a36839b1f1c63d87c4838f0f440cc41c58e561f120e0c7cb0e2e1e520deced500023b5a018c11d0062048a0ddc093011106e654b8a99033500ee1b3803b06dd06de6de81a51b7d06066ed8ddd029f1cdc0c08bea823337a40d68dea821304246ca400b801636946ca814f0016070c0e78da50232356c6b58d7d0016369c6c28d8e829f35bc6168d70823336546a88c251aa5002e0e98119039e35b40e18d5f039a353c0e48d3f029e06e40dd81bd038206dc00590932122333a005c00b19b906de0db8cea8383071467a41bd8382340a0ddc1bd1a2506e60dc8d22829f071c6984119839e070c0a681c9039636046c18d6f1ae235ac6ad8d5d1aa2352c69c8d2b023206fc0dd8d0b1a1a341c67d814f19f1046668d81191a29074e6c28d9283a3074467b81a119f107460dd8cfa839f35840d38d62838705340e68d4c829b073c0e881c3037e06ec68e8d1f1a2e342c6868d0719f6053467c41d1839634b20e7c1c91a7507360e681cb038e34ba0e6c1c91a79072e69280031a4d072669981a31a69071e0dc81c31a4106e60de81b91a2106f60e081bd1a0107060e281c119e507160e281c72122423c66641c78016336a0e2c1b719d1070e0dc81bf1a1d06e60de81b919fd06f60e081bd19e107060e081c3211e423466541c3801633620e0c1b719cd06fe0dc81bb19f906e60de81b919dd06f60de81bf211a422c66441bf8016335a0dec1b719c906ee0dc8ced037606f48449087198906f60058cd2837706dc67041b9837206ec8459089198d06ee0058cd48373338c0dbcbe319bd002e5ef8cd08013002463a800a836b0024639800a83670024638800a83630024637800a835f0024636800a800f0024626800a800b00146078006835b00146068006834f00146058006800700146048006800300046038002834b00046028002834700046018002834300046008002833f2f945f08bfa833b2f8c5ef8bf883372f845f28bf683332f7c5f18bf4832f2f440054195979e002a0c9cbcb001506465e3800a831f2f04005418d977e002a0c5cbbb001506265a4800a830f2d1c0054185968a002a0c1ca77001505ce47a800682d322dc0014165916a000a0b1c8b30005057e3a2800682bb1cfc003415b8dd6001a0abc6e7000d054e371800682a31acc003414f8d22000a0a6c68f0005052e003868b000904f60038689000904ee0038687000904e60038685000904a600386830009045e00186810001044e001867f00010446001867d0001043e001867b000104360018679000103de0018677000103ce004866f001503be004866d001503a600486690015038e00486650015038632f8008819718e400440c98c6a0022063c5b1001103162d580088187135c00440c189a6002205fc327000902f6192800481770c8c00240b986420012053c31f0009029618e800481430c6c002408f86320012045c3170009021e18a8004810b0b5c000408385960022040c2c9001101fe163800880f70b1400440798332001203bc193000901d60c8800480e70634002407183160012037c187000901b60a8800080d70534000406982960002033c0cb00090196064800480c3031c002405b818a0012027c0c3000901360608004809302fc0024047817a0012022c0b90009010603f8000807f01e4002403b80ea001201ac071000900ce0378004806301ac002402f80d20012016c035000100ae0188000805300b4000402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x33c057808886e7017435783728b532fcc2f685dc85bf0b7c5f94319834a0c622d3c00105c60b62004c00917a507060e08be8867b0cdc19e81d4845f069411745a38886308c21e45a19472320c51f459f97e6176c63485d886170c2c09240cd834e03322cec5db17e5166e2ea8bf28b2317745f9458f90862faa2c6c79717d110162028bf08b17000445e458783622d2a0dac1b50cb503fe07f8be68b0721ec5f6458190ee2fb22bfc9db17e115f64eb8bf0848f2994123457b80020b622bbc9d917e113860d281548807100c5f84407880e2fc2204c40917e110362068bf0835f06bc270440b88162fc22b8c1a3011103e607c8be68207040c5f340fb81f62f9a07ec0fd17cd04060808be68653068401b4005800a0ca203ec00300f915be0d2870884db09b45f5426f84de2faa135c26b17d509c61388bea8abf1e4c5f4454d8f2a2fa22a2c78f17d1150e5b88bf28a8300245e9453f96d62fca29ec87d17d914e65b98bf28a6b2dbc5f9451b96da2fca28bc5d717e514460d186c28a1f21e45f644fd90ea2fb20f6c0090cc5078e29a853917f9072e0f681cb1b6636ac6d4813317cd072e0f18be71b0a36240e58d6f01aa35c227dcbed10ee325443d40dd81ba036c0cc44f9946e32b451e44f79c561f4c71644f58aea161459882e689e30ee412a840e89df068447f86ab0d2907163e581c489db00fc0ce448189023462166c2cd20b113ae166905683c7078c6cf446b88d6351221bc4371aa913a613d8279033a0bac1ce836e89cf2fac05a82b704d1139657f8b090585094e1278c3704a5138e2d0858f17f90e6e7a4839b1e95137e73e88511cfd13767cd8a111f39136e73e88571cfd13661f184cd0e02047a052c367014a0da226bcebb07c63ae226ace8b1d1a39f473f8e71189639a2269cf4912fe3d2a268ca1917fd133e41d8bea898f2f9c07d8c2901f1130e4508874897f1bd443a44bb8622149a25ac36f18260daa259cb05083512c60be889b17d512be5bf8b7b17fd12ae17785ff0a0512a6175852f0a0d127e5f38103182603fa24bc2ef0bda140a247cbeb016a188c134444b96de26745f844478ea21d640cd43e3914a2fb2178c2f117e5079639a87bc83bf05ac1ae41cf8ed21dac0cd41c38aea140a0dbc5a507c506060d08694829b1d943ae819a8233269c4d1819a821304846118126820f112c2238bfc81bf28ec65a8a368017123c24b8119030207246ec81b703ca077c005814d0386073c6dc8da91b7635bc6c281071ade36a46a080df17cd041e6a48d5d021235bc6d481071aa104266b58d591ad235fc6c781091b41077e0ef8d791b0a36320f2cd8503ca363c6d1800b1b75125e2338e02891f385470241ef88ce38020e4c1ef091e078c6d181c903ca3642247cdb703c636746ca8db51b5630bc6d441e3839236146c641cb837e35d20e4c1bf03be35ea0dfc1e3091e125c0e481cb090206fa24bc46b1a8d123e21b8d56890334543578d16800f3b1c0038ec888fb3c0c0028f0488f33c4448d8f1288e73f342668fca88e340ac2c2902c859b0b3482a85f120a50b361668bf288df41d40da907683cf41f4004907e83cb077c6bf81e7086e070c6ad41df83ca11bc23581de88df10dc6ac446b9a822f9c04f8d4288cf37dc5f6876d1bf1119677b83131de9118613d824f08af025c5f3426984d22faa228c2890336242c51b429b9cfa0a6c73f44379aa202dc6a944359e863d5c7ac8f491e963cf462f8f3485172fac39a889b051510be0cf81a70339109e5f98b8316e11096184834105b1107e000833305c60b6220dcaf519662bc2200cbf107fe32dc4ed43ff93a62fc20aec7bd02ba1f021fec3b7075a06721fdcbeb0c460dfc1fccbeb06fa02b40ce437f97d605dc1bf43f59f363e7418a8a2117e10fc65f98b6b196e2dc20e3c3cd038d0fae5788c9715ed0f9e5f98bab151a2daa1f2c439011e10fa1f1c3110a390f865428a8703350f7e3c88be887bb1d5c5f6439d84ee09e413e819d07520e745fe43db8422084c0cc43d386de00ec2858503017a0f4a1ecc22b008603f21e9c07703390f464468be8874f022c0ce43a58ade15e45fe43a3845606740218104874305f4134439f855603fa1cec56f07560dba1c7c21301110e36486891303350e2e297853103390e265f888d1148e26945c08382870f2fc44ec8ca513b50e0e4ea8bf0870317b42ef437f84f209c21bec26904de01c41bdc27b03390de65858b0f05de0d9a1bbc88d17ce129404e80fa86eb0aac43b4373967a1ef21afca1d1446067a1aec24d183609421acc3070a5e0d4e2938c3b0a410b7e1de82de86a3296c5328bfe8593186c1644347937a1bdc51b4289937a0a2201cc03917cd0b368299055059a2e1c5f84345a0b6189482e431f8b2a0c7a1a1c7c518f21f0a19fc5ff08090c9e5488a8f03350c967188e46864739f413f8e7e8643299c520431f86220e4218ec9dd17e10b0e5ce82c286371d3c18cc7110e110c5e81e81b1207d0c567cd844f1f390c3e1de85d88617308409042ff9eda3e0a17ecfd7035e3f6217dcb3715f10bde82f82f685f3238c0cf42c7858e41a217bc2c720cd0bd62f685dc85e3177462385d485cf1d5457a42df8bda176216ecbf30c320a8a16bcb3715e50b563a488970f9a1f12169c7cd0fa22ffa167c1b1059d0b468068533201d)) (q (ReplayFast.packedGroup 6 0x1b2e7bd82099f1e3e8a0dfcd85037d0746104804b03a11b267948f3c806b03fc01a80fa8d8f3e6c22f8f9c8c4f189c30c85348d8b148462b85248d873fc480041e5816a04720a4c1e50e6a0522360ce531cb5057e5f587290b1e057c3e246bf8bde177a35ec12507ca08aa1afc22b0249056e7cd835f1f39055e0ad81570aed002659980088d770c3428e46b9918a162a35bc26b0a4a14b41c5852b05062ff235ac0a901991ace4b68ca712dd1ac677182f31dc91a5e296869682a31c2c2b7414982a21f120a1cdab1b52050c0a4819c8d5315bc0cd46a79f263e9a351c0c517f91a86120819f11c225ca34fcaff16122ffa1efcc8507bd1a6e4778b2f12e51a5e2958bfc8d2b396c73844e797d6188c0bf84e68d2726244c38bfe81af035c06c81988d2309b461c826e8a83185c312853e830f2ccc2a0418583062ffc0c2818715e51a3e5f882ed089210322c1c4fd1922160a1a4c21b04320d22346c75f0eb6066a345c4c101a61242344c7530e9e066a343c69903011a163b08b3715dd1a0e1b48c5106d91a063a783188cff231c2c5467994fe19e2314c61b0c5214fa33ecacb159a067a300c5f30c02146a33dc755160a2be233cc8cb0b6119de170857a8ceb0c342bd42f585ea2fca2cdcbf30c36166c339c21f043a0662338c2e50af519be04e840489671d54259466d97e62e04541851a869700f40d5832886930d241a581988cd702745f8466995122a2c0cd466791ce162a253ca4b094e2fc2332cfa71f520c547c78f711ef5198e5f88a47070519865f68749110a14f232fcbed0ebe1be427e465d8a5a182c293465b97ce040c60e80fc8cb3188c0be851c8caf026407f4437a02210da32acfef2005194e7f78ffe840b3f947e182048ca33e7c7d8464f9eee3e42326cf771f15172e7a78f648b8f001c79c45c39e4a3ce223ccf251e7d080610084788b833a0c74c45b99d063a7a2dbc3d91cd916d672b8e6c8b67395c73943b7876e391a0f4c1e91c45135e7058e22890307a470e447d9c163872238c46f0b963e82237c4650b8e3e32232c4650b863de2232c1f50b823d9a0fac1e109ae3d420f0c00708fa3cea003c46503c207d40038eea88cb119479341e188d607842dc8eb088d7119c2db8e9a88cf10bc2da8e84885f0f642d98e6e87b30f642408e5887b30edc2388e48876f07e42338e3283f307a40fc8e1e8377068c009820d037507a60f881e91c190eb600e801b17ce034c1ec4037801e00340d0805f04c600da18dc3b7130a262c1d6842e862f1d6c54081a50e621c4c38441db834a2a2c18d41bf837e36640ed846f1b6107c60df81f108d6366a166c3170599175e2eb82cc8bb70c5c2ed464b8bae176a322d00b203518fe804901a8c77402c80c4639a012406231bcfeb1ff518d67f58ff88c673eec1d346319f323eb2317cf971f5918b67cc8faa8c573e5c7d546159eda3e12309cf6f1f05183e7a28f5a8c1b3d1c7ad46079e8e3d722fec2031e6106f675281bc8bf33a9c0de45f79cf63a3a2f8ce791d1d17a673d8e908bc7393c73141ff9ca23992005c00b1c7d06fe0ff81bf1aed07fe6b98d8a83cf41b40f341f7a0d6079a0f7d06d20e10776835907083930724713400b8392002c71441cb83ba383a0e4c5e303de07fc0fb81cb0392375a2f1c1dd1c2517760ee8e1083cf41bc0f342c7a0c20b1a166d0510599176e82782cc89d7413427545d9a09613aa18bd029062d175e81383168897409422545d5a046112a21bd021086d11ce80f8436874f3f241d342079f8e081a17ecfc505fa11cc7e842fd85fa3f722e5cf890b8f3dd42e1cf630b833d3426bcf3708fb119479142039de2080a0feceef03f907ee77681fa88f33ba40fa4465800e11e423e8ee708ca3be223ec47d1e0d11e623c8f14837b3adc0de41f39d6a07ca0f5ceb303d5080675781e0800f16e410080071d5a135c75e4007800e3b2a2dcce970b6f3a042dace6b0b673954240ce4508e338bc233ce1b03f307a470441f19b5e076a0f4c46f08ce07e40f88dcf1b5a07a2233c4671bf511be6cb846b9ae6361a0e8cd0703a1082668281d083cf08240f3846f20f5079e0f3908284130824235846f20f111ae0f39080862f0c5c81d847120650c5e18b90448897112c81c84712061112e18b9042886f10dc81b8471205d10de18b9040874f0e9c2398fd4874f0bf47f04207840e11cc7e9420785fa3f7a102c20508e63f3a102c2fd1fb5080e101820508ca3c02102c47d1e1d080e23c8f1c83fb07f410184651dfd080e23e8f0c83fb11e478d41fb83f607f42328efc83fb11f478541fb88f23c620fac1f503f6119477d41fb88fa3c220fac4791e2d06f60de81f509ae3b120fac0071da507ce10381f309ae3b0a0f9c0071da107ae10281eb09ae3b020f5c0071d9d078610181e109ae3afa0f0c0071d9907760ee81fd0396374c0fa41dd88ce37fa0edc1db03f607cc0f58dd083b7119c6fe41d183c210dc23581dd03a2076c240439d9f823efc1ce8fbf094e3f021ceca4b17e10e3e13d839c85b300041b7803b074e0b621bec5ef0c0617fc225422786fa2faa0bccbf30c2e089a057c1a3015e0e3a0aac1a5035205e40aa44d19f363e741fa84d08b63000448588e9117916be0d186cb0d8502260d18091011116b65f688a1097d12ee30b84ba884b000421245ab8346) (q (ReplayFast.packedGroup 6 0x19a44658b81024201a40b884b100fe2fb4258866117d101fe0b280bf033a08ac062809f052101ee5f68be70df601ec04f80c300fe12c43308be880ff2fb437d80c317da2fa43c0866080f72fb437a8be70df62fc44d281610a12140c05f80c9071614ac17980c10a6208ac036851d018a2e141ae807f00f61002060c0c9017e2f9c270872b02e214641158bed17d612c40a780030df2069437b819b17ce1bec5f889a50372245c2c5875f0ede0d740628b5101810a463c4853d0e922fa2090cbf111962694090851c82cb149c090c3131216162a061cbe702c2142412580bf01920e2c298852b053e08ac5fe80c30de6010a065c17b0a3901fe5088455083a10645fe807f0ecd0306267858f016e054c42d8291033e2ff446d80c1087103165f3838300f7129c019c0430de500be3248bed17ce01ac31e86430b7a17142e885cf0ab615642a5802f013e031437c81a50dee066c37a8be70df62fc44d283890cd2232c5c087a3070615f42538a290b160c4c22e84550b622f9c3d28589033a08ac5fe804301fa0da403d8032818b0584289402f805e2fc44d28bed0df2069437b819b1202291c51f84cd118a1bd42cc8be70df6165c2c4829d018a13345f6831312ba10e405a8beb11360584270814f05722fa2062c67f0b162d5c18e845d08aa1cfc5fe849f00f6032c0918be9016a1dc45f5402f805e1e54090402f97da2f9c3d186fb033a08ac021849f0202030c253802f08ba162414f8bfc805f2fb45f386f9034a1bdc0cd8bf1134a1a8c0658b85063a0594179850b0a0603240628069005e2ff23d4c0b7016a0a2a019c03302111e9e0b0824a8a27138428985088f4b05c427080770a4104860b884e100ea0482065c29f01951a8e5f888cb17020c72065c161049a142406586a28f47029c05d84b48f430bbc1e9479791da162a017cbed17ce1e5c236802f053e093c090479797da1bec01a8be9111a020c3a4879882431e5c5f4402f8eea1bd437d808300fe1df401781208ef7075452f891108a101ae3bd85bd0b8a1744035479d910a05843c4479b8df61dd43c8467f951219fa3cccbed0e6e14f2138cbeb04e23084136479797da1cdc330479582b21384038824c8f270584281467f920219fa3c8cbe700861294080478f894a1d0a3c5cbed110a13ea3b6cb310dbb241436e406b80d62f9c3c5806d00d21db2035cbed0f1e01ac5f487630f02198429e888d04951e3e0b084e08f1b2c2c57c478b80d22fb43c4888517d11e26155824a8f030f8c44d878117d51e1e44680f900862f9a3b8c77117d91e0e5f6816f0ee22faa3c0c0b504d11df637d877502051dee04e8be68ef3226c32f4775825a2f9a3b8c89b0cc11dbe4428be88edb1d7c270476b8df20a223b3c75700620f940ce47659e6a3d4c7aa84d31e42170a3afcbed09621d8429e4759975a14fa3abc12b0156048a3a8c0fb009a03f23a2c4c9016a10e23a1c2ef0aea0d9a3a0c24b00ea093a39fc12f02622ff233bc3bb061a19da39ec0bf033918ce48786328e7715d425546eb9ffa18e432582c7200a40542ea85d905ee1baa280c52f05d61402162cbf3175a0b120f8c6df03e116362f7858c8e6f0f8c44d827086db0d9462e836c88072fc439b84028e732fc404e87070bfe1cde63084048ddb17cc202463394ce1bd451b446d894e13342368a3e851b1bd414641ad835a067a2ebc6ed0bad0e761ce8632840b3f8c1ce8204886f1bb421b44738dda11ca17ec39d05f9177637785dc84031ac410040078dde1ac40e880071e7d07ee35881fa88cf1bbc0e884671d3d07f635881fc8bfb1ac42fe41cb8dde072a0f4c1d10dde07a20e4c6ef039111960e886b10dde11947c541e18dde1ac40e881e08b8f074437786b10b8d16de37781d10b6d10be37781d1085d11be0e886b10dde11ba0fac1d10dde1ac40fa8f6489030744377848088d71bbc0e8846a8e5b074437784671d310ede37781d1076d07e637781d103f107c637781d103e106fe37781d1037d0f6637781d107b239ca2f1c00b0bc507fe00581fe8c971bb432542cd8dda0b322edc6ed0bb5112e376844a8bab1bb42ea46379fc618da31acfe30c69081e1ce8206874f0e747de83a68c8f3f8c7f3461f9fc63fa2262c61f0b26131415d864703d91cae0be84e08e4f0c3421c44c389862fb2392c19d07160bac282472186463a2a38fc4c902460484058805f03311ae647486b88aef15f465185768e3b26ac4d6819a8e33034c091431b9e920c6c7a5471797ce126c01e80fa8e2b00f4341471387c6226c5f58215042d1c3673e82991cfd1c2e229845b17f91c26199833903311c1e5f8809d0bfe100a382cbeb175a1cd42c746cb97e23dcc18a86ca8e072fac311817f04d51c060e886ef03f213dc19246ff813a027c1c146fd948e28e2379cbe701fa306c08046f1858e176417b86ea8dd302745f3400b8dde3814374800a8ddf372c0b58dcc8ddb2cdc81a41d183a22f9a375d07303cd1ba60e581c88ad716542b546e789ee381a372c3110dc7165428e42f597e6185c17a46e1860e11242d146df9b5604cc6d440538072014c19440099752002236ecb0b057d1b6e59b86ad12d11b661c582a08daf1f2c39481cc8b1b18642ef41c197d21f2c38b81c118ee16322b6c56d17f91b563e687c08da70b4480a46d19182162a367d0012025) (ReplayFast.packedGroup 6 0x18640be85208f571e943d5804501991fee57b8c9315dd1fe626080308fef38d427b8be88feb3e4c8028fa70f7605c23f9c8c50232162a3f8c0d5051228da3f7c79d0fdb3e8c7d284dd1f0e19323f5cb37057d1fa604e824a8fcf0f044d28bf08fcb39f414a8e7e8fc72fc42058c1f08191ade59882be8bef2fcc2f786c48bd317dc2f48e7d1cfe39d47348c4b1ccd18d606a85808c3f1adc5f543a7874e187a0fdc3a70c6907ae0f581fa8c6f072471d461f8c3e18da3f0c61f1fed080e17e8f9f1f6907f60fe86b104063cca3efc1fd1e5d191e0fe8f2c85fb0bf432342079f72081a3edc31517e2056c3ef87db09a10aae1558be68f07044c3c147dd97ce04b41c481008243269409047d9894e1ee2337cbf10bfe19ba060c8cb01811ae647c86b88fa31d845f647cd97e62e0453e8b6c86970cec1a54671861a19c20ddc00d037519de19a86768aef26141fe898b0359114634c8450884b0eec1728424883f15dc5f843cd879a0c3420f45838b062fb23e4c70f0e9e15ba33cc9a30cf1135e2ee84d68caf195c5f347c78152048a3dfc919122e066a3ddcfb7040d1ab635687bc8f732f9c01e81008f6f06e429f47b58f9e1f0a0a8c72302a1035606a8be68f2b048c60b812487d70f841f5439d873a18d22ddc5bb17d1049e1d8879517f9011e0918c19024d01160228047049d1ece5f38097093d1ec653d8b2f0cf51eb67d1879d8c8e3ecc17e45bb8b762fb43aa83d08d2310c47c345cd8d222faa2ddc5bb0b9a1eac2e685bb0f4a1e7404b8be68f57016c033824e8f4b0134030824e8f3b1e745f58bed1136160a3cec02100320dec05680cc8adb008400f801906f615b237dc6fd03b2291c37d43d197da0f442c047959e920ed47a5478387c2232c2c543b19e963d241d847799e92317c7a546518ca208123b7c4291f0d1d7e5f68749113614f237ec9a90df91d2e06f86fd877a2fc237dc3bd17e11b165f9851718ce167235ac6f90dee0c9a099c13317cd1a8e29881770d8919fe0a68aee8cd71a5c0a081470715013e125804f04a1198e5f58e6709be16be7388e8683e32f9c6c281f08b3f06e42ccc9170b1515b611586b486f709e41bd45598be6177a2a9c51d0142149228ccbf30c3208542cf4513935e26cc0cd44db9cfa39fc26d886117fd14062ba82eb067613be01e836689d32fb40cd86f709f9078e097813103c608aa26ac5730ad9125e74684d51cce39c222ec3bd0c360e0222ac9a50df911463a584ee883b0aac146c28d17d9106622e827287bb2f9c523866a85230a442ba438f816215c21c4c0cf01a206620d8c4a317f905c630f8ff482cb313c204411f8b2e1492017cbe7005d031637c86f7033501fe04e809f0cc501b608e8c29023d01ae5f686f902c900be0b0802f0b8a174420c8bed0f02197a017c02f16ca06945f685bd0b8a1744035806d0aa6156c5f48763018a1bdc27d878b0b061e241f1889b013e01fc13440c596ca2d5c5f6819b048a19a40b48525092e1404298822b02e20e2c5f6878117da1bec330853d0f12027c06241718f02160a035c02f0ba206e45f686f700d501fe05b851080d701ac5f4402f805e06945f685bd0b8a173c03f876b0df21bdc0cd81710319065e5d78b74832b0c4c2d1418d9216162c47388eb0b4505c637c81a50dee066c5f382f30366232c0b080c080ff2f9c0b0807f032e11541c48be9034a0a245f6863d0c8616f42e8806b0ac60f743c5835d16ea160c2c081951136225c20e878917d60bcc04e809f0dfe15f40c681b080ff11540d2864907120a24017863d0c8616f42e285d10b9e05845f4878b06ba0e3c03f806b00da158c0b884a703b10e3e0d282890366291c0ec41b397e2103460e840682e313842a9855b06de00ec1c7819d17d6022c061851c80ff2fb42de85c50ba205c45ba807f110a05642c083dd09c1065e0d28389051211542de85c50ba2065c5ba84e900fd065e5f48649034a0e24144845516ea13e451e84a7146e246c2de85d10aea0bac177819d17e2010c1b483b3075e00fc22881610a2619245f68a3d0b06129c51b891b0c7a190c0cb8bed0b06020c07c85af106a09dc5f5419797fa06cc0cb8bed1136225c0d88bea8a271e2c1ae44e98f162fa203fc07f02b22fac1ae8bad00e201e4292855b09c111563248389005e18f432185bd0ba2173c5f48bed08aa06941448b8502c20d745bc85831136228c44b8beb09d2158c03544e983b206c613b827d094e291c11e81b10aea2ff427483af052111565f88513183a1152289cbf1013a102222acbed17d21e7427d4389821e03dc017864917da17142e885cf0b7a2fa43448581083a26941c44165821e03dc0b28bec883b2f9c5f886e90f3910665f684b10cbd0e260d2838307122faa200c4a714710e2607b877b122228dc26680b5087d032602c830a805f2fa401785d1019201a4036806a813f027c5f343838ef22fb2148c683008613a20b8c06900e21e0c1ae40c9805e17442e280c882cb2214344858082432e145ba40c997da1e042c140c3975a2dd203dc00308b20672035c4e117da12c42c1402f80d62fc44d281a517da16f437c86f7033600bc122807a81830bcc0e1407f82b209e41ae407b8cf216c41798161038500be017806b0c7a190c2de85c50ba2173c2ba8bed0df2069437b819b17ce1bec5f889a500f6)))) (q (q (ReplayFast.packedGroup 6 0x1f2224ec5ef0f2506d624e81b4915717942ce48a986a228fa453c5c30b95107e507841e914b2f9c25a849f017a08aa449cbf3170a146a178c23d05e10966398825891232fb43aa858083a307442378f8709ba194229ccb990a71223e0b084e0826f02ac09b8453019922365bc85348da3236436846939e921a4c7a5488991ba1b42443c3cf09361a2a3c6c8fd0f192206397856e90e72fb43aa8580906b2264455869e901729ec33d46679196199a377c44b0de11ac6363819d08b33e6c22c8f9c8c6f2c0c47e8af885e30d44520407b9f363e74363807b02b50a5673e82951cfd05ce1e782f082af05cc0ab819e8bcf00e443945c78b8e172a2f0c985033d176632881d1091f0c547b844718bb20bda17ec5e10bce2ff2102c80b1c86123c17e41d19016123c7218637040a1ac40e886ef08e23ec2380ce43091e1c022e5c80b0b95001e721848f0c6e001a233c48f1c86119a30ac80b0c290bfe40582fe83d3123c0f444659016123c721863708c907862478e4303c1171e2478e430b8d16de2478e430b6d10be2478e43085d11be4058e43091e18dc2374481891e1202235c48f1c8611aa396c48f1c861cb21dbc48f1c860eda0fcc48f03f106fe24781be864b390c19243d99c86123c1ec45e39c86178a005ce430016393c73242c7906a0b1a17bc83505ed21f64058f6890f7390c72648799c86392a43bc80b1ed521d630185ef0a3521ce02883288a2f2fcc2c88c490a2d04d615981350f8d07d6721880b091e07842e5885103e91bc641a85db0de121be1918e6690db180c4318402896312c43c0486b97e60bc410c822090cf3a2472985b490cb2c143aa8af090c72e0404e8bf090c32fcc4d2866c90bf243c51d44e589ca1a7c5bc8b748b7316e40f5485d829e1ef241ecbf31706146a205c16110790f061e089a50815215605f8079033921463bc8f34906b416c312905c853339dc24b429585320a540ce472197d639a473a87208fe31fc45f647f78a1630dc28341ff8c3607fa33ec1712009184e48589110335052e5f985ef04ce14240b082208277052c09d867d15a615d430942df97e6186c16f47f18f02143a277c4a509dd1bae25286ea8f0b0bbc0e147458b82080238ec2ef0bda142a375c04306e119fe32686508c2717b4177850a8afb09541de840e850f39f41438e7e832712940c944d9891e365436f81f882ab05840aa44a98e3a2fc20f8c1f1091f35bc06a8d7088733974738883487ff191c7a043458c360ef42f98266816702cc21c41ff8c920f3c35f41ad97e20ffc65a857c81970c44065419397e20bbc39c418985d612a461b850a8303116450e81ac829b06741768260810b0c4431187448097214433f8b37009626f4144814d15e60354355818109f61e145f4404b966e21440c4814d15e6161406a867f03361aac0c081a108ee2f9c069804b146e0764266893307062fac31180b5032602141c4419397d6188c5f6801702fa2fa43c2850f07b61e020c4cbe710a219fc42a80d501ee2cdc5f6876115e613ec274889b0b5a40745418a8d1c8636540c48beb0c4602d42c280d30fe21334427830d07120584255418981aa35c40df85dd039239340ff8bed11362fac05a8e69112e228c1f187611d263e1c5f88f7117ce36140698c290dbe3ebc3f8881309b207a479086af0fee392c73085e91cea06f439085fd1d4207cc32381890f162fa20c4cbeb016a188c734819305a23fb41a2880b1ca60c8c72d8e711d0e3a740f58f291e8610d43038f6b0c263dfc7c98631073a123c622821504d61c0c823814f0dd61f0c0b881890f7613447d3448f891e139c0a787c30eee2fa2042c2e3061a0d9c042843890b33d241fe8f4a90af07ac7438e9c8aef3d242bb8f4a90ab1a145f6447781aa129c23b81d890a70eec0cc484b877a212a427c84f0871214654b868517d9213e630843a909b2f9c3798103094e1bfa425c2550dc210fc055819c881b101402d840c85fb18dc17e86ef0d6207442388fb483d718dc0f542018c6e08020f9c63703e517e631b85f8837b18dc0de41e18c6e07822e3c6370b8d07d631b81f4835b06b40ce467f82222a6433f4849862212ec039851c908f0884133467f966e19fa1e0c3c113522fc20cbc9b1032d211622180490871096e5f989a504b5210e10d83d701620222420c1670a62142241fc4dd1f0d1b06745849709be1b0241ec5ff049520ee2c28a9b0a0520e6253849b094a28e44d28bf08f6b1a943da48379e92262c7a5483586463a1a2f5c5eb036920c648886ab12d120be52388fb147d145628a8ffc905b220c4458bfe8f671a943e787c08ef7043407b86f90ef51e963d287b28dc71b8c2ca80730a4d20ae0e18575105301dc285456d812e15b2404c10d02221d1c388872f1011209e030826e904b2a2c18c482384fa09dc5fe48218152011a40fc2ab0a7920765f5827902ee09c240dc881112e14f240ccafd164e2be240bcbe702561eca0d8c4ad03612056399856e9027241422a4811921e0a72407c90f03a518de75582ab1d51072631b81c9101a38820e4c1c91c7120367158e2d18863862405cf611ebe0f044d48bf0901319a435448078496020c126480584221caa401cc450491100624c84008927124424e849317f920065f6889b0ec613f2180c3010af51ffe2ba82e306cd06ee1c481ba8ffb) (ReplayFast.packedGroup 6 0x1cc135475997e61d621f3cbf313620f9a0d9c7e7089206ca4b8c255036507867298beb1cd20c8c0f0487783b228fc437c90b018916e66c28be71b2a1b7c3f94325842a2fac3af41eb83e2177471088ed08fa0c9443b8e53085e07ac43785b883bb3ff47f99001202e176c0ee84710d9e112a4b6c61904cd0c161c583050a4d25ae0b385310a09257e5f98b8112bd094e154825292c717d4139457381121eaa0dac5730c820aa40da49619f4618e40b8879d200a3fc480a86f092bf19a428d495d9352269449c495982c20d72283c07300de141a414c8290a050236046819891672664459408d91ba0e240464957952a15ba194c0d1065122ee4d288ba92ab0bfc3154491897a0f3c24845798c7a15e2304cbeb042a182413e826e92a717cc04e84a5041a103a4a8c8850e361532401c2ab1005157e3e7855e90171efc405494f97e625365c289348f570dec3d5819c82ab06641ed81548a3f0adc5f541478172147a0a0c141028e067228fc0870a3d23263ce88c91f45200e401878892972ff4411829f049d207e1f1881e85270a4c124494995fe2be2248c0d709361242378c6f108961b3e7fe82d10d9d24ee0d5893a928f15bc340816b0a110d8e442878886af0d541ab86f286c30d841b186f285270a5c149819c9093185c424406380c60adc49e494582ea047a4a1c09702051eae04b87aa8f63243c3d849418c2e1b9249cc2150c36099a07dc2ab01f517ae44285808b5f396c2d788448af315e42f548478c36211a0d4c16706ba01e4284417b835208640bd888e8197185c0654821825620820cbc669032d022613c893880832f9c1c48199011201043a0822b093d24fe1c480c8927b132445a42f7859a10dc17b493b8352066249cc16706b924ce4428932926f2a4c35c49358a6a330c28d47c782561f1a499c581190214f2498ce8703e513665f38d8509b124be7ab861489bf1d1426f87f28bb311942ec492d97e6185c133492b89a63c8241dc83b15dd24a619b88868bf704a40ad41ef811a06620dac5fb0369079e0f781e6924f02ac09249078c3608842ef40c3848a030a28bc603170a145a366c5b9120e07aa20fc6cd083d0c8637a83208d673e8c10346a18fbe3d022d5c4a31045087e10f85aa8483090435086a50d651aa634686a891772e0445d486b8e6a05243e287d5033d0b262f983bd0591199e52f877b068e19a4333819a8faf035440b41f79702030a0eec1dd03ed02ce30d80b2832f2e040cb41798c2e21ac0bc46638cc621123eac7d50fae2ffa492ca850ccd248e0df847c92033d5c42a48f78be6027412748ab8c0a22aa3f7c64f0fdd09b65f588f706f609b40ce48f7817e0c0c21d48bb94fa030a459ca5f105d21ee37f824a90f3016403e48779ca6396c2d988f690133e547d345198bde14623f9ce53085e1d14437872c830f2ed40c342fd825604bc09682fc8753208c1d783a88377008405482268027004c00a81ba8bfb240408b87f28b3f043c089859e8bf3045c40441fd8bf207f20dec1bd03f90b1e0de85fc83df0b1c0f741dd858e077230ac8770c29219e43b8f8090ab21dc7bf41c9839221ea0f9cea303e5210e71b887889e3126427844bf897e2fb2187c30f17e51e0e59788ba8ccf266c3334345868a2fca0ffc21503fd1d1e2268623077212f40568311088919c60878782806f034401b40cf819e210a0a8c74702a10eee1dd8670887310e4433422d845a1b2a2dbc06710a908062db8200823b22cc08e40c9825a0322057c0910b55028e04a80ae811b028c046472d8e5a0802490cbeb0c3609ba2a3c547201913ae4878aee88cf3a1c2dc443989d610e21d4c3a906f507ae23381ea8d37297c34d4831864a16ca2e0ca5f106116de2db83230b81247e028819c90fb3d5443e491d861a066248cc22b0f2924565f981b91125244e159869685fb04c417e49118dee1efa17ec2fd04c113ae4838e8685ef0b1c27581ef05ee079a484ca4314b628fa483c4df1cd101b605a82b700d9240e79a8f3c91ff243c47544bf913a12fa41bc7e120091de67a489871e9517867a48f4b106e17823b2c87d0ef21d9247cc0c5102523de43383231d0d23d606a84fc91e7291c4828a3882e72fcc30b8172828b051433548f18b0a1fda22fcea103e5060622f81808e4f185c0cc82210e4d23b671a887891d72bcc65e8aee861f17cc18740b387ae02ca472cf5310f9238e06a881291c3291c06281d887530ea441148df88fa0c92278c09d09e1237610c821b0331120e2668483147d00161c9800491b7311413545478a8e403a46cc3251cb920ee41d8af291af228435648d5864a16d2136c07304d9234e7cd8f9d0d8e0602239c473119f13ac17b45778b8615dc2e548cd9e563cf20c0ca230301217642e826c91933e3c463cf5310fa3dea433ce5d1cce198c7388866918b3e3c3d648459d3a07aa39ec3251cba39c2046c08d0ae1110e22188450e7915262fd8bfc86130c242bd446b88d608022a3c5470a920672461c89b0dad2306154870a917f0f8c44d878117d6311405a826a891f0314407422d9efa3e3c3f6848f1f4508a6114822d0a0522f6055879486970174068834a91772a3445cc7550f1922de00080c4806f00f401b48b5816a01b2459c3e309f922c63578108915f031451c48ad94be243c51f45eb855212b42f547938e62)) (q (ReplayFast.packedGroup 6 0x1d0404f86e9035221a4441888b0dee1be43a48b810cd217e45ba80c50586232c59581ad031a1ecc0c043f380120ece0dc8b3709ca2be21cfcbe917da1bdc37c88fb04b906a62ba81a8871f0f9448f86bc86df2fb45f386f501aa1dc43308beb07c61e0405a81770ecd0b661ec884484bb06e458587ea849f173c127833505c619d2127cbe70696173c127817b0119093e0178be70696033c0cc424d82d6092e17181c2820706741c58944811f3e943ce406997da17442de8be9002605ac3c2871b0e22020c2e786490c7a190c125824d100e01a42e885bd17d2004c0b587850e36040c3af406997d609ec1d4802f04f209ec13e8be702c60b6410f84a5081e08cc12e80010af62384047806906d9092e04e8be682070aac374824a808b1dc43c4875e80272f9c0228be90b7a17142e88013013a0dbc126897d005e093c5f580b502050dbe5f384a50b7a173c1b7806708710dbe2e88be700262fa42e7863d0c8600bc119824f17d609dc13c827d0752097400882e10af6254c047837b0aea1baa16ccbe705c20ba41c4819d04561e4212ec23317ce12941c481990f7200f4098822b074a0ba41b8424f97da19dc1c48199007a0ddc3af422797ce09e401c416397ce129420282e10073087c20484050332029c0ce80390fb9041e25381d882072fb4442875f0cc20f8c137410185de20aa045c0390ef901165f38107008a022c2e785bd020202742268164820300bc1c480258ba217142de8be9013a0404012898d0b9e040c2248164820708ac5f4802f033a066401c805102060c2c155836e82032fb43a4806f00ea1e641558885049d009604e85cf0b7a12942028409014e26440688bed094a308c04e8be90e9217142e88025022a03fc1cf8101046200e43cc806f04a90096068809d02c60424012810082c704b4115822700ea1dc43af82ab11ed041e5f48bed0e9216b2058c0190092089a034c04306f5011604580830b9e16f42e285d117da19245f38045021e242c058809d05b20ecc14f8069139e272c0c681d907e60fdc0b3879b0af901a600980690bfa162c46589c9094a0a7424181610aea2604083404584ba13ec1558be70116173c2e880450712058c049838e82c7022c0cc86e90365041e11987a080d3020c2e785c50c7a190c189816311d201a40c680d1089e112408389df0b121f6428e806f04550ece041890b17d217144e689d10906162c4c780b506df1d7c5f542d997ce0b6403481b285b3020c4858be70b9e16f42c582f3094a06cc4c8840e81632fb4041890b17ce2fa42de85d1055622143748741094a06cc263804300d2162c179857c80d3020c485811702c6239c058404597d209742c183e30b7a17142e88bed005e01a43a48581110a011444d826884bb2fa45f686f7018a1a242b7814f034a2f9c04585c50ba22fb4067819904ba0aac11887370a7909765f3809d03672f9c252803d098d022e0458be90b06022c5f480010b7a17142e88bed0c7a190c37c80d50dee0314344853d0556221437481b309e6260c18689848367093c3a080010d120b942b7814f17ce22044c18beb04ee06cc0f183b28367142c2a58524811719245f685d10b8a16f42e7808303662f9c1f18be905ca005c008808b0c922fb42e885c5010606cc12e83e300020314438856f16ea053c4198beb016a09a2045c33503b215ec2538a470e86010c2ba836f0116226c3c58beb0112254c113804905b1097600089cb03b21be437b86a9029e1e020d9c2e50b9e16f4374840517ce1292041cbe90b9e16f42e285d117da18f432189a516ca26c44dd89bd17e21a245f3898d0106097444286e90f1223dc0b581b3110a2fc4374878902d626343c0814f00d21aa40d0819905ca101425241b38b0623d432f876b0d5206944408983029e2fac370837b006a1df42508039104606cc0cc425d810626ec4de8bed17d21a245f389a517e22d942de85c50ba214f42c087810ed6053c12e856f02d61fa20d9c5890d75020e2e889b1134a2fc45f68be9137626f43448be70d1a26345b285cf0b7a171432182ab0a7a160431a875f07c61e043b58beb029e069405a856f063209bc0b58071010609ec13e81b3033a08ac3b383ab0972014426a819905ca140a0d9c9a517e20bb40d9405d871201721d9c98b01fd0eae29e863507c6042202ec19900ba0422018c3e300610ea613c827b07520eac1d9819c887f2fb43b085ac8163173c2e28bed016226440c680c485131be437b8288816302c42e785bd0b8a1744324898d1322066421f802f099a026451d80df094e1022144c24503360a242d842af855e26224c5c4a10d2d02c605580b11315249e0958926802702c400949938ee22faa4c8c5d1131a11344c5498f8626239c427498d8162004a4c5c02f033126262578b74930f227c123468d97da1a342d649858a42053c35449838e621aa24b6c96d17e525764d2895d17e5101e6608af082cb2fc40b284068d83396c3908e770d81260600f80190156095421f48ef94be243c477896892ff0aac2c0497d889a02ac09580cc88730bbc20742938bea0a4a1ecc1f10bba38844768e5d07b210e40f5497b97e6269428d41c197d21d240e04979960a2bc2366c42f0d9922f609588bc8e5b39a439649779b2a1b7c24045918dfa269430b859092eb2fcc144851a84d713dc5f4407380f2) (q (ReplayFast.packedGroup 6 0x1d670c8be91c0a13dc46f40698b12164c39f40458eaa2fa2020c1310972048a01cc74f12ad00be5988a8d0db9004e182819c801b2fac1bd819d06ba01bc138400997da2fa42e785bd0ba200243c5800d17e2160c27d889b05561ba45f584610e8200bc0b1400d8c922fb45f38be900121e2c067808303b2291c25387490b7a17142e8863d0c86160c1ba83e311362fac23080b5005e09bc11983a9052100265f680090f520034041864917d21d24009822f018a24dc33c85750b7a0a24179882b00021bdc3098be70dea03542e785c5035a033c24e823303320f4c253846d053a0e3a012c2331149004e006800917da1be437b824517d21d242de816b00261c4439881c318a2251c5f685d10b7a2fa41278009001a05ac009870f0e22070c06a80b917ce077c03c822b06ae092c39881a50dea1d240d680cf033a0664021805100fa0eac3e988690399004e06280c1051100365f686f90dee00241228bf100d10026004800d17e22f9c252400d801a00bc5f88bed17ce1bd406a8be90b9e16f42e8801317e202745f34013880a004c172802506ba01141138bea80272fa43b88beb17da00340178bf117ce1bdc37c85cf0b7a17142e8840505ca00e40bb827100f214942a580750cd21c6c009400d97e22fb45f380d517d21d242e785bd0b8a174409580990cae1024155806700921d7c13783e30a7900260d6839f0012046c3248be917da2f9c37a86f701aa1be404185cf0b7a17142e8863d0c8600bc006804117d6051c334806902a2066401e81a903b6053c1388197025a01442f3830b0ab610cc28e4197829e0dec2a9854b0b1216ac052414797d219245f3839f0b7a173c0418009023600bc2e885c5001a01042ba8075030207445f6864917ce16f42ba85d10b8a2fa4041824f0012010403a8181025a297c06a803d028e01440cb86f283a3010c0cc87ff094e20420d4c6130ccd05465f686f70df219a45f58001018a076c0a8814f04e206a45c08be701aa000c021812d046a1bcc253831d05e619d20d4c37b05b60c020cbc7cb0dea03543a484a710ee1c8c0e683e3021106060ce82eb04c1051e7fe82d11fda19247d7800909ba3a4c70281cb03922fa412784f71c3238844768e6117da2f9c36f8d850dea36543808e5d1cee125c22f82d90fbe0e7c7908f29086a002c2f481fd1e86181c30a811b007a1e3c7b888550c5a0e7431c85d10b7a2fac734820108f21bdc37c8749010606043308897114606e44878b37024224240a38af883030b447f68e6917d63ff436f8e5303c20224191887d063607d47bd8f950c9e3e9c7d187bb0f3a05c47f890050da61b3c22582cd03ce233c21b86530ace074401b8f34828f2e6c34f407597d614c40bb850900ea09c2020ca5f17da1bdc37c87490ebe226c441890f12120fca006cbed17ce1bdc37c800d002a02bc5f5875f0ee2065c15580410aea14bc0c4411b8c92246c14e84a7066a0cec2a88bed17ce03542e7811b0256023437981a5069e199c24e411b97ce00bc067823280132f9c0d6802f019e08cc7498e05049e38645f484f717da19246c286f51b2a2f9c36f870105b20e7c7908f290352132479a8f3d0ba217142de85cf010606b40a388e51f0e072c0e48e2111da398472e8e77092e117c3ef843510ce3e4c332800b0bd207f47a186070c2a18c47d787bb074e133431e864306d219842dc85c30b96060400486490ba217145f48083073e06a40d683690c7a190c2668bed0dee1be43a4811b0ebe17e4309890911060fca004c75f110600241b741819c3213dc6c286f51b2a2f9c36f870105b23c8479484c91e6a3cf447281cb039238844768e611cba39dc24b845f0fbe10d44338f930cca1eec2dc85c30b9608b43ce87e1001617a40fe8f430c0e185431883a71ffa40143228e5317d639a419185d902363fcc7f682d10da61b3c329844b05ed051e5f68f491e961de41fe881d0ebe1dc40c0411b8dee1be43348c2309722f9c5f5881d0766053c13482710566046c08a827d0752208c1d284b50b12051c292819d018e0fda1d9c1db0c260eca1fbc04300f90ece59b867a86d32fb43248be7019e0e7c0d484b9184606b40178e931c0a093c70c8be909ee361437a8d950dbe1c0416c8f211e52132479a8f3d1f0e072c0e48e2111da398472e8e77092e117c3ef8435001617a40fe8f430c0e185437b80830b8a17447d7863d0c860f8c44d8781112e228c389860917d639a40a7827707520e9410081270b8623942e588671f2618c433287bb074e0dbc0ed80c50c2600042368199007a0da21b7c6491f5e3e1c116879d0cca1eec3f08ffd200a19145f686f70df22fa43a480831fda0b447f890150d9e06e44878b37089601a44848af9059a3dc434f81e70c9a0fd446786510ca610da0d6c021003e00645f680d517d21d242e285d1102e0aac3af83f907c614f20d4cbed17ce1bd406a8be90e92173c2e285d10352243c1cf8bed0c922f9c2e885c50b9e2fa4127836f019e0aac3eb802f0466035404185bd121206b42538181031a067418385a308861e8c2a58526835b242415587d717d2220c37b86f90e9228fc53281ad076620720d6ca6517ce033c37a86f701aa1be40d68be90e920eca0d6cbeb016a0e3c39341a98ebe2fac40e80b50ece0f8c29e418d97ce010c09680fc83030aac5f3801b103a) (ReplayFast.packedGroup 6 0x31c01286f70df209140908beb17ce085412185bf134a2dd45c0808907aa1bd406a890b0d7216c417989c5018215d45f48a3f02c2142c05884cd033208cc16a83b6818f03140d28731021a06640b581df04f6070c17583b7018e2fa216ac0bd0969090e00485ef0bbd08fe01783bd17d6186c10a83f282db1264277402f951a15ba012cbe702da1bdc37c85d9175a2fac10a862500121afc0b680c5077a2fc433c83bd17e216fc012816d018a0b541de831d17e100960b680d5018a033c01788e9060a15d417980c10fee20a424e823f0486009216ac00902da03145d68beb042a2d7c66186250d720e045f8402f97d200bc5d68be90dea2fac37c816d0dee176410a862501620354437828905e617bc0448bad17d6033c004821516be330c3d8855109ea127448387f7046600f425a8367017a11b41db416d8ed206b45f48cc316be1da40d28ba517320024270816d079e08841a58731167a0b5448782fb12121a7a0b6cbad17d618940b644e180122eb45f582c917e10ede0ce822b00a20c2a063c27d04ee09ec25c84cb09aa0edc281803d0af20bac5fe83a9033a08ac063805100f905b610a86be82b305640b684e08d9b2fc41de89708d973e1c36546bd97ce0e2411580990f71113e7b98bf10c9e113a120c8fb04811aee5f981b904b51ab63b288e488bb002422e41ef838e07ba31ecbf30c7a0bd2355c6fd05f31f9c5f9428b97e617bc10a896c82a72cf45f5828b0e0a2eb439a814902a6057c17c8ac48d5317cc346468f933222b2346c2670012177a058cbe717d61f5c2b680b105560f8c3a4853c8b87239443e88510b85196632c8bf0844f2fc425282268d17044c0888bed0ec20314276433f97e617bc496409597e2025419f4689829e1cd44a0468782ee14c429046758f6632243da41339b5604cc6d4466b95322a5c57588ae84ff216c13f8bea8ccf3e6c50c8f9c8ab30ef42ac43a197d618641d041ed857607b232cc4a50289195e5ce888c8ca7386427b85fc8c8b1b0422f46378b12164c5fe407580ea16d231ac76116622be2306c75517d116762f7859c8c0f181c30688511e81184e30b884a88fb07c423e457f85e615fa2fece2111d917ae08c882e887b021c21e45d98f7e0c9c2b544ef80c21a2a250c33b09dd03f64d483cf0b410016011801d0009029607e80a5094117362e6885c8ba312942c6432191f60c822e7c0ef1046258a2e5c18906f5032e2d280ca8b8b2cdc4878af28a970cbc2a545bd966e23fa2d3ce751d15168e1f0897885eb2fcc1de82f48b3f213c5f8459b966e1ab22c6cb8110d905965f883bd0be60592235ce53064611aa2c5c20b07210b9e58282e6800b095417480048af7246c19788ea8ab3185c2ac45719662202a0a2cbf1013a17cc0a2456f921e1a122b5c76116622bba2a8c6030bde092a205c8850dd2102a07acb0b01e9152e2ba856a8a8b16142ba8af48a872fc41dc868e84b32a4412c453b8bde1e9a0e6c90f039914de0b0872a83c7078c29b853b0e7d10ce38d843288072fc430182ef0805148e0bb85248a3b26943e6447588ea129c43b45198b1214ac116404f82c2005c46e85ef009d064e0c98bf08977165425d4511877a095422241d791420f8c44d81d717d513ce0cc822106130b8c18444ed913613f2275c11911c1133e2c78153099d139634b85088353180c2ff85ef17e2269412540f5920a06a2076c0f501da100a0d4c755035112a604f809d09521442263c90f0e9a2cdc41d44a18ea213b4341449787c219ea224cb370f6510f6224843c89172cdc24544918c2e0ef4370448d877a146a245c3e10c6d12160dc8bf289072fcc4d2895e88ff186435142fb921e0bea134c8db04d111863ce844f862a3e8a221c7530d0d109e5f98a83084d10de4868924886b0c44264844488672fa43448544883f2fcc3248172880f0c4432c407583e201d2202c70117d10c06188830087fb2f9c1c4881687ef2104628896a86fb17bc1be8bf287e700241c043d98392072c70243b78e9e251a12ec8fd04b90ece36681ea821b04344c1432d865a12421d5c2150b1905460a88be6874f0edc1ec439f908e2fca0fbc9a503ed05e60bc8bf2832f065c5f840b1804202c21c7c93317d90dd649c8bf286df22ac5f94369883e2fc21a7cbf30a8632ec28d40938796024a199c09912f90c764d58936815f084c057430d8a322fca182c9bb0b3d0c06311843a85ef2fc417484490fc508e61838520842f206c5f6406180c20cda091c30702ee08aa030c33906660f6c48d848d090a11fc5f686850672122c1998b370ec2166c54b8a990c460bdc05a8af30b0a23ac18083e3113612c43c0821705b6048c384817700c215c411c818086032fb406284fc85ef2fb43b085ac85c31d3457942db816a1fe216cca83107905160a28bf0859b0bcc37f42a797da1d542f5429d8bd62fb213ac7ed040d093e5c58b8f17fd092e49a8bf2846b2cdc3c6422fa026411c377422d8a4e30f4291422797e20bbc337414585c2101209fc66b028a04fc1c5421f8e5e22043b987c483c304ac32b41db8d562cdc153404980ce012413a41d1951a046a0e6c6f514ce037a0d6cb2f0d6a13aa0d4c40715e5065e04d844d0811058e18685a682a3035c38b8198828f2a0c43240938126087a08dcb2f121e1fea05cc8ed09ee2fa2041c76317d9))))) (q (q (q (ReplayFast.packedGroup 6 0xf962668a5f016a0f9221ac021003e006415588850f562f9a1c0cf29070110965f386df1b0a36547498be909ee38142dc82010ee239a220bc43b18ce11020e7c19b039e2052205c3e31136209c02341c183822fa2203c7491185070644281c0880b00241d08be6877f00241d0c337110d04ce09981f4870b3cac23c40c7818e113a1b5c3bf10a50d0630285e50d19057e497815f07e50c060f886531c0d09960cc81610955094e70c840a838f09ac46a419f920210140afc8511e7904d67b889cb1ee502b61c9815e80b70bac1b5404d86220e84026838b0b2a101c02d84c900b202b41a0893f17cd02b61c8839880c323ec22a81d50b3d016e5f68623033e1d8445086e5029e166a026cbed0ec216b402d804d01a62f9a026c05b098a013403284bd00c202b42ca83110cba101c28c8135024a1c2c02f8641038e124c5f3404d80b612f405686230b2a101c1888445038e1224129805b015a12f41888623088a121c2ca8489080e071c0cf8bed0ec21b940a7804d0a9600a41858b3711ad094e1298bed0ec20a34155871684a7017c4938be680b7016c12984c917da1d845f38595080e0c4428c832f04ca03543ab8135057615b446087d684cb2f9c2c082ab0ada0ff420b816284a72fb43b085ac80b7188c1888595080e02b4212843f09920c04032843517e6019c229805b07421b945f38be904a6208449e88e307120cbc1718575070a12d2129c3e304ca12a43308252886b13d402f830b01a22f9a212c0ad00321654203862306221a1c5f8842504aa1d1c21f84c9086a144442783bf121e2fcc0cc805f03aa2f9c06a89268bbb06e4342429185220ea22e7c17d1239172e5f982150bed152613d838b0b950e1e2fa854882332fc408c838689cf2fac05a84e7188a1c0a1c6c38d0ff516d61f184fc83e307c44768843101a11f22d9c02509f5169e1f188a1116916763a2826b11a91546418885706ce14de19184de8a6738140df42e59c0a0c2206bcbf10cde17fc172880302c2035a1d0c59504590c865238320843b08741d0451d877a185c46e86a8847f2fa458c823e861f2fcc30b830e8a0b25445f444f584420212159c32b0e410a0e1598283015209ba0f6c4cb03d913ce5f9817b09df088419f423f8d3208fa276c4cd14be184a270ca5f136628da120ca5f0481137e73388d489af133426084f8899f1424628850488432fb401284fc882b1054210826689530aec489445d8ec213f2219c8dd0bed10be4d28bf30bde25720dfc1bf11da210c40689228817077c71088430ca6381c491420f8bc6083a202cf5910a9100e7ac886687e73d6430a43d98fbe181a1d9c7df1e850e9e32386068703191c7a141f39d1207ca1b3ce8910890d6e1ec8e5e86ab0f64730400b87b2002a0e4c1c91cbd0cae0e48e60863b10142d94309880a16d2182c4051cb907c60f884d683df07c42ee41bf837e135a06ec0dd03dd038e07185ce860703dc254410d86aa0432173cbeb00e6148a16cc4ed17d90b5613184f285930e9c1d942c78e92225c441887e8513195c5f9425f88ba0b7a126c59d17e505b61dc816c848b0aac20541ff970a100a0f0c2110a6d070e1958308837b07845f3415595060b9a0a9c51d17e5052616c8bf28277054c5f940db82762fb2051c0db014500161818004809f003c02740b99b0a02e45f488850e920a3205cce9303e217740e48d9502921b7c05c815503fe06f422f81c3080a1dc470341ff82aa07fa121c649125108fe5f488850865083e2f4820e83ff06f40ff845e841f19140de41ff9cc21c820fbc7610b7907a65f58e69064617c20efc1bf0bb907165f8820f044d070e7308e5d0531056674982c70386002c0ac85e91cbe394c3b88be8838707240f885dc836f2fac73483230b4d067e0bf81b682bf0bac25a41599cd22fac00583230be105560058e610bd1054e54687588293365436f81e8820b08ac08241458f7e2be201cc42f007104ee442889081470f1c0514121899a1e52086c20b06b620a2061c6f7018a1efc3cb40c1842a022203ccb3d0f6607140cf403989be1cb2017c07906b900960128a8d0add00965f38039004a0d2c5f884a5077a033c04e814511ba24ec0cc879b02ca056412a4025805e1cd444d803917e21bdc37c8245004a1d8406084cf167a226c0a9815f029204ec0cf40c180722fc400482c88073002401780c117ce2694086802f019e26941a588bb0dee1be406186030aea2fa409081a50e6600e41268198821b24a401287351136133c45d85750df21bdc0618b7916fa180c1228987167a0434062886f111224243b0886a821b226c08b810d0eb605ac0a985330a110486062828900020bcc24e8198818f193c3f640c181822a4c54a80c48183269406080250c062dd2060c02f0012085430d85df07aa0f5c0fb8be7018200940908b3d005e1cd444d821517ce022437b86f5016a03542ba80c717ce002410a861b0bbe0f5c1e783d5082215b42ba8be7042a02240aa801d05d609820aac735113613345f3822b033a010c37984a708da21dc48581a5021a1d6c0cc81df06e6097c08440c7818e055435781250eea06020aac7d10f79031e49386af05722fa2060c34b02a900be01280d517d6186c017823f17e21bd437b86f9134a2f9c1228121042a033c060802f03fe2faa060c2430b7e0f545ba8b810112) (ReplayFast.packedGroup 6 0x9445083e300e605145f58215005600a4013802d17ce15e430d80b5021222d4137812d09960ea402d837a804b020c27e8073028a2fac10a85ef01122fb401285670d8905165f481ab011201cc5f680830342081c19286f70e6a226c59886b50f8a087c3bb8144840f159c041807301122fb444d85ef08421b120eec79d1f0e08220d0cbed17d2226c2c1418b80e607745f8820717d22fb404481a110021bdc0c5420797d6085412f41dd97d22fb404480730342077410a8beb10021bdc0c541dd97da020c0398089040e2f9c044807317da2fa4014842f03ba009426b85a70b05081e5f5889b0842159c2fb41dd8ace17da0c8c5b317d9062e193876c82e717bc2b9415f8e421b043b88e52823b24041cd410d864616ba045c4f711b20432044c08b17e202242b382f4821b13dc74981730ee2198c7348e7101f70c8c42b408b8ace06ac0448073005600a4013802d010604345f481ab011201cc5f6808b17d6057c07d410d823a04320b9ce530aa104764cc8be7074217bc1fb811d094e22b2063c0c70f3904365f3878f1ee23c8459b810d1e6a0e8482481731f5e3a4c70281cb17d2194c19584f71c3211f446c829908be0ffc7c3800b0bd207f41d382ff05a23ff47f68bed0ee2230c33a8e5302b617bc2a883f70c563ca418d839d1e7a240431c88e51f2607347bd866501623e3c3dd88a71f4605c4326879d200a19440ee417385ba2faa086c00f00222f9c5f6859510920cb40e684c90bde0474493810d063d057e2f78591148e23ec44d868902e628fc4b28967057103ee7498e0503962fa40d58653065613dc70c847d11b20a6422f800b0bd207f40458beb0ee2394c2a883d917da226c044904905a23ff40398fed01063cd426988c30d4224bc07d80b11e563cf4472840302be02240b988b282bf3e1c17a81731f263dc47d786310cca11247bd839d0f76056c7c78960822b2cdc12040fb8bde1644190408b81120b7202dc57500b50226039802b0052009c0418be70112022c2d6849101f601cc30b808b17d22f9c01680270f1e0684298811517da200437b825c822b2fac0bb85610a4903ee115865b103e0422058cbe909ee3a4c7028425132616e2045c0730bde0fdc045807317ce2fc41218bed17d206ac3af888311160aac40086f7113626940158027005a0684041855704ba06e459b82fb121e029410f8aff1212129c161887716ea2de41a8408b97d6020c0d0802d005200ac5f4807317ce2fc44d2861717da009c2d68215103a022c30b8beb042a20742f780b507c6169c389810900821824265827704f604b426a8180811713f429e86f7055615842ab825d121e0c2c23680a481132fa40d58be717da01cc0158027005a020c0458073005600a4013802d01060224039840481132fa40448be917da068452f80b111f60d1c12e40b197da226c45083e30c3208541bf811d094e186410a837f0bde15d44d881d9016206043ba8108811326c45f38661042a17bc044853d055604545f888b30aea029425388ac81172fac400875f01162f9c37484a501f5022e1df808b11662fc2045c5ef055611e45f3878f0aea0fdc0528181094e000c045809f113626c452f8b37118621dc11d8b57043d04765f386f30a0208aa039c11d17da020c0398bf30b022fa45f386f70a7a225c4518027005a06840af8bed010601cc5f9858117d21bdc0d0825c82bf1e3c5f889a503720bec48783f112f62bfc0c8890903162ffa08ec08300e62fa43af828d17ce2fac29e83e30052130445a407397d22fb4015802700e621845f88376822b04745f34073822a3fb4013802b05562fa45f6888517e606ac04185ad08f23a4c70281cb0ca60cac72986c108be083c72d84f71c3211f42a883d90b723cac1d9815f17ce411c016807317e23dcc374865b0f1e3dec07d812d09a6129c24c854712023ebc1608f951f0e1b2c31886650f3a0e741038ff102e2401c31d86d30f061bc208ec6e9094a03ea08ace9317da2fa44428e53035638140e586531cb613dc70c847d0aa2020c2d685b91e5600ac01383770d5a11544814073834200b4013802b17d22fb45f98493010616b42ab82ab0ac22f9c4418029088604740d0802d004e00ac5f68bf3092602d42ab89a50556133426082db121e11b41a386f3014a06e408a816710ea18a403984ce8887169c27e86f7166e06e4185824708a50b6e2ab8be917da020c0158027005a068440086f7090d04760158be917da2fcc24980830b5a26945f387550ace172c05a890508861d542b385cb016a158408881a302261bdc47c84d7036a047401484a9151a131416d83e30b050b6e31182db0e321d5c09f86d90b9e149a254c7551616241459b8af8888712a437c844309ae1abc08e44a9920a2c2c3aa81b9166e2be2249c49317d5121e44182ab090d124e0d08bed10021bdc013802b05562fa40418883005a155c243cbf3134a2cdc0dc853f1752114a23ccbe70256250a185c30b025a04ac1c587f7045a021c11581770c46149222ac55717da020c5f9802b0052075c27e86f717ce16b4264892717e2269401681a1063e06e443a88410415114e4878bf3134a2f9c43a853f0a360bec3c6884103161a7c052849b1211113e26e8f871f1d1116420814c88832fb437a84c2887f0274376426f87c6226c13743b781a20eda21dcb2f11dd)) (q (ReplayFast.packedGroup 6 0xcd6021839910f100e619a8038845b2cac2c340138c46004a091c38b0db2048c11641299ee2067c3648f7117e21a9c249812902b50f7e5f4869d0f9e0f7c2ab40138d46004a2abc55f17d112061808e190902155a2f1ca5f11f6291c2edc999147d173637b86f90371155e2ab86e70e7902ae26483110b2a1b8c055884e8abf1a742af444f9f0e0c54462444d84a638645f48e0509ee248c39e43c19012113c25441ff97e626944a64099894a2fcc04c844d03fe0f0429a444b88aa173422545af8956176a13fcf350d4216ba0e3c27f1192178c0e34533918e178c3a2428788be0a1a047cf7106423e3c04742c3921e299406f4287868a0a1c161400b86b6002a26fc53306a90d9e0d580fb09be0d9a2f1c2f505b60a52047cf71011d10ae36187bb106e0e7421545d98f2617622d7cf350b5a16bc49586c88bc33cd4466859e883718e43dd85e0822f29ec08b841a8bc319f424385bd0bbf11540f345db8b660b44117459d9cd22fac2ce859e8baf0e1411d41c387aa070a1f9c7bb08e50c16182883f07e5173616890128a0319f40b88500827b3dc41908f8f09261eec239808f8b9a04f40474473895612f4243847303cd175646283219e6a0c82280c48d0b7a14022e6cf7117e21eb42fd808f9e6a023a239c45505a216f2215d0130c7e10ac239459f843e24ac20144e18b3e24ac2d34163843e231c27084ef02c5128618a830488e711cc25081e683370f840cd45c7a026112a270c31508a5058e1ce87bb0cfa05c42e185bd09c100e61ea8162800f0b2401c8f2b000d102e00f800f081511e680b84788857405c215444ba02e112a2e1d01508f116f680a842a8b673fc432a43b39e560eca239d01d08e5121e80e8486891b407424644a1a03a175a1f9c3f309410bfe17f84a08b5f24bc31545ad87e618aa182c3f30c590a6618282988b53236414c44038b86100a2d3c5c31ef9167e4728f7c8a730aac2c0453792ca14e2061c6b5018513b629b8bf288871d845f6423f88862fb2071c0f301c5043e087823e88df07f4237425588be083c23741958d5e185c276861304aa13240ca896885070a0c34b43198be608544b6419b8632066a137c26f0b9915160bb88be80571d842a2802b0f5e1f243df459d84d6080220dcb050835164679a88a689c7138c1c8418794d6061a0f2c6af03c90a1e1438856815702ac00944d186fe134444c87c48aef3e1c18a86a685833e1c16043198e5e0c622b0cbf30a7e32fc29a451197e606e428844d58c3a13522abc3051ce11186327846089df0c5440441bb9c0a09ac3f94117822e06ea132c3c304c902565f882ef012911a60f78e53039238140f886c11cb613bc13542979ffa19f2066c3110c2e14a204dc09b052e11a406645518aea00a22a1cb23040d07e67298e0503e2396c0fc8e530aa209aa0cbcbf1077217fc0cb8543033911967c782db118d081610284651ee20c5410144ef9ca620c40f9449589de2fca04ac495012914e61a8896711321b5229bcb790a7109fe729859d04fe1f9403d42c39e6a117c1ff82c31202215c13f831a83e724c429b81f286430c847bd454b966e1d3433a422fa02a08ba15fcb371506243c58282be878f2c143a68af485f73cd417d81f4811f1eb404786c70aee193204acbf1078e0252180c1ef0601151e1aa8720845f05c411742ed85da1ce228fc09d0069106e223841a8a330e643754513950625e2288cbf3175e14445f9431d9b2a1b7c18e4511936214fa280c47103cd13d60ba85310a5110ae80e85d486a710ac1a944e78e9a16f20c3c89f030d10e62f6843889c311540f344d380860e641b241299f1e04a446344cb837e3812260c3e30a7912f6168817089573fc4255446f9e6a183c49583a6840b11bc7d2820484073e8c10144b38fc218ea0b8c1710c7512ae0b8900689533e547d444a19f2618ba249cf931f51002e00585e8891b411c3254471a08e11c2243d0490c9511e682485da88ab412423840d79856035a205c0110d79073e450840a81d30c9c0e740e381d2038a181c111060508d63a68234887f10fc5f8423f81ee08fa1dfc3bf17d9062e0c58bf284d309a45f541ed8c4207b2141c28317d5087610e8bea863b0c1418e411d823a0d12182c1f10609024604883a288a70bfc31644498dea035441044438dea22742c140c38df2144c061444185de12820f4c00b03d110ce210877117d1071e0e38744884b2fcc1de85a88843147c27344058252234a1dfc76108810dfe1fa866706fd0ea653d84b287431d8459b88ea871b037c37c85ea85af1d8416b437f8faa1f6a185c5ef061606021a3cbf3079e0f3446e833e868b3cd435082c2865b243c484432b8d561232190cf2b1e7a1ab218fc5ef07ed0c2e2f7884085f724ac2e3427f9cfe09fc73e42f58046008442c4129825204e42f042db8032006c42c42c3920224ac0cf42c197e23dcc18a867e85730354439428d8cee0662120c6f709c108ee2e18f7a83cb133453381e4843f2394201420981aa1602103c75512910476350811c833f3ca40cf41bb965e0e320d5c8d91061067e1d9819e83432c9457f8af2831708541a2414581aa21ca043c087014e105a024c0490ad902263b0848a81072fac00c81ba80b710cc5f9402d9e4209ac0fa402b8aea16143068af080530e2c3fb4027934a2dd2012c18b17da) (q (ReplayFast.packedGroup 6 0x11e42ba832f00f22fb4002847900761d84054802a80f32fb44428005062e096401d866110e6030c17984b50416141c3c0402b97da22143308209039d004e5f682590ec2069c05481cf09fa01e435a86d10189001605c8013005600ec026800517d62fc41c1868b0d7502e60158bf30899004e01580b917d605545f48bed00562fcc01d8761110a144c104825b0956004c5f8415597e62fb45f485130add02e61c1868b0a2100ae0158beb0ee22fa2015cbed086638640c183bf1b2a137c1298faf1ffa00ec1cd806b01723c847498be90ee2057c07d845f07020e9c0f28fed05a2080410b821f02aa0c141ce863902c6079401d847f17da2fa4442806b0ec216fc152851301b6051437b84ab0056060402c81d682c7121c0f384550b7a19f43dd83c1118e0ef47b8415597da10cc70c8f2103060efc7498d9517d21dc407d8217040207941688fed0172137c129815f08be0e9c1c08faf1ffa00ec1cd8bf11ee605540b1421781620e12100c04d007507965f483e1009a00ea0c1c3cf00d505262e3852281170aac260403b877e2fa4035814900762fcc3f38513112500ee5f68be9110a0ae40a4818303ca3fb45f684331c3201ac0588f351e423a4c70281cb17d213dc2fe83551b2a248c2d4845f07fe022c364840301720e9c18282171f5e0e7401d83bd1f0e04f42ba877117d602d46338b370ec2172c10a85650ace078411085710bce1abc2a4826e824b3ff416884a88077085c0a4818303ca3fb45f684331c3201ac0588f351e423a4c70281cb17d213dc2fe83551b2a248c2d4845f07fe022c364840301720e9c3b084dd101e0ef47b885d7058201ac0a48bed17d208042168c6707ae1dbc3488217101e11240f2877117d6243c01d843b04b21a6c35780c3116a249c09282f3057604b42ba838b05fa16241da8529096a05f4119403b80d605245f684331c3202c479a8f211d2638140e58be909ee17f41aa8d95124616a422f83ff01161b2420183bd1ee2175c1e084dd0506243c10b8261094e11240c181e51fda02e41d383051f5e0e743b88ffd05a219f431c85c303ce11542e386c30f5a193c4538f4907620bd401d42c1835a0fca100cbed121e085c0a48261094e13745f48449030607947f684331c3202c479a8f211d2638140e584f70bfa0d546ca89230b52117c1ff808b0d92100c05c83a7060a3ebc1ce87710d4e1eec1608bed121e085c0a48261094e203c0c181e51fda10cc70c806b01623cd47908e931c0a072c5f484f70bfa0d546ca89230b52117c1ff808b0d92100c05c83a7060a3ebc1ce8d850ee22fac36f876107da0fa41f7879b040201ac1e483cb0aea110424e8198840317142c282010e3a20a40c0852f08160832160cf71027a175c22588a71e920ec417a803b8af22fac10a85ef0aea186416e88410aca190c11583570075085e1e7806a83cb2fa44878b3706fd060e5f6806b17d21dc45f5890f110a2cdc3b082bf054a17242e980db0a262bbc0a283e30dee00ac1eb80b5096224841108233004a179c2a4414997e23cd47908e9317da10cc70c8e0503962fa427b85fd06aa365449185a908be0ffc7b984bd17e61dc407d819f01720e9c36484a117d6036c06a8885054a228c1f18761042e01ac35581491fda2cdc48785130dee2bbc01587eb040e146c058844116122dec25785d70d260d4427788a703f6193c1dc831506d63ebc51f86b3034a11840c180c50b5e079447382c0897b2fc41de806a895719841c78518853314c433942838f760f3c7d741298aee04a2130ca5f133228fa035c06b17d61dc45f442019c32137c702829908be3c841c08f350d9216747348bf304020bbc24e403b80760984141850a88f3221412c84fa88973e3c3d684ab097a193432885b308f2112c0f34595804a00da27dc4fb116e19ca2b8c03d004a0ca2298c4270a79148e22a81e68a330f8c410428b81620e12035c06b051611365f6856f0a262fa2035c06b051511265f688850e920822094c6c91f0e04a21d5ca4b09360762035cbed044e26945f4878b00d61bdc48a8009075507fe5f6889b07c602d421385d882ab2fb425282ef0cc21e2c289815507c61bdc224847f0bda00ac2264191832207fa289cbed0b9a1e2a1f0cbed110a1d84330806b10e61bdc2d183e112220f1c3d7868082ab2fb43b086610f16055428987af104a244218bcbed062e15c4268c6f7054d109e5f6805f01a2075a1bfcbed110a19ec5438a85018a13ea156c8cd0736231a132cbf104ca089a091c4d1191213441bf87290f821a940ad40ab8256048a04cc5310a45004e2ca832f0aea0bbc28c8012800b0cbc2ba82ef0a3202ac2ca8625084e02641c586d9055a0014037819c827325d43ae8880825304a409c84648a033ff41688500808302d402045d9843a06622c3c6f90dee1ad42ec44d3835a203a254c6c30b86171c2ef444d89a6060220dcb0b05010fce7fe82d108350b2e7c78fed05fe12a41ce83f281f739a45f5844d01f508067f68e1917d2381427b8201050a3c8409e41e5859607944b7441b9f5e114c404841a866b04b419a455f9f5e0f644aa839d0c72121c0f384550b7a19f43dd86a7033e0a1479044939fda0b4424945578a961d341fa815b106a1b5a249cf871ee23ebc08e86c905fe119420dc39d083511967c38f7117e21a9c249846511a5) (ReplayFast.packedGroup 6 0x265f38009066e221a000cbe903d62fc45f3803b17d617e45f68749013a06340af80c5000214740d941eb97da1d2401d8beb0bf207ac54480c5031907ae01d8beb170201dc01341e39146091a006c215001a06a45f440dd802617bc5f385790b2a037404282208373381470c8d8503d506a65f684350b0106365f6810b913613f2009c01317cd00ee10a861900121afc1e78bed08862cdc0858be7002615e400482150ab22fc401d8be9057e17bc2ba816103c20214284856904ee09f42a4852b03c6010c0d880dd11c61bca085c10b057e2fa2085cbe70026033c1198009042a02d430c85ef0aea00e44838389004a15c42f386af0a92028c13787a502bd03762d58290814715d4185409b902e0632039c6f702ee207410a82110b6a0f6c1c4826900e600f4194810b0de5022e00f801b05c61542042c21112b1020e0418bf105de020c5f880d50936090c5f98bed00661be437b8a33010a094c0dc824317e601dc5f5808317e2028c5f686f90dee131424d8a3301aa2fa4010812b037a02a42b6840b08c60a7c04d83a50eaa0994045866908f6180420640858aa219a42e8851a8107035424d82530372090c5f9807717d62fb401986f90dee13145198be912be15d40da808505560a7c11e81b904862fcc03b8beb17da1bdc37c8a3312be02141558575043a035424d80330c4a2fa417582e3010606e41218bf300ee2fac5f686f70df228cc4af82e305d6021406a849b006615d42a4821d0c4a089440e8271045606740be87b901b9020e1fb818104561ee41ed81a9010508f63fb85510d2e12dc3e381a987c61d2429e4085836a087406a849b0372090c5f9807717d600cc31287d7093e08f40428131025e06a42fa82eb0c6e02640ce421d81aa126c1218bed00661be437b8a331456027404b8c1b17e2257c11e821d0aa1094e37a8bec806704b4019424b8c9e09d2120cbe909ee386470282411d2a1bd46ca8d850dbe0b22120cbe909ee38140e586531c3211f41b3408b837a022c3e3423d81aa126c3eb818c8373107c5198bed0dee1be40e083cf146606e20e0c7b717e506360c683f7038108e63118544843b180c16641b98c922f9c0dc86bf0692221a0dccbed0dee1be40dc8540842f2fcc541817a838f394c0e342098cce155a100c57708c907fe04e84a50af907ce5f8820d0cb107b6546838b0471029e053843e83d31e9406a85ba83cb16140c441db93622fca0ebc2ed17e1073e52388fb147d07062ba8180834f2a1433d4197921e2cdc2478a870cf5065652f85da832306ac0924183805e059c267417b97e601dc29f416f8d8209520b6cbf300ee26942b0415f8556057a037c07100de09220b1c0450a71057e3af8be882ab2a0c2978189166e2fa42c282e081f72fb444d80fa829b21fc44a823c82932fc425282e905ee1634195413b86260c4436d41398a9e0a82092ce5304d607ca08ec4a517da04b43cd878710e50456270844e821f20b42c040fb88ba2fb2076cbf10a3e065a061c74917d102e65f6888b0ebd02b604b812b01fd024e2ff82ef07ee13c2042c8170aa101de5f6890f166e1d841c1868b03722be42c2889b0a7a0aac27e8be717522e743eb80770c062d345f482bf11061a7c0c983f7121202140c0407780ee04e43bf8be8810b126c1d64077921e2d7403b868517d901de03b824317cd01de5f48bed00ee2f9c5ae8b5f17522e743af87eb11061a7c484822680f305ec01c819880ef2d745af8ba9173a0ef45f8890917d22fb43af882d1656081a017c077005d00ae33e802a8027004c5f5877117d1004e0028013050a2fa201dc59303d9004e009866117d1004e0028013007501ae08e88511201011e10f839a80772fb45f4876d0d6a0a9a009cbed11360f8c00980b5043a00ec0428427044100ee035801317da10cc59b8e19113607a474988a11b2a094c2a3845f08de001447d8f871ffa32541f18be9038203ec01d8b0b110a3fb41ef82d100f22fc47b8815b068a09fc35381fb0c72024c3248faf0f7602c4023409380d6186415140478cfa011a03cc0b50c320ef4248842504be15942b3855d05720eec17386730456179c0ca810880d700145f4804191f62c2c28987ea80270134009403b96062fb44828c9517d2043c282879f092e1342009c61917da3254450889b07c6001447d80b5043a004c4598bf101260904035848b04be17b401d863d084a15942b3855d0c8615541dd80990712066402085e70c3e053412b833280d7297c37c81db13de13e2009cbed000a0f3c324816d17e2145c00940478baa049201dc8fb0482228c44b8c95136220443bd81b9149a291440c82ae8057170c3618148802726641b481c1022900165f6806b0ec200ec002802b00262fac3b88be880572fcc3f38a8d129e092c09d8bf10c062fac25282ef17d2221412c838f0cc200ac0a283e30ad618d405a8047065e03b41bc402b97da244414e4013800a00ec5f6876100d62fa41eb83d500f201ac01583bd17da10cc5f4803b17e226a41df8005062e1dc43b083d5110a0a6405a84c90322319c1eb8259065e16542ba8199015a004c01d8bed077e13241f18781116a05bc02c83f8802713f406a89110192004c136814a80f3161c0ff84fc80572fa45f68005005600ec3b0806b0b0e13f41eb83d503fd00ae5f4861b17da001418b803b0b2a)))) (q (q (ReplayFast.packedGroup 6 0x184228825d036e094c30185f50a6a01dc5f5806f00d202aa00fc01f00e60a145f382a304a604b4097812b026208ac1c5830701320602014c01f00e60a1401a845104ba06dc26b806105462f9c0b18253012e09a405b8095025a04bc09880f104560e2c183809900520bcc03f8603013502662a7865d09aa149a039c17701f62faa00fc28517ce00d40da845104ba06dc26b8b370dba0a8c129801f012e09a405b8095025a04bc098807307161b640b381390b12164c1c38508803f0a1406d8be7006a06d40308b370dba058c1298099036a006c00f802302ce1b641498069093603fa04cc073093d02565f3871907c6160a039cbe7025a04bc115812b02621b640f6860b0c6d01be0b1849e806b0184228825d036e2cdc36e82a301b62f9c142816304a6243c110826f020e2fc403981bd07ba127c01a85ff04560e2c222806f02710186228825d036e068c5f385830d162fac06984d701a2188c05a80610b9e22fa039cbf10802075a032c073121e07545f381db17d2019443a815701a60542032c1db00ca2fa406d8073121e058c0568861055e026404a845701d902b65f480db00e6243c0ea8be702c6297c0ed8a4117e2027405680d680cb2fac10b8be90eaa243c0ea8be702c6297c0ed8a41094e2fac0c380d300ca290c144809b034220b40a640ed84f6092206bc4a701d902b624480d70289026648781d517ce034c0b0890f03aa2f9c0b18185055e01cc43080990aea0604487816314be076c52084a7015906165f881c5013a1c5a04cc1db0132243c52f8a411492290c5f4875500e606840c28b33031a2bcc109852f03c906161638bfe81330744103853480e71d844878a5f03b629041f3816717d22f9c0c28beb04f2078c1a786270d4602645a08687062625cc0ab853500ca292403941e381b62f9c0b186030492091c1fb418583b6085c03b837d07ed01ce5f483e717d61894343831301322d0435184a7030a078c04585c100e612120c2c18d040e0b1c0c24151921e297c0ed8a4102c60abc25380ad012b0e2c0ce818903ca15d416b4065921e07545f38163055e297c0ed8a41094e2fc404a822705de02742ff848907861c1c07f815100ca05844b587248427243c0ea8be702c60df45f480db055e0dec0ce8573010a115c10983cd02a10abe5f382dd05be243c11e81d5003a006c00c80d3055e0e8c04e8bf085bf2f9c16f849b05ba0eb216fcbe714be243c407874b044d0b7616583d0859b297c487880f0e96089a165c75517d10abe1d6880e80cf004c10a8be7101e1a3c06a84a7055e025c03280670f7217bc0428256855f203c06a890f0d1e129c01982ae8567297c4878a3f094e28dc06a8be70ada0b2c1de82b285972fc401982af855e10dc0cb42af81460c2c2c282d6855b1bd428740ab825a02aa0f6c021003a07b45f941f38022005c0f9400180020abc246404587120112076c0ed17cd066e223819a8127024c5f341e5960a07920d3c917034d060e0c18be6806700cc5f3429d8b2a2f9a056c0ad17cd03661568320814b2f9c1d08b370eaa2bcc2c2828509360c7c14e80d9067200f40af80a48593175c15c41919ca606420f3c639055e16f4000c00103cd00160028be6800311c40008454823f000408f409181222fca0aac15517e500ae000802a80ef01dc5f9414982922fca020c04117e50b0600082ca857f00042af42bb8002124a15cc00107e50ace0008318855f0004243413d800204f2153c00108e50a96000849485470afc5f9429d80020d1a0c5c00103150a66000841485070004279427f80020c3a030c06117e509d600085ca80b7000402d426f8cd62fca136c001067d099e0008266849b0004126426986062fca132c001083d098600085f684bb09745f9425f80020dd212dc00106dd0966000892c84af00041cf4179800205e212ac0010619094e3c18bf2848f218c5f9424380020b7a0a5c001029508f641c8bf28443204c5f9421d800217da108c76b17e5081e5cd8bf283d72a5c5f941d583aa2fca0f1c33d17e507465bc8bf2836f26f45f9418d974e2fca0bac9a517e505a653e8bf282af2a0c5f9414795322fca08fcbf30c9217da082c1ef056606dc18081c90866394a048c9a500022a3427681e303a21d545f3809101062cbc487832d0a862be4416869f112e0a92048c001151a13b40f18755165e243c1038af916120bc444188970a1d02365f88f71060a0f043f7842a8097185c1ac404583320234048400d87120412000c00117ce064a000c00117da003437b86f9121e1772006c00d17d603ea006c00d134a2f9c1d58045001a26940008be70756004c2f780c1121e2fb440780d3006606741c58be90eaa051c0f285c4808b004c2f7800117ce03044878bed008a06741c58be9166e1d540a381e515e501164878be7009600ca006c01317ce006407d802117da17bc5f58619008a003205cc04f07f9029e02183990d0612d4525857e80770bcc27f887a805f1d345f44027814e1022000cbe70002033c1a58078801310cc0ba802f023d00065f6821100762fac000800917ce064c4d2889b17d202e42ba815f031a1f5c18585ef01aa026c25280430efa027c253812d000614f432f80770dae009c5ab884d02ae05a42c7872f09d1009e4418be7032601dc0138b7903d508463a48be883d7243c59b82071151) (q (ReplayFast.packedGroup 6 0x1b0422f821517d63fb47908159121e3cd47d782d11f0e006474980131ca601fc0e68d9503be07245f386df1b0a132c360845f02de08547338beb121e3cd4342868b07060c9c70281f90612000a00cc4070a9607e4342868b0706056c19380a100a5000618f807f039a2f9c3b082d10002203c26980d500ba004c03f81cd101e035434784a70066134c7fe8d8513323fb45f386df1b2a3c840ac8f351ca63ebc70c85c512ee1614185870d08d202545f48e0505163a4c05083a707fe01042cf8e67005a09fc025400184fe3fb41688be91d26004c729807f039a36540ef81c917ce1b7c6c284cb0d82117c0b78f711f0e3c8479a8faf1c0a07e426c86c9068a04a417f87bb03f60a9c0b8813d038e000473385bd00320a5a02ec61704da0d642188429123100c613683d50d5601fc0e68be7019e185c3b0890f054a0e2402e803d057a0ad437984a7094612b408380310d2e06b41a94061842a2fac2e2815f0b0a1f5c18540539ffa014a001cf87063e3fb474986171e422f9c1688ffd06b2018400182bb013a0472030cf2102b23ebc35882950e8a014e1d383810d92100c2d680648097169c04640318b4228e451f80d50241002613f8bf117da002400c803111362faa018cbed165e22e435a858280130014729827f17e209b435581cf14ce36540ef81c917ce1b7c37d8bed1b0a132c36085e31f0e133406a8f7105a217bc7f68faf1ffa0a14749816f08be00c413683d507ae087430b85ef17ce0a0c49d88bd009600240ce856500a500c60fc8749068a0bfc1ce8639006200142f781828063018405483c11f1e1abc3dd802b166e1eb47cd807b0d620a64018815c81530b447f68faf000a394c6ca81df03922f9c36f8d8509963a4c0b7827f1ee21b0422f81f9068a0bfc1ce863917e217bc03083c11f1e1eec01587ad1f36116414c835e80c336545f386df1d26361400281f90642028200cc0190f62025c37a8060812f00645f3857900c2035405587d7053e00142f7827b010a15b40548097042a186c12f821d026e116c20882570826190c34b89270e2618dc2948749029e0dca055c01900c2035400285750bde08545f3861b043a01cc321800f010a028c0a5827704fa00cc29581b080e717bc10a80cf04ae08cc01285e7014501862178be7020e07645238029800a17bc2bc821504be08742dd83d50c86028c0198389010a07842b182908033001410a832317ce00647d78e531e6a03d408b811b121e073479086b501be074c6ca81590586008c52d8f8703be381413582db0486072426c81bf0c1e3a4c7b881ab0b52025414386c9118e3e3c16087ad07ea00a200ccfaf000a394c79a811101ee044c37b84eb17ce3614790815903de07240e68d9509961b0404880190752243c4078fed01be3e1c0398323042a008c12182db1c0a3dc43078e93063a0a1c04a82ff073a04f403080a080e71a2c5f5406180ae018200cc091039a1bdc4d38113022203dc2758be7020e243c3d880df099a02ac00285ef042a008c0398275018200641db856703c2095a055c68b17d5019e1e080670475028670c80b0813319c44ad81a6812b361470281f117d22f9c74980051ca6215c043831d047d024e59b81a680cf062c7b8404180ce0aca002c01317d20104002408f9ee62fc418a8452810f2fac734810c80ff2f9c5f884a505de1ce2032c39d00c901b658286f90dee0fac48b819a80d31d8408540658fea079a013c1eb028e009a030c4cd14ce01b2013c0c5003d008e0308023003e009c034801f042a01fc03a811f00c901fe03480210146007a013cbf10be6009c032861b016a1b341de843c804f2fc404e85f3078a12640134075803e01d44878215016a01fc08f80de80ff007c30d84cd07ca1aac1eb83ab00fe1ec45f4407f810e0c1c20b80bb017e0db43fe803d0e4d01d6487861904ca037c37d83e480e715d400f82eb0fee02842f7849d00420f4c19b8233059a02ca034cb370ec2243c00f821503ee0b5c2c285ef085e01cc17583ab00d2127405e8365007a095a039c28517d101be749885680d32bcc47588f080cb007c4878a5f101e217c3a58bf1094e17cc04e802680c31d8400f801300c20aac2c04061842a05ca014c7550342043a00fcbe70326007c0488be8803f00a45f380d3032605d43b0890f047a00cc00f807702da0f4429a88170c060fdc04d81810b0a0b5a00fc90f17ce08f401480d300661d845f584210c46007c533841d1142166c09d8817029e0e2c290401f80ca007c5f5890f17ce08f401480d300661d840308f21000a2fac1918d85020a39a4729842106021a544988be70dbe365403a8467070205641d38e1905a23ff40c98f8717d2013427b82a31c0a3a4c0588f350bc23fb40498133000e04a41828f7109c219340fd8f8f049619f411786c3040a101410140618d0a05545f4897f0b06205c11c819c8053007c002806517ce064c0ba866d1fda394c3198d9503be072436f890f1b0a132c36080df099a3ebc1688ffd0ec23c840ac8f87166e2fa470284f709b206441d384fd07c6226c5f58e690842188c11c88b51c3206e445f86af08d60e040a783850f861ed420182010f960c140fd87bb0636140433e804d045e3cd401486c2806b023c3614029914e0454047401f97d21d54261806102c600a424f801f00520a145f38035036a) (ReplayFast.packedGroup 6 0x18e40ee802a801300dc00380110fae035401280190ace159401c80090146179c46e401197da1d240088beb05b10046012800d17e217bc5f3801112ba0eac014402d97da00dc00681cd17e100960e1801917da00543a48575000e004c2f78be70ace0a7446e8183004a00dc5f6800d039a2fc2012c0cf05aa013c447849d029e0bac0ce8059066a2cdc3e987c5005a0f8c49e8bea803309d45f5826104360864119800717ce00643eb80a302f2010c0128051065100be44d8735051e1ad448786b6802b2f9c067834b00f1000601b8001001a2fc400385ef0d1e203c52580d50135004601b8215001100365f680310e76058417785750fee17bc0808be7094a0274003801500220cec01e8371017a003200acbed00621cec0b082ef0aea1fdc2f7810117ce129404e8007041a10e405f802f002a0112017cbe7094a02745f680310e76058417785ef020215d4003823303fe010c375803f01f1001e0038be905560c92011c3c109de2fc2003cbe7006e001c07380eb17da035401885ef04c2096437d802300262f9c5f68031000e035413085ef04b216ec2ba830b0c2e017414f82a9075e1a5c068814a80471594341400797ce2fb4018805d00aa14b42f782a90aea0a7c07984e50462181413987f705e605ac1a0825b0596157400383d10df21bdc02984130a4d001e7f680371f5e2f9c74980131ca638140e581c917da00c402e82a90bde15d414f805501e61394118852d0fee062438e8bf104b615740208d95037e1b0422f820f0306050c1a08d8503f20f6411583611e42181420c8f9d1ee200bc1ce819f06ae3d242b282cb05e60a6c07782d117d22fac734827100460c240bf8e2b0e8a38640fa80070bae019c3f787bb0966012c06e809680bb190c308824c80ab004c5f385ef0306306c02a84a300ba0bac0a0805f0f720584152405f97ce004c2f7818305d6050425184cf06ba0d5c37980430b6e12e40d7405d97ce2fb402a84a3006215d460d82a9093a1fdc09f87b9054901565f3829f0552049c5f680310bde15d45f486370d2e13945fe8755006e2f9c5f680310aea004c3fb818904621c745f88f711d26394c70281cb039201046ca81bf0d82117c10785ef030608ac73e814305e605ac1688fed1f5e36141ab836103f20b3c79083d9033e006c1ce802317d6399c1e883090df21bdc3a285d707821eec0b8804b064e03a44d185b080a7099c35583270b6203a2025c0371f5e3ff401587ef09761642011cbed046205ac30c842f07a21be437b804b17da00c40b58be90556053c0bf87d30a9a2b84011404b84e214a429280e906260c9c2cc404197da2fa415588a117da1d54156403b9ca60b940fc86c90a66036201bcbed04ca00c600180270add00be0cf8452805b1d8444d87c480470d0c3e287c307c622c200dc2ff107e114a00cc06917d9000e5f4800104aa2fac5f6890f0149000630b80010622004c0e180030032086c10c88dd04c6132405c805f0036169427a858a8037006474980131ca636140f781c917ce2fb43b0821517d612fc36f8d9509961b0422f820f043200040e1838911ba00dc01e807f1c3207e444d880107b214f45f4806d06ee3fb47b882850b8a06b41048f21033e06ec164401997d21d34000801b054a00640658bed035a108416c40198046246c00d82a502c2006430b80010bde131c1a68b3700fe2f9c019833501aa1f4c06f8bed12ce12c43e040238026000c00d82a50a76027c0b0800100320e645f3804304da1aac13f85ef00fe243c0d085c5050a131c2c28b090d060bcc05384a708ee03c4236884d147e03f4064818f0a6e2faa00dc02300320004136827f1ee2361418882d10036003c00c8bed0eea00c200dc0131ca607bc0e483010d82386402a833117ce006c00e814307321aac03f890f065a068427385c5050a2cdc7f68b091e421c540ac84a708ee11b40ca8a3f01fa03241c88f8714ca36544bb8beb1cce145409184db0902049403782be804700bc01185850b89008e0098be9000600bc30b8b370836000400c839917ce010c13686ab04fe070c18885ef00fe008c267814b02c20cc402a8715005a129c25184ad01e2039404f823700fa029c20c803b0d56243c2d0403b8e3e132404084e2805b000400c833100060e645f3826d0d561c5423b812d093d008e0178be7160a0f1c2bd8281153a12d434184a70075006600985ef0006087413680190c2e0004188838b00460c7c0b3825100e214840668a7b16820f1c5f440238bde000c10e826d003206741c58be903ca00bc2e24019802607a2001c00317d20aac1924003843a09b43558be700260aa414f8c1b0c2e00042f7800317d20aac192400380060e4c1cb83950732057c1fd8beb01c203044a586970416116c071400382be09b41eb827f1ee22fb43b082ab00020e6c30b8beb0032246c131800302fa1fc200ccbeb04fe3dc45f38bed0ec200041cd807f121e000c4798a39094e1a0c021802280073a4c0098e531b0a07bc0e48e0503e2083c360845f010e0f645f385ef17d603041918e6917da2fa406a86f50dee1be46ca80630b461b7c2648e1901423fb406484f7000e0ecc358821f118e0ae435a856a80032fa41428bed03ee0004001807f0ec2203c34780d5094e00cc030400397d23a4c0098e5300fe07346ca81df03922f9c36f8d850996))) (q (ReplayFast.packedGroup 5 0x3fb43dd82d1073a19f401786c30006394c1208be909ee381437a8e190b72001c36f8d951b0a006400e8027002200340128beb009a00c200ec2fb0d1e138409a80c6802f011c2f0401597ce129404d401397d639a4191804d05f61382008cbe7032500260138234800700245f580370006009c008400997ce00c4004800101aa1be437b834b002600541ed801717ce00c4000834b0026005433b83da802f2fc4015808b0aea0b8c11580170452127a00bc223044a140a009cbe70062004c0068017015e2fc40d2828c802b2f9c311817f00020adc024800908421bd437b86f901aa00c400a81030eea015c08440098062165c0bf801d0012188c2a9400997ce00a40048032803b008400e82eb0aa10006000801e8077000404840278002009a01cc001038100de0008076806700040a4402f800208ba016c001054500ae0008482805300040a94025800205ea00cc001069d005e0008210802b0004162401380020be2008c00107e100360008174801300040b4400383262f9a000cbe700062fa40008bec80072fb45f8809d03e62fa4004800c8003000c0008037086e065a007c305011d00365f8809d077a000c5f881650be6108c13340098e92085446e8beb113614f415581b2800f0e144598f2080072fb45f48007001e000a003c037000e23ec0098be70326291c01885790bde0004004821504ea10bc12b8643147206940b0808501aa031413d82770cf21cac0be855b05421b6434b84a30065002601b8be7019e00240188be70026030c2ba85ef013a062c1de84a505de2fac207889b001a08640b0824506ba1434287879b0b6d002600388fb0326030c2f78beb001a069410c8161071a0024441888b06c60b6404f8a6514b6000458c8a4711a21be451681190dfe063c551824f05620b4c11640098186001c44d80010a1e1be437b8088800f001c001c03700622f9c00980c30326000c06785ef0002243c59b8be9001219ec5438039018a066406f84cd05b22fac10a80c100ea06a41db400d806200e40cc40078186001c44d84fd17d2069400480c4800f00dc018800f002e016c5f38be9034a15e40c9800117d610bc003810708ea031443780988013024c00040078c86004c2f7821902c20d7414885631009000e37a88a10b062fa2000cbe90006001c00985ef17ce15e42ba80190c86004406a87d7000201cc04d8161010a128c13b84e480033fb401b8faf001a2fc474980131ca62fb400a830106b600940b78f710d82117c0168d9517ce1b7c6c281f9068a006c1ce8f3517d6399c20380091e4200ec01187bb0a96056c0008beb17da004400a802f0ebd00067fe82d10002) (q (ReplayFast.packedGroup 3 0x2fa427b85fd0d8211f40c881fd04820f6437a803101063ebc37b86f901aa001c7c380a100120274177873b001e1e6c11883330aa100261d982d11ffa3fb4008800d00623dc4035801b073a00240268beb006e00e2004c32100461eec33e8009005e3c8401a40079d26001a007c5ff0029001e5f380031c320014729800b06b638140e58be909ee17f4360847d032207f412083d90dea00c404180110b720ecc0038017001e00645f380110006001472982410062020c5f484f71c0a1bd470c85b9000e1b7c6ca8d850dee1be40068023002600dc01c401997ce0014008800d0062020c7d78027004a2fac1918e691ffa) (ReplayFast.packedGroup 1 0xbed0002000c0168be880072fa4008803b17ce000c70c80051ca6002c1ad8e050396))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800080080000004800010000000000000a4008020000420100080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800080080000004800010000000000000a4008020000420100080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800080080000004800010000000000000a4008020000420100080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 44, 53, 58, 77, 87, 98, 101, 103, 156, 175, 178, 207, 219, 235, 250] 0x4000800080080000004800010000000000000a4008020000420100080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j15.mp hpred)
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 49 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
