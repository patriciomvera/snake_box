import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xe619c31843) (leaf 0x13666527e))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0xcbd9031e)) (leaf 0x1b62ec4d81b))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x19222424809)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1025fd260)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xe65c5388)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x17e2ec5b8b3)) (leaf 0x19224444809)) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x11862926c)) (leaf 0x1ba3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1d239c718c7)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x14167b284))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x12589a)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xde19c27847)) (.fork (leaf 0x1021e43a859) (leaf 0x15687c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x10d613424)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x2023e47a8b9)) (.fork (leaf 0xde19c2782f) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xb613425843) (leaf 0xf4de2258)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xbcd722e2)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x13b846)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(prev h 7 7 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 23 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 15 4 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 68 [72, 100, 4] (by decide))⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 29 6 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 26 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 19 5 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 3 5 (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x123816)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x7e0dc17827)) (.fork (leaf 0xea1942a835) (leaf 0x1528f4))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1328b4)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1da1b43584d) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x109147) (leaf 0xed5d3254)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x11a804)) (leaf 0x15e27c4888f)) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x139842)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d239c64869)) (.fork (leaf 0x1d21e434865) (leaf 0x146685508))) (.fork (.fork (leaf 0x10a13f) (leaf 0xe05b9370)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da3345688d)) (.fork (leaf 0x1021fc3d877) (leaf 0x63e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x13583a)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x73066)) (.fork (leaf 0x1e61dc39853) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xfbdf03de)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xc4581300)) (leaf 0x10d197)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x12f65727a)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(inc h 17 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 71 [72, 79, 87] (by decide))⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(prev h 13 6 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(finish h)⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 21 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(prev h 5 6 (by decide))⟩,(bitC h 10 1 0 (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 36 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xea1a432825) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x122814)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x13e25c0f817)) (.fork (leaf 0xea1cc32835) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x131832)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xe21b43582d) (leaf 0x14785e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xe95cb252)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee3cc6b8d3)) (leaf 0x19623c45883)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x11c63126e)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xe21a433829) (leaf 0x143856))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xdd5b324a)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xd219c32863)) (.fork (leaf 0xfe1ec3986b) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x110619268)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xf8dea25a)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0xc0d7a2f2)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x13c8c8)) (leaf 0x1ee37c6b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 16 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 69 [71, 65, 101] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 30 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 12 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 27 4 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 20 6 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(prev h 4 6 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ce19c31827) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x124818)) (leaf 0x1ce2bc53827))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x720dc1a833)) (.fork (leaf 0xee1cc33837) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x10ae0e264)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0xe21bc3384f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xd212422809) (leaf 0xf0dda256)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xb7d68236)) (leaf 0x16228448889)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x13a8c4)) (leaf 0x1ea3746c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x2023c4778e9)) (.fork (leaf 0xf61b43584b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xc611421803) (leaf 0xe3dc024e)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x17e2dc578a7)) (leaf 0x20220430841)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11562326a)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1e61cc31833) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xff5f725e)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xc7d8830e)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0xd619431843) (leaf 0x13365f4bc)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 25 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 18 4 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 2 2 (by decide))⟩,(up h 72 [68, 80, 88] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 14 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 64 [48, 32, 128] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 28 7 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 22 5 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 6 6 (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 37 4 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b634c4d85b)) (.fork (leaf 0xd219431845) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xcdd94242)) (leaf 0x340380600a113c2704c020))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xbe13c0f80f)) (.fork (leaf 0xfa1d439865) (leaf 0x150870))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1035ff260)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e634c59873)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xe7dc8250)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b235c6a8d3)) (leaf 0x11e23445883)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x11a62d26e)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ce38c638a7)) (.fork (leaf 0xd219c32849) (leaf 0x14267d284))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xdc5b124a)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x15787e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x10e615428)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1021c436869) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x12d8aa)) (leaf 0x1722dc598a7))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x11d88a)) (leaf 0x3282d04e09812a24842014)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x12964b276)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 8 4 (by decide))⟩,(low h 80 [79, 78, 76, 96, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 23 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 15 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 69 [70, 71, 65] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 30 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 12 5 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 26 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 74 [73, 76, 78, 66, 90, 10] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 34 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1c237c6b89f)) (.fork (leaf 0xee1a433847) (leaf 0x141852))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xd55a3246)) (leaf 0x1ce2bc538a3))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xda1ac1682b)) (.fork (leaf 0xf21dc39837) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x109e0c264)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f23dc798d7)) (.fork (leaf 0xda1942682d) (leaf 0x149862))) (.fork (.fork (leaf 0xb212423809) (leaf 0xeedd63aa)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xb5d64234)) (leaf 0x11318f)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12263d272)) (leaf 0x1e635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1e23bc738af)) (.fork (leaf 0x107169) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xe2dbe24e)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee35c5b897)) (leaf 0x3f83f87a0ec1b82f03e)) (.fork (.fork (leaf 0xea15422815) (leaf 0x11462126a)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x610a212422843084)) (.fork (leaf 0xf61cc29833) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x12f82e)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xc658523e)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x13165b27a)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 10 5 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 25 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 17 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 1 5 (by decide))⟩,(bitC h 6 1 3 (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 32 5 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 14 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 63 [61, 59, 55, 47, 31, 127] (by decide))⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 28 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 6 3 (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 36 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xd1d9c244)) (leaf 0x3483905a0a814a28842024))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x7a0d416825)) (.fork (leaf 0xf21d432835) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x105e04406)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1da1b435865) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xeb5cf252)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0xb1d5c2b6)) (leaf 0x19a2b44688b)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x11e635270)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xe21a432829) (leaf 0x145683504))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xdf5b724c)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x2023c440871)) (.fork (leaf 0x10317b) (leaf 0x2b9))) (.fork (.fork (leaf 0xea15429815) (leaf 0x11161b268)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x5602c)) (.fork (leaf 0x1e61d439853) (leaf 0x14c868))) (.fork (.fork (leaf 0xba14426845) (leaf 0xfadee25c)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xc2d7e23c)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0x1021842f859) (leaf 0x12d653278)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 9 5 (by decide))⟩,(low h 82 [81, 84, 90, 66, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 24 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 16 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(prev h 0 4 (by decide))⟩,(up h 70 [69, 86, 102] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 31 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 13 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 27 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 21 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(inc h 5 3 (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 35 6 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xd8daa248)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x20230440841)) (.fork (leaf 0x1021e43b875) (leaf 0x1558fa))) (.fork (.fork (leaf 0xc214426811) (leaf 0x10c611266)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1de1bc35867) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x12c828)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xb9d6c236)) (leaf 0x16625c49883)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x125e44274)) (leaf 0x1ea3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ea3cc718b3)) (.fork (leaf 0xf61bc3582b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x128820)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x17e2ec578ab)) (leaf 0x14624c41803)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x116e2626c)) (leaf 0x1ba3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x18620c21803)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1005f93f0)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xc9d8c240)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xe619431823) (leaf 0x1346614c0)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 11 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 26 3 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 2 6 (by decide))⟩,(up h 73 [75, 65, 89] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 33 5 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 65 [73, 81, 1] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 29 3 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 22 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(inc h 7 3 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 37 6 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1be36c6585b)) (.fork (leaf 0xe61ac31843) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x121892)) (leaf 0x1be27c4b81f))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xba1340e80d)) (.fork (leaf 0xf21d439855) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x102dfe260)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e638c69873)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x14685c))) (.fork (.fork (leaf 0xca15422843) (leaf 0xe75c7250)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ee39c6b8c7)) (leaf 0x19226444809)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x13783e)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1de39c71867)) (.fork (leaf 0xe21a433865) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xdbdb024a)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xda1ac2684b)) (.fork (leaf 0x1021e434839) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xe615429813) (leaf 0x10de14426)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x110a1f)) (.fork (leaf 0x1021c437869) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xf5de4258)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xbdd742e6)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x128649276)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 23 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 15 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 68 [76, 100, 4] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 12 4 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 26 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 19 7 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(prev h 3 7 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 34 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xde1a433827) (leaf 0x13be70280))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xd45a1246)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xee19c1b827)) (.fork (leaf 0x1ea1d432835) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xc214427849) (leaf 0x10960b264)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea3545a875)) (.fork (leaf 0xe21b43282d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xee5d5254)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xb4d62234)) (leaf 0x31c3384f09011e2284300e)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x12163b272)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1d21a432829) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x12789e)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3545a895)) (leaf 0x1021fc3d83f)) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x113e2026a)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x79072)) (.fork (leaf 0xf61cc31853) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xfcdf225c)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x11f80e)) (leaf 0x114197)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x13065927a)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 10 3 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 25 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 17 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 1 3 (by decide))⟩,(low h 71 [72, 69, 67, 79, 103, 7] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 32 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 63 [64, 61, 31] (by decide))⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 28 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 21 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(pinD h 6 0 (by decide))⟩,(bitC h 10 1 3 (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 36 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xda19422825) (leaf 0x1408d0))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xd0d9a244)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x13e26c0f81b)) (.fork (leaf 0xea1cc2a835) (leaf 0x1518f2))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x105603262)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xda1ac3284d) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xce12423843) (leaf 0xea5cd252)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0xb0d5a2b2)) (leaf 0x3285509a11c2304580a)) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x1388c0)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf21a433829) (leaf 0x144e82502))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x12689c)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xea1cc32863)) (.fork (leaf 0xf61cc3585b) (leaf 0x2b5))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x110e1a268)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x7)) (.fork (leaf 0xf61d439853) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x12e82c)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x11e80c)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0x10aa13) (leaf 0x12c651278)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 9 3 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 24 3 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 16 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(prev h 0 2 (by decide))⟩,(low h 69 [70, 71, 77, 85, 101, 5] (by decide))⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 27 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 35 4 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x116a2b)) (.fork (leaf 0x1ce19c23827) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xd7da8248)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xee1cc1b833)) (.fork (leaf 0xfe1dc33837) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xc214426849) (leaf 0x133836)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0xde1ac3384f) (leaf 0x14a864))) (.fork (.fork (leaf 0xd214424809) (leaf 0xf1ddc256)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xb8d6a236)) (leaf 0x340580a012223846010)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x125643274)) (leaf 0x1ea3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ee3d4798b3)) (.fork (leaf 0xf61bc35863) (leaf 0x14585a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xe45c124e)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1622bc568ab)) (leaf 0x14622c41803)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x13683c)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x12620c09803)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xffdf825e)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x120810)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x133e604be)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 11 3 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 18 6 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 2 4 (by decide))⟩,(low h 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 33 4 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 14 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 65 [69, 81, 1] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 22 6 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 37 5 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xca18c22825) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xced96242)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0xba1540e815)) (.fork (leaf 0xfa1d439835) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x103e00260)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xe21b435865) (leaf 0x15069928c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x129822)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3cc6a8d3)) (leaf 0x19623445883)) (.fork (.fork (leaf 0x2b03603c0600b21582a048) (leaf 0x11b62f26e)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ce38c53867)) (.fork (leaf 0x1d21a433865) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xdcdb224a)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xf61cc2d853)) (.fork (leaf 0xfa1ec3985b) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x109153) (leaf 0x1348b8)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x2023fc778bf)) (.fork (leaf 0x1021c434851) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xf7de825a)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xbfd782ee)) (leaf 0x115195)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x12a64d276)) (leaf 0x1b235c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 8 6 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 23 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 69 [70, 65, 101] (by decide))⟩,⟨⟨(low h 44 [43, 42, 48, 36, 60, 108] (by decide)),(inc h 30 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 12 6 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 4 (by decide)),(pinD h 27 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 20 4 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 4 4 (by decide))⟩,(bitC h 9 1 4 (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 34 7 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ce1a433827) (leaf 0x13d673282))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xd5da4346)) (leaf 0x1ce2dc578a7))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1622b41882d)) (.fork (leaf 0xfe1dc39867) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x10a60d264)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fe3dc798d7)) (.fork (leaf 0xe21bc35867) (leaf 0x159eac292))) (.fork (.fork (leaf 0xa212422809) (leaf 0x12b8a6)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xb6d66234)) (leaf 0x16224447889)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12363f272)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1de39c5786f)) (.fork (leaf 0xde1b43582b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xe35bf24e)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be36c4f89b)) (leaf 0x2022043c841)) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x114e2226a)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x640a813024043084)) (.fork (leaf 0x1e61ec39833) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xfedf625e)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xc758723e)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0xce19431823) (leaf 0x132e5e27c)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 10 6 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 25 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 1 7 (by decide))⟩,(up h 72 [71, 68, 88] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 32 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 14 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 64 [60, 32, 128] (by decide))⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 28 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 22 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 6 5 (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 37 3 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x390360680ca18822024) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xd259d338)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x15a29416825)) (.fork (leaf 0xfa1d432835) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x106e06262)) (leaf 0x10e1bd)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xfa1b43582d) (leaf 0x148860))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x12a8a4)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xb2d5e2ba)) (leaf 0x19a2b44888d)) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x11f637270)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e23a473869)) (.fork (leaf 0xf21a432849) (leaf 0x145e84506))) (.fork (.fork (leaf 0x10413f) (leaf 0xdfdb824c)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x2023f44087d)) (.fork (leaf 0x1021f43d83d) (leaf 0x2bd))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x111e1c268)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x6a054)) (.fork (leaf 0x1e61ec3b873) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xfb5ef3dc)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0xc357f2fc)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x13d84a)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 9 6 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 24 6 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 0 6 (by decide))⟩,(up h 70 [72, 86, 102] (by decide))⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 31 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(inc h 13 5 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 27 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 21 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(prev h 5 4 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e639c718a3)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1428d4))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xd9dac248)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xda19426845)) (.fork (leaf 0x1021e43b859) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xb615429843) (leaf 0x10ce12422)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ee35c5b877)) (.fork (leaf 0xde1ac2782f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xf3de0258)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x2602c0380400620b816028) (leaf 0xbbd702de)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x126e46274)) (leaf 0x1ea3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ea3cc69873)) (.fork (leaf 0xf61ac2582b) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xe5dc4250)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x17a2ec5a8b3)) (leaf 0x18628c41803)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x11762744c)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1322240c809)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1308b0)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0xcad8e240)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x134e624c2)) (leaf 0x1be3746d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 11 7 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 26 4 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 19 3 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 32, 56, 88] (by decide)),(prev h 3 3 (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 33 7 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 15 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 65 [81, 97, 1] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 29 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(inc h 7 5 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 37 7 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1be36c6589b)) (.fork (leaf 0xe619c31823) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x121812)) (leaf 0x17e27c4b81f))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x7a0b40e80d)) (.fork (leaf 0xf21d439865) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1025fd3f8)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x14d693524))) (.fork (.fork (leaf 0xca13422843) (leaf 0xe6dc6250)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1ba354668c5)) (leaf 0x15226444809)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x118e2a26c)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1de39c718c7)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xdb5af24a)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xa213c2684b)) (.fork (leaf 0x1021e434859) (leaf 0x1568fc))) (.fork (.fork (leaf 0xe615429843) (leaf 0x10de14266)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x10ea1b)) (.fork (leaf 0x108a0f) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xd613425843) (leaf 0xf55e3258)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xbd5732e4)) (leaf 0x1aa25449815)) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x13b8c6)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 23 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 15 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 68 [76, 84, 4] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 29 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 12 3 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 26 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(conC h 6 (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 19 6 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 3 6 (by decide))⟩,(up h 74 [73, 106, 10] (by decide))⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x123896)) (leaf 0x1ce2bc548a7))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xde19c17827)) (.fork (leaf 0x1ea1d432855) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x108e0a264)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0xe21b43284d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x10c147) (leaf 0xeddd4254)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xb4561234)) (leaf 0x15e27c4788b)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1398c2)) (leaf 0x1b635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d239c54869)) (.fork (leaf 0x1d21a432849) (leaf 0x144858))) (.fork (.fork (leaf 0x10ca17) (leaf 0xe0dba24c)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x17e2bc4f88f)) (leaf 0x1021fc3d85f)) (.fork (.fork (leaf 0xea1742a845) (leaf 0x11361f26a)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x7506a)) (.fork (leaf 0x1e61dc39833) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xfc5f13e0)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xc4d82302)) (leaf 0x110197)) (.fork (.fork (leaf 0x10218428821) (leaf 0x12fe5827a)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 25 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(inc h 17 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 1 2 (by decide))⟩,(up h 71 [69, 79, 87] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 13 7 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 63 [64, 61, 47] (by decide))⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 28 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 21 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(prev h 5 7 (by decide))⟩,(bitC h 10 1 1 (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 36 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xd219422825) (leaf 0x140850))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x122894)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ea1d439865) (leaf 0x151872))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1318b2)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xfa1b435865) (leaf 0x1478de))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xe9dcc252)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee3cc738e3)) (leaf 0x1962ac45883)) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x138840)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xf21a433849) (leaf 0x144e82286))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xdd5b3364)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xda1ac32863)) (.fork (leaf 0xfe1ec3585b) (leaf 0x2b3))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x110619430)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x85)) (.fork (leaf 0xee1d439853) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xf95eb25a)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0xc157b2f4)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x12be50278)) (leaf 0x1be35c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 16 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 69 [65, 85, 101] (by decide))⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 12 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 27 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 20 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(prev h 4 7 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 35 3 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ce1dc33847) (leaf 0x13e675282))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x124898)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x10ae0e41a)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xfe1bc35867) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xb214424809) (leaf 0xf15db256)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xb8569236)) (leaf 0x1a22c448889)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x124e42274)) (leaf 0x1ba3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x2023c4768b1)) (.fork (leaf 0xf61b43582b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xe3dc037e)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1de39c578a7)) (leaf 0x12622c41803)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x115623444)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x11620c05803)) (.fork (leaf 0x1e61cc29833) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xff5f73ec)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0xc8589310)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xd619431823) (leaf 0x133e6027c)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 25 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 18 5 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(inc h 2 3 (by decide))⟩,(up h 72 [68, 88, 104] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 33 3 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 14 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 65 [69, 73, 1] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 28 7 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 22 5 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(prev h 6 7 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 37 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b632c4d85b)) (.fork (leaf 0xea19431845) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xce595242)) (leaf 0x1101a1))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x7a0d40e815)) (.fork (leaf 0xfa1d439855) (leaf 0x1508f0))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x1035ff3fc)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xca13424845) (leaf 0xe7dc838e)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ba36c6a8d3)) (leaf 0x13623445883)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x11ae2e26e)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ce38c63867)) (.fork (leaf 0xd219c32829) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xdc5b1360)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xea1cc2a853)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1578fe))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0x134838)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1021c436851) (leaf 0x160eba296))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xf75e725a)) (leaf 0x1722dc59897))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xbf57723a)) (leaf 0x10e195)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x129e4c276)) (leaf 0x1be3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 8 5 (by decide))⟩,(bitC h 15 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(prev h 23 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 15 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 69 [70, 65, 77] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 30 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 12 5 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 20 3 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(inc h 4 3 (by decide))⟩,(bitC h 9 1 0 (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 34 6 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ce1a433847) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xd5da4246)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xde1ac1782b)) (.fork (leaf 0xf21dc33837) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xc214427811) (leaf 0x109e0c416)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0xfa1b42682d) (leaf 0x1498e2))) (.fork (.fork (leaf 0xd212423809) (leaf 0x12b826)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xb6565234)) (leaf 0x14224447889)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x122e3e272)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1fe3bc738af)) (.fork (leaf 0xf61bc3686b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xe2dbe37a)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x17e2ec4f89b)) (leaf 0x2022043c861)) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x114621440)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x2402803004003004)) (.fork (leaf 0x1e61ec39853) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xfe5f525e)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xc6d8623e)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0xce19431843) (leaf 0x13e8cc)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 10 6 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 25 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(inc h 1 6 (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 32 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 14 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 64 [60, 48, 128] (by decide))⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 28 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 22 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 6 4 (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xd1d9c336)) (leaf 0x1161a5))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xda19416825)) (.fork (leaf 0xf21d42a835) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x106605262)) (leaf 0x3783f0600bd1682b04e03c)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xfa1b43584d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x12a824)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0xb255d2b8)) (leaf 0x19a2344580d)) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x11ee36270)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1d21c434865) (leaf 0x145e84286))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0xdf5b736c)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2023e440879)) (.fork (leaf 0x104a07) (leaf 0x2bb))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x11161b434)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x5b036)) (.fork (leaf 0xf61dc39853) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xda14426845) (leaf 0xfb5ef25c)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0xc357f23c)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0x1021842f851) (leaf 0x12de54278)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 9 5 (by decide))⟩,(bitC h 17 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 24 5 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(prev h 0 5 (by decide))⟩,(up h 70 [69, 102, 6] (by decide))⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 31 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(prev h 13 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(conC h 1 (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 27 6 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 21 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(inc h 5 4 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 35 7 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e639c718c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x142854))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xd95ab248)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xba15426845)) (.fork (leaf 0x1021e43b869) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xe214426811) (leaf 0x10ce12266)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ee39c6b877)) (.fork (leaf 0xfe1bc3584f) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x12c8a8)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xba56d236)) (leaf 0x16626c49883)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x126645274)) (leaf 0x1ea3746a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ea3cc71873)) (.fork (leaf 0xf61ac3182b) (leaf 0x14c691520))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1288a0)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1722dc5a8b3)) (leaf 0x18624c41803)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x11762726c)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x12222408809)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x130830)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0xca58d240)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x134e6227c)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 11 6 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 26 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 2 7 (by decide))⟩,(up h 73 [77, 65, 89] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 33 6 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 65 [73, 97, 1] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 29 4 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(inc h 7 4 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 37 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be36c4d85b)) (.fork (leaf 0xe61ac31823) (leaf 0x13766727e))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xcd593242)) (leaf 0x1be2fc4f81f))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0xf21d439835) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x102dfe3fa)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e638c59873)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x1468dc))) (.fork (.fork (leaf 0x18a19422843) (leaf 0xe75c738c)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ba36c668cb)) (leaf 0x1922a444809)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1378be)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ee39c71867)) (.fork (leaf 0xf21a433865) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xdbdb035e)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xde1ac2784b)) (.fork (leaf 0x1021e42c839) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x10e615266)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1021c437851) (leaf 0x14b866))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x12d82a)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x11d80a)) (leaf 0x1aa2d44a815)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x128e4a276)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(inc h 8 3 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 23 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(prev h 15 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 68 [84, 100, 4] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 12 4 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 26 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 74 [90, 106, 10] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 34 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ce1bc34867) (leaf 0x13be704de))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xd4da2246)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x620bc1682b)) (.fork (leaf 0xf21dc39867) (leaf 0x153876))) (.fork (.fork (leaf 0xe214427849) (leaf 0x10960b414)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f23dc798e7)) (.fork (leaf 0xfa1b43282d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xa212423809) (leaf 0xee5d53a8)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xb5563234)) (leaf 0x10d18f)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x121e3c272)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x148689288))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xe25bd24e)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1be35c4f897)) (leaf 0x1021fc3783f)) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x113e2043e)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x2102202402803004)) (.fork (leaf 0x1e61ec39863) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xda17426845) (leaf 0xfcdf23e2)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x11f88e)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x130e5a27a)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 10 4 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 25 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 17 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 1 4 (by decide))⟩,(bitC h 6 1 0 (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 32 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 14 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 63 [64, 55, 31] (by decide))⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 28 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 21 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 36 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xd159b244)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x14227c1081f)) (.fork (leaf 0xf21d432855) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x105e04262)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1f23d4798d5)) (.fork (leaf 0xda1ac3282d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xeadce252)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0xb155b2b4)) (leaf 0x19a2444688b)) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x11de34270)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xe21a432849) (leaf 0x145683286))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xdedb624c)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xf61cc35863)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x2b7))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x110e1a432)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x87)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x12e8ac)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x11e88c)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x12ce52278)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 9 4 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 24 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 16 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(prev h 0 3 (by decide))⟩,(up h 70 [69, 72, 102] (by decide))⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 31 3 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 13 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 27 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 35 5 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2023846f8d9)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13f677282))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xd85a9248)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ee1dc33837) (leaf 0x15587a))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1338b6)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fe3dc738d7)) (.fork (leaf 0xde1ac3382f) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xd216424809) (leaf 0xf25dd256)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xb956b236)) (leaf 0x12e25449883)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x125643484)) (leaf 0x1ea3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ee3d479873)) (.fork (leaf 0xf61bc3584b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xe45c1380)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x17a2ec568ab)) (leaf 0x18622c41803)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1368bc)) (leaf 0x1da374668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x14620c11803)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xffdf83ee)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x120890)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xe619431843) (leaf 0x13466127c)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 11 4 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 18 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 2 5 (by decide))⟩,(up h 73 [74, 75, 65] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 33 4 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 14 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 65 [69, 97, 1] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 22 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 37 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xea1a432845) (leaf 0x13866927e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xcf597242)) (leaf 0x1c629c51883))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x7e0dc0f817)) (.fork (leaf 0xea1cc32855) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x103e003fe)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xe21b43584d) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1298a2)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be36c6b8d3)) (leaf 0x13623c45883)) (.fork (.fork (leaf 0x108159) (leaf 0x11be3026e)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xe21a433849) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xdcdb2362)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x20238440861)) (.fork (leaf 0xfa1ec3585b) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xb215429845) (leaf 0x10fe18268)) (leaf 0x388390660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1021c434831) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xf85e925a)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xc05792f0)) (leaf 0x1ae2644b893)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x13c848)) (leaf 0x1ee3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 8 7 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 23 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 69 [71, 65, 77] (by decide))⟩,⟨⟨(bitC h 43 0 3 (by decide)),(inc h 30 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 12 6 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 27 3 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 20 5 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 4 5 (by decide))⟩,(up h 75 [76, 73, 107] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1ce1bc33863) (leaf 0x13de74282))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xd65a5348)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1622bc1882f)) (.fork (leaf 0xfe1dc39837) (leaf 0x154878))) (.fork (.fork (leaf 0xe214427811) (leaf 0x10a60d418)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ee3cc738d7)) (.fork (leaf 0xe21bc3584f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xb212422809) (leaf 0xf05d9256)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x11b806)) (leaf 0x16224446889)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x13a844)) (leaf 0x1ba3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x114a27)) (.fork (leaf 0xda1ac3182b) (leaf 0x14968b514))) (.fork (.fork (leaf 0xa611421803) (leaf 0xe35bf37c)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x17a2d4568a5)) (leaf 0x20220438841)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x114e22442)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e61cc31853) (leaf 0x168eca592))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xfedf63ea)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xc758730c)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x13365f27c)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 10 7 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 25 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 18 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 72 [70, 68, 88] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 14 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 64 [56, 32, 128] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 28 6 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 22 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 6 5 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 37 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xd2d9e33a)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0xea1941a825)) (.fork (leaf 0xfa1d42a835) (leaf 0x152874))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x107607262)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea3cc5a875)) (.fork (leaf 0xda1ac2682d) (leaf 0x1488e0))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xecdd2254)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xb355f2bc)) (leaf 0x15e2444788b)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x11fe38270)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f23a473869)) (.fork (leaf 0xf21a432829) (leaf 0x146685286))) (.fork (.fork (leaf 0x10813f) (leaf 0xe05b924c)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2023fc4087f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x2bf))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x111e1c436)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x72064)) (.fork (leaf 0x1e61dc39863) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xfbdf025c)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0xc3d802fe)) (leaf 0x32c2d84f09812e24843016)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x13d8ca)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 9 7 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 24 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(inc h 17 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 0 7 (by decide))⟩,(up h 71 [72, 69, 87] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 31 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(inc h 13 6 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 27 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 21 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(prev h 5 5 (by decide))⟩,(low h 75 [76, 73, 79, 67, 91, 11] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1de3a4738e3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x12581a)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xea1942a845)) (.fork (leaf 0x1021e43a869) (leaf 0x185703604))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x10d613266)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1de1bc3584f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xf45e1258)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0xbc5712e0)) (leaf 0x1aa2644a893)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x126e4648a)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xca12422843) (leaf 0xe65c5250)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ea3cc5a8b3)) (leaf 0x13224444809)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x117e2826c)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x15222414809)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x101dfc260)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xcb58f240)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x13f8ce)) (leaf 0x1ba36c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 26 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 19 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(prev h 3 4 (by decide))⟩,(up h 74 [73, 76, 106] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 33 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 15 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 68 [72, 76, 4] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 29 5 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 23 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 7 6 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x24c46d457389f2239215fc2bf05720cc22b8c8df083210840518449069915be46c859d0ce6196a2b6c3710d421854308456b829a10da2b3c89b1119159646d81410429158e343868d0a75158631486648abb1d643ea455b8fba26143ed4559915e1e2c3ea45578c76149a2a3c83b107a0d2a2a2c8af11c9150e413882b11e114ce29988da8a771f8c29d4541903e2064478453f868e0d24198453d89c61f1429dc7e706b112e6333851f11c20fec25c84888a73236c29880910419149e314883d0c21147e33689730ccd146e0808103069913c63c4878d0695139646d8215124a0842271c7c105c21f1226fc341067a0cc2269c34506860cc2267c3cd07a61e1c40944cd86360c841a644cb9aa235821dec3bd175913261de8baa898f0ef45d444c5877a2e9a260c3bd174903a60748ac4895703a456144a981d22b02253c0e9157d12960748abc870b0e1455b44a3870a2ad2250c3851565127e1c28ab0893b0e14557438987122a6224dc389152d12661c48a94892f0e24549449587122a42249c3e3147512461f18a38891f0f8c51b448d87c628d2239c26714310f761ee8a0888e30f7450343df87be27ea1f6c3df13f10eb64f583ed075a2772237c3ed13b111b6469874e88d7234c30c446991ae177a233c8d30b9110d646b85a4853f235414f42918522237a211c2bd0911105625a84bf11c21046311866a87c319bc30b865887b70dbc2e087950b790f665e0875d17850ef65d0800117450e6e0c3865a87170bd402b82fc87132a341b88a8e870b2aac556814f8c62236c0a788e084d32a6c48e8a9c81d32ae41ba8aba81c30384532400b801629d4532826900160f5c1f18a7501d228ac51d8a4d001629dc52a8a5e84d328fc48a8a4081d3299451089111445002e20880e907c628f41eb8a2f07c2287c1ee8a0f04d20e241c5839b077a0e140058d5f1aba267a005c00b13590e161c289ba877b0f644e2439b877a274a1c5c39b13c50e261c489f284d30f6c50040e987c60f5c13383dd07be29445298a3f148228ec5158a2d1442286c50489fb01d20eb41c589db13ba275c4e58269139103a64f580e913c9104652a8a6287db0fb44e3836713910fb61c589ca87c728c41b98a3287af099c1f08a1c84cf0f8c1f683d7075a0e2c4f689ef13ce276c4ee89d71396099c4e443ed87be27f21f1c3dd14150f861f083df07b627fa1f0c3dd14190f7e4fa800313ed0f76501836f14090f6e1c483d713e10e261cd838913c10e6e1de839b13a10ef61ec83bd13850f661ec83db1aba356c4ce43db801626aa1ecc38513710f5e1c483ad13bd0e261cd8389139d0e6e1de839b13810ef61de83d71ab635644cd43d7801626a21dec385136d0eb61c4838b13990e261cd8389137d0e6e1cd83ad1ab2355c4cc43ad8016269a1cdc38513690e2e1c489bd07160e6c6aa8d5313290e6e00589a287170e144d8438987120e2c6ab8d55132d0e2e00589a4871326cc1c2c8d5135d002e46889a0801300244af800a870300244ae800a86fb00244ad800a86f300244ac800a86ef00244a7800a800f002449c800a800b0014480800686eb001447f800686e7001447e80068007001447d80068003000447c800286e3000447b800286df000447a800286cf0004479800286b3235c46988ec869b235446888ea8697234c46b88e88663234446a88e6865b2334005430b9196002a17dc8bf00150bc6439800a85db21c400542eb906e002a173c767000d0b863b2800685b71d7c00342b78e8a000a15ac74300050ace3a0800285631cfc00142af8e7a000a156c637000d0aae31980068553183c00142a78c1a000a152c5ef000d0a8e2f58006852b179c00342878b76000a13bc5b7000509d62d6800684e716ac00342718b26000a137c591000509b62c6800284d3162c00142678b12000a132c0070b060012131c0070b020012130c0070afe001212fc0030afa000212ec0030af6000212dc0030af2000212cc0030aee000211ac0030aea000210bc0030ae60002105c0090ae2002a104c0090ad6002a103c567001108162a380088407151400441d58a8600220e9c5410011074629f8008835f14f400441978a7600220c7c539001105fe267800882fb13340044163898e00220afc4c5001105761f1800882b70f84004415987be00220abc3dd0011055615b800482a70ad40024151856600120a4c2b1000904fe157800482430ab4002411f8556001208ec2a70009046e152800481e309dc00040ed84ea0002075c2730001039e138800081c709bc00040ab84da0002054c2670011029e0af8004814b057400240a382b60012050c1590009027e0ab8004813b0554002409b82a6001204cc1510009025e0908000812b047c0004073823a0002038c0ab000901be053800480db0294002406b81420012034c09f0009019604e800480c7026c00240618132001202fc06f00010176035800080b70194002405980c6001202bc0610009011e02f8004807b0174002402f80b60012016c059000900ae0178000805300b4000402780560002012c0290001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1fde42c88e08feb214c4704769800a1da23f9c84f11c11fbe42b88e08abf0e042af4469812611a23f5c00104f116d600185b48833106446f47d386e2048a1f2c37707c91f461b780748f9f0d9c01844218842237a20bc41711bd1efe20e88de8837106c46f441f883e237a21cc43911c1110622088e0887f10fc470443d887a23820b0c37502c11eb61bc84d0831b063446c47a78006019a0c4c18911b106460c888d8890312044714485890a238a241c48311c518461b88610841f083c46d42118422236a135c00704d5084e10988da8913122447146578cae2362328c65111b1196632c88d88ca7194c46c47a5870223223cac009119d1e4644588e48f1f224c4724785911e23923c1c88d11c913de27b88e48efb0dbc2de4779801215a224cc44f08a623ba247c8d90cea219432b43df89320f7c5418a7b021229e21efc48f14aa29641ef8a3f016a29023bbcb7704862dd230acc630c2a31923b3c6fd12f21c020c5c18b11b11d9616582d106611d8e14d82990ab223823b0c0bd01760cc23afc80d130e204a3aacafb0cee2bf23a7c3f3066115f602d802f0af91d36059810701a9104633784108557147c155867306b11d163fa87f911e11d0e02c834c890f238c243894909091b8637089e88a27144c69247418a26348a247c48f14dd1b5e36b8a148da71b4c51246a1843a086c1a6828b0d420bf239fc1eb123e07ba39ecc130646305239ccc630fd2319239bc72f105e181e30380f48e670bd409082f68e531a0c0dd8359000a0d32393cb870e5e2e12392cb5b167e2cda38fc0d31226034238ec821103a0af417a471b8e561bea382c5fb0df51bce38686fc8ddb0b4c40646eb85fa1ba648282f88dcf14fc28046e591b6084c106843f00ca1a4a371c14b11b5171e2a088128b2b237c1478521083112463f287e111e111ce46f828b0892107221dc5c707c7036c48280d687af237c147850f08310e26447878a870b236c10c8212866704e431b426991be0fbc20c426788762382074c3670b2903863ca87910695037e6098333182902fe408898b1019002e13486e301d20e141ee8aa907121244239800b04ce0f5c1f18a8914f22a2c51f8a5501be28fc53c80bf1421037e50c8a2d01c228fc53c80df1441038651d8a291472293c52f80e114e111ce2398a4914aa2972248ca550922297c539800b15151b8e0b58ad284d32b9c57286e315aa09a456b46e387ba2a9425184ab093705ac56843dd89361b8c2478a7307ba124453046e3950e123c5368a65150a29ec48b8a78891f0f7452a8a5c87bf0eb452243dd875a11cc52543ad891e1b8c37283dd07be1b841d646e58dae285a371c6d3144d1b864f2805513cd1b7e5c9800717291b765e7800517a11b6e5ee82d317bd1866649882f1921144e30c8d210a26347a30cc61911c91b666a083811a85124e6a480091a9512462398a4f09261b4c1eb8a2a88e7124436c86d708e51b663698a288daf28440448a1282d72b1c0b58ac70c8a2b220b5c8d9159205ac47143d997862f041ec829d11c1083610688da8dab237c1f3857084772d2c11d8b4c8da728840498a228da30dcc1a646cf8c4619a2366ccd908b6336a365c14f01260832364c7bf131a1f1a155c6650556199a363c8e5111626344484215842a236a35ec07100da07a2211c8e3096a108a289c51311bd13ee27d88e48d7713341a680490ae9195632a88d88d73013c18646a18432086c10f834d066a1a8447746b78382070c19846a985fa0e2c46f84210832054c35446ab8a3600ec06a46a981460d32121c71504862362353c8e302ce1202098c21b026207ba352c03f11b11a8e28d834d00760372350c33705f91a660e180748d2f086c0e0812703dd1a5646f83f108311a4e224844b06991a46203840506611a3e1898909062d1a363c1878506b10b4e16988e28d17133417b42e78fbe0b9c3ea46878436084a336c20d0422026c331c21d0699198638a83bb010e034a327c2470df919363fb87fb06b118e61ac85bf0a761f1a31bc1e9121607b2099c1330afd18d616984848c67238c2438947090118c646f844b0266107a271c4e30f820a44236462f91b613cc270820c8c5b30ec3d9462b8d1e1a3447845778f5a15da313c6410d5a1bf2312c76b069518863d5876b101d186668f8d21113918563f987ef06b1183e2c1888a8bcf20c42f3460d96022c5a110cb4b04422d32302c74b0f8d17d645787a50be31d642f7c7df12ce1f622f6c3ef0af517ae28c81ec8bd3118447745e78e6a233a2efc8e30905105625e841488ff11fc47145dd9a120de468542e785460b9a2edccd919b6218443183588bb3094c07e45d586b21d343e445d3905a156a2e4c90f01ed16ee61b8c4c8b7332741bb8c9e8b5b34ac2d645b7929613f22d9c3ef09ed16c62a388e08b5f12f4188437d86fa34d22d6c37d1a6515b631d86290ad916ae1f4858c8b4f215447045a591c221444c988548b2712d41894591897a0c4a2c7c515038a13ea2c6c8e50a6215ea2c5c6710cea23c22c4ccd9089a336a1becd2f06fa34c22c3c4b511c1161635786ad0695160e3d387a506950a7e14f85818eba23822bfc41d127e107a2bdc8e5038a15ea173c2e706b115f60a684b7033915ee28884fc8af31cac37f45778f560d2a2bac31512820c422a4c37d0a9104e609c88de8127) (ReplayFast.packedGroup 6 0x2ebc1488bb092b312d4244429b85361faa4a9c15f11dd253e4b7865492973344670494991a21b5c1be8855093616b42554945888a23ba49fcb29167d24f647e88e28bab16641a5459780020d2a074c59701d1171629e853b0b8a175249cc51509ed24de2eb877c926705fc47745258a4a237a495c0b701720cc2494c03f05e9248610789210421249e1a5891901d1248e386863d0e0d247632586fa8e031bec4bb87009237236409b891b02d2062a48dc8d9026e0a0c48a818a92331924323834a922f192c240491582ce0cc2488c6430c820d2a486c59901d1148e291850f0f09241619886b7024524061f388de91ff0b1405c88ea91fb120449584888e9f0fc43a748fb849a0954477458f8b1e239247cc1cf039a0cc247bc2850fd523d639786fa8807100c20083308343236409b8189124e062a0cfc19f03420d32479c28f05e9148e29188de91db2364120812b031523ae01b816f0f9d0b5e2f9877c85ab0b5416b833091d3208440e803f05ed239e15982b70fe5237640e87c091af18f4386870291ab19242ff86fa91a7238c1f384229193036c48680d4918b0af424248c3829610da451c08301ad21be65c8cce90a332e466544c7995a3224263484f98ce31da260c4c118b120e66208c58906f31046294835983230ba418c3d9180520be5f78c028dbf2fbc60446db8dbe1b6a411cb5116c920665a88b6a8c17182c59d4811964a2cea402cb25168112962528b1682d705ac579472995b62bca393c16b15d91c6656d8aec8dbb13044288c54898313044278c428983128441c8c30894312343938c1a891b0f6436e8c0487b30f6424684a109822eda1ecc3d917e11236379848d106e2df2379c6d910622d9a36cc6ab105e2d4a355c60b10462cf2305c60b10322c9a305c4a510222c62252c49d094a2c0a033c01b003a000c28d804901f60c04033449d82d61274577416b892a05ac56e417182ca05c437988d88bc7007400d80b30d5500c6007800d06ce013c15f80308bbb19f40da87288b9b192439585f70df50e0638c8381104a219c45188c88b9720d42e645a990de16a2261c8c50c1511be46285e287ab230c2e542a187aa0a820bac4c302e90eb61d68a6908de20145404495875a125436c8a6a8a271774289485390a6144a42bc5dd10ad23464298856919f335c67348cd99aa339a465ccd719c9231e66a8ce4918332cc66248bf9966330a45ecc810c3122e66308c72916b317c63948b398c231c2458cc5f18e1229661b8c4e913f303c612489d98223092448cc11184d223e2628bfa877b2dc41de488d96e60ef2445cb4716b921ce5a48b5e90e32c7c598400b80162c3a42dc00b16190eb642d83ad148d216e5218a5a892734e424944ab9a6e124a251cd391a79126e69b8d3c87bb0f7457b447187ba2bd2005c3dd00162be21efc47115bd0f7642d849b0956128c1ef83dd154d216e2388ae290b311c457044939a76124a1becd2d06f9144e68e851290af346c28947419a321d0242acd170e81177667985dc90a733c42ee46e199de1b8236bcced0dc11b4e67586d68c33323c36944c9991a13222dccc8b0b72186464b45b98b72328a428cc3f109f30b441ccc170e4f300436ec3d917d913165de84c489532eec25444a79772129a36dcbb509410f6626086db0dba2ecc1ec8bc48dbb1b745e946db8db62f821decb830779127e5c0849e892f2dfc24b46df96f61232260c83709821b7c5bc872717111b7e36f8b96906f2d8c418cb4f105f2ce4411cb2310332c54408caff094b2bac24ec16b15b1125653f846e82d720140b584a5093a2a7c53e849482d705ac565480594ce1b665218a5687db275c1f644cb93aa0fb2249c4cb09261b646a344938926353a265c4cb100a1b646a24805892635322eec5dd1a0e33d467e45dd8bba3442370c6e11a0a33d467d46e18bba343a36bc6d71a0633d467c46d78bba3432369c6d30c32326a369c5b9194d13262648619193113262dc8ca4898f131c30c8c94898f16e465044c5898a131c1ec8bcc898f1b745ed44c58db62fa2254c4a9098a0f645e544c58dba2f62254c6db17cd129e25384a907b22f22254c6dd17ad129e36d8be48943128425383d9178d129e36e8bd489431b6c5f143bd877a12843938b9089431b7c5cf449f8992127c3938b8e893f1b7c5ce4497898e125c3938b8c892f1b7c5cd448d898a12343938b8a891b1b7c5cc447188e212a41ef8aa3094111c60b58ace88df11bc253849f092e2a82237c16b15990fb624686d30dae11c41f6846f0dc10fd61fa88de8d3333fc25f8d008cdb321c64288208713144429283888b7f19b446d414786de024434c412386e205b40a3812287870eec1e187870f8916f61b785bf0b79170e1b785c30b791b3e33786ce80eb0dbc03d80748d0f1cac38245e786de02bc04880748267237c22581328aaf236c0a0868684f3000414183eb04f1002600485e68a4f22bc47088b50ad6236a1f0c3e111b113461b8852689630dc42ab444f89620de4227832709a10f6e2fe869d07b515a625d80090796154c2b444fd901e25b440a441d91be04840a9841c89f3239427e894d09f117262e480fa8aff15fc46f456d907a15b2056c37301591cee27e88e489eb13d447244ff89fe239221bc43711c1001e003873a8cb7196c46c474780021d1a3fcc85111c1))) (q (q (ReplayFast.packedGroup 6 0x18f446c47dd8f92024c3fe87dc946b237c470812f083e079c0aa81d50d26112c222823d0a3623bc0ab803b138528c63e08a1f9042181601d89c288ef20843e0424b8142152c2a884d709ce13b423c84770496237c50f80890bfe0dc42fe834b0f26151c3f48605145e20843ff86a905221d643a34a1f91c204bc512424b943e092a517c8df0f8e0a4409784188c0b20743024a2d825e079a512c7d3084a107a4a9c00306b1092e1b886010fd2092c46f812914761f4a125c34d0a3600ec1f180d902ae092c41085ff0bfa0d2c3c9869f11361f2415882af13fe0e4435d88e0849708f446f812f03d2107c102895282a304fc0a886ea8143135c27384dd09da021c512847908ee092c51a85ff06e217f41a58a01014201cc3b58419083e0a4421288e10a8e28f2050c7d3146204ac46c8a37145a028434f8a2e946f0d3409f8155084128d61dd8a428497135c2738a39144a11dc043855509ae13b401d83bb049612bc1dd801d0036146c3cf8017143628ac51a8049097a12d419082f70f4e1d7c33b83d3037a0c5451b81be84972364515869f0e3e092c3b34a3994720d3409f81550841290e46f828f0d5128f63ac87469477027420f4a3991be04a41eb4a3785420a7a51ac115047a0342512c4e7144928ce386812f143128c630081031445289615e8a2494431d64510490f91b6084c487820e8e6f012439b4a2f9292235a516c1270fa6026c0f44a2b825628a612081e6944f0eec4944a25890a02541eb48c3825e10623adc7590eb6230c4704a2380760eec06c4a218eb610da50fc13f02aa10824fcc3bb13f12876322848494371a7c38687669433091c0f34a1793ee146a50ac71500760342509c25311b5284631e8578941f1d643ad8440941b00ec1a64a0b8696151c3ac876b0e8d28261898909062d28164578a04940f22bc44a4a0591c227a446d413b824e04ec3e94a0381ee018c0794a018bfe15da4ffc8af0b0622524fec0f90b92023c024869293f723944b4879f0f09114e28d8453135d06ee069806b01a906d657d8afd036a06ec1a649f9851e0bd20c6c18b013e06324fbc1e7014207aa4d7c105020e23ba4d5c1550699248e39589228b67239428785b29337237c224828b082d26462888268892b0b8424a49498e5e084a45ec5c913860e4641083d307222052393cce10dae21522bcc5fb0af1132e46f84cb13351a6634c89aa894b1a64574899114aa1c9c30689a909492166265894890a7132c429466d8cda22f2263c9af0cda131a369c4cb0da516e633685b88db71a6442c43ed92b61b6a1ecc69912b60fb41ec8c08894f256c25346d98d320fb436c8b6a8953256c254488f92b6223a238c69908e10f7e34c83de82d70fb434c816a87bb1a641ee448d8d32256c1f6848c90630fb434c895b1061182e34c83ed0c151aae34c83ed0d551b761f6895b0d321b72250c3ed0d32256c2508c2e93eb0fb434c87268de71a641f686f293e70fb434c86d916c927c634c83ed0949127634c83ed0939125634c83ed09290eb634c83ed075921c6005887089831a644ad83ed0981234626588d08a27132c28948578996215a370c4cb0dc11b5e26586d6918326bc46048bf935e22fa264c66d099118663368c830c3127be4d78cae93db26bc65849eb91be251420f43cf8a6a12cc1e782570aa61de24f4c14b0fa5011e0c580470321279e1d9803c93cb23844f1c14d042527861a587990e961f024efc22116b1277602783309207036448180d693071f0c4c187c48f331e643cd834a93b702cc07c49d9827e0d320d0c8d9007e09040d049d791c612f40b7847e93ab0ecc01b80d284732d2c11c8b4c93a70fb434c849d0eaa18324e8c9cd05ed273e12080d2939b0c7418f88ee9397087410d86bb099a0a5c18b49c9810e02243e049c78eda271640e880e9387035448580d89383238c0b28484937f020410e81ee937b04dc01f819293771bfc38185f70b0926e639e8c20936f26bc3368cb711be2ffc5fa8c07184630d46248c5b18da31f42648cb1197e26cc65d8caf0b7231e46348c57188a30cc4dac73d183926ce2658cd31332233c42b86d7135b0df442a885b8b5a26b2005c69910b626cc57489b11356002a4d9c471001526c60d18ad4935f238c65483f519551a6654d81391539132e34c88e287db0fb402084ca935b34fc24949ab87be0f722fcc5f90b4624324d4c75515ad269e25a8436934b04dc0c54045808a00cc3e742e194f6042453c4035809e00d216dc2e105b61f7a01ac0350f9d0a1614289a385321faa4d0c0a506992506457894086530ca41a643e191b219bc30b83e112c2196a4cfc08d00ed267633783589337334c4678949133333846718589198e33324cbc7490e8d26566668cdc8a931d5458245178a2e15221d6ca55075906a60d4811504d52646265804107d9263660e898b97e6301a01ec0d7007a034a0d1cafb03462bf24a0c53b0bde156c3ab85d106b1099e4708267128210fa4c3ccbb19992616049807493030204117873e92f7126c255497595f61a0c57e464d98c619346324971826e107a152c7c9054a1f024b7c08f015925b657d867d15f925a6457853711c12516223894492cf1f7c15187d48c27146c06a41198c261842089ca7b14f2044c08c834c92bf18441a547ad835a1eb24aecc5b18d901de03b87d092b7) (ReplayFast.packedGroup 6 0x135c09385ff0bfa139c1858268865b236c0a5890f04ce10dc053811f099a1fec1a6430b86e20d2c04a807303ba231417dc4bf096a238445787f683bb28843ac858682a317fc1b885fd06960a443a588df143e04a415e84cd0dd21aa2093c127025e237a093c379024e07740a8854906e215dc2a5855109ae139c26e84ed06ee025c23e84790c8a286c31b82fb110616141c288da85f7225438086fd06161c8450c88db0522021c04488df13921f0c17d832c86ef0dc43e985a7029e0ddc470454991b2059c1208424870b2884125813e86f3135c2738419025e237a1bbca0513fe1fd43ac8584824f135c27384ed06f2049c46d813d06ee1f4c0b3868a86f315541b881510aee1d7c409882111be0a2c1a6803b04090dde09488de824f049c46d42eb8d3e293a0eec3710aaa05442bb80a10a96154426b84e709ba13b443f88771136237c09786370d4207741e9875f101a204c169882114760a2c380841f0e5e080c053834d00760bdc2a4817d0672025c477838483bb226c46f812f0c6e1a6414883710aee077444d88df025e021c50c876683bb226c46f812f0c6e225c44c87010ece1cb43908a3311b60224093821f04320bac169847d101e1f4c2d38541029e077447042eb865a204c36482eb11e20de44d788ef06ee0ee41f2469991b2059c12087d3083e011c04d86988d43135c46f812f04d11a660a4834c86ef0484195834c865b086410f8821103a15041bc88ef0d420ce451c41dd90d21fba0a8c1dd10ee21f443f85550a96154426b84e709ba13b444d8899112e237c09782690516271c46f812f083e18dc053834d00760544053834d0076080c0978167048226f43e988ed02fe02a40a786e30e0223bc47087ef065a1c84434837682a32364380872f0a92025c46d8385099a08140a883b913d515263e985a7029e23843fa87ef0eba12fc15e84cd0d1d0dde1bb88f083bb139c27681dd0d3e272c4b988d883bb096410b8a4119b60284631855518ea2d8426e8d2709da2c442758c2909ae139c590877703ba15542a5855109ae139c27688831112236c09389c7057a1334436863702a212d41258813104228e446f41dd92e6236456a89110d321bf452a84950f26271c44a8beb03ba021c2a441dd9876276442d87010e5e01cc0ee821290b7216c0b68ae919d222bc38c88db166e33241108c5117fe1cf40ab49d9848621b40f349cb84b2085c51a497382ce04ac3cf885b940a22522d7c0530b5d1cde410880e8a930eec1bd828f11bd092e1e989ca82a3238409f875d02a1055e1ef872910e2222c1de888f113e16ec458866d0eaa2c2458e8b2d16862d645b6849f09522fdc6058c21186a312462d8c6d18fa13244f688c1118e15243068b1b10222cac4118b3f07da2d544178b69106a125c41b84a7109e2fcc26386df183a30cc622883918d231e42dc89ef198232f46688ccd19c2337436b86d30a261d041be885a82a30af439b84790d1d04fe47087f712e61fd2050c55509ae13b40508157049604fc34f887f0b0a236c3c989c7057a049c266879302a20d3401d82f9040a0a4441087e90f9121b609788de8e6f1f4c4f4814f027a23843f787f5099a21b43ae868e827f292412581570aaa02843c9837109ae139c26e84ed14961d7c4e3834b13b21c04397813f0e6e025c32286fd143608345238a18827f236c40e8793027e226c2e087c1148904fe093834d027e055420d4a4b9492055c2aa879309ae13b45258a4d14a6208440983d314ae1c0446d876714361cac50c80c50196294252bc34d14361f72529ca4d02ae292c50d87dd069a00ec1024a478126170a39bc7d31436236c31b81f902061cda4ecc8d902ce1f4c5238637013609044ec4a47903a1e4c44d8a4694a301242e44a4f824e236a526c4d7149204fc1344a4b91b2059c01f88ec949304bc46f49d9808e276420c4a478b821f04522c2910831109646c8424947723640b3803f11d928e617b803b0d4128de4708311062a12fc3ae87f2946b1c3448886fc941b1a7c44d88948ff700ec17c47dd91b6135c27681268d17286c46c45a793d2236a212c03f0315092e0ab85550f26135c27388df141a092c41d82b711c2203c410881d025e107c349844b00760812125c8df01421e4c26b84e704960b4c3b582b3025e09a420f813f0d1602740a78097069a231400184bf084a169c47087f310c2218c43b83590ff61f743e4424b91be055c2aa879309ae139c26e84ed101e1d1c410881d049601cc134841f027e02741a6803b0409092e15e81510d52092c20987d308f22882125c41f0252092a506c8df025e287a3eec82100760812345c1570aaa1e4c26b84e709da1f4c0b3847911b2286c0a88637014e13341a6803b040a208440983d300920c42125ca0d040b0af4345415789ae17fc2fe824b0a8e13b427386010fba152c2a888df025e18dc20f8155014e0d3428d8049014e05541a68205007613344e187a702ae24ca50fc29104d1049e093821b0c6d24ce05489328fbb0dc434f889b13fd1d6e02480fa8497092c050854b0aa2135c27384dd09da23843008793143e022451a869f11361b8c3008a3511be04bc2ff83710bfa0d2c20c87d30522059c46c88d70e5e236c3f4820d0eb61f7250fc8df11c21804097841f0832055434982910896146c3f48a1f0d9128ae50c8a2b0e06)) (q (ReplayFast.packedGroup 6 0xd605880348b3316642cd89cf11b124ee1f5828485af1a742e082d691fb231447148eb858e23aa43dc8e3058a23f22d2c2cb10f5100620085a488fb119423e44678112119a236c29108d91ca636d87289267023c07c4921915e1e3a489c89b0f09058e0b188ee920f0ffc19848ed8d3e1e0a46ac8e50d2213da444c6910fd5221609b88d890fb22bc470487b87fa268a43bcc7d09910ace278834b05661f7a436c03701b1100e20189a290b723dc198484f8f1623923fdc9cd05f9187630e811887ef0fdc1fc83308fef0f341d347f581f2241c07d46e58cda22fa031c6e500c6236409b88de8fbb12744f8860d03462ba23e6c9cd03711f0e3d1833101c620b425b82f48f4320b4409477781f2242407e406180c201940f5475d81020f8a3a2c09506611c9e634871593de31e42dc47118042006437f872f0b7e090e04788da80db01b412146ed8042006446d85e9011e2482038c92111b501be036807103d501ae035806f03d51b8e339899c80c718f404084e909b61354121806311b6008400c85e9011e02b2121c07100d2090a031c06f00c6090e0f582430dc51ba6010801f003217a430045c38126170a372c8db09aa13a401080190bd218da263c84f098d1b8e37f872f042118963b686248dab192c24246a1996e32ea34cc8e108960514133468b928a044408b86928cc72cfc5aa449594aa1252310ccd10e4d180628d896e8bd3086c33145e5807e090406845c3815a16a610e88da886f10dc08f843e8b4f1e743d0834a8b4b0d0c14082b91345161e14582c70b0300dc17a4577869616142fe86fa89cf237c290828d0da9126608281070932146a0b9c5fb09cd025e04b802702e5152606680cf0e66146a2a0c81d0f26271c310834a89cf1e7c416875e88b70f4c3cf875e865b1e4c4e242fb848e15e2175ccd919b61b342f4429d853a16020dcc2f912760bda0dbc547140d043602b805901a102a60db81b911dd028605780b10661019e46f812f09da137427384d70aa2152c2aa80a100ce1e4c17d810d0bfa17fc17588df04d2107c145844d08ca116c230834d0a36238401d8547065a1334024820511361e9c1dc80a90c6d11f6226846311c20d34430895285d7237c34f82eb11b604bc15e84cd083e18dc51c845b08c208641f2c3b911dd0bee3c988df05f61a7c175847d11b604bc134841f0c6e0a2c22d846104320d34477803b07720ce408b83e505ee0f4c37642fb8f26237c17d812f11bd0bee134841f07ae0a2c2268465069a2384001886110ba218c42f83590ece0bec50c80891216077438087130e161cb43a28541145d12de4108812870b27b465f432d857a0dc444a89ff11c212d45028097065a243c1c2826685f71c3438881dd91b2059c212415181120bea086c5fd06e217fc1a5876b09ba139c26b81511402019c27681dd1076237c470844d021a01cc133410d91be04342a441dd8e8e07743ac8073012e23844f488da88fb221c44488db103a114c2ff81510b0a1dac3a381dd0eb2052c47044538c42203c3b68584886b12f4462437991c212dc21f41278bfe17f41a5410d910e2204442887b06e215542a5855109ae139c26e84ed021a049c2fe8a1a824f055c38683710696151c15a88e106f2235c093872f0dc61ff4125820c86f31bf432285a6821b18f4343810d0bfa1d7c3b38a33010e02244c187cb0ef904361bc86010bfe05442a3834b11c20adc1bb81e71456207411e872f0dc6205446d87d307a611e44f5841f0dca04344fe437986e21d9c5198087011220744e389e086ef021c185c08911b909de079891301e9092e04987d482af17fc4e541278e1a28441b8876711ae18042ff88db0e5e0d2c2a382b711c220541e9841f0896111422989fc80cf019c09788de80cf155409385ff00ce221c4428cdb0142318c2758c2909ae139c26e84ed11b60af40ab814f012e1b8c09e88e1099a237c134828b118a0d3425f803b0092271c2d282050eba2084151415791b6048c57484710e7a0af45ff85ff1482173453283ad166e2354397876718ea2d846938b110fa62524106816708f2314404988d915aa33a44e587150e322c8450c8b750442021c61d89c717d6055c6638cc9049609da151c4cf062909de4258558824f019c443888506e215542a5855109ae139c26e84ed024e025c0b3847d08f2236432582770bfa1d9c50d870114321cbc04482fb041909de443888510f60d2c2a382b1056e238421f88df04d20f5c4cd844b0a3609dc46f869305460e144a442a38c02235c3818a19011228c213bc80d07a61aea093c06709ae139c276830b0fa6053c443888510f617f409382bd11be09a41478291090a12fc2d28767054609dc3e687c28617151c470830b08f22892185c3f511890bee049877c854717f41ed85c31431049e3e986e280cf137409385ff0bfa139c18581270bfe0dc42fe834b09ba139c26b8151140213b42fd837706f21d1c40182d305f6180421a84ed09ba139c26b837106960de42a5855111b6052c09189e9121e059c32588d9070a099c22188af02361f7c3ea82a3012611a410685e50e5e16a4033834d05d6235c3ee443591c222bc09f40678006012401d8067086a19dc28f43858292029c10184cd0a360d3435d804900760f2449987a6815302a4477437983ba1d64039809711c227a446d437789ba) (ReplayFast.packedGroup 6 0x2c6a3fdca89186913fe47284ff126a13da1d4c3a90ff52a5e09687d2952b04dc28884188217093c0858932952704f43e941d1883207443df4a91876624a2250ca85151228fc5ff84a0935b2a2c42b89ac951f088459a4231846223ba40cc819092d062e46c803f11b204b40c5497b825e25ea092c1250fa52a36472879312252a2e54588e11a4e22ec6944a8b9a4e14dc6944a8998521e8c6154a87968a1c92115c22b11b52a1658881c71625277e46d8b371686277a0e3c1c711b52a0e210891f0f7d2a062f4873e948b31a45224a7f8e5626ea53ec38519a116061dd858094f70eec5364a7791be0a3c134491582d2245253ac82307d929ce1a6803b040929c646f828f0a1e1082537c28f05f929b601d82fe94d72c841108b290cc5263e09b898e94d30fbc2888970931f09044df449d947e2994170849c8faf1f644c787d694cf238c1f7855510f5169e1a585a70e8d298e25e82bd061929060978122892b125451fca3f016a2902530cb2b167e258252fc973181516ce28783ef0b6624d427f4a5d935e17224b8c8df12e1296e09b89ec94b311a452bc46707aa1782529c69b0d3a0d2a117c4cd045e2732527c13503d11db640e87c88bf31db42fc4a4d82da05bc29f447382d2059c29f43b191be0a2c239891f08410ea61d483b09497237c1a6828d0ae128c60818a3094931a7c3b34a47892e2d545b44a458e2a32ea51dc9c301b620844e44a378892237a51ac8df07d20f5a24bc95b092d0fb64ad83ec893f256c24f488d92b622321dec95b077912364ad848c9063256c41844a192b612824a8c8df0a4204dc20b89510831184e0c6861294671d3c24544cb8b72132c65b8cba8a17142c2af4a3180722322517c6470d0d28ae47183e7090907fe0ff81f90e7d289660689b88acf23943c98566944323944f7c79f0f21264646f81350896107a0c7c197031e107a4bdc52103cd0fd61fa88e292df20841d9880f0f2525861108b548a1b14342af4427998e109c66447db8fce0a543ed495992b6331c4028b5516d2125c5f98c07183a30cc6228c5718d21c542dc8cd1119e204441183ed105e20d441b84c7197a333467186d70a260df44bd85ad0e821b4c49eccdf196e2142491ccd919b6218c4f743299826305406f83288f87238c4ac475d88a61ab409346718cb619664b086588c5f1c2c38988f0860f208440e892881db03b427588e111a6237a078c69f124501ae035875c81db0c1c02a893d09d6038c07680f10c5e238c244891712de1b3c4c888d88c5f238c0718991060e238c26c84eb002e004429f87a301c603b4078800111b218f43e18897113221fc13481390912134418486eb0c5e20ac4138127065a1dc43b98657091e19c447847c38686005c008853f0f46236431e80ed01c60c1c27580f109120c24375881d11c613641348139144200043e181270659288646c87710ede1dcc3e486570ce614ea3e1c2350b0a1342183c4d901c603c4183859311c51a9647089a7096a02742204669819a033c17a459384d213ce0518420860f238c07580ed060e13342c9831509e60f4c26c84eb002e004429f87a301c603b40788001122e238447186eb0b0a1d7c2fe81b704d218be43f875f0272134409344f387a6005c008853f0f46038c07686eb103a1db440a430791c6136427580e301da03c400088df04d2234c48b88e1060e226c43f813909a2049c510430789d6234c47084eb01e203b4244896f122e138426c84f3002e004429f87a301c6000433485ff138e1bac18388db144a005c008853f0f46271c49e80ed002a18bc35287c2944b040404780f50e5e1bec34f806d80da1ba604086e88cd3008400c8585036e096c2bb872f11b6023c2df462f915e0dcc27084f30f4620b42d186cf1336098c33982ab0cd21cbc0a7821300ca18ba4d3c9a711c1288646d84e109b213cc040806d0dd124f607680f109d624f250fc08101a1281e2668590940b087c10c88ee8b9f023c3bb45bd8b9e16f2500c2470e0527fe46d821b028a243a484c31712120c4a384c7090e421c0a346cc130d1a30524fec1010eb90f961e083e493f70f3402787cf019a03da4adcb77048e2dd21eec95b07ba24bc57843dd87ba2c22497cafb15fa24bc57449ef99b211f466d499191be04dc4c849e983820ffc4f449ed810e09040f38931926207924f5c4bf096a1fba4f2c3a7076a0eac47749e185060bd22b5c8e10a6215aa074c76d01d124e647284d3127125661fd895893b305a401a45f7877600fc38f45ed8bda23922f9c5f30bee0d2a4e7c053079a0c324c4c7d513121f5a4e5c06b00de018405641a395ae1ca446c8b05160e068c574871881c31d2c0708746938b1c544dec73918d1267614e830c933714ec1ac87570fbd0ec61d888ee901b1e7c416880c90e721cc5a18b36918320743c98816917f02d437e466d8cda230230cc6191181129e30c88be892f125c253447188e22c224adc3dd161523064f688c08b7327b466044c58b72319c63d44a98952256c2628bfc930712a45fc497389522fda2dcc5b913dd132663f84c8873701041cd496f897e238a29bc53711b518062ba8a3688070054201433d80421802164c10301420362142c2c9067a0a1221ac7931419066621a88e2812f066404b49538a6227ea31fc8db115e25a44f245f98c7e17e22cdc2411379)))) (q (q (ReplayFast.packedGroup 6 0x24ca4b5c6fd12d61c0a5aacb55093d08e640888231592260c6058c2114d2316c6368877070a26cc6688cbb119e1c544688c6906fa315c0b18c450dae2bac6708c07116e2fd411c8a7496bf00fc1d980d4897f12fc4714b5d94aa12725adcc210ff52d4e1f7863295f3236412084248d1b0ca41b9868c956f2ffc39e8af88d0314ec3408490934b09044d244938a3a2ada1bec37d09252d4646c88df07de2a525a7c837098e21425a4c1c70d3e13d25a3c525113613fa5a0c4ff0a22237a59ecb37092d2cee48a8480967331a42644b3381661fda582c72b16092cc64c18c0a964f071420386910a7e2c5a4f4c1cf0bcd142e124850a92bf24644af47d382ce1f4a3fcc16713d1074e5ff8bf5180e1cf4575415b82b6074a255c0b513f9126e24d84aa8c47188c3fc467b816a1e8233cc6790cf623c2592c2bb0fed05760ae88ee96470eb438c4b1f984229a258ecb37102111d646c88e308ea2a52428ccbd199a338c36b851306fa124c56d86d319ba337c2c48cb510a1271641c89c4961b01243d34af796422ca44028af6960f31746364ac186e2049a4fdcb210d5629d454788ea92cb20743b6833992ca1f1a19ac08f04ed06c60d8826a845f281419c8334845b08bc11689cc914b008404785be8477236c129853884632d2c5a6823b0461223657d867d15f90b3e2dc88df19a2162467088cf158102e605c82cf13f503863b5825f01c112a644684a8877b0ef4254488f911a223a251c3bd111d0df61be84a289370df424d47fb8ff6229254cc7fb189529a63fd8c4888e311c454c43dd87ba2a6224fcb6f093d24d658389348c77091c06b45078a0e23922d9c5b311c915361e98053062103c62fd80f088070044201445b879a116a19ec01f0679139e010801d09cd0ed62a683b4885f10bc6634031816200c230eca6911bd0fae31d861c873704e41cd428587d60a12235c13908d5298658688da9047298446d43ed90460fb258dc45d08be146a3dfc7bf11bd2afe4d78abf11dd276e4d789da94a3040c5284b1981220cc258bc07b0bcd24f649e8cda962b144427b4b1398da314462d4b1185261faa562c51b01ed27ce12386fc828f0244079407f80fe051a03cc08b00f123ae4f983ec916f23ac66c485d90ba336a109c6e518da2b12032c20d00ca084a3cac8b70f292c3e5aa8818961b2cdc5304335866a17a236ccc5118ad125e36c8496961714441fb84f690b313341a68293062920ce46388588e6b1cd44194b098c1a2012558c2651561208e305822110452c162d186648b5b1b5c2d641a3834624d254dcc1f15352c0e397870283a7074c4774741899a0bfa2d6c5130da60df43a084a30b5a124a4aac4cd0dd50ed628483b50492157a368c95507d9176e66c8cdb0bb6119423186d092c3258446d46c190ee0e144d946bf8d7e1b043e24b018b7233424aacadd10451efe3df8955082d2ad65f58bff0e7a2ad257fccd109920e1223ec86308f92be66038aea95ef236c1108b5495eb02d437d4115822a1a2a579c9af13852bbe5b6849e885f3324213842f15052bb6582893495d7307454d4ae78102133239bcaaf0e6e0bd219ac33514092b9638c860c95c707240e5833095c30f4c1cc88148c43316c1be8c6d094621dc24983850c4216b2475c8eb19b52b7e3068b2a95bb18344084adb8e8216b256ccbf5180d2b4e4088a7495a3315c567cc1d153631124dac9b515352b3657d8afd036a0dcc33e4acb98ae1c9a564cb69092d1f463068b2b167d01e603c87d0958f17a40f84ac590ee231c1c28ac399a23384560c6d713590ea615d83a8931b263454d494b91be144409b83f708311bce37983ec90b3252c42c48eb88c611941a6404d809a02c44754abf84a203da55ec9af0eed00c601b8030840f172413b8207135d143612283c10a1903a62cf80e89187237c28888c285af0d2c2eb82d695771cac38d897d0dfd2ae6418873d10692a5654a88de956f0ed42af45078a52141c39d4ab5905e20d2559c74b14792ac6130853b0ba2174a557c3b305e92a2e54588de91db239444d88ec954f146c2e4422b969608ac5a6475791c21d5c55347958e5a1e52556c6dd0e72131a453c8a70f1d2a0e54188de955713940498988955310441ac85a105552a9e43087f8954b1d5c2f74aa395d22a8a4c6cbff17d61cf44c64aa393ea18344d487dc936b2ffc5fa8c07136920ce41987949543086410a4125827a049233ec67d0d060d624f4c12b13d12a7e4b485310f1d2a7641688168fa704ac3e94161828a0582545c13713a524f642e885f11e121566638ccd1279058e42a85ac82b30bd417c815902c52a2625d89cc950b239428185290e7528fe281850911dd274e292841889972a2c265495995162a244ac47dd950a28fc3ee49b3951626ca4dbca8b151226da252ca3f150a12924adca85147e274a42cca8b10b120d6544883487b32a1451f895b07b11b6651f8a850db1229654488a48b772a242dd416b947e05aa246ca3f150a1232418ca3f150a20c2305ca3f150a182a355ca3f150a1aaa36eca89150a28fc4ad86dc93eb28fc4fa46f3947e2a1437949f3947e2a144f949f1947e2a144f843ad947e0eb2306ca850c1921c6542887080172a140058b1f166513065448a85147e256c260437d95160df22d6ca8b0b592a6e5448c3295332a1458e4935950a) (q (ReplayFast.packedGroup 6 0x12f406988af11fe237c145828300ea0fd41f9840b081210343c786c7038e157431b821d0bd2133402587ad078a0134050851b07fe0cc203ac8db11be0a0c14584bd049a29042a684bd01a223943c588db01a622bc47f88df05060934145856501a2034c46d88df05060a2c472878b115e23fc25e83b300a21adc520892b06620dbc03d85fb105a039c356862b04021cfc123823d048a1bfc397887b0aa60e841cc80750126069c2ac81350aae0a7418b818f139915960b985fb105a204c4108201090a04ec03d82fb0e7d15360298253009a028419880910bb2040c28d85e90ac90ffe04885d8878b12f40e386370bd2012c2ae821d099a0c4c457878b0bde1ec41ff807b03ce09141bc81c70aba0874266821f06220f141e5853487ff04ec19880510cf601121bcc5fb0f4109360e18b828403086c10041a7812602342ac84cd069a012c18940e78c9e1cfc4f385e881a7238406983e711bd034e25e88db16d2034c026825300a623840a688df05061adc52080a1066202442ec851b04360852069c0d1034e237c1478c3b01ce034424a8c7501a62fac46d873918a212f465b8d13166e2d8429541a796ca2392073c8db01ce238412683e711bd039e46f88e100a2094c02983cd04ee024407384bd034e28ca073c0e7120d093606888e516ca237c14184bd11b62da402883b301a623840a686b714820cc4495824d164a0de414e8537091220b41d0898513110936209844b081e18dc100c21d14e5048e1268aa081a7238446d80d111ca1e2c25e82df0246238406983e711bd034e06888e502e6014417782e911b6237c14186b714820cc4495836f00f6034c4b586ad0c55048e029804d02462df440e854d08b62dac2c88815016a17f4055862506e21ab419880910bb2146c10083e711bd080647088df0286254c29289908247094c02988e1029a12f405983cd04ee2db418c8091015604ec198819d07fe029404f83790402048a08bc8250f4904460888117069918ae2fd882d118110e63f0853b0b3a18aa08dc11b0871230631288c091ff239434f8912834f23840a6825300a612f42a7855301660f342e488ff13ae041c0d38142970704ec2424ad18e2a2b44634462195321882295c22116421b6c1ee8b2d16862d64577897311c2162466488711116128c674852b15aa2de45358ac904272fcc5128c0d14d2224462d87fb1172084a0d4c1a9069928664988a1896ff024409d452b82ca28aa0d3c52b028e2afc0d3819c96d3052408d8b248f4b22643d2453591de281411e81ea84ab14d412a8568964b23840a6843c95e71cbc3bb4a018e5e28024ebc0ab06190b5e2c48cdc856f088c4e640bf8bf60b5c15b80be932b0594242461f905a17ec3af44f191c233242c489948673171429d833885af13c416b413b82de2da2068c2bd11be0fbc14180d1014205b40cc40d181a2237c141804d15c60fbc145851100a6275c30f813b11be0a0c0268ae3097a0fbc5bf854b0aa2014c26d85331706004c03c8b25099a2bcc09a818e964b0c642a68b248c3f15cc5c2805f0c3d2e16141804d15c60fbc1988a4111b52bce16c8af297070a0c0268ae307de0cc452088da8277237c14183ef027602840b681988277237c1f7813b03312e063088139083d1186222844704a104ee5bf80d111be0fbc2888283009a2b8c09d89d70ae60a2c0b6833100be014c30f42dd99b2336c366846104a104ee14183ef09b614cc09d80a102da066209dc3ef027605b40cc413b87de0a0c145804d02760b741e98053164a164216ec2d905ba270a11bc2e905de270a119c23704660d32344c68909212dfe46f83ef097a12225bec2df0b5d09464d788ef04a21dda30fc8db00e2176408185e8866b0c0419a84cc8393094c2e7861e8277039428d81cb066205b40e4813a96ef33a436b462b8c561952592c29d0156262419880930397072c03a4af385ba0c7c57949cb8102272a23fc23d16ed034623f840701a2039c49585550766014429f8b2488ff12f406882cd0aaa0ecc23f8a4d1665034646d82530f0e03441f788de96eb059424140d1857a0342069c24701a5034606884bd0911170e11e80dc86270a7418941f18faa17bc3f485c281a320b42fd875f1026208406880190036007453940d180a6034401180210236281a068c82d0bf61d7c409805313ae208446f88db0bd2152c2a881c50a222904141819902de0cc403d8b750a52136c29980d10b220bdc14e85ef0faa1fa4049856500ea0d3406080ac81a30b744e6823d01a207c40878b7c93c7236c29889e296fb04d41a64b7b838a236a331cb290cc62b225bcc7290eaa2bb25bbc1a504d52dd62b9805f0b7d275e4eb83ef11bd2dce2a38a3c958b20743128ae091ff23fc56249d7897a275c15e848896e3237c09a8637014e107a5b7c0910eed2db655388ff8236048418c45cf8202173a30fc0530a360d3407b803b099e20844e1414382862382133c11b02420c3a0a1c1430896099a2aec21b11fd046640e85fd0bfe1e4c2a388af0aba156c3ae853b0c3e04625b5c11b024224224ebc8df09da137427588db0dda019c58b8283009a0cc242ec4bd13ae2da423f476190ba33620a3c16f02da0cc43b0814694670a0c5198b6982da0cc247fc1350c6d014602888fe96cf0fbc2444b658d3e1c344b54b638f0a264c3c149338202) (ReplayFast.packedGroup 6 0x2904322870d0e061cbc029890707a2237c1f7804b033a1224210854b08ae11744d741a591be0fbc02581ad00ae237c025819d87de10640f181e107c5027e02b870d11be0fbc25e8a1d117e072c02588df0dd60c8418d84bd07de287441280570e1a290404f81cb0096237c375831d063612f41f78a1d104a015c3868a4100a61c0c397819d063a0c8418d83ef07a20c043f5813b0406164c281850904a2024446d419d81ee041428d8593147e1544244409f89161544381872f013e0c740298a3f045a133407781a5033a1efa116c5cf11b5027e02984bd013e0d342e788da8407146c1a6808b0eed027e077841b013e067604c819c83ab13cc20c41cb80ae1c340e580b50ecd072e46f83ef039607540cc41ad835a146a0eac8df0a22015c3868a4100a60fbc02584bd0c8a28cc08c851b026a10620e5ca4111be015c40e870d0bbe0fbc02584bd07a61e1c2678815016a17f43b589110e061cbc0e58093090a012c46f83ef0a2203940b7813b15c62c5c46d41cb8a22014c1f784bd039603f40d6851b162204ec24241ad826a106202bc05711be0fbc25e88fc80f301e4198419b8fea146c09a84188233279c2d740ef814a02740ce40e58fd60a6c3b189890a6615cc0e288da81b70e0c1bd40d188be080c0ea845d0a3603441a6405791be144452083ef009612f4322805701b6039406d805711be29040b786450a22014c25e881d122616bc18680b501d60474483813b15c61cbc03d805f0e061fd41238a1681cb164c54186eb02a6133428d8aa5016a018c24440db82da05bc02b84d31876290453283ad0db60f745908b2d02ca2b545bc8b29168a1c941708a5512b62bdc24f8b611592260c00588730952237c39c8c510bbe31d465b80e514820f441e483d302da05bc02b84d3187629941d686db07ba2c84596816515aa2de45948b450e4a0b8452a895b15ee127c5b08ac91306002c43984a90096237c1f787870e72314428885df18ea32dc25e875f17fe33a405a8c0b112226e43fd8a691162316c3728c6d10ee0e1408c854b09d613a45418d1516e226dc06d80ef00be04ec075890902fa08c453a8811166a173c26640db87a20f2416e84611196036a08cc8df07de12f424440e597d61cf45f9889d144a1fec53488b1156e316c3728c4518da315c43b8c69070a1c5465d80e509d633a468a89b281cb237c1f784bd0911036e6638ac280af290453283ad0db60f745908b2d02ca2b545bc8b29168a1c941708a5512b62bdc24f8b611592260c00588730952012c46f83ef02de05b439c8c510c8a14442ef8c7500a632dc57385510a9633a454184190146015c06d805711be0fbc025851108322a0c0518a410c8a16bc0a9851b01ca02d432782e5099a0b8c50f40e58b5e054c28d80530b92236a06dcbeb0dd61cf4266832117e622740808aa1154a28943fd84030fd602d457a88b1198e193c39786e517fe08b413b833509da01a459a8d150afa30ec11c405791be0fbc025851108322a0c0518b6914820f241e988df07de012c2888ae708322a0c051854b0aa21e1c2ef881d0ebe205405a85fd0c4a066c1e988df07de144404981ad01ca024c05a83c907a6012c46f83ef02de191428884bd053a0a6c484805715c62a840a9817d047a0d344a288ef000623840cb81190ae5015e48487eb02a604ec550807b069a015c06d41ad931214cc46d81ad038a15642b9419b83361ddc581862096d31bac26683010fd62a82581c4570a352b9e46f83ef097a1222552c9fd048e28ca550c16d02de04ec03ccae3014201e2310c51107de072c3bb825102761fac149851b026a117c20d45df8aaa12f42ef85550c41275e05982530b92071413b80cb019e275c3734a4191be0fbc2fd8a4102e20662520c5fb11b6290446f83ef009612f42888b7b032a230450e864e9483155446f83ef097a1222519c053160603da50cc31113cf047418649d783fa07aa4e7c55b0fbe024c14d81cb0275272e14e830c930b281446d422d8dd608b431b873f026a2b9a489c16d00a612f438084cf0e5e0c3448380eb0141241e079830d00be03ac09d47cf81621f3a460c55d0dd60c8418d811a8f0723943c1878f038e18fa43dc5bb116110ce66384331991209618f86ea8a1b152c286447f91b6094c0e2847e8aaf236c0e28529104911fe18f8321063613342f485570a5214bc4e689af08fd209610f82108f5b21a431747a5876614fc599462187662934599422d86360c84116457d8a2a021c1dd84d306f515d65b08b790e7231442f7884b0ad6331c56488c717e6234455b86208ad72cdc46d8abb14d508ee2f4832b140906b646d8253038a014c25e88e10ad60a6414b814d0476278c09d85e9033a15f40d68575079228120cfc165033e06723d0c9d9066106563c3861e822f1c4c08b412391b6071404680710a5e14a447788fb047a048c087819504d508ce2928636845b08cc11647698a5e0f443bc467b892a2de22c8c2471431159e33986568acb226c2e2454d853a1da221cc62f0cb510363f2843888170a744e744098f6e1f621ffc53b154a0d621e2c9cd05f9012e15e804a849b239434f85668427277c5358aef159225cc10941a791ca1a7c0c7c89b16c5046e2f489cb0699039e45786c681a7070452040d1810202b2025c63d009501d60a4811a8097236c06888e50f16))) (q (q (ReplayFast.packedGroup 6 0x15c4728793105a204c46f86eb06420c6c38e803711b617a402883f10e9e1adc03d82fb0e7d0146022819517d62c8443884950db60f745968873009617ec02b88e50f2620b4409830715aa2de45948b450e4a223c46f873d0e72314463a8d1300a222bc6748cb716c22bbc2b58973159222745f98a250ff622c43728ab71532316c636887700b101460388057008a236c0ca8beb164221c424a86db07ba2cb4439804b0bf623943c9882d10260c1c56a8b7916522d14392888f11be1bac39e873918a231d468984bd06022ffc293889f19d22d845778b3712e629ac6058ac918422fcc3fd8ab711622a6462d8c6d10ee18640288cb700b101c602b80450096237c4708053032a1bac18d832111b617a42fd88e50f2620b4409871d006e12f403886eb06360c842f4872f11ea1bfc0e3824711821cfc531891f00f60a644824071861a0a7414c86b70c7e2aaa02cc385136632ec38a8c6918ae311461d862d0f7617bc3c7884119b615d2028c05719d2237c68988e11992162446388d106fa058c36b8ce119a232dc1c24045808a015c4728a13079a014c13b8051115e1e2c25e80b301ee041c46f804b018204d446d8091043601641fa83f10e9e1b1c3c781470172071c29281ec80b304d405980ef1506074424484590aa62afa028c8df016623841f3805911b501160cd805711ca237c02584bd01de01141fa83f107e624ac46d80510336015c47288af0231014654886eb07660144412831d06420c6c3a786b704020dbc03d878b115e1cfc3c7823d0cd214942ae834d133e023426f8071015a06bc3f483a9071a23ec2fa85ef0aa60f2c1c7821512220a740ba8a63012e120a08cc05711ca01141fa86c70d5e1ab4315404580ae236c1108b2110e22cdc4458b6103522fac251873d00962a4456a83df07ba2cb45a18b5915de25cc44e83b311be1bac18e838b097a20940288119198e034c0778d1318a219ec39c8a6b196e2b245f98a250ff622c402281c719d212242a981cb076614840438a4309be0dec1c38534839730ec0e58a6918b631b425388c711a20df40b186d719c233441c284c918d2315c55b8c44808b12f450e80450e35072e45b82eb047a26020d4c05703362394457805711ca06a435686af0c5506a602b804503362394363883d0f162d8c0d4862b11c906a649b85d70f6e174a08cc8db11be03bc02584bd04aa046402b819b11ca22bc02b88e503521abc356862a82330ecc0288a1d0dd60c74541844702da251408c8081021e071c35b896b0b4a18ec1cf8488835b157408d41a980ae23940cd86c7109620f4022878b16c617bc3db89370c55066e02b88e503361abc35681c711be03bc46d88e107ce09540258a83088a111c08c820b0c560ea20cdc0450e561c0208cc4450892112c4a28a0511f608f44c081a881df153c1228492808b015c47288df009612f405a819b07ea0fc41f388e111b617ec02983cd04a6280c07981470f1622bc048878f0e9e14940228119069a04d40778416835704dc514419b816a015c47284bd0bf6014c1e688db04a603cc04980590816201c2ac41998a4a157202cc3cd00a6094c50185c911be12f447080590532051c243405991c22c9418c80590d2505b622584cd14da1a4a073c8e50a8e039a072c6ad0a81015e46f83ef097a015c47e40c181ee046428d409f825e18da02dc81d0c4a13f202bc057038e237c1f7804b00b61bac04f84bd0a1a11fc37684db0911027e02d804b11be1bac0b6816f07de039402d804b11be1bac02b8645013e17ec0608a6711bd030638686ff0e621c8c3978b6507de12f43c3882d1026122440f871d0aa2152c02088db06360c840b281c707de144435985e90ae6194c32d89e30a6614a417888e1139a124411e81ab0182273a091c8db0aa214bc5a440e591b6094c029850d08fe007c03c83350fd50306060826a813f17ec375831b06420c7441281c707de1444286809f048e242c33486ff11b61cbc2f4855d099a048c3c3882d02760a6c07281f1012614cc2df409f8a22071c46088da80b7015c25e881d00b61e5c526819500a6027c34d869d11b61894129880f102a02d41e98906813f016c526816d02de065402984d3187631443cb8b6102ca015c46f83ef009612f4288809f02320c3407580a10276017c0cd409f95aa0f7c1ee819514ca0eb45bc8b2f16422ca45a28725001621cc57784a905c22ffc39c8c75103a071c1e984cf102a02d4674876b14aa1d7446d8b3712b6345412982210aba29ac40885cf159229d4194898317ea074c44f8c0b144a2a642dd88b318b631b443b8619136d016e40e805711be027c029805b0d361a7446d862504a61e1c0cc88df00ae016c34f81c707de155428884f68333203c40a80b5024e0f4c079800116fd016e46f8057013e014c40e81c707de012c25e85110f0e066402d83ef0a2220740e383d3099e02d446d8253162e157409d8b11035a039202dc1190b5e236c1298b170aba09dc09d851b011e00041a6875d0656016c197857309ee14bc29481fd0a9614d4477890b04d506b628d81a581261dda0ccc3cd0331027e04f8194833b1e1c54e419980a605b40b785551666275c46d409f8a22071c1f7855509ee1ab4357862a80af237c1f78057013e02d40b88198813f027c46f83ef097a23f204fc8df0a22069402b809f097a) (ReplayFast.packedGroup 6 0x1de1dd80370e3d01d646f8077005a2364140800109ae13b42a585510aaa064c03b802d11b2000426b84ed0a9615444ab85ff016a17f4093858512221c0c123870d010e07ac4fb80010b0a0a040f188db11c20864210849900e9064e16187010d3e1abc072891111b61bfc123808703d608bc3754077805a23641408017000200543cf84eb09ba13b42aa89570eca268c14d807711c2237c09a81930bfe17f409386f703c5064e46d872d0c7a04fc39781d3104e064c35786f101ca1c4426686ea832722543b388970f7218bc3ec82ed0d961fca03bc017002a1d944d1887c80eb01dc06b402d80ea237c26b84ed035601d430e8957152a05240f684d709da2dc4040834d00f624540f6801900ce094446f82d1006604dc1208193005a1f3a128c07b066108be10d821d045e0cdc19d834c846327fc0c6c34d099a0a5c484418b81161a1a05fc325140902a6041890281371e7c5054077876e251203ac9570aaa08c405f81ed09d6135c26e84ed0a96154404d88e1096a062c03a8555031613b426e81ed0462255c05f809b11c212d414884eb015202d444d879f00ee236c0a289e9011201f43e082bd031902a648a88fc80eb01d421f80b50f3e12d412880770026226c01f80a911be0ba41488693051e0c2c16440a9807e01dc46f86310d2629cc223851b099a01241dc80a90f4d094648a88c4831b1334474418b8aaa13b426e81ed0462255c05f809b11c212d434f84eb0ece286c15e824703160af405f809b11c212d422d8b6b11be238425a8a2b122a02bc03b88db14a21a641a6418b807e1b5437d872f11b6062c057807713d214e404881450eee032c102418b91b607b426e84ed122a08e4212806700e6023c106409b8f3e22bc21a88df107a20ec09382910d3e00fc147828b0316245448e80af0e5e236c0488777041a084404d851a83171a7c3b382471436226c0c5818d0142146c21d84770c2502fe34f85fb105a28bc34385cd101a0b4c36a84b511c222bc05f843484731d943d04233897a0af44e0408b8c96121203bc08b00ed08c64ab8a94825b237c0968268845312f44ca4225867a089411488ee845b116c186421592321a1a109c0390e3d07b60f6828311bd082e1dc868f095e26120f8c7210e5a12420c6c69f0ece286c123818c839312f40e441ed92ae2a520f1c62912bd07866638cbd199a215467185ac8097012c47241d390261ecc3ef41d1848e1c342fb88d88397091c0e386fc839301144ca88d8836b0a3c1bd41618d260d342f48160835f125436d8af115da29820d4cce1033f1b5c4d6419b91b218f41f04175875e2cca0b8cb3711d505b649e8cd8829b01ec0d5414794ca0b844fa414391be0f9c3498970828331a457f413b861e251c18a411991b2162c31e81190c5e196208cc8d90c7a162c21c40f7836a1d5446c40f38126180c07940d391ca22bc51040c1934a236205ccb2111b62cdc1108830815b021c12085f6812f295453282e113f5023659088db166e0884569407199920b3c4704059838a236a02bc4950db62bc457687190c1a2bdc59086ab092e2a3c40c402f91c212d43528441062e0c3401781530235011615e804480a30af4022404b8a6215ca022c05711ca011402583f50f1623b2025c05711ca0114025878b034d012e02b88e5008a1a7c25e804b02e223f2026c693052e1102025c0b511c2011402b88e511be12f446d814d0f1623fc4b48527028610dc14c85fb00a6146c2ec809102761212022c05711be012c25e804500a2014c02c8a13009a0fd41f883e707e6238446d88e50f26028403885cf115e1bac26686c70f1e04d410d81c70465013625e8057008a014402980591426013446d80710096237c375832106362a0c5f58cb70e723144590887114ca0eb436d83dd165a21cc63a8d13011a2ffc46f84bd00ae0114028805300b2284c02688db00e21cf45f58cb70e7231441708221164221c453283ad0db60f74596887318ea344c02584cf060e29546748ad512b62d845bc8af709462ca4564889f168a1c945f98aef156e25cc51287fb153222c462d86e518da21dc1c289b319761c546348c57188e2ad453a8b1c811b0c3413b83350856023c09a8141198e067c45b859515aa2cdc61d8b6116f233a4251821280e323944578793138e207422d8453061a09dc5b180e7053a024c204877c809b238446f88db01a601445098053009612f402688db11c2015c472805100b2284c0298045097a0cb422d830d04ee0a64048813b0c6901365f5804d0dd62cdc03888db06360c8446f873918a22384069805900a229941d68057008a31d4689804b097a0c04592844b0d26072437480a116c216941a88c3b196e14aa038c30d04ee0a6458c405980a2015c472879311be012c05a85fd0bfe01641fa83e711c2236c12985cf01ce22bc0e385850f1e1d6429280e10aba255202cc5ff0bfa02d4028805711ca1e4c46f804b11b6094c2e780590bfe17f44728071016a094c2e7805311ca1e4c25e88e115061124225816d0a36030450383910bb20a645bf863480b31bac190831b099a17a409a89d30f06151c02c88e080e3151c07385850eb2038202cc6931505014602285fb00ae23943c988df009612f4406882d10261c7401b80510c86190450e83f507ce1d3c470836f115e1e3c3d882b280a301140ca804b0bf6)) (q (ReplayFast.packedGroup 6 0x135c26e803305f601ac03b801b0642090c06d8821099d00ce5b0802f166e1a7c01688d900a21d5456a83df15d22bc457688db14d62b245ff83dd165e277c5778983181626e444381d3187629a40058873095222443fd8beb17e62adc6228c5d117213b42758b170eca220c31e879f09ba155463a8a65075a1c64306808d156a20e463789bd10ee1c5430c85b90066091c38886ff0e5e314439c8837098e32f466988cf0172040c528832107a60c4c07e40b9846233a40f04033805e13b434f84eb11b62c5c3b2879f09ae13742aa89570172236c01b803300ee006400d8a51040a0f4c25b40b9866201a403b8a5107a602e440941518132150406f40ab81562084151411d88d2295c3e040f5958a267407040df8eca00ca05cc821048501de46d8099003e046a019cb6b06361baa017c02d11b218f427584d709ba13b44ab8077005e0dbc2fe8a1b0066019c3b280b9009200b446c863d0206006c03b802f06de13b426e84d70bfa286c12d825d0aee00cc033876511b61cbc32787670d0e1e7c2a5855112ae133401d87a701be028408e80490206236c04480c50efa024c10880f50aae086422d89d0823b07ac50a83b904162814055817f1505037e1f181510eed02e604c802301720cc402780df08f200c206fcb6b01be008c22d822d023a036a06fc4cd0dd502e6588827f11bd01de01688d90c7a15543cf84eb09ae137427683670bfe055c32788db00662c5c03383310eca271c46f8283118101a613d8b10805f00b446c863d09ae1374276802f006616a403b402f8f3e00bc2a381b703a631445b0802d15aa014457488d90eaa18f42aa8a550d0e2994170895b041a2ffc1ef83dd15e22bb45978b2b168a1c945778983181626e40058873095222443fd84dd09da31d461d8739113629a445988df196e025c62d86e5136a31b4622887718ae0e1463487151976334c4cc88cf00d21ce46288ae90eaa0b844ad820d136a311462b8c690e2a2ffc2c488b701be33a40f084c7106e20d405c406980d2331c67486d70a260df456d86d319ba21bc263883713fe0b8452a8bff065220d405c4069999a3374370851306fa2b6c67486d2805f00bc46d40338042007c00c88db0dd2046c500805a805f237c01688d900a218f42aa88e1096a314456a8ae90d0e299426e89570d32013413b895709ba238425a8699009a012401688d90c7a040c00e806709da13ac58b87650d0e1e7c26b854b0aa20954043893b032602841988069069600cc1e983c9005e2324123823d0e062514397844117020a7444080fc84ab13744ab88e10b1233246288b61005a2b540288ae911b21d5431e855514aa1a1c53282e112b608345ff83df07ba2bc45768b2f16562d143928aef1306302c4dc800b10e612a444887fb0f3e31d461d873914d222cc62d8c6d10ee186446382550e1a025c4da8c4518ae31a438a85b919a233a4470858919c21b5c289837d15b61b4c35084f084ab332447085890e722d8456a88d90eaa18f452a868714ca256c1068bff07be0f745788aed165e2cac5a2872515de260c60589b9187629a462d8c6d001621cc25488910ff622cc63a88770c32231c34c8329166e0fb44da8c4519d2315c63487150b72334442884c7106e20d405c83e104a909de00e88e10b1233245b0875514aa0b844ad820d17fe0f7c1ee8af115da2cbc5958b450e4a2bbc4c18c0b1372002c43984a911221fec63a8beb14e62fcc1dd8ab718762a6439c8c4518b622cc6368c5710ee31a430c871519d22cdc46385b907da334455a8b4e809b01344704255913620740db85c511c21a6400184b5009b01341a6409991b617a41a686370132243a129c6ad09a1094646f834d051615c2125c69f11ad090e01d810301a908360d78ac880a300b446c805083db2b6c0f0886f05ae1b4a0edc8df050609a2017c2a9054e00ba07ec24b01f9074e01784d7027229da0c9c01d00ce1e7c000876b01420cc4034803307220b22017c02f09ae29da06dc90906220124027834d05260cc2041c3010f4d01de121869f11ae1cbc108407591be0a3c2c940698a36019c1a683310086172446d40618aaa1e7c30f405b803201a42df402f80ea0184041869f010e096446d86ad0d5e1e7c27584d709ba13b42aa895700e6003c05882d1009e01dc02d8ac50e9603842e4829d139600bc23c80cd0f9d01de0588087077601dc01b886d03b6040448780990409020e03a80610b0a0d9c039c8db09d613742768b170662019c039821d121d018603a8083005a236427584d709ba13b42a585510c7a064c123870d010e27dc030824709da00b446c870d09ae021c4ab825904ba097c3cf84eb09ba2b143a580e1053a237c097802f11b5018606d80a115ea019c039872f00c2083206dc2bd077627f41f186a3020a0a2406d83c4832700b446c89570c7a1a1c12c825d04be1e7c26e8703117e1cbc46d85cf03262b143a580e114a20a7404d88e10d4a12d41a68a37141d064e4ab802d11b218f434388bf0e061cbc46d85cf09ae0eec15e8a428107064c3b3824709d6020c0e9807d13d2236a0e9c0750662021c03b402f93d21d9404d802e810700b446c819309da019c041863d0dfa1c344bd88de832700b446c85fd024e2444308814f06e201d427584dd09da064c58b88da83270cc40c9824703b625243814193810e) (ReplayFast.packedGroup 6 0x11a1c6c8391379052e48a814b0719175e48a838c85bb0b742e9c1490831010e1a6851b008617222e0c02d034d16fe38b80068b6f1e242f842a984be160c15445ad905a2052241c041007e194a13cc27911c90fa632284828097239428883e9038a012a280c515054600b41fd850080b7236c25586e900b6091c397863d0e0516a654d8bff105d157e1d98b3287830f04124855e8573000415c45598b8215622d3c8df002a0a0c4a54437886e195a098c241026116963a786328b4323941268993151915fe2a388e48ae3237c14783e703aa15c42668a7a8afb02d437d427184e209bc28f457591ca1e2c47f42d791c6239446f83ef05ad15ce47182bd0f8509e61fd82788ad72ffc39e889e83530e140d445598ab22d4207fc103009203fa193c327017d156614887c08a731b243e28291151514de01f83b3058a1cca10ac585042914ce574875509ed13ee4ef8aee8967155440942a389f6255c2b9423391c60a8c4ab8232895b12b425988ee8a570fbc192403380662042293c055062112963ac85a68893299417084a4852f238414b844901c9148e28883e90e75142e4488bff1815142624a871889fb258456444f795e22bb2247c2c30fd50b1e290855c83770b1c2c040d581aa1ccc0dd41878272061c24744f5915e1e2c44a44f38c9628aa278c169145513b61d885e889bb1e1c3e444d796862d62268cafb15fa19fc34288f089832c8411086f2897b20843c988128547238c25e82bd05450cee19d88e489272ffc4c18c0b112226e42dd8a6918b622e437288c718da21dc1c28cd119c21b5c289849b15b61b4c66e8ccd19761c54634849318ad09e6472853104f109f613e8b10896f12ec29787788933239435680d289272fcc24944978c16088440c4493956e311223fc5250a2203f223bc3bb007e23ca238c27f162111862b18688825304a45494455897e1222228c2bd122d1106628873918ae31b463488770e2a01c630c8070887b12642288455135d08ae57e8afb16962d3411586ef0bb910ee0a2843e8873034c47041a999a2232c0d4443792ee1942215c8e5087e0c3c4f744258042008c15e84cd052e12d4484440d91c62d9a205c5250a221e4c07e4409842e189419a44038b4219cc28f43e190c6188a1e5c1c50c6d0f1604487990ef906ee0dd874305ed0efe58d89ae82bb05f40ae416591b2059457c43b78a8e034a1cfc30f0a450e3e203853e871b0cc43a78a968713238c16687c28707239428783e900950dee470853107d21a6219fc0b313850cee457820b12fe1e4219bc555059a0c6219ac64312190cb648888d886570c3c2f688da864b0a4454a4319867e05d2054c51b01520d320e7c1cd039e1d92019c495006502162908084862f256c3ee88d886272c54472430f8a6e22ec470430b8442236a180c51107122392178c34b0b46249a176c47115f60f741ef8ad715aa24b457e4109821218220dec8d90cee06f2172c2bd07890b8e20688d885bb19045c042d7968223920f1c23503c50b4615d87a4859f0c1419a41af93e206ba106c9f1041907260e488e285932c2c47242b990ba238a154c25d16e5016e010805a845308a447142a7857a2092151cb7511c50a6e1df850a851321ac3ca427b8f122aca13cc8e50b6e13d213bc89311c901ae1a2806a80cf0ae403342538c8e094a119c23311c503ce39780f2822f219c08b425583862c5a118c2d113b1038612c80e0845b2de40d1420b924223920f5c25904be2394457860e83d3007400c80f68323008c00f80f6808f107c023819083c30dd4099863106b2149415241d3899231a439c41938dc6147a0a8c2911391047616d8358822b26f42644033954600ca087c28b0d5103f65b188e481eb22bc3ef40e591c21104492843c81bf059446c4047808e268205cc68b022a043c34940ab91be0f9c4a2857e811b04044514085810a07a203ec51b044e26ba03bc6ff12fa1bea039c92b13aa0cc2036c889066101ae03e89e880d3344c2dc86a11365019e14c827880c32bb43aa81a280672ba446c8ad50eaa2b92017c4ad096626ba016c4d709da00bc34f88db005a003c00b806700e60142016c02f0d5e155401980b501ca13b426e84d7005e1a7c01688d90c7a236c01980b500da255c27580a1162e1d94034809900920c8401d86eb01560bda028c6bd0dd100ce276802f0d3e13ac46d8b170eca00b446c863d09ae13744ab803308f2014423c84ed005e13ac46d8b170d5a049c0008031066101460368051005e1e7c2aa845310390146018833100d20264024832100761bac05582f6806713b4017869f09d6236c58b876505c22d8459b802d11b201443aa8ad507be2ba45788aed14d62b245ff83dd165e277c5778983181626e40058873095222443fd822116421ab43578883110e21fc3cf84dd0aaa31d401985ff0bf6049c52a8a65012e000455c89b50662311c54c804f18ba22e403080010662013c3b280f501bd0186030802f0d5a1abc443879f01e901865f5873d03a600dc2608c3b18de26f45568ce910ee1c5465e86190b72334c46781e113fe214428d8cc90b92270c3ac83d310420e444b387d5055e0472019c4ed005e1a7c27588db162e1ab4357802d11b218f426b84dd0aaa01b40a888db009200cc22d806114a100ce27584ed005e1a7c46d8b1701be1d9401688d90c7a))))) (q (q (q (ReplayFast.packedGroup 6 0x20d223ec9830a1511be4c18c0c88db25cc285446992e63032224cb57093d10de5ab8ac885db0bb4596443585da2cba005c2ed00150f761ee8b2c88130f7459743f987ba002a18bc31710090fae18b8b2a87c3125439443d5892a1b6a1d6c3ad0e510f1615e8570877b085c1e243b78b4a238a1b8c3b711c90bc62f982f0835f06bc59e41e384be078a1a0c63d0e421c2c383430d8576157a184cb5311c50b7627888e28553148c47242a3876612f214ac3e111c108d611a840881771e342de407f817601fa12cc25905510a3615188e484ef00442d342338f021dfc329422d892a1b6c1ee8b61045a0a540d1823311c908b656a822d051901865b084950db60f7413b806105190a5624a86db07ba2ba4578806116c20a3614683088347068c31e84950db60f745b08a5516ca09dc14a80610611068e16e849503450b7656b83df07ba2d8414683bd15de0b72173c87305cd0c261de82dd15dd0bd657783bc85cf13ec1de42dd965e277a16dc8db166e088444542b9875a1b6a159cb6109460a541ee84950db50abe46d8b370442135a156c28b0dd50a5659b88db00160884445428d80162cbc439427794ca0b840b540dd8a360372101c43711b106de47083e7052d04fe292851104ed043e55883fe81bf011406f40fb8c8e1c6a03fc34100fd03d633888d880b7237c2fd805a81c3192c319405b915e238c070805b055e03d405a88db0bfa17fc2a3837307de10d428881c50aba043c0db8203115e016c47180e1055e236c07a85fd0bfe151c21a851107de0dcc0e2855d021e06dc52d88d90fce00b43cf813f051a03ec401896705661d6435681e30c5204e416e4203810e146c511834c81f7151c1f78a3d102a0d2c2c283d306e2078c31481390836118c08f89eb01f5043e410881d14e6043a0dbc0b5115e016c47180e1055e236c07a85fd0bfe151c21a8511038a15743f383ef0f3e0dcc15287c710fe022414a87db03561f641e988d90eb229441a5834d03c618a409c82dc827f201c40083190fce1f6c3e340f591c600b44698cc714ca0eb436d83dd05c229540b58061165e277c0058873166e0b6c56a83171046127c25488d90c7a1d542ff85fd0a8e1e7c46d80e111c60fbc016805b18a222bc184830d04be00043ac8a3d01360ae409f880b10061ffc2fa8ae919d20ab463a80f50faa0b9c24b8469000619cc2f083d5036e1a7c37a887f08ce1f044fc839b07ad06de5f58547036e080c65b82f5012a0cc404c8c3b0e721fa424986e9116d0c362a383ef005a0d2c2c281e30c5215b410181390796107c10e847d13d61222184c8e307de00b431942f59136107c1e5821d08f90b6e2ff85fd0f3e236c47183ef005a016c457845505b60bd448a863285eb151c1f78001069616140f18629036e080c09c87ef0d2a107c13f847d113600642f483ca85b700b43e142b98bfe049c25282d30572049a157c5ff05a61d941548ac083bf07142ae40fb861a013c1f540e181f617f42ff854703be1d6407041df91c617f42ff85470522049c2c2820304d204e412940fb8bfa17fc2a3879f0522238c1f7802d00b622bc05a82bd0dd60c8418d81df07a6112410183f904d2164c09c851b055e00043ac87d9012603ec02783090662025424542af84a6049a0efc1df0522238c15e879f00b620843fe82f5006e1ebc07a829d0eb2049c1b883ea83bf0a4447182bd0dd60c6c19083ef005a1e7c2ff85fd016a0b6c1fc81c70d3e161446d82af0a2217a40d6855d102a0f2c0ef85490abe0ecc09784e110da1b9a16dc8af0f3e0b6c2fe85ff0a8e0a441f780f50ab61d642c2820308da164c3a8834d08de0dcc2344449838e1a7c2c288db000214442f481ad0aba0f2c2a4812f13ba17221fcc1b70f690fae19880ed00d9083e1fc88c28407149427a4099851e160202dc8df0bf61e2c457836f0bfe151c50688db002a0034571807b0bce13642ee88d9013213bc05a805b07a62944107836f0a8e238c5288015001a2b8c03d85e709b215742778091055209ec14883eb0a1a0af4153842107721bac068831b0a6a095c10143eb94a2238c28682bd08421aa437580d11266042c12b89cc841f1614093862904a604e419985e905b9016e00a800d0f1622bc1b785ff0a8e2834571807b11b6179c26c85dd11b2157404c834909c213bc40a8821103a083c2ff85470d5a016c471862904a629cc09c82dc841f049c3ac82a90f5e03d204cc8df0bbe1ce46288c3b092a1b6c1ee85fb05c2299452a816b00c22cbc3c588af06de17fc2a38a0d1642277c005887311b62cdc535849f095208842ec85f10892204440c89830a1616ec4588ae9002a0034571807b0bce0d2463a84d909c2024459485dd0aba236456a875509822fd45128a6918b631b443b861901322cdc110814f0c52083c312821d17d633a44698b6106522ffc4ac4099915e17642ef85ff11b6200c3ff85f706de151c04c8015001a1e2c1b78ae300f6179c26c84ef0fce1f6c15986c904a60a4409c841881330054006878b141a2b8c03d85e709b2177446c84e109de1ab41f58253133604e41998003043a026416e45f791a617d6169812711ce12fc20645f1802a0034571807b0bce13bc16981c88bbf01ac46d45dd802a0034571814c8bb300b447140a7814e18da0f6c8df196e32ec4cc86d70a2607b41be40478ba6) (q (ReplayFast.packedGroup 6 0x2b545f589f908da30ec2dd88df13f230ec5f5850916c22ffc2f8873d14be2c7c220898d0332236c311837b14ca067a0dbc8df11a623820d4cc5b116631b437288770351067e089820c83332c842c04161871a1c520a0c7870b89026e30f88da801f003400788de80d3270c2c3851a801f00b446988e0801b05a456a83df11b205bc29984090eaa2d845748029004e00ac008800f06ce003432588e500d215e453288db13be0bd4577809b0e061bf452a861f0e5e0b84106847d17ea11bc2f98bff136a173c60384930c5e1e7c47084b50282201c1e6851709e203cc50c834d053a1f5418788df08721a620a0cc5118ea238462d88b91992344c46f8cb70b121b9446388e10b1231d4664873918da21dc1c28cd119c233a40cf409b96c205a446c816f15aa0f7c299840911ca01a44ef8aef05ea1a7c574864b0af22994591875515be2c842c0847d11b6088459b8add14ea2fd423785f306ce00a40138025005605045f586df0b52124c47288db0d3e08845b08b370af229943aa8b2117d632dc46f8d130e7a026c1e68c5118ea1ce462d88b10dca295417089f9091630ec6238ce908f1026e46f85f111ca161446d869f16c22cdc2bc8755196e1ab40e38d130136239446d85790b92237c41d851b0aba14942b6409b98a21ce462d88b111c21624664873d17d61a7c1108b2114ca295417089f9091630ec6238ce9013505060b488e500d2192c2bc88db06ce16143d58029004e00943b588bd020604040a0816110761dac13d416191be1a7c1b385850f561ab435781c711b2238403884b5008606641ba8135058e21e4158816111ba1db407a87e708d6119c2e5861a82831dac3d583d3079a205440e409b90720e3463784c9094e06a2038c8e1096a06da034c16915aa23640b78b61005200941b3870d0282198461d83df0a66102459089df15de0b9c594875515d214242c0847d11ca236c1108b3715ba29d45fa846f0be6161435686af0e7232dc46f82211642142456e8a7517ea2ffc4da8643180e31142498c5d116631b40348739044229544728d130c561d2c04d8a6505c22ae46288839106e33a40384069956a0e342648ce900d21314628883682830094014816911b219840a0407198de31a426284c900e111e665b88df071a20e438a8c6f19761b020a0c47900560504244843911bd05065b0816911b21c34590816f15aa0f7c2998b290eaa2ba452a85090b02192c343809717ea2ffc603840913be2bbc23789b5092630ec6228c5d05ce11f42f98cb70c86237c23c8d130052009c015847b19d205046898687187632dc32186410c6a0404472879311be11fc5fa8bff180e26d42498c3b196e190c3438d13143218d428d8103132222dc66388c7033e3384668863f070905064708cc90b12231c628819f0e72315c6708c6d0281190661d83990c8110e61fa83e7087111e65b0816915aa0f7c46c816f0a6610243868b2113be2bbc1738b290eaa2ba4284858108fa192c343809717ea11bc2f98029004e009423c8ce90cc230ec65b864316c21c3459083df0a662ca43aa8ae90a12160420489df15de1a1c04b8bf508de344c32284b5198e32dc46f8b6107be14cc204870d1642277c5778b290eaa2ba452a85090b021a1c04b8bf508de344c0818101116e20cc1c2873d163e18fa322c635079a1902321cbf517fe26d46038c450926317445c84a70e7231b2320cc5118ea1ce44db463f8d0e0b845328b6117fe26d46228c5d0e72236c636822109922cdc55c838c8c6b172446d46319322292a317c3710bfa1bf2316c40307fd188e2fd8aba876f238c009800f02ce0eda108c72f0421164638685908bcf148404382c7026a086c2f346218042007c00c82470e1a046a234cbf308d1014e02a80528c3f0b8452a8a6516c223643aa8ad507da2cda1acc8d90dc60d642ce820283372364386819a8c272fd436f43e984c21f6c29e40cf91c628744ab83e8819b033c06682fe8be717cc2464611848e2a02307c34d099a160a306c3e10a662b5a2c1c3b30b0518263aa8b2315b9180e10d8a4e8753095c1d445f7827e053224fcae9093d17d624a85f397fe301a28bc3cd14a10ab618d82ac844f089c22f85168be30c6c14582f88bd71cac31e8aa88bcf072c0f245e185222592215cadf13520faa0ccc8e107ce06dc349834d028a0dec34c842b153e071c34f8198845f08bc51c44ed843a1a4c27645df8e5e1bfa2ecc8df07ce2a0a20bc8df026e2a0c20b83f507ce149410588e08b7b071c39786fa87c30f845768935125e1422220cc3b188a317445c84408b4f18c412845a580b629222c9c5290a5e27320b0c67702c1160e01d82f68b032c2452384370ae3088426b456d8b06082a2afcaed13620eb22a4c81b102d148e29089ec87fb0ff414c89a681cb238425a80e480a7014c332450b8fca19e4340450191ca073c1c1432f8c922c1211dc52509b902fe05f832f0bd102fe05f823a89f714ec3eb44f58812277a278c7650d720cc2277c531038a140226bcb3515b913064718b3a897b23bc50285ea894b29c40ea89aa89472d8446c8ad50eaa0f7c27b82f4875b0eb45768935125e2c8a24fc2b915e224d42998ad71645125e1f58adf0eaa2b5a173c87105cd0bd61fc840910e6277c17a416b857205aa24acc2314d1124e6118a98891b308c3fd448b891a) (ReplayFast.packedGroup 6 0x180646f8419083e052422c834c81cf1614073426791be1a4c1a6826708410c5e5908ad5062e291c185402b89be00aa289c8e5196e238c67485550a2631d452245f58f16082a2f9c5f311c50bf615e828b06360bf2155c055055517ce25a8a2a8b172ffc36e434b8b160d2c47845ab912e229a2b8c5ab11c910c61748418885b10b4218841e88932d542b8844886cb0d944a84085843a02121dec8db0be60ef44d483168be7066446d45f187aa18322e5c03f0f9916e621a89de8b5b0c8453d45878f0e0ce21f0c58707c116a643b819f12b9163641b84c4813b238c15e858d11be238c02288d9057a02722c6c24d07ea0722289ccb70a26237a171c8d905c62194248457591ca22a42ba455f8a1e06d228bc0b30a2d144e2af89990dae131c289837c8b0f26c427b43ad898e0df20b5c3ad136205aa230c72f0e050b8e46c82e30c2e118407a45138a26160646683850b12331a2b6ccbb0abd131663484c48acb16e44654385870a232a2afc38519a5152662e8c6e8a17316c45a43f987f2222a005c00b10e513b668988d082c7344c0b144cb9a2a2342264cd1510ad131e68a8162892b0f4c3978606887302243be43e989da237a132c26507d1105e30e8416864f1f84285425b87de10e205fc327017d078e12d81e28537152c14d420f841e237a1fec3fd11c10c5e1f58316846b17fc11a43eb87c20faa0f6ca6515aa0eb452a81ec8927090409b8479810211e2245c6770ca911e60e28511158d05ae0b58aec88ef209c2a4446b8b7622ca065c0cb01f1119e2fd80b50b9d0ffe40e83fe83770a3c0dd42db80160b6a15bc2b709990b061608466887f237c288843f04a1119e01f8283155d10fe46f851113210ca60118021065110ae187843e8837288c61d42f3807e0eec147847712860bca204c81d09b90ffe3c385ac877b2c240cc43678b5231121aecaf10abd0d2e432865485771a7c472416f966e05bc46d425385760c842c1422995d6124a10fc78b0ac9085605a86fc83db06641f58b3e833f2cc4220415397e6054a0b7cadf033d05a656f8b0882a711bc2fa40d991ca1e640d340d591c60fbc240409d91c60fbc114406995b633a4369404391b60064452402b8a4206d2014c8df0d261762013cae9093e27d4215400f81b200340148025001e236c0e288df0a220fbc03489c30a1a086c09a841f08b20efc04e852f121d003e0b488d902de2b541ef85330812277c574800b10e62d8457784a901b22fac236800f0e56299459181a917e611bc2f988df196e00940158ce9013627e41d986df187631d424a8ab7188a317445c86e518ea32dc628873918ae31b463488770e2a0e1465d8cd3119e07b42638ab5106d003e00688df11b6071428880d902d2236401480250056192c021800d11be236c0b488d902de2b541ef85330812277c574800b10e62d8457784a901b22fac236800f196e00a40138025005617ec02d8b5d013634544fc81a917ea1b7c61d846f0be6125455b8c4518ba22e467480d50aaa31d43728ab508f103561ef853316ba06a45b0840913be2bbc5fa846f11be0fbc65b8c510e7231b4253846a80871e1c46d88df00ee1bfc2ae82470c42035441083b310260f4c2f8882d0085048646d8b3704421b4206cc8db001a048401480250056021c0a986e902020d7406c415391be0eec14784668243236c65b873918a230ec5b0816911b205bc56a83df0a6610244ef8aef15d2002c43984a9001a15ac2dd88b117fe14240d48b310882316c63684a707fe05a446c864b06ce003446f800f07de00a4013802b00b622bc50d8511038a157426482470c42122c2c2870102421a1c12d845b0c6a03cc02183bd14321cfc25784bb043e14344d7412186ce151c10a834b04a618a422d81390c02010c0a9812087ff34541ff855518ea0654674809b136d0ffe0b783ff0e5632dc39c8c5118762d840b488d915aa0f7c299840913be2bbc574800b10e612a400688df0ad616ec4588bff0a1206a4598844118b631b425383ef0052009c04d8ce908d50486090841a89171dac24544c98dfa189c2c286af0c4a122e3a5825887ff192c0b4816f001a237c0078787187632dc014802509162ac467483fe891705a446c8cb70e72314461d8b6102de2b541ef85330812277c5778ae9001621cc254800d11be15ac2dd88b117fe14240d48b310882316c63684a707de00a4013809b19d211aa23dc511035911ae65b844118b631b44da8c4518ae31a426483851a2a237c4db8c75079a145c2e48101116e20cc2c68cc687ff1ce45b088d915aa0f7c299840913be2bbc574800b10e612a42b585bb18a222c41f7857b061e163429782210a2213fc3c38bff1a2a1d5428481a91662110462d8c6d094e11ac6348c57188a26d404d8a7508060ffc0cd8b2115ba2cda235ccc709920e1426588330e2a3364366892318ea02040778393077e0362233c8df0a1e0fbc03a874088831cf458f438d8442198a0d4c75515be06a20dbc8690cd506a65b088db166e067e59f81998442291a007c16915aa0f7c46c816f0a6610243aa8ae914aa142456f8a87001621cc5b08aef0952003c68a88df11c21624664800d196e0094015864b036e155463a8ce903320654532809b05c2083423e8bf508de17cc5fa8bff136a301c62884930e7206a20ccc55518ea295446f88d90eaa))) (q (q (ReplayFast.packedGroup 6 0x1cf4469839f081a23840dd8c3b0e72063c0a9887b12ba129c15388d90e1a237c46988e100ce238c1f7824b057a0e7c0dd818f0e7230ec663840d196e1cf45f585170556019c1cb83a3013a2364386818f097e32dc46f863d0e7a2fac13082271246231c265837d098e190c53e836b159e2ffc4c542ab8bb6231c265837d098e190c53e836b159e2ffc4c542a798ea21dc140872718ae0744567426392ba315c1b58512844f098c13081010b9e172439782aa83770f5c04a84d2827b236c15e835306ae0d6c1a881bb14de0a9c269831d044a18bc09e8227056e243a1b6c87705e502662c0809885e72384664858905e50dae59c8c5118ad0d9e397804285ef257417b42e5918e2ce4172436191c6101c353406780ce236a186c8770e4e15b42b2809885ef1b9443b82f3918e0b9653e809989960262034cb0100d10a6e276829a80d3190c4c3864119ba01a41be429b8cc20df2033c06711c5092e00780308133190c263837c80cf019c3c381a711be0264125829a813318f438680990e5617ec37f409998a20274033870d031e23940c58c75013230ec5f5822d16c22ba4532835d093e277c577846d0e721cf417082e5040e11ac65b86e512ba21dc2898c57159e2ffc4c581a914aa27d2172c0670e1a063c47288df07de144427f429b91b218f4311809d00ce2364386818f11ca062c63a8beb045a2d845748ad507be1d5427b843513be2bbc23687390e7a026461d8a650332054c235829b03a22b3c58388770c32144c6288c568537237c47283ef0a2213fa0e8ca6516c206640e842818ada1604265849b098e190c3228cd9084e261a125c03f07de090454a82551235019e03388e2842b027457482e114ca2d8410681e9092603da033c8e100ce012c46f420796c20d744ef8aef163e2ffc52f41d197fe262a0c5c5550619019e39c88e1096a0af4664809918761a7c44d89531202062c46f807100ce1a6446988fd18a200b40e88255122907465f5822d16c202742f88ae90b722bbc236887b0a36299446c8199013607440a9861306ce023c4ae8c570c1e2ce463a866283171a7c0c541d18d3e18f43868b6504960854579412380aa081a04cc8e3057a026401f81b9063e0c74513836d06c20dac14082f3077608c40e8818f11ca01ac14d88f911aa14142a885cb135e0894127823f0a51026617988d90e1a063c472806b057a0eec04c8957080a101c34880a1006e0e2c17b409985e62364386818f11ca01ac31e82bd0b86071c091807705ca237c04c89f90a1e0dcc53883d7051a0e6c187865f0cba1d5c37142e591b20bcc386818f09de2392091c2f311b21c340c785c3038e1414472812300d60af41dd88df01320a3c2d984670a96093c17245c391b20bcc386818f11ca01ac15e88d70ece1cbc233809987760262179c2f311ca13bc47042f38b860bcc46f45c3860623622d2c0b51205063e34f85a5031d163e62b85128a53081415b81b087170c7c47283bb0b1e1434043852f0a52164c4d785c286071a7c470879f120212d415e83bb0c7a1c3412580f1117e1cbc2e788df078a0a3c1c583028d0b238446988de8d032b64334c73d159d032e4f48091019510ee470844b087512e646c8673097118b647182c50901043e39584030822043a305c63d0e5618b2282c50511c90e7e33488e282eb137c0ba4303873e0132076c2bd050603b418186ea81db03b4141848e8c13236456a860887230e4412143f78f0e2ac204cc8df0a1e290c04c83f683332cdc46d867f033114ae081803b06422c3219ccae90c1625d429583388b8b25d426888a10b89159e46c859d0ce6253c2b3404791be04dc0238970809b1a6402645678ace2362313ca65093e2ba40a3862713521f422b3c59d0acd050640e814081ff07f407f467f893e2ba446c8ad50eaa2c8c3e846798e722c1a0c7c8e50f26063a300c601077d19c614c82388cd30fbc24041298e9e245409445a989fa16a2331c7270c32196658088cd09da19641be46618c86058a004c8ab001119660b185498c8a32dc4c343ad98ae152443b86190e4e159458083ac8caf15b4321465594fa190a005c2ed0015135e21a800a87c30f8421a435d86ba10d221bc1690332135c21b43f992ba1ce2144c82b051103ce59b88db04420fe205ec3cd017a03ca08ec96702390afe1fb82bf09a6216a329c61306cd19465ff8ad8891b1ce42464295852a107a327c589198e261a208c6cf12c610421d6c64309920eb2324c9870c8911260b4844887b3190c26342fd96420bf20b8c1af02e22fd41ec43e187aa0f842f8435d893e0ae41ae464599c62dda264cce10991190e6708b7688df2fd423744cb99d2132a276cce909d9190667488528a172d6c28545bb8b76142a31fcb5b1161123624688b287d70fac543463595d6311a24bc3f509010ef612386fc81b3192406c434b8696236217ec4970779039e07388e484030bf4100462f85fa29ca30fc62f11c5181e30388e48beb17d4472432b915e0caa2d5c5ab11c9125e0b5849689e724542424027804e187a0b5c16b0be103ce02780f281b3191c27980d911c113ce25a84f28c5f12d41f384888c4f0fac59f422b94ea08ac1f640f98e5e03e21c4c5550711187e59f84fc8a0b1414294828c8c371b642a445638ac6124230bc7b50e8d183646f83e70b29181e2aa83ef09fd) (ReplayFast.packedGroup 6 0x12e628818f11be32dc03a87870e72017c40e8c3b009a2d8404e8ae90e56299424f85b915de0ae417a8b3705c2035463a8bff0ad6295443d86270dca13f40cf895d10ee03640a0809d00be013403a881d0f0e237c0c780d501b231d439c8b6115d21cac532849f0b722bbc5ff8c3b14aa0b8459b862709fa067c4ae8877196e0ae417a856b10f61b94397838103060e14265837d098e190c53e8cc70ae20af446f85f3030205ec29883ef009614ac26a84e9085a01942d3414195ae03dc2898c570d020fb4115896d067103de56b830901ee15c466340f794fa1604265837d098e190c3228cd919b6261c231872701ee1a0462b40d98d3e016c457889b112a286c4e385590a8d035646f83ef00ea1cbc06c804d12f21cac02f82cd0aaa0f340598517076a01f424480d50b9e2ccc5a384af0756032c48a8471069a0dd40a081b10f0e207434f805b115e225450d80e90ab2151a0d8c4ff0a0628fc4d7823f044606c20c7c0750e7230ec04e872b14ca0ae45b0849f05ea2ba42dc8aef033211f443d804d11b21c340c788df196e0734663858902f2073a0e6c05f11b201d41c08739187602743958a6505722d8424f82f515d216e4577819908fa21ec026870d031e237c0e88075013a2364386873918761cac53282b916c2127c17a8ae90b722bbc0cc847d10f601340c78cb711be1cbc05985170b9e22dc0e641d198ea060c5ff809b033e1a041d641798e7231d43728bff0136067c3408178839f12d41f782cd0aaa12220e6c09b039a2ffc34041cd98ae04b44ae81b997fe067a096c4a705c901d6628872f0e5601ac0dc823111be143c1f7803f07760af4147807505fe04b416782be83071d8439687210e561cbc0f8818283730cdc63a8cb70e722d8404e8ae90e56299424f85b915de017c5ff819916620ae417a856b009a2364386818f11be01ac396872112f21cbc1c0809b05c62b640c181a5027a05dc66341a58e7a08a20c1c78719b2336c3b0846310be11942a1851b0b8e156c05a81a482f3257462b830c82ef12d446f83ef049628d4200874511f9055e46c8c6318ca18543f687f10ace1674433834a82971cf431f413d92ba21dc53e8643098e0df426488c70dca1cf428540d98aa212ec3b4406d95d21822026ccb701b231d403687391876237c6288b61013a2ba43958a65093e16e457782b905ea15ac43d86e517fe2cdc1708a550c4e04f403688df06f601c428d88e1096a0fec298872b0e5e00b40268489076e0b2c3b280a116dd013602f881d11b2066c50d821f08ce000c026413d8b520bca036c06b11be31441bd8cb701b2238404e897900be01b4016868480db055c118806d027a0d0c274814b09a5055e63a8b6115d21cac532849f0b722bbc15c82f50336066404d87390d1a11f4237863f0dca0bcc43b895d04522ffc56c406d80d608c447083fb0a6209e40e681cf11f2134c338806d04fa0ff427f86a506d20d8c28d81f306be169419e81cb04260d3209ec3830a0224ec47c40d991c212d41fd85310e561cbc1e680b30a2e24cc02688de80fb155423980d480cf091c230405f91c6237c15e82ad00be239403387a9027a170446d88ed07ea23fc187869902262cdc664809d01b21ce439e8c51045a2fac5748b610742188c52a8c750be2189c2dc8aef08da055c02f806711ca1ea446f813d11b6238c2e082bd00fa0c0c46c4157987621ec27e815312ba21dc33686590e4e315c5678bff131504f6472869f11a61684470412591ca1a7c0ab83710bfa286a02fc05f027a00fc46f81250c46192c06041258c7a188c02f407d86ae289a02fccb711c604f415e88df055a019c46d805f0a9615444ab84e900fa30ec4a68c7509d62fac1168b61013a2ba4532849f0b722bbc236873d18a21ce443d86e5024a02745748a65093e05dc0d48a55028d05de03388e311b604f402f854b0aa2255c274807d18761cf4628873909d632dc4a68c7517d608b45b0809d15d2299424f85b915de11b443d86e5040e257443b851318ae2b3c5ff898a824b2b5c0928a550429049639c815312ba21dc2898c57159e2ffc4c540f7813a2ba45b083ed15f607a407b817902ee11e203ec231007e0af41a283bb0686289c26981b9122a0d541a7831d063e0894092820480bf2fac1168b61013a2ba4532849f0b722bbc236806711c604f411888db057a1cf42b9836111c2331c16884d318ea30ec628873910f6237c65b83ef055a0c24070840d0dca12bc25d805f11be236c47182bd027a08c4033836109a61ce45f5822d16c202745748a65093e16e4577846d1876314443d82d118ea32dc3728309055a15cc66388e10e7a1c340c0817b0306063c2958bff14be2c7c4ae887714fa1604265837d098e190c23c88b680bf2b5c5a88b2301c6245447c80a100be01740e880670d3e138426c805b123a27cc1e083e300fa08420e8cbff14be2c7c4ae887714fa0a042c087270996315c1be8acf098e262c321816f19b2336c4308acc827b23643868a11196e237c6288beb045a2d8404e8ae915aa0f7c46c875509ee16e4577846d0e7a238c0338a65033211a4130894d09d6152c2a884e909b631d439c813d03a218fc61d8229159e1b94131426180ce02745b08a650332238c12588df07de32dc6288beb045a2ba456a83df11b21d5427b85b915de11b438688db057a)) (q (ReplayFast.packedGroup 6 0x28843c283f5107a20ec29288df091218cc09380e1095e12ec48e89f30d0e1cbc28b88ff1516173c077812312e217a40d6834d077e029435b845f04d6038c4f241578aaa0b3405983b3079a0e9c118834706920e3c26041438f5a17aa060c8df0602050a05bc1c7038a03f2035c019003e008408d402f91be040c080802f0a32050a01ac8df00e201ac01a817880d714dc46f813701de01ac20e812311ca149428c840b0f0e1ab43578625059a02dc01a81571506115c08f820b0a8e20ec1e689090bfe0c5425d8055135e0cd4493804101820cfc48a839308e105ee24b813e82af090403588e511be048c3c381a70816071c29b881d0a4a0a444e4873f04fe1abc3568519016e24542eb81ff03ea07ec2b4820b059a189446f80ef1076125c2438157073212bc4ed412391be04dc2e98970816f237c038803502f201ac472879f034e237c038803502f201ac472879f115e02dc03d81c306de0b3415680ef029a11fc28c813f103a1ab42a3883b0c4a18ac2ff84cf012209541c983a10b32122449384af024505e646f83f507de1d3c47281c3115e1e7c19d85f6806b0b34007803482a314940a8416b94ca0b840b5415782ae0bc402080c082ef1cfc0f28525038e1e120b7c13701de12f2004c86b001105b63cf88e482d3286428d41578baa0bc20a4c7e11052156a06cc16901b101de46f8077026a107a0a0cbeb0e7a0acc44f40f78a4a226c35e40d996aa0c2a065cb2105720f7424f89df15d2236456a875516461122056c63d0c962be2053c8d9007e0622051c0810202035a04cc9fd0051022e170849d14ca0bf4106809d15d101f628885dc80ef028c053406b8c3a052454a40658a22181a030c8d915aa0f7c299875515d22d84284816e80a72364120803f1235012e321864f0c89001e46d800711c5011e1f7872b005a0384382400780be01ac40e878711be0fbc02586470c7a001c169876b0c4a245c045812707b611d425987cb0bc1001e025863d0c8e192c46f83ef00d61e1c02f881d000e03842aa880f024e1d2c4b287e90482144437480468097017c025800700d6237c1f7805300ee17fc3b58a530159014e0298cc700d601f402f819514aa0184170809d15d2299424f804b00ee17fc05a8065103a1e1c46f83ef000e03645ff8c75196e1ce461d8b61102a0f4c04c8c51015a294c59b85b904f61d2c3138aef12ca13f42b587e70fc6067c43d888d12ba1b9443b858f14fa1a042c083ed09962b5c1be807507b1026602f806b103a01f43c38815104e0f4c0298cc7032a295403082e1013a2ba4532849f009601dc2ff80b500ca237c00380d917fe31d465b873918762d8462880cb14a62cdc2dc827b0c4e2bbc27e856b033e21ec4ae86e510ee03dc53e80750131032e1ae8bff05121e1c39c881d18762d8438188d70e121c3c56b816d01960fac1068aef1662067c2b5814b05ed032e4b685c480a7012c03b85ff0bfa027402f80650512014c3b588030c4a294c31487030e121c3c065804b0e06017c03580650f0e207435f81e31096211c3ef405380be012c003806b11be019403e881d0f0e0fbc06c819500ee02d42ff81410aa212d4570805314a602b20a0c57111bd032e2488327036d014e52888df0f0e017c40e809d04f61d2c426884512ca014c332866b0fce1f8c2e482750cfa07840828101020e0d34133844f147d02b63c38703064a02b436288dc80fb001c46f83ef0aaa02cc16683cd076a01f41db845509121fdc25783ab013a012c00388df00ca01341f780770c4617f42ff805b09fe140c51f89af049e17240658055047215842cb406580be01ac0a08bff18ea237c0388c51196e1ce461d800705c202745748b61032a299452a849f06ba051c030806511c200b415e87c280cb055c56b89df035201920abc09d15d229941ae8b6107d60854032caef08fa067c43d895d00c905064708388815b1ad4361870280fb0e7403e406b815a001a032c6e506d9013612b84b6800f017c04e88d90c7a012c38687030d361a74312869f15d2128c5b08c51009a30ec46f8cb700ca01ac04e8b6100be2ba425188d90c7a012c38687030d3e1a6c34e862518a201340328289059a15543c3881d11b218f438687030d36066c03b8381024e1d2c003406b813a23645b0805f0c7a1c34381869b0d3a18941ff8a6503321ce45748ad507be1d5427b85b915de128c40e856b10f61e1c40a83d30d3e01dc0bc80b5024e01d413d400792ca161c171856f0ce612e43588273000d019646c8cb711be1ce461d8ae915aa0f7c3aa84f70b722bbc470806518ea0ffc5ff856b14ca21ec0cc86e5033e257443b82f280cb12d41f782cd0aaa1222026c04b11b218f438687030d3601343ce8140809b017c026809d11b218f4025870d0e061a7434d8077196e2ba42518b6115aa0f7c3aa84f70b722bbc19b82e1166e15e40f6847d013611bc09380b503360a24032869f11be31d40358c510c4a207413d881517fe0f4c56c81a500ea04f40bb8cc68283049c37f40d595b2069203aca5119b6176c45b883f044d019646c861502ae15bc33986b10a3e09cc2df404d91b218f4025870d0e061a7c19b88df18a22cdc1708b6111c233242c487390af207b404e8ae909462d8446c8ad507be1d5427b85b915de11f431e870d0af2026c2378c7517fe2b640d28cb70279) (ReplayFast.packedGroup 6 0x20a42f788f1109216aa06bc03701660b14156825301ae146c0d68621011e0bec57986fe81a324cc31085de805b00b4471409398a21ce4565406f81420372034c0470319016e1e983cd1025011e00c801d0d7500b646d88df07de00b40708046809b03140f34047808e1e7c08e88e100b601bc3af83d302e6237c288800703be071445783ef005a0af4026828b05060b7c28d881d081a114c25f83bd0df6046c001804914a20c5424a80a1053a024c097829509f5013646f850d005a011c3cf811d11c2016c037875f07a60134288800703be07141f7842100d20c8418e831f099a023c04080d10a6901a65b08047000e2c84037817314ca0ae41ee88df07de2a5456a89df15de1e7c08e88e100b61d7c5ff82e111b2295418b8b310e7a0b9c44f81c50a223144134813900d2237c08e88e100b6011c15e879f00de144445783ef005a20841dd896f05d210c422987730ee21dbc54a842102721bec206820311b212c425f86730cde197431287570c7101a615e83d318ea088465b8cc70b5e0bfc574803b0eaa026c39c8b3702e203540a58ab912ba1b9431a887718ae29f439388cd00d222dc2ed86210add01be46f8511000e077c0e283ef023a238402d802d057a0ab4228851b01da0f4c416806f01f213341a686eb14a20a0c06280c9145a0282037c8df07de00b4228824b023a238402d82bd0a1a144400381df038a18bc100898f0dd201bc04c88d9047a050c270859302ea01e2076c8df07de00b4228824b023a238402d82bd0a22001c0ef81c5054618bc100898f013223640a184e1081a03b403c40f9811e1ba40378247019203e437f417585061baa023c8df0a2207141f7811d11c2016c016800703be00bc46c818b09c218f402381430a2e0d34125862d051614fc04a826882df0d2412a41698cf62ba45b08509086d056e56a8ae914aa015a0a8c0a101b613c4182810682871884388411d805a234c46f410782d21722082c7e30fca050a07bc8af10d61cd206bc3b30c5d011e01b8393008e15e401a86af0c4218ac31740c18aae2af2051c3fb087d00a615e84b5084a06341c886ba803f007c00d88df050600a2021c50714b900de46d85fb11be145c16680b50086027c051855507660304145831b05fe00dc10782d081830ecc28881df0bd2146c04c89c3006e0b42051c5170766237c2ff804311ca161404f86f90dea0a1c0e388091016200440380b5005e2364060810511c2035c051855d13fe14941878a9f04ca0ac415a87c114b22622051c8df018200bc46c80b5100e202c4048043038e0a1c2ff86f50df2027c4728585020a238406b83cf0bd203bc400834d0a360dcc37480a313861fa411e804101ee1d4c3a4899710f21f2207bc6e30cb60e6c19980f709ba0a443a585d9088a0b140ad86ea81af0f9c021809f0bd203bc2ff88e50b0a00040e380b5058e021c290807f069a146c06b809906620b54374837f070e08f400684ad090904162f488af04b2151c3ac813f0aba18dc28d89c3073619cc337811c818317fc02188e50b0a20244058807020a21e443a81070eb20302083c07111bd041646f80430bfe0a1c404807101d323942a3820a814b1614472409f800e0aea021c16f02ea239402188af11c102660e0809e808702d41d985fb11b6040c1e78179005e236446f80ef0132091c11e810502de236c04c824711be054405a83b3020605e4187802f11b20a2c141804302de202446f828b051e0a4404c80b50766040c18788010a4a075c3e489ff0fd203a2021c99104a2146c43686b7014a010a082ca83005225141e38933014b1cbc31e87028133237c0778151016a0ecc0b7817511ca236c0818179061e12ac1f180a50132041c082840b0a320a2c256843b0699054605a83b3020605e440488010102242c0528151005105e60b7817511ca237c1f388af11c105d60ba83ef11bd05d605a83b3020615540b7830f005e236446f85110656238431e80a5087e091c02c83670e0505be1d98809016a00bc46c88df02de23943c287910a4a0fd446d85fb0bfa17fc31e81750a8e091c470870313221cbc469839912660944081c1030c0905d61fa85fd0bfe02942d8416f91be0b1405a8555000e0e7c206800f02de237c2aa88d282df238402d88db11be144428683ef0aaa0ecc16280650af614fc297812f041e107c1e5815f077e08dc1174115907204520b3c8d90eaa2ba456a85fb14ca295417081ae80cf0234033893282af237c65b8571116e331c096410182061d6a07dcc3b0e721632052c0b5076612ac05240e9869a1ba446d40c18c2e1f7a052c2431322094201ac6ad01f500be46d80a5072a00bc059803f0202270a017c03f014a153c1d08553072a055c472879f0166090412a88df006a00bc0e3869f16be1d34082851b02de06cc22c859b122a0a0c20b402f91be00d4472879f04b6237c09b824101662d7c2f1851b005e11fc3008970805f238421e802f0182051421540a5814a237c166861f11c1029646d815711ca1e7c16688af014a03a446f817b0d3e090435786ad038e237c01a81ad01c503a647280a50d3e090435786ad038e08c4457879f059a059c0ba88df006a038c0d68525027e20ec2a38127131e192c1208a81069a022403d8375122a0b0440e80e90a79038e28b862b04a5029611883cd11ca22bc3cf80b3059a)))) (q (q (ReplayFast.packedGroup 6 0x30206bc23d048a237c4a288df11c617641f783b114e230ec060c00711be238c1f7851100ee010c28d8113017f2d8400780071642090456a83df07ba29944ef8aef05ce238c46c8cb718ea295411b831717d611f40a982630dca011412c865301260256135806590ee012a021c24111b2091c508400f801e238a013cb37004d003e2aa88db001e238429881d111bd0096132804a80470f34553400f866e009429288db000e07140218023016605bc1e68065001e010a032cb2700ca06c404a83cb0bd207dc07f40658aaa14fc0e64025817e237c003850d0766236c0e282cd0086008c2aa83ef0a22074403281e10402094c2978099035a122429f823d01ae00940ac40bf8086236c0e2855511be01941a480bf0522003c0f1820e817f001c46d80430c9600bc06f88df00ca0e5c1d183490aaa074429780ef0a220cac40e8787038a2364166802308120a943f186e3001e078c04c80bf03fa17a4080872b0182182c20a85268087010c46d8031164d010e16685550901008e01788d9008a008c21288e08047236c0c58397068e0d240118021005e133416288d9008600142aa831100aa03040a884070911030631e872b07ee064a021c4bf096a12bc25d80070aaa236c07b872f0e56010c059804f03f6237c29f80ef0a22074404c81fd018103de1948007164200bc56a83df07ba2d8446c80450a660b9c4ef8aef0ad62ffc16688e104862cc4128863d18a21ce4002855503ba010c18c80551876199c0cf895d11c2001c01788d9008a2c845b08ad507be14cc12188db0eaa2ba41668c51003a1ce400280210aaa1b8c1fb8a6506322c8c61d81210d02315c0ab404391b607142aa80b3079a237c07783ef0085038662b812c81bb039c395863d03661c2c38980f7109e15142e685a301ba147c434866f0ac6182c2f780e1108616ac4784225870a089213ac201013102b6056863d110909ce4e2804b996e237c2b685810096080a0b4c75502d109ae39c8b1284cf054c235425198a209420d5c137048224c40d541e38a7e078a132c6810125098e39c846a82eb30ec0ba407991be0a3c1dd80870a2a083c2698079094a157a026c0c90099098605a89c284b32ba404d409d93162b3c62b87270cda2c044668cb70c92080a013cb61013a009a12bc8770cda089a128c63f0e71093e0178c74844f32dc46f88e119921624113424d95aa1422121c8db166e0e32116c93f045908e6346873915a108be1e9882d14a108b65b08a4683bb0fdc55441ad838a11ea039c0b30766091c31d80730d2e146a02bca6505c2015a095c8d9048204ac0ee418d831a06b43c2422b91b2014c54a4225998e0892113c8c7044b19541014125800e0492030c09d00c1027e04f80070b41083600382bb1519080e106820309d900b6336802d0b1d011e27988e28037006c0234035806a2392111c5110816239210fc179093107ae0c781ea842b259402f40f1800e03c44724213943623920cdc19b00bd0726003824c8347068c472402b8766021c01541638e7231440a9895d10ee0e14276837d02c6190c2b680930ca6025c0e48ae881b32c8406c421185ce15aa106c37d02c7058c01684c681db03b447240dd81ba2392021c02d0085038e07188e482af00b40ab40f781ee2392032c02d00c904b6016812c827b00b409e400980122392103c02d0759080e01684ca83ff00b428941fb805a0b5a0fac02d051907ce29c88e483e300b415441ed854623920f4c02d0625045e08b88e483cf18ac47241e3805a0b220f0c02d1509077e3ae88e483af25bc472417382e623920e8c02d0bd9073e0168938839b00b446a41c388b623920e0c54111c906de2bb88e4836726ec47241b1805a13e20d7c02d0e7506b645488e48333264c472418f907623920c6c89711c9062644c88e4830722b447241818d5e23920bdc79311c905e641e88e482eb2b3c049416587aa13d415785f107ba0274590414991ca1abc3cd80fc82172fac159805f1642238c290891f02ca2ba417682af15de11b461d8221166e17c449f8a4702a611a44fa81210c26123433c8c75005e2b542508839022a186465b80b780be1444471814904a6148461d8b21123e059457482ed055e2bbc5f58221166e17c449f8a4702a611a4159846d015a0af415680b70e560bec20189bf0bb6183c1c2837509da3144326837d106e058c2628656816f2cdc02f85250a4214444728793016e08845748c3b16422fac4718a6505c200cc53a86130ca6123433c84a702ea31d40a480b30eaa042a0bac2e1166e144443b817900be08842908c3b0a22238c15e8b2117d6336466d8589081e119466386eb0cb20c8426689c50bb6263c4ba817482f30e14276837d02c6190c049856c82eb2b54250410b85c2299402f82210a4230ec28c85110a3a2c844718beb04a600bc1e68ad5094220e408a810b11c600bc56a873d17d615b439c858b0989042e2c084ed06fa058c3218cd9116e1b3420785cf02160ea20b2c04502c9035e02f88e302920a0c32580d711c6071400686b681af157406b414984a60b1415683b300be2364120892900a601ec0e18a80828724542cd411d9072271433c8b390cb215b466385810b120a6a076c5fb006a18ac55a40e18ba2052206ec78b0c7a1cac2c285a30a3e19d453f870b0e260cbc2088403005a250445787350a76) (q (ReplayFast.packedGroup 6 0x29600380a4814f001c0cc409d800e063a04ac0070afd022e003816c80fb001c0c44079800e060a036c00703010196003817a80c7001c15d40599876054c135405798a20fe2021cb2111b62cdc110822c805b1a0c33988d90482029a012c821103a18ba010cb01119a1524101401d97fe2b62007cbff033d001e00388df001e236403e88e307de08aa008c61b00c9003e47182bd11be00740078007164200440228ae905da0abc02b8cc70eaa1cf45ff873918a230ec63a8b610be22bbc1218211033e21ec1358877013a00b45f5868102422954010401d881a12fc007800711be236c1108b210022011457482ed055e2cdc005875507de2ffc012873918a230ec65b8c75065618cc00e804314ca2b54065867f00da2c8c254856b161e21ec0cf86e504d621dc02580930d022d840904057896a011446f83ef11a623f42f8804315aa32dc0078c7500221ce46288c3b16c2001c5908ae905da084443d86e513be2bbc39e8bff0a1206a40cf826b10ee07fc62b8acf0d02262c04d819517d5010e46f800704ee01f448a402591c6011462880110e72003c63a8cb71876001c5908ae905da0f542998b6105ce277c577856b10f61b94113887712ba295439e8b1f004a2d840038b2105da277c5778011187600845ff81a9033d00965f58bff14bd00860a3800f032900763c3863d021d004646f88e307de001c04380110b2a0eec1478a83025e0af42d6801d0496238a00ec4d30abe05540d688da8023016400788e3057a004406380c9016a001c46f83ef0a2201dc12088d9048e0074010873d001e238c15e8b61000e2c841208ad507be0f740088a5513be2bbc17380c314f2031c06488df11b208f41228247196e31d40228a1115d2299412c8755062e11bc23e88db166e08842c9817104a20bfc1148bff0dca0a3c1358ab9187621dc31a8272804307d43d18063099a18bc17f828b069a2074407863d0a561dcc3b8848a803b003c00388df11c60fbc0f48c510e7a2d84590824115aa0f7c1ee801114aa277c57782e711b2091c65b8c75008a284439c82590eaa022c23780b108fa18fc3728bff0c6603540dd826b187621dc0124011801e001c00e88df11c60fbc0108739002e00440e78c3b18a2090446c82c3122e14440ed813900ee2c8456a83df07ba2d841238cb718ea0114574875513be0b9c577804311be238c1f780210845010e0218a1114aa026c156805701ea11f45ff866f10f606e456c82390dca0252021c00f000e237c47183ef0a2201dc5b08b2104822b541ef83dd11b2007402289df15de1d54574873d0042005c00881cf18760a0c54181af032e0b0c11e8245048e32dc63a88e1198e284452a809b00ae146c0dc826b10ee29f403c86eb15121032010c8df001e238c1f78007003a0a0c541851103b604e416180771642090456a83df07ba23645b0823d048a091c65b8c750aa200840fa848f0866065c214811f11c2044c52a89df15de314439c8045139a284412c86eb14ca18f42b780b9062e2ffc10885db1662035409e4021801e001c00e8739068630ec62888e30aa2237c28883ef05062a0c03b8b2104822b541ef83dd11b22d8411e8245048e32dc63a80210412111c22e82eb198e044c52a89df05ce2bbc0218beb08da21ec37288c70406190c53e887704d6054c18b8a1114c9008646f88e3003a0b0c14183ef150603ac010815f02fa2822010c551047a09141f2802102ba0332010c01d01d6238c2a882c3047a091405f8a79001e001c11e824511c6007439c83431876314446f851103b604e414182c31642090456a83df07ba23645b0824718ea030421788e114aa270c01d89df15de0084375819517fe0844532804510f60c5c12c8b31088218f42b786810bb6081a05fc9cd1411010e5b0800f000e2c8456a83df07ba29544ef8aef0e72238c46c8c75032a2ffc1088a65008a21ec18b8259033e1a04103402191c615444e6401d848223641238a11000e010c66388df11c60fbc2888077003a146c01040b9820614ac0bf83e48043331c4708b61001e001c590824115aa0f7c1ee8a5513be2bbc17382e114ca0c5c23e88df11c60fbc46c8cb718ea011415e873d0496096423782510dca008461d81b904d621dc53e807917d6194c049804a80f332dc0078c7516c2001c590824115aa0f7c1ee89df15de0b9c23e846f04a21b9432888df196e1604007824111b218f4471890b048e144463a823704d2012c10181390126190c2b78acf0836176a010c8df051e16b403c401d96c2001c590824115aa0f7c1ee8a5513be2bbc17382e114ca0c5c23e88df11c60fbc46c8cb7003a00841948739116e3144022824b04b201e42378c3b04a22ffc0cf868104d60382051c72f0b9e0d32021c043000e237c47183ef0a2201dc05c80a3088e0ec40898a711876176428d80be8173154429681f08147238c25a80d70772001c46f88e307de144403b890b017230ec2738595022204bc4368a2309a6028c1bf81b4818312d447140b991be091406b80c10172238c12088d9019e237c06083b911c6001c1f78511082618dc4e1803b07d2236a067c0df057a033a06fc8e311be14441348139047a091406b80c1089a02e41dc824111b2091c4e1803b0736120c0518373057a2734375866f0ce61b8c50487750ef614ec2a640c191be238c1f785d90762) (ReplayFast.packedGroup 6 0x238c0ac80b5015a02bc02980b905060284097800d0d6e0af4145828f0522019400d882105b2031402680c9019e016c5408525000601240a487c9062203a429d84bf04de1b3a002c8e119921fe4135824d10ee048430c826500410006002802b11be001c48f813911c603fc0288001024e006c03788d9024a022c15e80a5002a000446c863d057a01ac31082fb0dfe1cbc2e780b3018e278411980d6802b133453682bd0c5e030411a805510b1001601588df000e247c09c815711c603fc0288001024e005c00a801b00de23640928289011618f415e80df06820ef4035862f099a030417f80db008200ec25f8187023621640028055046a1b3c09e807d01ce23c405d84770ee20d62015c00702ae238c07f80510002049c46f83f1002e006c0378ad507be2ba446c875509ee10d40928b2113be314431e800d0e7a08841708bff038e16f40e581d90d0e2d840b48cb71506295404d8a6504222bbc59b8b31157205c406a82510e7218d402b8c57094e074c025872701f631d401580b302aa173c351400791c6237c02883f10036001c0e382230831001e0ab88e301fe0144000812711be0fc400b801b00de2b541ef8ae911b21d5427b8435024a2c844ef8c510c7a0af45ff873913a62d841268169196e16540a4810f04222bbc0908b31029630ec06e819f0d02003c1358c5701660f3400384a7167201d44d1822480a3055c00d806f15aa0f7c57488d90eaa13dc21a81251642277c47180ff0116314446f863d057a2ffc028812f07e61ce44e98b61049a05a465b85950292043c074821115de0484598814b187602742ff868101ba315c007819f00ae2ce405983cd094e012c03a80fb070a2ad410182350c86015453e842f020d01460ab88e3001a1adc00d806f11be0284198836f04aa01440ab801b00de2b541ef8ae911b21d5427b8435024a2c844ef88e3051203fc0458c5111be00345ff813900e600dc26f83a10e7230ec4698b61049a05a465b8cc704222bbc0908b310296067c340826b18ae129c59c804b14fa03ec4668ab504061894077864308ee336466d876110be0462039c8df123e055c00d806f15aa0f7c57488d90eaa13dc21a81251642277c4718c5109ae0af439e822117fe31d459b893f16aa12a42b5873916c209340b48cb702422cc40a586e501aa2b641358877009605d42d683510dd20f1445b8cc702a101460038c7502ae006c0378ad507be2ba446c875509ee10d40928b2113be314447188df057a1cf45ff873916c209340b48cb704222bbc0908b3102961b9406a8ad904d621dc02581750b5a021430688b7198e0542007cbff0d021ce463a86e5001e047405f8ab4800f2b541ef8ae911b21d5427b8435024a2c844ef88e301fe022c0a38c510c7a00345ff83cd09be038c1d087391876234c5b0824d02d232dc663821115de0484598814b033e1a041358c57094e2ce40258a7d01f62334028800701d90146101864300ea22dc09f805080df238c15e803f05fe0c6c266851b0102179202ec081131e06ac0e382228037055c471800d0e7a0a4446f828f05160a0c056803100ba237c145873d02ae238c0068291051e0a0c05680310a36019407086b7003600fc017898f040a09843af834d004a179411b80491392030c03d80a10afa125429285d703f2026200dc15711c6237c1478b6115d201940708b2105da02b44ef8aef04221d54145873d001a0a4414180310a3630ec65b822105c22ffc56a824d02d2067c131801b00de006c46f828f02ae2ba4471806501c22c841768b61015a084461d8bff13be2bbc56a8169033e098c126875505161cf40068291050600c428d86b7196e0af40098c5104d61ce4253809105de0984090868115b2315c59c804b02ea31d405980730af21bfc28b80a28123238c1f9806501c230ec1708bff17d6080413a898b0e7e103c56782fb19b2299452a810b022d01be19880a1012218ec2bc8a650eee2cdc090872f0d021bfc30d8a55006e129c55c8c750e72047202ec8d90256014c01f824100de017412a401b91be0a2c39e815711c60034148828f050602b4018851b00ca038435b82bd010201ec317834d099a0cc43a7837705de14ac024812f0a4a098431b841f018208640bf801b027606f40df82a1053d00c6471806501c2237c0948ae900ca038459082ed16c217c41088c3b17fe237c35b855d055e2bbc121819f04c6149409a821b032232dc56a824d02421a0456c861b094e02dc17d8030816f07bc1bb8ab51072045452a804b016e31d40ba41298d6e04c403d8129066100c659b819104420b845328b6100ca03845908bff0e72314462b8a5516722ae407d804a801b00340184159808a06820abc8e3008a068446f415188de18fc37288c70406190c53e887712ba2ffc06a40dd800e03720a4c0070291051e0038544827b001c0c6412d800e068a08ec0070239047e0038178822f001c0b140e3800e038a074c00701d100d600380348223001c0bb4009800e0022087c0070be9039e00380e68207001c2ba400d800e0032080c00703e503fe003821e81fb001c0f640f7800e07aa07ac0070415034e00380d281df001c08b40eb800e079a070c007034d037e00380fc81af001c0ef40cf800e075a066c00702e5030e003845311c9030600381c2817f001c0e040b9800e084a058c007036d))) (q (q (ReplayFast.packedGroup 6 0x402e8137048200bc0d581110a4a086c0a480bf099a009a004c8e3002e000446d80090e72314409b8523187600145748b2105da0abc5ff824f16c217c457782430422067c43d826b04ad002e4718001005e01941bc400980120af44714009802e000446d805d026e238c25a83e70482019416e800b016a17fc2fe8095001200fc21280290006133428d89d3004e1dbc51d400b91c6005c00088db0016007c094400b802e000446d805d11c612d4032802500b601a2004c8e3096a0f9c000801700ca04a40a2844b0532110c187813f1321000646d8001196e005c590800515d20bb456a88d913be002461d800b17d60acc39c8b6102d20084577847d02a6194c133861b094e089c59c8c5118ad002e40e801111b218f4005872b0bf206743b580a50df5002e0028ae9002e2c8400582ed11b21d544ef8a65019612a4170815b08fa002461d8001196e2ffc0cf8c510b7609ac39c84a7044e2ce462b801d004100261708017000a236431e80110bce002463a800f0a42088400088e10eaa2b545908ae911c62d840b4802114aa003453282fb00d60f12006c2ed13be2bbc2378b3705ce11f4006400f802e08840008b21000a2ba41768ad511b21d544ef863d038e2d840b480210d0e0b9c577847d166e11bc5328a5505c200360b881a5091a09ac12b400991b200340048001002218f447180b311c20a1400d8023009e1ada006c00100e2238a004c3af0012005c043801111b218f439582fb002a00345408035007a04341d280eb0b050036000807111c5002600483af0022236431e806d077a148404388e3000223841f380b3011a00f4318400998ea01b400b822100222c840028ae905da2b541ef88d90eaa13dc4ef863d00162ffc59b893f16aa12a42b5871b002e0884590800515d20bb456a83df11b21d5427b89df166e24fc5aa80010e7231441708a650012005c0028ae9004100260ad846f01aa052c1358256800332dc00b8b21000a2ba41768ad511b21d544ef8b6102d2008446d8b3705ce2bbc23e846f04422ffc56c80d5091a002453282e104d6129c015800f1876000446d8011002e00340078c3b075e002446c863d00ca236c03f80b3079a145c290808701fe00044718011057a085c036814901621d9c12d87bd00ce16443be8135025e02f41a6833109be0a4c47b400d801a0062015cc7510ee012c0498a5515721cf431a400d8a4204d410d800c801f005c590800515d20bb456a88d90eaa277c5b08aef02d2008423782e708fa2ffc56c80d5091a32dc13584a70e72314400482e114ca236c1108b370d02315c59c804b098a20dc52a8ab88003027412e825f002e2c840028ae905da2b5446c89df16c22bbc0b48065004211bc173847d17fe2b6406a848d11b632dc008814701ee04fc0e3855d0032000461d83b3001d002600288d90c7a0044508871b001201b41fb80dd028e16dc3f08104804f000c375402191b21d545908b61049a048200ecbff0d0100460028ae9002e2c8400582ed15aa0f7c46c875509ee277c28480d90952059c23e85fb05c2299452a88e3006e31d465b8b6104b2236c59b846f044205c40d2848d0dca0084008801d11b617f42ff8095002e021c29080d3038e180c00c4011987619a40b080108043005c00288d911b6088459b8b610bf60b845328a550eaa2b545908ae917fe2ae200ecb61000a2ba400b8b2100160bb456a83df11b21d5427b89df0a120364254816708fa17ec04b846f003a0694246826b11c600dc63a8256802f0014574805f013e08340e4802116c20c3c1fa88db07c21a6409689df15de005c04f88e3041a236c39c8b61000a2ba452a83e113be2bbc628830f03920fd434c88e1096a0a5c089812d0042017c01780cd0ad62ffc53280271662052c01880b504ae09ac0dc8c3b00560d94054403180be027c471820d11b600bc5ff8b61000a2ba452a83e113be2bbc18781c907ea1a6447084b5052e044c0668a65004e2cc4096856b18a21ce40a5807902062cdc010806300ca02e43b3875f15ae1c3c41384d107da00c412b401791b2066c03080f10d1a11f412c846f003a0944114801680630354135402b91c204cc038851b007228c40248a51047e09241e883c9015625140c2808301c900864718c75049e00dc05c88d8803702cc29080710a2e0f34068834c80330eec000401780ae095a00ac1c70e010036043863713da079419681ca800f237c0ea807705061ada002c8df0342238c022400391c605640568283001a1adc15e873d05160a3c1488065003620840018cc7006200144718a5507aa03cc0b2822100ca038459085fb02d62cdc49f8b550952299401b8c75051e30ec170873d02b200cc0218b6114ea11f42378b1f04c630ec5ff8ad90d02186c43b81750c32012a002c4b500b601a4002400397fe006c174814117d60ecc63a882111c605640568283001a1adc39e806501c20a3c61d828b0522314439c803110f6146c001801500ca038417082210bf62954003401581fa016c117882d069a1ba407c87e90475001e0b58ae907c2277c59b80430c4e262c5aa817500b221dc30c8020800b019400c821d011e020437484e50fd2177c10a86108007238c0ac8ae917fe0a3c61d8283016602d405780a116c231d42f8805305b610d44ef875501722bbc59084a90ad6090c0cf8263000a) (ReplayFast.packedGroup 3 0x2e00b8065000e000400488e111c608c435b8331029a149407a40078002238c118800d0012238408f809d024e0fd400b800100ba04dc29188e3002200fc0078001002e04dc29183f50012238408f809d001a004401f808911c6019409382bd000a0dd409480070506278429283070e6e1bac1e181490a7a03a4271800b06461f9c3f0802d0b3e09b43a882710b6a130c3908108801f081400780c5045e03f2008c089024e238c000802f00ca20743af80bf0202035c3e58438801f238c032800911c2047c04e8127057a0fd4000802f004a0d3415681230186088a006c8e300ca0024470811f013a049c15e80a7002e)) (q (ReplayFast.packedGroup 2 0x238c00183f1000e000400488e1026e019414189d301e9000e00b80010012238402e88e3046204a40068005002e0194000813700122384007863d00ba238c1188129004a1adc017800b00260fcc3e9814f057a050c00180470cee274c25f80df0cd61bdc061400f91c604ac005400d807e0af4266800305f1) (ReplayFast.packedGroup 0 0x8df11b6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400041008a040000840800010000000000010000040a00004200000a0000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400041008a040000840800010000000000010000040a00004200000a0000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400041008a040000840800010000000000010000040a00004200000a0000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 31, 53, 58, 77, 79, 86, 108, 156, 175, 182, 187, 206, 213, 215, 219, 228, 234, 250] 0x400041008a040000840800010000000000010000040a00004200000a0000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j6.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 54 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 53) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 53 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j17.mp hpred)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j18.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j1.mp hpred)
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
