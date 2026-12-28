import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ba3346584d)) (.fork (leaf 0xe619431843) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b62ec4d893) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1ee1dc39837) (leaf 0x11f637270))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xb4561234)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ba3646a895)) (.fork (leaf 0xda1ac3284d) (leaf 0x107607262))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x720dc1a833)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2023c4768e9)) (.fork (leaf 0x13625449883) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x123896)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1c2344678cd)) (.fork (leaf 0xee1bc33827) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x15222414809)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19623445883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc4d82302)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1be35c4f897)) (.fork (leaf 0x1de2bc5382f) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xe05b924c)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1de344678cb)) (.fork (leaf 0x1ca1d432845) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x72064)) (.fork (leaf 0x17a2744a81d) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x20220438841) (leaf 0x126e46274))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xbd5732e4)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xde1ac3382f) (leaf 0x10d613266))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xd219c32863)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1e638c698b3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xdb5af24a)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ae35469853)) (.fork (leaf 0xf21a433849) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1c22844f821) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19e27c4788b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x121812)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f23646a899)) (.fork (leaf 0xf21d432855) (leaf 0x11762744c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1be35c678c7)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x17627c4e89b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1288a0)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 3 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1da3746684d)) (.fork (leaf 0xe61ac31843) (leaf 0x12b826))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x87)) (.fork (leaf 0x1422744a88d) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ba36c6689d)) (.fork (leaf 0x102a03) (leaf 0x12363f272))) (.fork (.fork (leaf 0xd212422809) (leaf 0xb8569236)) (leaf 0x16a2944a835)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xda1942682d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xba15426845)) (.fork (leaf 0x1722a453889) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f63dc798e3)) (.fork (leaf 0x16a2644a893) (leaf 0x13de74282))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x124898)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1a233c48851)) (.fork (leaf 0xe21a433865) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xba1540e815)) (.fork (leaf 0x1c22844f89d) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ca38c62865)) (.fork (leaf 0x19a2344580d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xc214426811) (leaf 0xc8589310)) (leaf 0x1f62fc5d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b235c64859)) (.fork (leaf 0xfa1d439865) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1722dc5a8b3)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea3545a875)) (.fork (leaf 0x1722644a889) (leaf 0x148689510))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xe2dbe37a)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 2 3 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 14 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1de33c6584f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x13224444809) (leaf 0x13c848))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xc157b2f4)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ee35c63897)) (.fork (leaf 0x1e61d439853) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x15e2ac5388f) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ae27c4c897) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xdd5b3364)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b635c69893)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xea1941a825)) (.fork (leaf 0x15629c51883) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1d239454869)) (.fork (leaf 0x14224446889) (leaf 0x13866927e))) (.fork (.fork (leaf 0x103153) (leaf 0x122894)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1ea1d432835) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ea3cc728e3)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1762744d81b) (leaf 0x14685c))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xe7dc8250)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 12 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(pinD h 9 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 15 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ba3446688d)) (.fork (leaf 0xd619c31823) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2023f460881)) (.fork (leaf 0x13a26c4a81d) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x104177) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb6565234)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ea3746a855)) (.fork (leaf 0xfa1b43582d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xee1cc1b833)) (.fork (leaf 0x16e2bc538a3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f63d479873)) (.fork (leaf 0x1a625c49883) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd5da4246)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a233c64851)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x13a2340e80d)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x19626c45883) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc6d8623e)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1422644b889) (leaf 0x144858))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x12781e)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 1 6 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1be3446788f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2102202402803004)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x18622c41803) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xbf57723a)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1be35c69897)) (.fork (leaf 0x1021c437869) (leaf 0x10e615266))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023c440871)) (.fork (leaf 0x1622bc558a7) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x10f195) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xdc5b1360)) (leaf 0x2023045e8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d21a433829) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1422741081d)) (.fork (leaf 0x1c22844e821) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23a4728c9)) (.fork (leaf 0x12223c46889) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xce595242)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ba36c6585b)) (.fork (leaf 0xfa1d432835) (leaf 0x13783e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ba36c6a8d3)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1b62744d893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x10c15f) (leaf 0xe6dc6250)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 12 5 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xea1b434865) (leaf 0xf15db256))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x5d03a)) (.fork (leaf 0x17a2844e81d) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1c23746689d)) (.fork (leaf 0x1021fc3785f) (leaf 0x125643274))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xba56d236)) (leaf 0x16e2cc53897)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe21bc3584f) (leaf 0x1338b6))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d22a452889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xd95ab248)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d21a433865) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x13e25c0f817)) (.fork (leaf 0x14227c4c821) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x15e27c4888f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xca58d240)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1c23646a8c9)) (.fork (leaf 0xea1cc32835) (leaf 0x13683c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f63cc5d8b3)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1b22e44c889) (leaf 0x14968b514))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xe3dc037e)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 14 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xde1a433847) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x14620c11803)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19226444809) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xc357f23c)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1e61cc31853) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x17a2d44e895)) (.fork (leaf 0x15e2ac4782f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x144e82286))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xdf5b724c)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e635c69853)) (.fork (leaf 0xe21b435865) (leaf 0x105e04262))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xda1ac1682b)) (.fork (leaf 0x1c62cc51883) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e23bc678af)) (.fork (leaf 0x1a228448889) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xea15429815) (leaf 0xd1d9c336)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfe1dc39867) (leaf 0x1388c0))) (.fork (.fork (leaf 0x102145) (leaf 0xb255d2b8)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1b627c4d88b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe95cb252)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 13 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1a23346288d)) (.fork (leaf 0xe61ac33863) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023fc60881)) (.fork (leaf 0x1422744d895) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1ee1dc33837) (leaf 0x139842))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb5563234)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ea3646a895)) (.fork (leaf 0x1da1b435865) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xea1cc1a833)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13625c49883) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xd4da2246)) (leaf 0x3783f0600bd1682b04e03c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1a233c66891)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e6394718a3)) (.fork (leaf 0x15623c45883) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11f88e)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1358ba))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x14227c4e89b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x110197) (leaf 0x146685286))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xe0dba24c)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 10 4 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1a233c6388f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x7506a)) (.fork (leaf 0x17a2744681d) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ba3344e85d)) (.fork (leaf 0x12622c41803) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11d80a)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ee3646b897)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xde1ac33863)) (.fork (leaf 0x1762bc5588b) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1e638c59873)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xdbdb035e)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d21e434867) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xbe16c0f81b)) (.fork (leaf 0x14227448821) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e23a4728a9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe615429813) (leaf 0xcd593242)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be3746d85b)) (.fork (leaf 0xf21d42a835) (leaf 0x11862926c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1be36c678cb)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x13e2744d81b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xe65c5250)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 12 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1ca1d432863) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x4f01e)) (.fork (leaf 0x1422744a81d) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb956b236)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1da1b42682d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xea1942a845)) (.fork (leaf 0x1622a452889) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x16a2744a893) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd85a9248)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1a233464851)) (.fork (leaf 0xd219c32849) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xea1541a815)) (.fork (leaf 0x1822844f899) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x19a2744680d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe214426811) (leaf 0x120890)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1f23646b859)) (.fork (leaf 0xfa1d439835) (leaf 0x11562326a))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ea3cc5a8b3)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1181f5)) (.fork (leaf 0x1722844c889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xe35bf37c)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 2 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xd219c31827) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x11620c05803)) (.fork (leaf 0x14227c4d897) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19224444809) (leaf 0x12be50278))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x11e88c)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1e61dc39853) (leaf 0x110619430))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1be33c4f88f)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16e27c4b893) (leaf 0x1438d6))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12689c)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e635c698c3)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xee19c1b827)) (.fork (leaf 0x1c629c51883) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1a224446889) (leaf 0x140850))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xd159b244)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1b634c6585b)) (.fork (leaf 0xf21dc39837) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xb155b2b4)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1b627c4d893) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x129822)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 9 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1da3446684d)) (.fork (leaf 0xe619c31843) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x720d419815) (leaf 0x85)) (.fork (leaf 0x17a2744d81d) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021e43a869) (leaf 0x12263d272))) (.fork (.fork (leaf 0xa212422809) (leaf 0x11b806)) (leaf 0x1722d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1da1b43584d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1722dc1c837)) (.fork (leaf 0x15229c52889) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd65a5348)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c234467851)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xbe13c0f80f)) (.fork (leaf 0x14227c4e891) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1da394718a5)) (.fork (leaf 0x19a2444688b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xe214426849) (leaf 0xc758730c)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1c23646b899)) (.fork (leaf 0xf21d439855) (leaf 0x11462126a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x17e2dc578a7)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b22644b889) (leaf 0x147e88288))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xe25bd24e)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x19e32c6388f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2402803004003004)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1c237c6789f)) (.fork (leaf 0x18624c41803) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc05792f0)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ae34c63897)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x134838))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023f44087d)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ae2644b893) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xdcdb2362)) (leaf 0x2023045c8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1b635c698c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x7a0d416825)) (.fork (leaf 0x16629451883) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23a472869)) (.fork (leaf 0x16224447889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xcf597242)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xea1942a835) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ee3cc6b8d3)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1b62744d88b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xe75c7250)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 12 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(inc h 8 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 15 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ca1d436865) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x6a054)) (.fork (leaf 0x17a2744a88d) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ba3546689d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x125e44274))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xbc5712e0)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfe1bc35867) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xea1cc2a853)) (.fork (leaf 0x1d22c454889) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f63cc71873)) (.fork (leaf 0x1aa2744c895) (leaf 0x142854))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x12581a)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21a433829) (leaf 0x130830))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1c22844f891) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19e2bc4888f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xcb58f240)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f23646a8c9)) (.fork (leaf 0xea1cc2a835) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1da394668c5)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x13e2744d893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xe45c1380)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 14 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xee1bc33863) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x12222408809)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1be35c6785f)) (.fork (leaf 0x11e23445883) (leaf 0x12de54278))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc3d802fe)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1e61cc29833) (leaf 0x11161b434))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ea3545a895)) (.fork (leaf 0x1de2fc578a7) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ae27c4b817) (leaf 0x145683286))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xdfdb824c)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e636c69893)) (.fork (leaf 0xe21b43582d) (leaf 0x106605262))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de33c5786f)) (.fork (leaf 0x340580a012223846010) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xd2d9e33a)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b632c4d85b)) (.fork (leaf 0xee1cc33837) (leaf 0x11e635270))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb355f2bc)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x2023f47a8bd)) (.fork (leaf 0x17627c4d81b) (leaf 0x14785e))) (.fork (.fork (leaf 0xd619431843) (leaf 0xea5cd252)) (leaf 0x19a32c6284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 16 5 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1da3346584d)) (.fork (leaf 0xe619431823) (leaf 0x12a824))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023fc70881)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1dc33837) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x101147) (leaf 0xb4d62234)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b235462895)) (.fork (leaf 0xda1ac3282d) (leaf 0x1328b4))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x7a0ec1a833)) (.fork (leaf 0x15e2a4538a3) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x2023c4688b1)) (.fork (leaf 0x16625449883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xd45a1246)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e2344678cd)) (.fork (leaf 0xde19c23827) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x19222424809)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e6394718c3)) (.fork (leaf 0x13623c45883) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x11f80e)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13583a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2bc4782f) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x145e84506))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe05b9370)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a233c6588f)) (.fork (leaf 0x1ca19422825) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x73066)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3746689d)) (.fork (leaf 0x20220430841) (leaf 0x13b846))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xbdd742e6)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b235c63897)) (.fork (leaf 0x1de1bc35867) (leaf 0x10d613424))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xda1ac32863)) (.fork (leaf 0x1762bc558a3) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1e638c69873)) (.fork (leaf 0x1aa2744a815) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xdbdb024a)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21a433829) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1422744c821) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e23a4728c9)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x121892)) (leaf 0x1f62ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b23544c859)) (.fork (leaf 0xf21d432835) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1a233c668cb)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xe5dc4250)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 15 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ba3344684d)) (.fork (leaf 0xe61ac31823) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x4e01c)) (.fork (leaf 0x17a2844e895) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ba36c6685d)) (.fork (leaf 0x104a07) (leaf 0x13a844))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb8d6a236)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfa1b42682d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xda19426845)) (.fork (leaf 0x1d22a453889) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f63dc79873)) (.fork (leaf 0x1aa2644a893) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xd7da8248)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21a433865) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x13a2540e815)) (.fork (leaf 0x14227c4e821) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x19a2744888d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x120810)) (leaf 0x1f62fc5d89b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1f23646b899)) (.fork (leaf 0xfa1d439855) (leaf 0x114e22442))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x17a2ec5a8b3)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x1b22644a889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe35bf24e)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 2 4 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xee1a433863) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x15224444809) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x11e80c)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1e61dc39863) (leaf 0x110619268))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1de2bc558a7) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x143856))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12681c)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b635c69853)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x131832))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x7e0dc17827)) (.fork (leaf 0x16629c51883) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16224446889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xea15429845) (leaf 0xd0d9a244)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1be36c4d85b)) (.fork (leaf 0xf21dc39867) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xb0d5a2b2)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1fe3ec798db)) (.fork (leaf 0x17627c4d893) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe7dc838e)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 9 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba3446684d)) (.fork (leaf 0x1c61ac33863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x720d419825) (leaf 0x5)) (.fork (leaf 0x13a26c4681d) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021e43b859) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb6d66234)) (leaf 0x1722d452835)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ba3544a855)) (.fork (leaf 0xda1ac2682d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1722d41c835)) (.fork (leaf 0x16e2bc53827) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1a626c49883) (leaf 0x141852))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd5da4346)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1c234467891)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xda1341680d)) (.fork (leaf 0x14227c4e899) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1d2394718c5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13e84c))) (.fork (.fork (leaf 0xc214426849) (leaf 0xc758723e)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf21d439865) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f636c5d89b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1722644b889) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x12789e)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 1 7 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1de33c658c7)) (.fork (leaf 0x390360680ca18822024) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x610a212422843084)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c237c6b89f)) (.fork (leaf 0x14624c41803) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xbfd782ee)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1021c437851) (leaf 0x10e615428))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023e440879)) (.fork (leaf 0x1622bc5388f) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16e2644b893) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xdcdb224a)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e635469893)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x14227c1081f)) (.fork (leaf 0x14e29451883) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23a4728a9)) (.fork (leaf 0x14224447889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xced96242)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1f63746d85b)) (.fork (leaf 0xfa1d42a835) (leaf 0x1378be))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3cc6a8d3)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762744d88b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xe6dc638a)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 12 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 8 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 15 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xda1a432825) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x6604c)) (.fork (leaf 0x1ba2844e81d) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021fc2f83f) (leaf 0x125643484))) (.fork (.fork (leaf 0xba14426845) (leaf 0xbbd702de)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b235c69897)) (.fork (leaf 0xe21bc3582f) (leaf 0x10c611266))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xba16c2a853)) (.fork (leaf 0x1722c454889) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f63cc718b3)) (.fork (leaf 0x16a2744c895) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xd9dac248)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21a433849) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x4207c0e81b)) (.fork (leaf 0x1822844f891) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19e27c4888f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xb615429843) (leaf 0xcad8e240)) (leaf 0x1f62ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c23646a899)) (.fork (leaf 0x1ea1d439865) (leaf 0x1368bc))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ba354668c5)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe45c124e)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 14 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xde1a433827) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x18620c21803)) (.fork (leaf 0x1be27c4b81f) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1be35c6789f)) (.fork (leaf 0x1922a444809) (leaf 0x12d653278))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc357f2fc)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1e61cc31833) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ba3544e895)) (.fork (leaf 0x17e2bc5388f) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x144e82502))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xdf5b736c)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e636c698c3)) (.fork (leaf 0xe21b43584d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x7e0ec1782b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1a22c448889) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xd259d338)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1f636c6585b)) (.fork (leaf 0xfe1dc39837) (leaf 0x11de34270))) (.fork (.fork (leaf 0xce12423843) (leaf 0xb2d5e2ba)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x110a1f)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe9dcc252)) (leaf 0x1ba334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 16 4 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1da374688cd)) (.fork (leaf 0xd619c31843) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x2023f470881)) (.fork (leaf 0x1422744d81d) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0x1398c2))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb5d64234)) (leaf 0x16a2cc4a835)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b23544a855)) (.fork (leaf 0xfa1b43584d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee3d479873)) (.fork (leaf 0x16625c49883) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd55a3246)) (leaf 0x1171bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a233c66851)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xba1340e80d)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1da3a4728e3)) (.fork (leaf 0x15626c45883) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc658523e)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1b235c6a899)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x10413f) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13225c4a889) (leaf 0x146685508))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe0dba372)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 1 5 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 10 5 (by decide))⟩,(bitC h 29 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 13 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1a233c6384f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x79072)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x14622c41803) (leaf 0x128649276))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x11d88a)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be35c698c7)) (.fork (leaf 0xde1ac2782f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xee1cc33863)) (.fork (leaf 0x1762bc5582b) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xdc5b124a)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b635469893)) (.fork (leaf 0x1d21a433849) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1822844e821) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e23a472869)) (.fork (leaf 0x19e2bc4780f) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xcdd94242)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f63746d8d3)) (.fork (leaf 0xfa1d432855) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1b235c6a8d3)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1762744d893) (leaf 0x14c691520))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xe65c5388)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 12 5 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ca19431825) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x5b036)) (.fork (leaf 0x1422744681d) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c23746a89d)) (.fork (leaf 0x1021fc3b83f) (leaf 0x124e42274))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb9d6c236)) (leaf 0x1722dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe21bc35867) (leaf 0x133836))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xde19c27847)) (.fork (leaf 0x1722a452889) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1aa2744a893) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xd8daa248)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a233448851)) (.fork (leaf 0xd219c32829) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1c22844f899) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea394628a5)) (.fork (leaf 0x15e2444788b) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xc9d8c240)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1b235c4c859)) (.fork (leaf 0xea1cc32855) (leaf 0x115623444))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x17e2ec5b8b3)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1b22844c889) (leaf 0x14968b288))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xe3dc024e)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 14 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xee1bc34867) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x12620c09803)) (.fork (leaf 0x1be2844f897) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be36c6789f)) (.fork (leaf 0x15226444809) (leaf 0x12c651278))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xc2d7e23c)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1e61dc39833) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1de33c5788f)) (.fork (leaf 0x1de2fc578ab) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x144681286))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xdedb624c)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e635c69893)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x105603262))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1c62ac51883) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1da3946686d)) (.fork (leaf 0x16228448889) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xd1d9c244)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1f636c6985b)) (.fork (leaf 0xf21dc33837) (leaf 0x138840))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xb1d5c2b6)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x17627c4d88b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1298a2)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 13 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 9 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ba3346284d)) (.fork (leaf 0xe619c31823) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x7)) (.fork (leaf 0x1ba2744d81d) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb7d68236)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1b43282d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x20230440841)) (.fork (leaf 0x1622a453889) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x13a2644a893) (leaf 0x13d673282))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x124818)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1e234467851)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x7a0d40e815)) (.fork (leaf 0x1822844f89d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ea39471865)) (.fork (leaf 0x19a2744688b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xc7d8830e)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1c23646b859)) (.fork (leaf 0xf21d439835) (leaf 0x114621440))) (.fork (.fork (leaf 0xa611421803) (leaf 0x17e2ec578ab)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1422644a889) (leaf 0x148689288))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe2dbe24e)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 2 2 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1be33c6588f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x640a813024043084)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x18628c41803) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xc0d7a2f2)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1348b8))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1de2c45782f) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e27c4c897) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xdd5b324a)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xda19416825)) (.fork (leaf 0x1c629451883) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1d239464869)) (.fork (leaf 0x1a224447889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x101153) (leaf 0x122814)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1be36c6985b)) (.fork (leaf 0x1ea1d432855) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1f63cc6d8d3)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xe75c738c)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 12 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(pinD h 9 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 15 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xda19422825) (leaf 0x12c828))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x6b056)) (.fork (leaf 0x13a2544681d) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba3546685d)) (.fork (leaf 0x2022043c841) (leaf 0x126645274))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xbcd722e2)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1be3646b897)) (.fork (leaf 0xde1ac3384f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x20238440861)) (.fork (leaf 0x1d22e454889) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f63cc69873)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x12589a)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ae35469893)) (.fork (leaf 0x1d21c434867) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xba16c0e81b)) (.fork (leaf 0x14227c48821) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x15e27c4788b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xb615429813) (leaf 0xcbd9031e)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b235464859)) (.fork (leaf 0x1ea1d439835) (leaf 0x11762726c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ea3946a8c5)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13e2744d88b) (leaf 0x1458da))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x128820)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 3 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1a233c668c9)) (.fork (leaf 0xee1bc33847) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1322240c809)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1be35c4f85f)) (.fork (leaf 0x13623445883) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc4581300)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x15e29c4782f) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x145683504))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xdfdb836e)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ba35469855)) (.fork (leaf 0xfa1b435865) (leaf 0x106e06262))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x2023c4778e9)) (.fork (leaf 0x12e25449883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x123816)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1ee1dc39867) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x11a804)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1478de))) (.fork (.fork (leaf 0xd619431823) (leaf 0xeadce252)) (leaf 0x1da374668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 16 6 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17a42c643738df6289a1b7c2830a1d0d962df8a1e86c7091c1a087d310750d862d28a1c86bf2884213842f00da1154122435d8942128c362435b916607bc45c435793be1c7a1a9ca270de627044d44349851601dc070434794320a2c0fa827c868b289c4d78aef13550d06422883f048d0cfe202833d89fa12fa197c8c3065d0cee484890314650cde1e183a906670d9c1b4824083ff07fc449832f918e091a196c4fd09fe1c92193c5a50b420394190c11b023a091218fc85b10be090a18ec3e5143e230c45e41ff943a223c0ff889286373aec76542998532344218cc2991a1d0c5e14c8d0c862b0a6468543138532342207ec0fd18550c4607e8c28861f03f4613430d81fa3092185c0fd18450a461488c1c86130a4460d430785223062182c291182d0c0e1488c14852b0a546004301852a2ffa17ec29517f90be614a8bfa85ef0a545fc42f580162fc2179c2d317310bc61698b9685df0b4c5ca42ed85a62e4a175c0cb16ed0b361668b6685cf0b345b242cf859e2d6216bc2cf16ad0a8e5a482d705462cea172c2d7166d0b8650685a6809f283c02742d585e21f3c51042d190ba287a160c6cf156e1b3215fc65b0cba28ca156c11314290a6668280011a0d0a5e2d18a1c852b2fd412e8bf685233044609868a81fb307c1328c2081db2f845ef8a691769033e5e480ed1795002e0058bdb17922f2c07e800b056e0b4c5ed80cf17122e645d5800b05a6032c5ed80cf17ba2f045e18bb5174e2e5c1708b8681fb2e745338b9e819f2f2c5e48b7f14b22e02005c2e5019e0b4c5cd82b7171a0b445be82cd16da03f414a829705320ab4148800b1d923b1c57e400b80162c2a148c29116310ab615f8b2285330ab4598429785322d0214ac29516a103f61608b5e819f0b4c15b80cb059a0b3c5d78bb1173a2e7c5cc8b8917162dfc5c08b7916ce2d6407e82a3052e2ce459d8b351652033c59340fd96922d0c5a280fd05a90b9616982b701962f145e38bb505ba2eac5cc8b8b05c32ddc5b78a5316e10b765da8b9d14c22e7a16bc2d7164a092459342d7852e2ca216ac63914290b4e5c7826117210ade06582d116f5032e16982d5056e0a8c14b8b4b169a2d1459c8b3b166a2ca40658b2685ab0b3c5ad42d3859a2da2168c2d1059e0b045ae42d1859a2daa167cb5300062d52166cb6104b22d8a160c295056e2d3a14ac299052a2cfa14cc2ad05322cba156c2bf055a2c8215fc2bf05823b1c7628afa8583002c58442bf85222c5a15bc29505462cf214ac299052a2cb214cc2ad05322c7a156c2ad056e3b147618af8856f002c58342ad85222c52151c295052e2caa14ac299052a2c7214cc29905463b0c7608af68547002c582429985222c4a14bc29516360a5c14c8ebf1d7a2bca14cc00b16010a5e1488b0e852b0a5414b8ec11d7e2bd214bc00b16050a565888291941e2c32005ca0b15fd00260048aaf00150a360048aad00150a0e0048aab001509be0048aa9001509b60048a9f0015001e0048a8f001500160028a43000d09960028a41000d09860028a3f000d000e0028a3d000d00060008a3b000509760008a39000509660008a37000509260008a350005091e5088a0d145d09165078a0b1459090e5068a11145509065058a0f145108fe0058a09001108d60058a05001108c64fe800a845f279c00542199306002a10ac9810015084e3f3800684231f9400341ff8fc2001a0fec7df000d07be3ee800683b31f6c00341d58fb2001a0e8c7b7000507363da800283931ecc00141c38f62000a0dac7ad001506c63d3800a835b1a7c00341ab8d3a001a0d4c69b000d069634c800683471a5c003419b8d2a001a0cbc693000d061e348800683071a3c00341818d1a001a0bfc679000505f633b800282f719d400141798ce6000a0bbc66b000505d62ec800682e7175c00341718baa001a0b7c5d3000d05b62e8800682cf173c00341658b9a001a0b0c5cb000d055e2e48006829f171c003414b8b0e000a0a3c585000505162c18002827b1604001413b8afe000a099c57b000d04c62bc8006825f15dc003412d8aea001a095c573000d04a62b88006824f15bc00341258ada001a083c56b000d04162b480068203152400140ff8a8e000a075c543000503662a08002819f14fc00140cb8a7a000a064c0070a760012061c0070a720012053c0070a6e0012052c0070a6a0012051c0070a660012050c0070a62001204fc0030a5e000204ec0030a5a000204dc0030a56000204cc0030a52000204bc0030a4e000204ac0030a4a0002049c0090a3e002a046c51b0011022e28b800881130fbc004408786220012041c30d00090206185800480ff0c14002407b85ae000203cc2cf000101d6166800080e705fc002406d82f60012035c177000901a60b9800480cf051c0004065814e0012031c0a500090186051800480bf0284002405d813e001202dc09d0009016604c800480af025c0024055812a0012029c06d0001013603480008097018c002404580c20012021c05d0009010602d8004807f0164002403d80aa001201cc0530009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x11bc51245d984ba19ea165c00705950ca61948a1a864b0c9450d45d788ea28922eac8151435174e4b08a208ba3205c50d45cf851a27fa2e6c81b1435172e45c8a1e8b9322cc50f45c79356289a2e0c9af144d16fe0048a008b7b269c51345ad8ee628622d3c959144116964d68a268b4726a4513411182222852260c4c1144d166e13e8a1884ff09fc50c458f8c8628522c5c2590b1916263238a148b0f18f450a45858c8a28522c1c63f142916063ba8a188a3b190450a44618ede286222dc76b14310bf6004851c85df116c2308a30859f0bf41778be917d62f845ef80ed02462f245e78bb9059e14b65ce80bf173d0bbe1778bc90b0614b42c082cf17762e84176804b09ee0b9c16b853905ca2ccc5248b348b070bbc5e4852d176a2ee41678581973a02cc5cf457f83ce0acc140457b94321db456787708af3031406082408aef0f2448383aa8aeb0ffc1204115822a28522a5c2490fe2158c2a5457391b623845194571808a09122b7c473144914e629c8b4685df0bbc5e9449b89363a3a299c49b1d1914b61778bd489ef14cc5b9404b8a5a2e0a019ca1b0066012c192432b84a2093c50d824505d213dc195456d943a1f2448f888e8ad7206450d4569845229c41164551943a0f0c1e48a1b0a931f2444b43439aea0d0c6bb4547995a1cd465745459b9223246e54543903a00da041ca1b0646020c19245418dbe078c1238005048914fe675829519d114f665d8cad195e2a3229dcd75108e35da294c3a714be0ec2251c0dd14b6036a224c7970ed50f2e2fd876a867b128c51142f5868214a412342f1918a230451942eb90ba218416ec33d144d0b4e0728a4701c10af64d6885d14390ade2dd8356852b1e6c50c82bd0f422852104ca19051e09e2103c209040e0902148c5bb0c7903f61e58a2681d3064413c40d18892288a067c2490a95032e43388630485002e29d853d01fa0a441668c0f052a0bc4175800b01960adc1698bf117be2fcc5ce82dd019e2e745ef8b6f01a1033e5bb8b8b019e2e7c5ce8be117be2dfc5c080e90c6a2852067cb99170e2e5c5d68bc1019e2f5a175c2eb174e0bd40768bbc85e30bd407682f117822f640058bf28a7b065461c453b98763122180c195186d0b36180853b05de2f6416682f1178514ee5f782ef17a62f245e58bed17c229ac5ef42ef859a2efc5de82dd059f0a8c5d142cd85460bac5d442a385de14ec29e82cd059e14e4151453d8a662dd229dc52d170914e65a18567168914de67b800719f10f9669880051a650f3e1e78a151bfa0f946ff43cf9bfa0f3c6ff4495892a14dc5108e6112ee397a24aca1b1cbe125473045379cbe1214730449b89363a2c26d8e888937126c51345359d560a3475642f39d66002475a42f185d62eb4179852d056e2e22175c2f10a6a14cc17545358a5a2e1a299cb6f010a2dc20cacc2d185e06545124531943e348c3eb8d248a5f32b41348cae8a5b2dfc1b28b808a5735bc6c18d851aea35dc6b48a991ac114a63e1881e8a4f246c48a8a328a4b136c4c384c684271cc4397834083fb28843e3896103fa084c41a45238bba177c1214171942a16bc31f81710e49117e721845f1c89148636481830266091a28fca1502ca05cc31f4359911a28720f2c1e51461060e36281830d910d3e1ac834f0489146e3ce86890d89136e26d84df89be2882261c4c3144d14663cb863c830306040cd86c689bf26fc26f8a268a2f285432081570a23193412344f7943609341278253048a0d2c27b8a308a1f07a40f582408a1b031c1d5450b8efa1e0401a80de8a032894245818d08d913fe01a80e689ef286c23d834d065513be0588a1489db288424183fd084d13ae21484e788aa115c12240b5816a02e412044e58826104412044e188fa122451844dd943a1f2448388651376134a26bca1d11262b7c44a4157942a19040ab863c89a7223c50e44cd92b6288225dc251048912de46f88e3048d12ce36c8a32895f089c527822a890b121451244ad88da2892255ca2108ae0564216406980d20912254c6f90dee12963f9824289373a2474589c3143912663a08a32892722dc50f44798c261922235cc6318f109566568255195d118e49b890088bb2ad432344478f86091a08bc1171429110e5128405093e107221ec897143910e65128405086b128420e4433917a2b0c45d44258d121c7a13cc2791431108e512846b154611ba1dfca25093e0efa20ec46b14490fe60a781670c850fce739826f1ce90fc64fa8a0087df053c0b3864887db2a1c13c4119823228521f5c2470f86225a089ca1514ae044a1f0c9ab15b226c21eecd991b5d0f66704826d1c150f4674a83d087ab1f2451043d39276287a1cac3951d3d0f461ca8e9c879f24fc50f43cb898e2a1425f43c18782190a13dca1904f62a0c13b43c1956619121dfc3f508d50ef62ee858c87771f4c45d43b79c86116472243b592fa11aa1cdc83d156e20ea1ccca1b102e2b8c40a439791a628ca1cace9905063a6a1c6c38d14290e4e3ff8807106d0e46382870304850e0e43b8382871f1dbc56c8774871b18f4562863e87171d041c0438982ea091a1c3c7010dfe090a1c2c68904850e0e43a8242870321044218a3286ff05cc123437d8faa20ca1bdc83515c620ca1bcc1a906810dde13d8a1883ff07fc50e427784ee28621bac87d0e02) (ReplayFast.packedGroup 6 0x286c245803506451d4e39387250d0e16bc1a04751805e04fc06f474d837629bc0e0474b831210d239ec33d093e20ca360c40b0e6d050e1a0873d0d8105060a1814114611d26353819108b5136e4dd8a2709b607b426147478b5e192c3244745891605743a2819303711d16245815d05c61cd40dc47418a9e033a39dc6a50d46090a39bc6a708d91cd60c6824085630ac41404713906620dc0ec852086530c9454983288e2328742cc89cf0deb28743e486b485eb0bd450d46f388160fd42028a21137a168a2bac46d14fa175a207c3fd0ae9080e10282030481103614d807701b90a9e14782a70c09073e207840d0481072e0e081cb039e0912378c29b02a206e2372c5f30b151b4648f8a1c8d97241c50e46c39286251412146c187021cdc1a046bf92861ae63ea861a8d6f243450e42d585aa1f2c50d46b5943a241c26946af94321a94301845a8d5b389471b43159c3237d418a46619b9e3782182c3051b7d19766d18dbe8cb7368c6dc46519af63642173c2e71ac9193e6a88d648a6f35446b545318a6e14c2323ccb3199119166598cce8c87144c64e4641990e327229fcc8719450c2e1858c7887cb30fc62a4195832a313a189cc3f189d0c1618286611b490c16182865d1b250c16182865b1af90c16173853f1acd0b9e1f282e7060a0c4c68d43e587ca354a173c5c505ce194467045c58a82193c66545418a6a191c65a45358a26191464f45138a26190c64445138616190463d430b86060c2c6324303832a0c0c628419585ee065462043e78c6e0f9a284c6d703b6150224dca190d4a1e5c2fb876a877b21dc2ca82590dea16dc1de44958f4a1e1a164c9fb0b89014616480508613144c28442c78a260b1a151c2a306110b5e1518bcf05ae14d45f342f785460bdc24a8bd087e70fcc24d46638cc6126a333c3f30ccd1aae33186668d53390472846a19c7e394234fce411c9d1a7671f8e4e8d37387c71846999c3e38ba34bcded06311a566e28ddc8d27371c6ed46919b8a376a347cd991b611a366cd8dae8d0b35c46c3467b9ae6361a33ccd711b1119de6b98d888ceb0c3c6ae429999aa0a62339ccd7053119c66558cbe8cdf32a465f466d99563302335cc811925002e0058c708623002c6374309979e0bda151c30905462e92184cba117750bce75082f286033a8475342cd859a3162172c2cd18ad002e166800b18b50b3e1728c42859b19ac180831106120b3c1668c0c8cd70b94623466985ca3112179cea505e50e5674b839489373a1c24d46679d0a126a299ce830a651996740853287e739741f946639cb60fca29cce590a7113de72b853887b3395427b43199bf60c6218bcdf9062d0f3e6fb83d9079e380a1ecc3d91c1d19866c7865d9af2196e6b1853f87ca353a187cd21061d0c3668f830c860f347418345319a320c121f2c3130a7e0f9468b85311a4d0f961f28d348a7f34fc6a0429999ce0a6217ccce505f10bb667182ec8a6f337c17343138ca20c4c29b8cdd0a7e33b229bc53719f51946663864f9962191e64d8645990a190e63b864198c20c2e6268303832a30f217bcbe505ad065629a819506160c0c6038be305ed06560ca8c308a6b2f3424acba1176d012e59a804a86372ccc02542f386360bcc29a8eb085e70bcc75c431b8636125429a8eae892b0bcc75b43f387e639c424a8e6687e70fcc73d45398a7239bc24a8e648a730fcc73c44f789ee39b424a8e6289ef0fcc73b431986320f3c703431987b2384a18bc317079e381218bc3d91c210c5618a83cf1c010c561ec8e0c861f0c3c18a85311a5d0c561f28d3c861f34fc6a4430d861a0c3c2988d2c861f0f9469d430d9a7e351a183c307061a14c4695430d87ca34e2183cd3f1a890c1618283070a6234a2183c3e51a6d0c1669f8d4285330a64182853f19e90c1629b8d0285f30c6417c853f19e50be629b8d0085db0c5c176853f19e10bb629b8cfe85cf0c54173853f19dd0b9e29b8cfc85cb0b9418782cf18160c1a172c19518690b5e16b830d060a0be460442d7832a30ca025c2ed009613dc17382d705ca14e2205c40b144518fe734833d1cd518f64a2867f0de6176231ccdf3078a37c231bc93d143d12ce46288c109660cba15ec4d909e20af231ac4fd144518ce50c81910411163650e89bb0aa10fc612c85930b1901be12c807700dd0f2e50c87970795024612c80ab012201ba1d7c92f127a24ec27783ae801300241f8463184b20ef21bac25906e90b1614a82c48c5f289c4de894313510cfe19f8a268c5b1b5c0ed8be117be19642a0813884fb286413c8a7b04f906f60dd8a6d037913162628a268227044c08b43f987f228521adc35b143d0e3e1c78a1881530984054462b898a289a25fc4bf144d131e2638a26888b11145114629800e1eba30dc0010f7109be13789848c2f25745104283850627aa309c0050fd5145614685148c0b1dc450c45db84c2176a2ffc895143917f645a8a1e8bf322f450f45f19122287216cc00105b1170e1b28a110b8517b64498a1c8afb000c2be426d84da25022f4c81f1435179640e8a1a884f109c510414984ba05222efc2650d41177612c806e86470c8c50d402584920092217c42f144110ae2158a20885310a4510442d885a2882227c44f144511362268a228897112c511447388e62892236c46d144911c62388a2488df))) (q (ReplayFast.packedGroup 6 0x1a60df804100d126663c9871e86570cac50d49938916264a4cbc8b7000609124bfc97f14310cae19480310655264e01a81b89323232450f498b82aa08924c3c151130b0a6c1124983852a1c9a4c0c5b90e7525fe3c886ae8f031e040dd49779ac235fc6c0853b1a9a193a108c5e9025a084412349718da2240c48e8a1c8beb17d43ba4505944e141450f886f0b4925b606e805b01bd258650c80bd1125076e62e8c5f03b6078c12245118c9614424afc1b900d606ea4aeca150a3a2afc2c2495b8d1603424acc5650a39058e08f8121146105360a681630291255e3f78a1a923303b417b88b31791237e26c888a84eb099412340b384ea1604059489792f2210c40a480d943a225c2f847d9943217bc4fc857a8c7f18fc71e86a912321f62185c5e10b01012e4068c4b00962ed461d830a901f18fc40746978c7e1f62331c63f0cc518e631c8696862b237c31c831487b318fc1ec43cf8c720f3a334c80d0cd114c64058530860f202c1834541901a012c2a08cce861b202c1864675901619d2167c80d059d0b3640682cc85cf012c406880b05cd190e406804b0c8514d6406804b0a690656025880d03291716406804b0b892556025880d0a8233224a9c80d00960c2a181c80d00960c0a17bc80d00960bda076c80d009603b2289c80d0096144c651466b801619aa182c80d1016012c18246ab8c7e1aaa1f9c63f07e5199e31f86668a7318fc29c44f78c7e13da34dc8df0d351a6646f8698862f18e418b43198c7237bc18c495191be386a491c8df1c39140e2f385eb04850f8e49185ce85fb02c41dc80e08587140c24e83e305860bf24a5c11d005e03920b5c16b029101060dc8041037d11262248a1892830fd4511493f8322289249eca1d048621a43de84d2926b06740cf82408a2f285405285590a2d038e0718a4501c124b62f88adb0bd921a6434886b048524ae6568267195d249e51386fb13be16f2492c5b3092509f650c828b04f924865f0865317bd24667268e351c71245e72188b71c89166e50c82b3015e166a489c48b032224362368909954a11ba16ac92f12010a5e16a829709a5241604284d29207037c52780e290ff21fc50f48f580fa094411648ef868635a46a58d5491d313640fa84ae91cf1c84568871e91cb1fb43f8824291c702f4145827c862311a451142e5944226ec3e084cc80172034188800b03a6312a005c2e50015237e5128e150816385a406cc0302be301231fc63f1449202e4058a1c8c7318e44068a1a8f1b1e3450e48d78bea16d42c5405780ae015407048d58322234e24f847691a300a406e48cf893e1112465c029090622f60ae81b891771a1c36b86cc9173063c45648b792e225bc12348b59072060c1a048b397c2048c5ef48b1809222b2457c9df13ca131a456c02900490496092812f0b0522762c781070b0d1ec62d787b09137287416a85a109a5225e55d843c912b2854123855b0a2d18c62da86308caf28640cc82b904f512164bb8485144100b60168024871b28542dd838c830f061c36346558cae1954519480385ae200a449ca19051e06441bb4891944a0644447c48308d901ce03982448f8b286c1a082470f8a17a2446c33d106d222e27e84c88bf317243f285f902ca091a18dca1f13be16ec2e442d782ce053c2c142a3995a1cfc65740ed854603b416b404b863600dc02548899aaa35a2443ce4312e2391201fc0e1007e03720e9cc5d03a6317a0baca1f02e921fe46385b10b9521f67138e3890f71d0c123487380fa139a42bc30105e5215662e86df18bd214e6418c8a909f1a1c36681a90e512136343872703521b32425c15d0449211e26c84c8907732b43a18cae896f372425b8dca9063057421648278e4a061c38f481f8d0e1ca40d486c6903b10f40b784d290371ef430d481983e207cc1204817811e02a240ac83715c220e2409c55b106d204662e86d718bd203e5118e35076e1a7471d8e4b0fb114162828a228fbf1f7c50f480d9be21b446f9480b9a260b5468a41758b66172c0ba87248f9f114c3e748098e4a1ff639687fc900f159450a48038a3e17b21b0c3610b42037209ccbe117be04e409f82449003176412147ff848e0cbc3e988be8ffb1ccc51947fb9b82375a3f5cdd71bd11fa61b285828fcf127c2eb4129825204142c147e5943e1f4c2fc821110791f7e3ef87e3865e172a3f0c341048e1f4c41e47df943e2b0c2d987aa8fbb38ac71d8e4a8fb70f7c29447d98d5613dc1ca866506020f4417947d185de09123e7c45114611f3609381310b051f2e39882468f77322c65045758aea28923dcca1b108a157441b8a2503220ed23dbc56b15b617323dac5990b151ece51284a10ee50dfe50f8a150b76172c1ad837f0b1d1ec639887248f5f167c44c47ad8e6216cc39247a9942a24ec3d447ab943e0cbc12387d30bf11ea650a85bb0aca161a2cac5950b151e9e26681a50ba51e960d185a68a9b153406747a38d0e1cbc39347a1835a065c393479b8b122b0428e478f8f9204b62e8812d0bd10fae50e81ff065e167c1f5478d865e091c3e185fe8f0f28940c884ad944a120c256477b942a192c2d8858e8eef28743e489cf09a51dd62db858a8ee728940cc841c89e32874123832f0b3e17fa26fc4f109bd1dc650e859f0de91dbe50e89cf0ad91db605b80bb04811dae16a8a1c8eab) (q (ReplayFast.packedGroup 6 0x50428e4af7810a17c20afc15f02ba133257ac193031a0cca0dbca27080a279a074ca19051228640fa80e8807b00bc01e81b695e700dc01a85e495d728643be857a95cb2864377857a869f35d41a78d7695ab0bb465b8ccc94f7284471342f9943a168456a42ed90160bb214cc80b0cda329c14c8cbb0cea334434282f907ba25443488d6d145a360c34e8d9714f61a5a298c80b0a612b7e40582f88ce7202c3394adb90160a62173c80b05cd2b5650e89c109a52b4e0cb86c6911b127c4464ad1926e1c4a31ec6890c791fd650c86a3079512a63fa84a8933b21bc4ce4acf944a0fd4241847085630a2415847dd944e270442e85c68d1b35546b7852b0cee365c3468dab0d2237045168dd70d3a29143ee8696959b28840ad8457085927762a28db490a732ec29e854710a5260e1bb83ed1305220e51386fb13ea27742d2416f82de220c4408210958f119c18882448817102c5124ac5944a122c0c8846c957f213c561884c947f1fe451f4abb8f22283c12186890e512ae650f87d3118610ca55ac5650f2e060a559cd7510a235da558c255196d2abe7108e26955b28942458736932f0c444cb47a98f521e7450a4aab89aa1452554c7f90ac620ca246c48d090a286a551c01700220cca550ca1f118e053c2e547e7944a1f9c53c8442953f0294061878c90ff21fc3d54823904614824d5c9ab14392a760028246932f119c4cb4a9b80fa039a54cc5b70b0d26ae4d581fe952f286437d8a8e941b01f450647c7943a230c3e348cf919e288a129c253049a28c254ac7790f1616b2514c11b1451202e66d829f19b10b3640582cd14fe314a166c2cd18d529fe62e8c5f14fe312a3a0c5eb0e81197e49f87371431196614480c7032215fa0f4c6590cbe091a0b5c1e9081205aa549c03705360702365ca1b0d9617a24f0c5bb13c12a462dd889c951f28643c886a708b50bee17d82d8951b286c24082e306452a2e3eb82ff10652a1e3fa854c8fcf10143f340ad832602b2541c5f30bee090a540c5970b1517f650f85c915ce17f2054c637125e0ec202fc8fb0751016e31b893b074e031c50a405580b6017c02a80a894fb06641404a7b9b56392c6e08e3b1bae29144d84a7798760f946338c6903a629ce625831294d7286405e828f07db28641f683768bdb17b449683c5878a286a534ca190512206413c42b183ce0ac2466ca111ba637542a28db50cb502d650c828b016a09e21cbc8cd072d299e499863707551f5e3eb8a1e90f321e450f47c78f8e2032530ca19051602f413c4a5f942a24ec1c646579432031c32b4a5d995a098c6574a5b943209e4531827e8ce31e4c22d466d8ce219b46568caf194a2a3464b4a59944226f426649fd920e21944804923851607d4140469b89be26ec4f3469993f209e231cc6390d350c6618c869a860f0c6434c42ed85da0c1a405c2cd18d91a6e491869a879f248c716430f879e373c6f3430d861a202c1878d5e93f70c346ad4951861a35621e7c3cf12a10c5e6f583169163287c4f2441b813627f220cc419083627ea40bc021102d141627e8504861728643cb830a8a2f028c28b40ad815a22c24a0ca2512fa25042eb4913922628923a5c74b14491afe43a86be93a71bb42cc86e488eb0cf423a45438a86286a2fac4df13a5117e43885f484eb21241a7885104e90dbe7218e4508be0dba13bc277143124b64968a1c917302e445c45918dce16442d5858a8f6f1edc50d43298652286a170c08505c10f9633483e486eb165c2dc8374811f2854047811494af27042d24a5593be1692529c40708120902528c4090816101c1fa840504822884513824913760e1c2e343e99376289a028c05107d1293e36185c6949b101451144338866287a525c7c914352926240846c948f27e44804a459bd20c5a521c5650d8929063c88712947f158c3894a3d943e21744ef85ca947721745134a39817a039a51bc0bd01c128d609781070d9d100e0fa828b045110062008403048128be05e80e2945b18e434c4a2b80520392181c30312a611ac0e98c4a80b3287c2a28a1c80ab015402c8228945301f41694a178fee1fe45074a139ba628464a88de5079d0196507845a80bf017c032822880b7016c0308228941f1be437b8242941b008400f80190976205a505c021003e04e2504c5110c91281e3c98a148fd71fac18b4a058a76286a330cd75153235da18ac661062912963fa84a4906f24dc2b288369407285449b85869403286422d8ac70b5927fe3928acd0e45165637385b90b2927f618f87b493f7139c02ec22500ba08aa4f5cc970a8e27a66508cb692332ed448c47dd92461f7240bc321102d12ee12784ba93cf289c27e81ed0989278644e882706fd27462dc870106ad270e4368871048526fe2dc858a9323067c006802b08c90bbe08f812105de0c8229eccbd0a7a325c650427784fe297413b43c187822852232c241016a00921c4c2a31076091a1b7c46514610cae14781ba83c3209c39283890925036e4c8836e808b0cac2408a1a8087010c02280da83bb07740f08a30815702ac05682408067020c01982449373375c7258de91c760c5c4d8c9231c5526be0c68992935b1dfc4ba85ce93571674123444594461284222444d94461284226446788ce288a4d4c6030c02090a4d3c0850d69268e1b285c893431bec4cec9df1365) (ReplayFast.packedGroup 6 0x9a412f816317612f4614d884a933316ec4cc4bcf89b213024a9cdd71b6637023dac79311390ac62dc87b4830b0614158453192a614c25e6c253044d2f1e65b86448fd7370c3f5434b869612ea2a0cdb31b79145e50a80a50a2d0bb62a082ec8853137c214440189b210042604bc594320a240fa827e978705b44964b7196e22a7a425c4d910952f0646385fe977f11ac29f4bbd925e2aa24bbc6a912ed2d060f4890294ef29dc59e4b279b022d02537c5e10f262e922d5c7911401062e147818b164d13462a38cb6891f0d0441b445788d6115c62f442f97c22f7c2d58138885328842178a6f08510a9624784d1078e0a9428a4671950619c24e9c5b513a52a0654082429777270451344579876115a5dcc00503d12ede1e78e3a850b0a1414049779c961a5a48ccd751aee2acc48c4661968219844bb4209943202f41044bb39ad22e6a503cbb30162281a5d9c0bf017a116a5d8c2fd14612ebe4f58255196d06e601a81b88c5b0994122445788d60c0c3168c5c85df115c1778872975b058c4814bab9bae369c5228dbd0632284c31f4ba999a22b7a5d3ce43158e39125d2c6e30efa18125d1c3f709ce10c2586c15d16192e866338b3c973f21541c44b9d8a12317a46bc59911ad2e6e6bf8b40865700d419545ab84ca07a21f8c5ab07e1010e021824486970d2c129452d859e0b3459f8c9104ce283c646852d062611aa5ccc1f903f60902296c0ed0a5a18c45e54b1f806e00d42e848d78dce235a536c91d163d26e659d8a2d1b561a746e089b8844f089c53682288533330c14c4b9788d632325cac79714852e4e23586409723213417a453393d632dc235892b03b50f4629983d0961f2c3c3284b8f9aae35a25c6c6410c8d2e2e6bf8b411b4d2d364dd8b4c971316245c3c00507112e1662e8c5f03b609845a449eb991a27aa4dcc9b90d2d2cb61768c8d199a27ae64b89eb19422cb25c1cdbd14252e064dd89b296ff33341764aab88d63234650429d853a2aaa2e2c5c50a612c7e1a08b1e96fb154c2b54b7b865e1f84123834115c2184e3e1861290e7240c017887301c52de63e489bb103922de72188b71c890f5e15083d715552dde057828b0afd2dd61218b738b6e274a1a1c3431a95225644a8a2096e32af41f54b6f878e145227ac4f516db133c31541ef8c9e19420eac1ef03aa10f25b5c6370aed2da6463892c96cf286c1e1832296cb1bf45104b6390921f4c41a4b6182aa0522538ca71144121fe50f893b10fd249650f88c712492d7637c8b5c84f307dc37d827905122862075c0eb0e252d7e2b1835c96bb16e45404b5b8b661c7a5acc32f0b3a135a5a5c55d1695033e2b180ce96af21643ef42a985520a0235cc7c10d71163e2d0858e8aab159c016c02d004a286c2aa891d0f9217425aac5970b6e1b925a9c0cd10312d460fc8b46969f30ec18148579ac2355c2958d69167625dc6d588568c63165c3184b4d8f92134a5a5c7c713552d2636b86df048d05ae0a8816a95831f0435f4589995a098c65745178a22145c2ac8ac10b11215e6e08b411bae369c42b4b4782a205225a2c105168704ac3644107820e04bc3644b1f8f6e154c17a4b1d87b60eaa37ec15d0df9061e0d481868077217450f4027804e00ea02dc92f00b52abe57383589233212412348579b7a29146e989b1142238ec7138e4b1c72199c72383950a72215c332c66507a1132e26584d11461203e3ea839a8dfb137c4dd84268a5b14b448c468d963a2c7c346463f963e0f3c31f880f155d0c0e37e852d06050a6658e8b1f0531012e29686fd0095255658f880e8d2f2c7c34b4651963a19422a0c52d0dfa1502347cb1d0d1d0f7658e83dc85cf14b437e82e68c8714b437e86428a6b14b437e8534832b14b40ca45c58a5a1bf42e249538a5a1bf44aa480b8a5a1bf44a940ed8a5a03b2235c6fd08d5144e37e852d0a2519ae37e866a80171bf40058c8119290c1658e86fd0a5a202c1824395963e0e521e8cb1f07a12d0658e8d94967f1bf463f4b3d8dfa31f259dcb1d1b2d2ce62a7854a8b1f24743bb443182ba1364218445d88ba163a2cac5030b2920be2ae882d105e2cde1978432807700ec0124b35944e131c54484c094cb0ea453283b08f971cbc3e54b3382a6052244ac15d09b2109a3bdca150bc224ec3bd88949663286c1e18754965f095464b48b7958e098445b4b2d9972320c3204b2b9376287252cc67f14b12ca612f8a308c8b19141764b27806a054c0dcc49103712c962da87f896471f2457e4b218cc2358258fce9111623a4a58eca1d1b16287c4308d8c84cf329c29e426384ce098c1224b1b943a1f0c57446fd98e607dc63a4575944a122c2ba41f783ee286437e4b19817a0f0c1d44b178c6e14a2538c42f14e210aa58ac6d1143529ee71c8dd314f52c4e4d88e3a8ff31fdc3fc824296230cec21e473583261cd2587c64f0c8f191c2984b0d89b208aa159c2b303220a3c057828091eb057447a4b0b87f6136441848f5853623d2584c3df01620eaa237c48d08dd2c1e12189c30c352c161b583a6960721a450e42f78a5a0bdc48c4ab1991a32845584b0192a235b2574ca1d123a16841ac48319442120c4184921943a0d6457485f085ef0bdc076892117952bfe50e83ab074e247c43c843c8f0f28941fd878695fb2874483843c95f7122c2374af982c6)))) (q (q (ReplayFast.packedGroup 6 0x3a630f8c1e805b241c24f87ef01d205ac0f6829b09fa2a943e4833d125e1a6c4d3802d103a18443d184bf07420e9446883328f471fbc3e489f90d7e2f7439d8be30e06251434185d883ab127c446839b0aba0754123472f8d0e1cbc3d14771805200940798bea8c7f231c3d7461186821f842e9c55d10290c3e50c819113210b9e1738a2285fb1cec40042e7944a306407482e7183a287a173ca251832241c24f87ef01d21e4419e8a1f125e0b9c4e786e30e221ddc3b8870d05fa1cec3ea839b06f60d0435887a285fb1b8c3c88abf18362902173ca25093e2a9450f892f157215146d98e7f1b3a0cf460c89070fde03a47298c3b059e312c62985d3176a0bdc1898b3d192e0b346488ca510a6002c336853b1ac2127424b8c83191632842998adf061a1a141ee86910c2228945528a1f125e2ae42a28db31cfe367419e8c19120e1fbc0748e530ba61e4429d849d092e0a6c62587c9017e17ec3018601159628545e58bc116760bf45da8c3b11660c0c24f8d61059e314c17b8313167a325c1668c91194a214c005866d1906322c650853315be0c3434283dd0d2207d46618b7f14522f6c4fd852b1ad22cfc5cd8dc11b4e375c6de8dd3062e0c641878bb5053630ec32782e71a9632b41068bf2861f194432d830f0c7d0bf65b68bad09be13544d38b2302c6231417e80e501c628c458f8af30742001c4ba80fd070222c42df461197aa1ea44fb89f111662f5c0fb81f5150a07e46618b7f13f635b46c18b3f1b82375c5d78a1f0f220fc40ba8bc10c2222ba5d7cb3b08d619045d787ef189614c43238bcb195e050c41b4baf9aae35a45cd8da71b7a374c18b8319175e352c32786510cb60c3c31f4bd78162287c3f7829b120e1f245b68bad09be13544d38b2302c6231417e80e514622f5c5794bef89aa2fba610c0e5006e307e1ea846c983b27e44dd87ef0f921afc4d0894517c52b0e5618728983715741f54baf954a122c5d7819308d92f0650f88c70b66135c219816d0faa2aea5d6c4c116da2bd41d0846d091a122458f8bac8ba7289460c80e90ba51d6e0c68b468c3b30ec1678c4b18a603b41898b3d192e0b346488ca510a6002c3368adf061a1a145bf8a2913f62eaa074ca19017a03a2308c249066500b60f689070f920cf455284fd02d61a6c59186f5103a287c3f785ef120e1f245ea88c513f227dc4f884bf06662bd41d2846d091a122c1ea85e9005a0844308861d0702159c369878b030e18a22e9ca1f093e1fbc3c885ef120e0cf44978bd513ee27c45e087d50e7a10cc41e855d118a231c0a18381065e1b4c34382c10eb61ca44528726834b123424584830ba613340d2821097832ca424f8791067a1cec59c86890dee0d7455f855d16b21f822cec59d17812f162ce88c7113105ae0c6816a94c728640c880e914c62f1260cca251661305e103828f0501305614f828f181d304e2ae88511029304639d8c0e8e2b1b8c3e587148bb319f42ec4a47925e291a180c4df13761302179c30105e51f6650c86ef0efa1f62607ca190dc61e442c04c0d83b62e824cec9f913762672605c107048d1e8e3948ac30f4530260d585a68a7b30ec16782cd1906323c6258c53176a0bdc1898b3d1916329c29e800b0cda2ea41868685053602c4459854500962fa45bf89fb175635546ab8a291a9614c464b8bf318ba317c408869b15ee1b842594b399652140c59c8242980f2f840f48bde980b153c1214c038da61b545194c0195c224925ffc59f0b66176a5fece7f17563672553caa709812f6e320864712562f6a5fdc0ed05ee2f2c5da8bf98efa0c2a5fbc0ed06252fc66b68bed9b062cfa5d7c1fb039e07ec0fc824106662fc2346cdb315721a341c4864494130ccc16e450998ba317c40881db179614240028565127616c42f08797141114ce5d78533196e11ac0028b9e87e738a471c8e4d09ee0fcc1808bed05e52fd64a88d55175735b46c1868f0d222eaa5f9c035078603725f8c2d9087e03f25f7c4cf02c505065f0814117bd2db62798b6c94bf28542b2879d14bd2eae6b48b3f173637045d54bed87a20f647238e49076e38843564beb81ca037c042876e97d3320c645853f175d150e1a0854284430a6c1108992945322cc61d8bb50606320c32082cf18a60bdc1898b3d191a14fc5d78b7f053635546ab8d4b14522f6a5f3cdc31bad2f9640a81050f6d2f8e4d48bd483bf31740ef8c5e93cf0fdc26c89e697bb18045ea4531990614d43238b2f0a612d764838afd157b2af42ff435189e6133c262434b84a60d441a54b298bce2d72297ccad195e14bc5944bdb9876191c298883b173b2e7462e4a7b94f6391a4cbce43132e391259dcc5d1692317a4c8ca1903ea2982339c011001e2642186c67306192b6e56d830c8ceb19cc33a439595b619d2180c39506011a3e59d868e97b32cec6d64b3f967636aa166c2cd167d2b7e6698ade967b31a459e46718ce22862536ca6d143513fe14f84fe974b2e9450c4b4d969a28725bccb7914391ae642d86b889eb13d451342b384020aca54fc0c9153d0f562458a1b091a120c1ea83988837025420d4817803e205a3c2c29f0f0929be5378a1891af219c46b458f8b1e2872585cb0b1441013e2b3804e95632ac44f54bd7800e0e025eac90705a92f4e2ab854c977301dc0484bb197c22f7c5dc813884bf) (q (ReplayFast.packedGroup 6 0x10c45b982e706f50246512849f005a04f434d84fd093a125c41c8a1f18320cf4294829b03da03f40b5888b09aa133c102808503ae0214294863710721e5c2b2809106f609640a28b550be616dc3eb8af90b0e0b640588a2b0481075e50a80b114ca2ee45f783db123e15441298a311192205c15782cb03ba075c12282fb0482064c014846d01ca187c1ea42058ada29941d48a15016e02fc25a87050ee90246294863710721e5c2b2837b0fae1f4c3ea82d90e7610c455a86c911ca091c097825d096a1db410280910fd2177225ac5290c6e1e5c2b2837b0fae1f4c3ea82d90e761db41208ab50d920ea40c98247123e11b409583d488631e5c49d85650e250fce2b1874085331cd423642298256091a0eac17b099905062d381ab15a504f6511802d1832289425a8299176a2894016849f093a125c60c833d0282075457a8a1f13be0c3c37d89bb0d2e1e443e4846d091a122c24483f3097a12c44ef86fb0d2e1e4414d85b913a21c943458b51066600a4456813d0da215dc06e8903010a03d43728a14827b134c482813d0452097c3d443f3905e28a453685770c6e2bca0eac49f093a125c19e830f1ca6287c4ef86fb137615146d987911ac21f242948637157205d459d81d50d2e312c61d82f706260b3c6298b3d192e320c6458ca10a6638d46418c4b18760bdc189846b0c8214a429d82cf059a323c6528c53167a214c005866d15be0c343428d9d07ba1a446ef83a907720f1c1e1856d0a5e352c09e864512a21ea46aa88b30a5635a459f8b9b1b82369c6eb8dbd148a374c18c8a11079e38ec35483f3062a196c328864f0c8e17146618bcb0322043c49141d5905e28a43084141944a306414c802d1bbe07545da8d9d02810756512833d183200b424b849d093e358418782991cfe03f4458843f03aa367429d8c9718760b3c1668c83191e32946258c53176a0bdc1898b3d10a6002c3368c8b194214cc56f830d0d0a287c2a28db30f22377c3e487ed0fe220bc29482d91ca6283c2dc86370b962ae40ba8b3b08d619042188c4b18762ed417b8313059e314c59e8c971906322c6508533060222140fa81f90dca330c3b68a1517961872218c4310da222041d480bf0b1510c62948d9d0536377c48284d3027a1ea40588a6507b62fcc1e3852f1a9619145fa41d59c6a10dc7218441189630ec5da82f706260b3c6298b3d192e320c6458ca10a66377c29482d90c6e075450f830f0f2207dc0fd81f902ea1db41208611032622b434385670861075618084c10eb613643b68e210752247c55c8d9d18760b3c1668c8f194a312c6298bb505ee0c4c59e8853001619b456f830d143e151414d87c9120a20740ea8bf31676028c6a5846b12a21904729868c896b127c6ef833d061e2ebc1878791143e1b8c39789cf16d20d0434b8bc30a8e325c61d82cf059a312c629858f176a0bdc1898b3d1922329465d8d9d15ea0c3c3c88a1f0dc61cbc34b85451b66002c33789cf0a7635843e48ae3105e394c23689d30b3216e44dc848d0916120c50a8bcb0eee24b46a588b30096246c2bb88c3065e19d44f58637167615743428adf0c8620d44a886450fae22846aa88e70e4a2eac385872d1cfe169c25a800912ce256a5e2c6dd0d912f0e30888150c6e15742bb83ea92cf259c1784bc18f5a18425d7ca1f139e2da43c88a1f0dc61cbc34b8529075218dc3b786110b3220ba5b4c59f16d12eb62d988c717861c925a5c51f05ae24b2542c5650fda2a12579c1750c2129b640e8211087926e6463859312591a5e05f859d81621ea22aace211371050657a8e7f143e15146d9849f1ac214ec64b8c3b059e0b346418c8f194a312c62982f706262cf4429800b0cda322c650853315be0c3434283dd0d22127424b8e5308da122c24484831c6a352c7108951145a35b45d58d831aaa2cfc5bf8dc11986375c0fa80bd124629145b689b1028238ec35486971c96390c722843b12de119c5a88b8506660bb44568bcb02162f22218c1870e4d0a6650f8a25061e127c60c87c9067a2474594882f053226ec5148bc5068220545a54299944a0cf460c849f005a0c3c50f8b29105e394c48e8c9718760b3c1668c83191e3294005866d1896314c6ef87c91cfe36742ce829915ea11b448e8a1f0a8a36cc29d8d61192e1f24246848b090604b45368d4b1c42245c40882a3174232ec645867519421a1465b83dd15be1a444a88a2d1ada360c59f8dc11bae29144d8869f0d2e392c71a8e3a853339fc07e84371c6a390c512833d1832127c016830f143e2ca44178a5f016224742a28db318760b3c641853b1ac2127424b8c4b18a61f246ce859d0532127c19e83a70aaa2bca14cc4d30f8e187c59d83d5174210c46458e210162394c61d82cf059a320c6478ddf00160e9c532846d07b60f1c1e181910a5e352c14c4af38c6e18422e9c32f0682174a28bc0a30a2d07561a081d4950b239439d851a94531e4437d86bf0e762afa2aac6871376137c52f8a630f220cf42638301115e10fc0fb81fb03f2213439382d904821a9c39b81870af212342aa482f8f22287c3f688e50e761bdc34486c5157e20ba231c5fb08c50c5e6e98316805b289401684a1144520e650c819114d520064fd8d6c805b00b451147af840a02423d1c29f12950e962ae883885cf1f5439d402d98322894173802d143d) (ReplayFast.packedGroup 6 0x11b4124848d063e1f143448b5a8aab130426c8d9d0aa914ae29587ad114e22a445a871f0ac61a2418f453d836a10ac4be85c50a7a28922e2ca1f0b27216c054453d836a287c24e8497154a14cc2328859018e06442368b0509120f6c14481f506a214f4518454f87720f6c1d6453d85560a02299c1b510ba287a232c1b5144e217450f44598aca146c338442b88560c3c512442b836a289c42e8a1e8717214c1c58855174106d60da8a2287cf320c64b8b3d0f7614ca1c5ccbb170e10ea0eac5c5135506d65128b31143e28940eb8a2713be2a9429e8a25093e14ec50f81d7144e277c6b08e7d154a11946ef854518760b3c6258c53192e0b3400581b51442388c24186fd07161e4437d83e70716287c594897d105e287c4be8a25093e2a940da8a2109060e2c0eb8a270df6057421584590dfa277c3c88bad0e6e2afc1a081d487cf2ed417b8313167a3244652866d10a629c46ce8bad08aa11641f38cc317520c3434283dd0a9e2dfc558846b102221545c28341065e1f4c309454f9ca627ec6b68d83167e1a4c5168955136229146eb8db31b8114f629e848314f228844dd85a503ee1bec1044543865e1b74178453d944e277c29e86fb0b6a169229eca251432064423643e7832211b21c5ca25036a28845528891143106d6512849f0a76287c0eb8a2713be358473e8aa51ca611944be854518760b3c6258c53192e0b3400589bb0a9e2ed417b8313167a3244652866d10a614f4241848b1c42352c33a86850b261bec44185c707ce25144f786fb0d2e1e443e489bb0ece1da455f81b511ca16e42c5838b0aee22042a1438b887a0f545a2832e836b1bec34b87c9036a0fc41c58b6b0c210f9e6618c3b059e312c6298bb505ee0c4c59e8c97059a32446528853001619b433a8685175225446ef8d9d1b660f9a2c9c53b1ac239f42a28c97198a2ea44a88ddf1b6636741f3453d98760b3c6258c53144a153c5da82f706262cf464b82cd19223294429800b0cda289c4dd853b13be358473e8e531bbe151414d86510d2e1bec44189ef0b8e25144a180a90d1a320c6458ca10a662b7c18686850b2611b4472819119862dfc6ce89fb0a7a02145f98d4b1aaa36cc5d5453d9b3a16e437d87c90a7635846ef86e5179636cc29e45938ca21a5c37d879105361f244dd89df036a16e4413838b123e174c042859317e603741a08037102a17342ae894716f5174e3c885b9104e24b45d685d28d5315745e282f08a8718dc51e438b85361f244dd890517e60224197858d113203742c98542836b250c37d879113be1b0c39d8a290ac6205436483410b661c940da838a8d1b251437d87911376277c07786a911ca1cdc2dc85990e4a2d34496872d0e662454197868d14651aa64ef87ad068214ac40a89290aba158c1238b7b0d86258c2dc88088d1b15745e2454f8f92289c4dd89df144a24742a78a271376277c3468b29128a250c39d8b388a9f28640c880bd04f2171c38583d50aa6153c36185b90b2e226419786a9104d1c2e5128a19032211b2354c29504f51a3637d85c68ca3289450c819108d911962328a248c5b24c44f1879f0b7d17163e1880c88cb287c0eb8aa5144e171450c8651144e171450c8191017a09e44ef89bb158a17742e385a5143625144a188eb11fe1f243d4828904f6296c0f981f108da12341ea846506ea3012232c9a7163e308406e894b023603cc1d0846514da0bec31646519122288230eca270dd21f722eec7ef1226286a2e2c9f90df6277c49385a5081626ec51086fd090628922dac9bb16c914ae3978bc089d30a6c45e44b594320a3c0c888cb14d1124e1fe846c816b206405a4457900e280a21dccbb10a624ac60644318712000c2c442f9923a0be21f3cd6d1b062cfc6e083dd1c6a1a445168bab1aaa2dfc5588dd708d6291462e8c5f10aa26c40f18e3b116e25da1d2c9ef0efe16b21c9c4e916dd0d8650a8bc908ad0b9e34489a88453172c5708492844f28643be85ef181d08165fd8a1883bb0d041d241d7805a28841fd84831129075640a855d16f505161dc8b1c827b044c1ce80e281df1e44371872e815328542b2893b00a21ea428d8a82805b289401684a11445024629786468113211440a81050bc900b6512802d154a288a027c5b50b0d00b60168a228073273c5b4402d944a04f40168a1f18321f2434d8039118e1544463892d101a02140b3814f053605ac027836706661db4468404f94ca0ea405480bf078100e6512849f005a04f434d849d092e20e450f8c190f920cf40488af506ce00e4042829b03da05ac199876d005222b404488ad005207b414d869b09fa127424b849f10720cf42c7859906c22fac02783b9078e154450a825317de1dc40778163049610ec06d40898112159c042879712760dec0a2810d01ee15dc072843d0c2a18244518648828b24ec1bd87d50fa61e5c0288ab50d92091c3bd846d0256037448f83d48113285404480f502422fbc1d58227078e094a074c56502ad022604280e701ca247c07440518f2e1a8c39d8a831531013e3cb893b0aca07540a2837b0fda1f4c236873b07aa2ad411486c880730d9c57a869b0f9215b4269891d053605ac199876d005222b41d580df01ea022401c804f00a20f9a0eac7c90f2e24ec2b28b73028a0e4c3f688e508da1cec33f848303aa1b120a2c93b0aca))) (q (q (ReplayFast.packedGroup 6 0x202e0f688de85db202c17645ab8b562862200c401144d077605181dc8ca3032432847398df62672028c0511429111641088228113022450d43ad925e0eb211ac2350e7106b62228a22832f065c0d6439390b20e4a38ac715144d1b963728a1487e71a941f94a9d97f22862385c70b14490ac642f82b0937326e450e4a9996d228721d2c3a514310be617c8a1c807300e450e4493892628921a8c351144d2a565918a1c8b83289c2e08aed0b450f861f08a268fd32b0c39347438fd228722c2c585142913363a184cc950b07ac5dc49e793ce289a53ac85f1651271642f8b728033007400c81da803f008c00f81da8de300d4378498f806e03720dfcb5d143901062168041037d22a613284ab048e137c40e4071823601c40714885952a2862341ca25083a29e42eb467d83ee137c4c784c08a4b22142924435881610d228cc8a9144d13be4e289cb1465113e49a841c85fb1a0c33e82fc8897288c2278a7508950eb631b893b09de0eb2039ca150abe17dc28c4041808201ca53ec0f501cd229e1fa88a68ba30a2c2e84a69944a1cd45144927924e289a52dc0351435161e2c381230c910cae245832a94af289c4fc886f124f1dec578892694ab1b0c5134a4b937a171a514ca25091a11b2508ca190bc22baa501c1910d4e286232fc65f08d9123e3f7848e82c7125c24e8162897f22144ef84be85b70b6c17d435f94420914174835e93d700c408e80de85db0bb45bf49a3943e24bc21948179256076a226c76b124104664d1811886ab24bc1be434d8942288a040c08108990d2e4c783ca852f242c14b424f849e09441a5834d06aa0912238ca1907961a9c238425b937a1b0c4d94257902e095c12d8a3093d31bbc12186c30cfe0bf24f2ca190e760f2a4d5c2f116212616068868b05f913b6510815d09d9247e3f789fc89a3322c6538852878b247c1e242ed85ee19a46298ba1191a144c26882ec92fb1024203876c8b571cec2d5497789c620c24b3ca250312120c2494963944e13641fb84c092b71a9c20e4165829e05944964955923e29b2498ca25094210142b748f991ca1ae2473c74b1445235651284070e95234620583fb0b8d232e03b8898917b28545e588b3032922d651083f509ce20c239cc7390285219e51283f5094211ca0f7cd4b03dd1c4650e88670e211116202844491531bec2de427d83ee09f2322c29b1195166e42e8a1e8a6b286414581e70b3514c65da8a15179622cc29842ed85ee19a46298ba1062611ac5f48c830a6a0bb45978644914f120c46a489d817e02f41c7489394ba2ec23f1ca1f104e1f8a23fca271376224a1c9c7ef17a901560ad8054854311fc1508392913305744c248938d86168a445c859143d22164f28a1e910324cc1bf485785362fca424c1ed192d20be1ee869086ff22741bf4809815a09020d6c1ad15861e82403c4df095d1fa642c89c5118a2c8a3d6c9c107d51e3e3c78a1a8f3f283c4cc47898bc22ed202ac4bb00aa09122c2c5851592160a3bdca270df62952252c5fb126612944fe4771944e1bbc52b463f90b218fa3adc76d07860eca3a0c4a504211c8e1f5832f15791c5e18f8b748e2b10145b644ff8f1216b227bce5309ed03c607884fe83f71c843918ad680df07ec037405580fa0152386c197035a1c82385c18915f51bf6645848793d22dfa1ebc48707ad1b963c982908d2f02bc34b46dd8df61b0c4ce415b849e056c257469783320ae4491468d87f6175a33cc85d143d0e266b086850cf235d46bb8ab31ada21244a883890d0332dc56f44cd8e7e2a7413141b5836a28920bbc177099919c64a88bf08ca3028c34087148c2700d41e180de8ba716ec39241b5836a128451145d1903229f219ec33d144917365738ae88b8b360c34745558a62190c2aa45938a7635322aac5470c8d14f63e488948877120c144843a8a67292c2e8452b8536264a232c8f911ee116a0dac1b5144510fe057889283df358429d81ee887705740df442b907624ac5ce435d8f220a7c60a8acb0b5906d61ae81b508ca0dac215897d143e21642c98a6507850e2e1e18a6486bb0d7424f8a2486bb06d4215897d06ba164c50f435d944a14f46618a1b0a7635842998e7f1a9606d4232836b08561e444be8c3b059e312c6298c97059a002c5528497093a0d740fb86e30dee1be426084bf1906239426a84d9099e38d421b8c8f1c42367450f8db31c863294336854510b6216418f838b072a1cec6ef85630e822ea434286c5176a25441ee87170162153c17b8691195e28c41898a2d03be0f9c34e846b16fe2e3442b435d954a14f46618a1b0a7635842998d4b036a11941b5842b0f2225f461d82cf1896314c64b82cd001603f421b88b1143e36cc585854515ce216c42f88590e76377c426843f150a23945328e5317961a2448f80ed06ba1c7c39383130aba16cc59e824719220014652866d08760e545d4868512a214ac50d87c9139e1c341ac452b87ce2dfc6aa8bfc887f06d4232836b154a14cc07e88b112fa10ac3c88a1f10b6217c39d884d143610dc58585451c8636cc71a843f0a7a330c29d8d611a9630ec1678c4b18a6325c166800b0a56320c6478ca50cda0e2c1ca8ba90d0a25446b68d830d1e1a441b580fd143e21646ef85451b6622c473f8e530aaa216450d87c906d607e40fd8a6505b2247c39a82410112) (ReplayFast.packedGroup 6 0x2f2c0768a7712ae071c61d8c4b062622cc0258a730d4e11ac00c885516ca1df41388c0f0c0e089c0fb8791016631740d381a103be20440338a1d143e2b745128a1f143a0cbc0c9849d15ea0cdc2a783a914360f1c0b98b1b09be10b20d9c33d065a00940338b6903ee28940c98191031229e450c865f0aca1e5c16c85e106162e64000851b0c3206cc199838b143628741e98a1e85b3009451281890aca064450c879716d229e432f833d156a312c0c98067187607dc5da82f714ee0c4c4ab8b9908d6000400c885516ca116416d8937067a0ccc50f846511f623ac39e8a8b0fa60b643b584f085b70ccc16d8a1e87a729d428e41b38aca146c49b81b30aca1e743a38712865b2da4512849f0d0509ce2dd826b927619220d9cb250c91009601280ed17961e7401282f7176a03b45e58b6d08720f4c53985e104d62da40d9426b9436287c2b285bb0c9209ac3e9844306f509ae0fb851103da207a100c77d0b42273c328402596d230ec53b89570932312c189846b003221545b28025179622cc02588551022287c512846d0916120c50d8173144106ce512848b08d905ce50e89cf0f920cbc574402594ee255c61d849918960c4c2358b6d16d2009453b8a7312ae30ec24c8c4b062611ac42a801916ca2db45b48443144a24dc2b285fb0f22317462f86db102205cc49b85650bf61e440fb820104d609cc2ee8913112211b441b8833143628840d9834104261d4c2d787470b0e2fac4558a1e82e70cb44fb89f108da122c2418a1b14421fbc24788370b5e0fbc1c08649138e05cc5ba8a1c865b17ec3c881f7016218143fa8565065a1fe446b8a1c865b287c1aa845f13c900960128a2485b729941e48855102214a4058833707be286c1968b86804b215400c8b6514e6009450f836714ca0f2442a881103ee02c41d382db07be0cb450d848b08d90b6e1b383a70c6e0f7c5c3856514362ab416d8a1d0a362e245c2402590aa00645b28c5d16e629cc5cc85790492287c26388d3009206cc01244c7970e286c245846c865b0e9c31b85f70b761e442af86490d4a025404b837b11ca152c3e9881506c620143e583ef02e613c41ac832d098d2e2618f8ab8970f15941e9837b0faa2df438b8a1c96fb1a8c28d4b758f92248224ccb69144a128434141439086210411a849902852dce007801717311f163e28a1a96df17bc5d24b6d867a2da420e47c586822df43e24b69944a10145114b65990607d40f68c8b1986325c6508b7f171232da539c1f51431082e5398360839732b4495820b03952cb66298ba0809f2854541804f04852b0e5d481f51985255e0fa81ed19862cb217ec0970136027c38182fc90e30cf43414775943a10f41e28ac28653037c041832888bf21c43ba8085027624cc14f845f16ba161c35b82d312ae24025aec58701c12d6e04284dc96ab06440638278968b17c44968aea83a324ec38b87d503a220ca59cc33d14850df649d837d0e2d28ce49787d50b9125ae6528cba92cb25944b58a3296672d3c5c64b2f9ac214ec5d94291942a1e741484b2998ba317c36d86e114651e0e205846c87c71e0c4f783e2907b049c41e4881942a1e4c2dd88809647289424f841c95f71e4c2dd882694132824513479b944e27e44378afa882f1e6c50a4415882a105c11241b982ba06e2034c0691665266637d8998963f22c44ef862a90c3217443085ec963b01740204a4994922892484ca251212197a588cab51815115e50a87970bf6115a582c4df1061147612188e507e504c60ab851d0262091a581c29f006a037257dc6f3144511e650c8aad0795117e499845f0b6e11e257cc7f706a92bce0aa80171732136402e46e5942a24ec372481d903a10f446e824680cb1e4403247cf9732104407e41618e4e058438f451f942a159428f442d94420fdc3e7842c95db20645304aeb8ed62cc2346ca2509021a32573c85d14392b763e5832f17fe091a4d1c1ed095d238e50a856512761e742dd85828ae307d44714515810a2c0c2c5432992da15c41944293852614524b4c6890f221f2c3f44733939e1ccc46e89690505263650f87d30bf908a61148a1e926306242954377852a1e441bb4867891a0cf42394697943e0cbc3e98859134512162428a268b832afc30844858d8626f42e041858322288c0c2848310cd06160c28a210ed212144938a1e890b064421c8a22830b28740c2885d143d06160c88a2314421a5c50a85fb126228741b58b19143612143e485f7080a06143af81f501fa0c0450f88b113320c7c0bbc17b02ed1a5e34b8931943a289c42e8a1e898f137c4c684c6890b1214498456b8ad6179656e85e495c7120c4334185817e061256bc41306652b4e50d848b006a020a409c84510252b2650d89070a652b0e2f8880d010a037240dc8e510352af60588902954f287c2d988c713be21746008a3c8987289c55384c295672894250840508e514f63b5853c95632894204841c888f287421e8165088d2a9649b891e8bdb2f3c51343238bda1dac19149ab943a0284053832f10ba17c22f1ca150bc624cc1e042bd89b20af4513499d880a288a19ac637066a0dea4aac2cd18760b3a283ca1f144e277c283436d943a287c430836c91bf0f0c4aa482393562872296c0950a59174605e85d083ab287448e81d48e471c8c50e435d86ba2862410c85f17b9)) (q (ReplayFast.packedGroup 6 0x3b45d08b3d14fe2fda484ca5918a62cf4473cc3b17ed17362e68a1c8cd730ec1f245cd8f92273c2e6858e867319ac19c48818a7e1e7c336895914dd21b66c28b3e90d736145ec468f9b0a1a3a059c9fb016521264fd8d6e907b2544059482192a235ba40eccb915bd206e65c8b7e9017255464747cf92aa3242005c95500150b361668c8e8f3f0b34648453f859a002a181c3030a7d1906181864087cb0c0c64642f785ee0f92334c2f70cd103b607683e48f13123419e85d68efb220450f4515812a1452252c9f9094914b604e852c806300c451344ad895a28923a3c81d14391bb604f881a80cb019450c46eb8f9e289a373c6eb12d11a5e3f788208ca7212450c45eb8f3e287a209c7471449071e0c6841282d305a40e345db90da28ca2e5cb6f1431166e2508b38834f069c51345718efa2c0a289c9cd1359131e0648696887f10fc50c43f787ee202a0eec0a103b9117622e8a1487e716cc2ed432d867a0cb21cbc86b0ae10bf64a282fc818b03140134335801e2bca11fc33d066908d611f823485631fc41f942218dce0ac2102ca25040a0e5c66181c5144e30ec16782cd12ae324456d8547175225640b98a23080a0cfc27e862b15ea0882102c513072e07142638d4d040a29da289cbcb01da29da102ca2705ee2ed450f8a23040a288c2b2893b0dda1bac28e87d506f6289419e848b080a175a102c205144a1014556446b82ae2c421cbc91314450d8650a8bcb1166144a189c65314710b563f782d4843f1e245e5420b88161ecc51141c5944a00d44738a190dde0a6c0e28a7701da0bdc1028bcb17922ed450187d91326087c52e41c5944a122c61d82cf059a239c50c86ef1986131c6a6895715b62ea44e38397062607145da877d153a20f44848a22838b0a6c61d82f7038a02c41054313872e28643c8829b0626286424586ef0efa2a7441e890914450c4e50e846b0626166c4e9836114321bbc24d8a1d138217ec3fa89070c0a1c3c49e43618786184c07d83aa86270a6c5da82f718760d841898c4b1262087c5f9446b976a0bdc61d89f90bf207143098c4b01f62a221cbca190f220a6c01a8c3b142a2f2c45980ed06062ed43ec83c301620fb42f589f513de17e41d481c50c6e287c43c8c4b13be0c4c2358c5d18be2e7437086db072e172a2f5ca190efa0a6c37786051402183c2f585e70c12280c35181b9144226f449e45cb8b66172a19cc66d06710f7e14783de95130c4c1b04a6f97522b6a473c91314450ce619c8ada898f131c1ca8cc31226288a263cc3b059e0b344ab88e714ee2a2461d82cf059a255c53b80ed17960bdc5da84c7001619b4647829b1792320c01a8a1914de1b8c512883d091606e4295895f037a288410f8a5d09160a6c01a83c3016223dc1f6858f00652a260768bc916ee06445124a5d878602c407380fb0bf129660768668938f32444e349e58faa02a24e3cc8d04cd256664b854712d5255e0058c910cd9239e64b800b0cde19b42a38c83191d22ae42e8a1e90a70cf425086c490931a8c224422b899e09a411541ef83de286a1ddc3bb143d1c061698b1501c1056e0f6815a8bf30f0c1d542ad8e0217e208cc2ad0c6e04623e2c1f9130d05b600a800d1732232a0a7c14f02da1c922f2c3410bca1f12020c041084f021c213484783da211a422ca190e762a7241ec19114060c2a3daca1515061ed240fc76b0f922cc2385ca2509421c2a402ca2710ba277c1f047a78bf627e4552479f8b7624cc2e447718b5a2b2c2c04747890606242b7473d944e07d42624701907a20ca33dc7ef0c21176e2cf8731118e176a17dc3f505be0bea33bcc5d18be006436f88b68cc319845cd46518f4e29b2327ca1b108a2f92324c6a70add18c643c8a26889f113c5124607880a13222e9cb9b164e2c8432745d18fce288a2d7c79d0d120ada2c4c7e71445161e50a8933052115e603b88568ae31c043184517944a0624559441388262d1a256c40f095900c64ef83870b79006e018829f003a006c19080770786039a288ca2710ba1dc216cc48305b1117e50e845f03ad131e3068619143e1262253c571143112662b2879d04e509ae2b2826a88df277c2e943e7943a2d344dd83e688bf1dac26941c5831200d4245870b038a06ea217c40b11cd10b615c85d087df0f0c58443ed82362a6a1f3caeb09a5020e50d803509160f0c041439194320e444f243df83220fb219cc4d117510cde4298ca516ee325a196c56706720dea142c2ab05090b6e24b849d14610b661fd853c854726ec0dc8a2084732d3c32041cb88de28920e3c68b0f221b120d9ca59144106b606480a71691069e26c83f70c5502ce33b867b164235b2033c9591429009661d8025142a2f240768a7707ca255c53987970166019c51240b3990607d40f68c8b1986325c6508b7f07ce32dc18982a314ba312c5d88303176a17845128189016600745b28517143d0206344879e80cf00945e480ed14ee255c61d81a7004a2f240768a7712ae2da461d8a1f0366285450f8a7300ce008c5d880ef151208e404081ac80cf287c0c48a15085e071c0c48066838f15941da893b0fa60dec2ba8a1a83670c0c52f8bb4834f312c1898361176a297c50f4173997621246524025804a288a059c29b0b1200bc0e54067944a129c20e4025804a2da4341404b85ee0c4a012c0250366) (ReplayFast.packedGroup 6 0x26ec2a4423b847a08ec17f4b6987ca32822caca1d10d2163a1c1c6bf0562093c1c185950a392d9e2d9873113fd14ce50e891d0a652d660c88a031401172e50c87910b952bae5a48e208893286450784488a831504571419b8336302243dc73f10f521d6507872a83ab075450e431b943e24ec43a831a95a72b4c51241e193be0e0c0f08aea968f20745934b1d87f62cd2567c243141e1a243f4496992d22892558c5150d9125a624f8ace8dff28841fd88951616021c241815d09b207d40c88289163916be37f85ae92af320c4de8c8b189630ec025895692ab2d64123485b990619dc5c98bc7107624ac4cb42ad89160ab21f8c84d12d1032e06583f08cc3216c330490f8d02255440e46ed9376243a330c7d50dd9192e1fb8a2509062bd448645b18cc2369a0cec19d1561033650c819f019a09ea0eac32f03a909ae5e585e10f2e16c4325826a88e7138416d847286072d1c61d830296cb38d43504b5389c20b6c23b4b4f8b7208a20f0c0c30142287c4ef83830b6605d457081e0969b0f6c2864b49876e288a5a3c4f912ad2cfe0a187e892af325c6508ad50856255a59cca2713be2ce259eca2713be1f7259cc85d0b49204e49d8812965f199417949838d0e260a593c6710ff52a2650f89df15110afe15f8246964b2a442534b1b87860eca288ca1f11860eea248ca2713ae14421afca2109220d7a58acba90ce12c266de8a6f17152c0e43387b695d3389c5744af39ac21a142c9883c95d70d6c123431b8faa0c6a545ca1b1a962a2a356c15706c51a7e3568e48879f0f3c34f49b193621a7a574c9b11c792b8e6e18dd88d2b370434a466f9b82376229fc53f0cdd002e005866e8cdb14fc3364adf801619b2355ce7d0d55199e73e86668ccb39f43324add9cfe1aaa56dce7f0ccd162e73f86648a8702142c541ff814e07fa224c4491431145646085428137026c28a43298dc60ca2569c18915c5217e42f8a1c818303045124895912a2882436c86d142927364e68a1c938f271c51246ed813a1bb23b8c77114310bfe17f8a22921b2434512430387ca0c0a0e3c1f9038d176e2ed8a1e898f029426347a38f4624f21f2c2f707c919363c985e10c992a465488a248e3b1c7438dc71b04512ace1ee86929027204c3f04aa58d8606ca550c93b06f50ef661d80ed05ee2f2c5da83bd10892a6e3f78a649523288c25086e3143e2a4451389df143a1f7420586829523288c202874a951735545978da6951316e42e4464d8ab61934139478f94521e3a09ac36f026a265a314c7790c51112639d84488ce3352c50d8d610a7619c253fcbb5117911a67218e45110e11a45d8417393e205ca49ecd61100224f253bc03509220b8c5b34a3399420f945198b968cc3355c6b4866089ff288426c8acc86531de427f4159806a0f0c17181590eda0ca2538ccaf0e7e32b2011c02300420d3a537c0a10146246252ec0c301922462523ca1d065e217a242ca2710ee121249ecbed0b2618f2487c6c31009104e51284a107ea104a289c93d143505ce4878512824f1e7c0b98ac2820b049c08285d48f7f1efc50a4a33803e2ec22c8c9c30b21217e2cc885f1259269619983f68b231644121496982c2091a2e9c5d31b4d233e62988ce92231bbc513490b944e1014504486b973621aa447c5ef111d14ce50e885d0a65223e4fc890a8f4720043d1463d9aaa18f2424cb97177d18f6424863c87b328941fd888e87a30f4472983d88bcb179450d46bf8fda1afa485c86f122116fe49c85be91df090439a864490db1e5c03348219442139c4b44043943600d42458ad300860c923d6c8ab13651e8e5f688ef10d913e612a8ad489e713e42798a308c3715146da8dbc895b2894009800f031a12b2299c7ad14390b4e16980e50e0200dc299451792b2320c26844819aaa20821d6c0850c461c02174c5ad14021e8a060c4830759006e174801b1436030450e8aa70682287c43a87d500e228543f680b1073618dc49783a685d30ba451140c18036288c060876b14361fb450f86bf080a2252060ca1f10ea006c50d87ed0faa186c0608a2309020ba45114481934a28641fb87910d0e1fa40d4868714321e4420284830a2e197c16043ad83262432174c483055b2bd448640c1944610144484071943e24ec18d401b944610145628a23080a120450c87370f22250437d8a33143a22ac1748001143e1f544ef895114920a6450a8af50182287c3ea8a1907860e2c1d687f713f2242c15685ad00e2099400d82449467287451184051156075c341490b8fee242c2f78a46940b0f241d5491192220b5229bcd570a6d2256241889483ff287c0508aa103fd27ee27984cf0c0d1efe3c98a908d7f1efc35f446b942a15942358066939b24745a649c7893e175a1a7c34f140926f661d82f6935b286c14d803509220ca2484cc4b121118f65f6886d164235a2140c19105120a02127c6a30c790116022824f143509fe50c827f16a609ea4b4ca2107ea29c217bc2f717422cf453f804a92a3287c2dd895086bf12ac1af4957977e2b5440d895584aa24c2467c1d317410bfe20382ff119d01ae195806b1325150e4628c030a85254650f893b0bf924f63e489070bd119ee497867a9263325c5c942998532289247cc7910e3d0a662458298890f23e41214205972e121a0e2c1c5144e08143f38a2281db))))) (q (q (q (ReplayFast.packedGroup 6 0x1f24202819104220f241ac8341145217a2108c0091446244c50d853b1ac2352c51085cd176a2b7c5128191172e26f450e89cf0afe0cdc33a868506f60acc64b88b30a8a38846ce82051c6a0a3c2a380bd042228941bd8a23080a06441da4211896628742a28a211226286c2e68e211b3a289420286e31a96028431f83f30422377c3a88ac3004a36cc45b8bbe89670d0433d8813102a377c5f1855d1b661a0448b8bd486b328742cf88c706b108465b3803906d612fa004ca2506f6287451089cf0afe0acc511891314361f2420282050dc6064410580bd051e0ddc4ef88ab049e2d9c1a080090e5e288a004c4870966239410883b50b72217c11085990c6e0024392876509a61cb4364891b0a2912ce2598814890f28744e7855d0ac6291c3618486896728744e7857f1446244c50d85cd0f9228941bd8405040a064405e828f06ee25ec4bc88670f6e1c8c01b891b122a037c3ba82f10ffa048c25986288aff28745118a2506f6101410289131436064410580bd051e0ddc0bb454b94361f2431f89070682184443385e886f7152c102828f017a0dec51281910afe03bc50f437b840a28741bd8a1e8a97152c50f42119442084405e872f0755152e5138a1d138208145118913143628940c8828f100a102c3b78a1d0be21da41108767144e21744e080bd049e1f2437688e50ac615345f8854a8edf2884241846c8e831a045934205944a02f43198a73040912d648a8b28840b289405e82050322120c24984b4840b30ec5118913198a082c51280bd07be18cc0fb8e3503220a3c1bb82048e5f288450e8913144a064448682d1091a1dba108c913143628743e48a250322177426e890710ca167c108848d121908167108a21144e28744e08d9d143614ec6b08d4b1896151c64b800b072a1a145128a1f1b662a9c3978b3d10ba15142e6882f081625145da89bd172e012c4ac8ba90ce21d046ef8aa5165e222442a82048e83286c5ee874080cf18640334bf1806e0cbc3ba4bc591122a9650d853b105e19c43fd8bc4900728542b280e911da200a3ffca1d1382217454c893b0ffd0dee3d487690be10b96510894305c905de50a893b0aca28941da8a2907b20dec51087d50fa6207c0288691172a05dc541476f94361b4450e87c913821dbc536859915492fa636181b304852a963f88aa511c911ee512847b092e175a571c96d006519564088b70857f195415f48cd810a187c4c747eb9b3a2fb43f58a1c8cbb367450e865d15c6291431c88cd17851fae3478b8b143e2c942a287ea86a725141a947ff8b76277c3ff4b2f896e245c5974be7978e2efa5abc92f16ad1c862d987208c8728545e588b30c852f962c584f71c6a21f2584c08505a51c8e50d812d0e4519be6ce863d1112367450e87fb0cde2c2425b49c9943a215459489c907d50106510848302ba01044184be397962da661d8b68946728cc4088aaa97af2f5c51240e9942a24dc0744bdd90ce19ea5edc1f70ec218ca5ecc0c9014e028c3ce872a97af127c20e4741943628743888a95120e1f243a04271944e352c0938271107a110c5eac82f17a918fe4e789070f9218fa5eacb2717592f3e6b08888885317fc214892c96e321545b88b3a8423286c10881be977f20f45df4b2f8ff62914592ca2d165d082e5928a27143a1ba41058b3d143d186e5f3861b15c528ce5e480ed146628525c4ca2713be2e225dfc82f0c7a2efa597cb1313622cba5b6cb6d1741164e6b088010b252f165228b8b178916561588594965f2e843338b2e978b36f4509831917872edc350869505e619945d084f715d621f25e0ce4715d61a7a065ca0f0196090a5dfc7fb17592ee65228bb396262e8256fcb9715bd2ec64058ade975f1f3c56f4b97937a1f3a498c8cf0f9d13e642484f91262206a348ca15127611aa2c9cd61172e1a442c988888a6f14dc2e9468f87ca277434748e19652238459d45b19ac216c23e5c32f0db31b6428a472b8f96091c343872a975b291418c869d0d56107c1794bab90fa13da29cce470a712e964f3851688571a04215890e883f2c4c5d0858a82b3320c18141539436054c20f8158919f242452c88ce89ef393427b45399c9a14e2333ce4b0ccd2b6e7258ada9743392c27b4add9c5238e2355ce5315b91a5672986aa8cc7394c33145c58b8a1a52347c68f0d290f761ee86948d2317143484b978d1e1a42349c5c50d250f96347869284cf0f94133466b972e099a1d3c9f9074d07860f08a1e88e711cc51243038cd60c0a242c40509090c8e49683228ddb1bb451341ff83fe28724dbc9b714492c7658e8a26833b0674512436186c228545e588b307c90ca61948a1894ef29dc50d466b937a19aa5cdc30d15e5275e5d4833915e526d64da89d713652cce6418a0b12562cca2efcc030bbd1f1e3e38b3a95030cf4341495592aa2872315c55d1069140e18f85031501079626f89bb0c55077e62e8c5f03be07925c6ca2509161cd44864b89944e1ba452545f1944e27043748b3886470c8c2f84b878fee2b025bfcb850aa92dd620387b2890b289c1fa86f3090a2882214c76b08512dce60182c0962b134458a4b6f9446102c59142ff944e0bfc2de4b0f916e2e9c537892b161d2db67108b12936f127c1fa868287c726dc4ba83e295e3289c53a86ec8a93289c4dd880485ff2bc42d2423d943a) (q (ReplayFast.packedGroup 6 0x28643778a25143603ac50e89c10f22277c4688aad14920f0c53b8b31031a1cd43b6804d0ae20e3c2bc860f113504062b18101148103ae50f802d044e289c43c8a251436002450c8a911442288c24587911712102c1e18b31121a1404556847500f21cd43b68259009a08442b88a1d0dda303c553810101d50a9e62589bd165a1f1c5da40b78c7a22243fd8b8b148a36f405b428d944638d41db815284b7358457986851752008c5c2866a84af28941fd8af51491089e50d8a23042a00b205bca13016d08561568a24820f1a7418b8106805b288c50d8a25005a002450c8589144e122c50e89c1143e201420589c6838b325c5c585d3004629745bf40b786322edc1e780b682a71a74083cb13016f1aac10140ab976e085203ac66304ad00b65118a1b00ea02ac1e1825b1ac235340048cc3005a28645488c4b1446289403a80ab02a62f24498895917522c0450d81c5107a24241e18ddf0aca38d43c886e30a8e325c1d483b1017e02dc4be86370f5225745568157187636d454e848b171a2fdc5da847514ee28746ce8a3308d6060c0838e2115aa297433784b7122e222431e85c5044d096e51083a9016e29dc5c64227971629141838dbd162626c410cca13042b2e8443e866304b5054e1c58a1a8157286c512800914322a44016848b0aca1e443718a1d11ae02ac51083f502a627e44f889f70bae250439b8a27036a1b2428d87710ed61fe43bc8837056608642cf87b10ae6149449041539436002450c848b0bf61e443718a11054e2a3c238899302a606d2055ca1d11ae15945128a190f221b8c4e780ab13f227c44fb890d144e280c20287710bae1de419e86c90a361fe441b82b3043206d42cf8573089902ae50c85fb0dc62a3c4864075943628541c58a1b0786288c5128a1b001228642458215051a27e451384050bae127423d86e3121a280c1ae87910ee2089c0c68035142a128c04282e314422a34055850b12da27ac08f812100e90b8e016800914322a445128a231436122c10a828d121a280c50e89f9144e10142eb81b50ed60cf43c886e30ee21de44fb89f1139e248450f879101de1aa4197428d942a286c51280091432122c01a87910dc6172c1538605151e257c3c083c301622b8a10ac02d0429096e723825787a20bca10aca1d001228645118a1f098e21640778a250012286456586030dc6121450d848b006a0f0c59888ed11fa0c943b584f10d060cf4609402d944a288c0168a1b0786085424589c712fa0ea210aca1f00122864511802d14360f0c54883af042a0ea41c5897d142a2ab43cb8565006a122c192847516c611aa10aca1b005a0f0c05f83a884072e840e8c58b05e506ce3528a3e805b289450f8a23005a127c50d81b3144e101424585d68367287401680091432216451189f90dde1bcc24f8682805b00b4512407589960d7a016ca23005a289c27e840501f900b60048a19143a01d44e086ef10ca27e42d18a1b0916288c379802d142a15943fa849b08e20cf40e88a1e805b00b45108a2314ee05ac54288ee80eb288c01683f7144100b60048a190dde27e450e8865005a18bc0d98a1d005a01d450f41b3942a115c24d83910b6e287a03ac009143227e437788650c5e0d4c4d48ae50efe1de414f89c10b4a286c24580350fb212444ed83c30eaa128c3b5808510460c8c4bc88a1114a2ef420d847e805b287c0048a191436287443286ef144627e437989c10a0a00b40048a1900ea287443286ef144627e437981b2805b1a0c0608203005906ce0048a190efe1de414f8b87143621944fc86ef006a27043418aad005a1dac0d9800914321e420d9c45b0d5e02fc30089a917d21dd4361825b0cfe23144ed8617042a208a03aca1d0012286450d88650dde288c4fc86f3091627042828683121a00b40c98203143a21940048a190dde288c4fc86f3143611e450a8b8715ca26a433f8683005a1dac24e847b0c021cec3b8860313d21aec35e888504b6276c36189b505fa24bc2458035138214140d98617042a0cec411845f087a0a3404288c911420cbc3d788350006214414c832500ea0f344c28257158d080e17184210406181a1a1c0bf0bde038a19bcb8f0a6e0d0c5c54327852a1482188ca1d065e091c496800506420eb216aca1d096a2dc2159c56515a10aa6483828790de26a416a4271850e0aa2108c637125e17e2105ca991025081e58c8a1a840b277c37485bb17b100260048a23136e287c5118009144208140c88a24840b110c5918a2708161ba457389df149504d631b8afe801328940c8837b07b228941bd8205001204d415980ef143d04d650f820b040a288450e8a231226286c4e78a2506f610140c880bd051e0ddc0bb4009943e287451089cf1c4236745118a2506f6101410289131436352c71a8191051e151c05e85cd0a8a2ed433489bd172e2b7c2bf83370cea002410887ef08da10746ef8489093a36cc10383c907720f5401b8271143a273c3e483590b9a390c722813508ce0c445f58327155d09c613882850e2a1382103c91314361fbc5128db30322101420e849d08da12246ef8bb5051e02f454d850d169a0d9c1038029115a03d406f4207943614ec6b08d4b15be28940c88b97137a0cdc33a8685105e0acc64b88b3040e305c142810f06de2f8c3a08bac842328941bd8a1d1442273c51189131436) (ReplayFast.packedGroup 6 0x279c5114039992e03bc0058d9d0b9a095c5da8d4b137a2e5c1ca8ba50d0a2ea44178e35016e13641338b67040200e2133ca1f005a17345da800914322a446258c3b009626f42a38a1f19862b540128aab17c6215459d85bb1276218419783ba84030dac4574127943e002450c8a91144628742a281c502e636cc016853b1ac2377c6258cc31c42049c40888870402086c61d8bb51a96367402589bd172e2b7c1ca866b0d0a2ea44178671145a1fec52289b10d560bcc71a841e824f388450e8a1f001228645488a230a8a07142a38db3005a14ec6b081731bbe312c6618267143e28744e7802d0f9205cc093803906b20dac3688a64824f05cc6ef8e211b66287c50e8545016207140048a231b3a00b429d8d610b9a2ed456f8cc304ae352c1ca8685105e28b44de8669080a273c2a3812702e6377c7108db3143e28742a280b1038a002450c8a9114463674016853b1ac2312c2e68bb515be330c12b8d4b072a1a144178a2d172e26f427e840510aa30ec025866b1752089c01282dd05d6131414d816b09ea2bd426a8a09083a00a40b18bea824f091c48b8e350d3a1aac179858b17422c4c52287fb0ce2049c1758ab916d60faa133cc97001636742e68257176a352c4de8b97072a25643428ba9105e19c451687fb044e291456a8e3516261a8435582f30b162e8433b8aab1876012a12bc173043507160048a19143e099c0e280ef0c96288a0e2c1731bbe07147118db3143e28742a2802d0a7635840048a190036096c5d78cc304ce095c6a583950d0a36744178a2d11561f3c2a388b3144638d4159864b14450ace1db869d192e25645d486710ff629145898ba100ea391c43e8a131b7a2e2c4448ad505b20be45da8be30b5e0c8a0e2c02d0a7635840048a191522312c50f81730036096c5d78cc304ce095c6a583950d0a28744558aa70a8a1f3c4ef88b31b66377c5a48383049e2ed46ce882f038a192c51141c5992e03bc4ac82b306462ea471a8bcb038a19c46de87fb142629145db83190d422e8403a8e4715ba0c5432d81ef18761552159ca1f10aa2cec5b887df0e66246c49c82d484cf38d40048a19152200b450f8a2107062ed46258a1d1876012c0b98ddf1c4236cc2a2853b1ac2006c12d8baf1986288c10d8d4b072a1a146ce882f145a093c45587cf1166099c0258db31ac22ebc6a583950d0a20bc51687cf143e204410288870cd62f2c34e8ba905da19c4159426784ce0ca40048a19152200b450f8a2107062ed46258a1d1876012c0b98ddf1c4236cc2a2853b1ac2006c12d8baf1986288c10d8d4b072a1a146ce882f145a093c4e088ab154e1f3c2a380b11166099c5d486710ff629145898b650662287c50e802d00122864510824f090e2a9c1a0899d1382265c19d802d11ca217c4648a0c8677205419e868286632e8403a8e4710fa284c6de8b8b11122b54191802d001228645488c4b06c2007c42a82e316e10ca65d486710ff629145898b65065221f45098dbd06460712194cc9700122864548802d143e0e0c5da8c4b049e15143c886e30a8e36cc66184f700ea391c34f8677062a196c0f786470c8611bc4e98a830e123042159c8890ff62e2c52282b284332c4c10c43238ffe274c54187170e7623945e942e385360c42133c66b04ce21543ff8bca85672c4c5d08dbd14f601d212bc2570715096e50c86ef0779089e7108d61127a1fec5228889171636f45098ae916ca1aac5f282f2843708541c5417382e6287a109c02f03c61d320dfc29b006a1d120b9ca230fce28945118405005a05cc0048a190f221b8c0df8a1d04420e4c10989f113ee1dc43bc821b067a1a0a10dc92f0fde03bc371867b0142030c5b386e713b20e0440a839b0ac61f542c841bf944610140b9800914321e44371802d1596180410983290ee21dfc0df833d0d05084e49787ef0f221b8c39d87d50736084c3f486b30d620d520dfc6030c022b2c49787ef01de1b8c33d862d16ce16cc39889d915760e044074173944a05cc1138a2282e7002450c8a9102e600b40df8483142a0fec3cb85fb01d21fbc1ec8a0308ea0aca0dfc02d001228640b98a15143a288422b8a1f1446101442c87c90aca06fc4518871154105ce50f8a2302e6192c51041739b6605cc3f38a2282e7002450c8a91005a287442c80390f9206fc4618b3b189617345da8adf172e26f44838777010a1c442a28d9d02e622cc6618d610a761fbc49780b1144638d419184fd080a1a9c39d8aad0a9630ec35f8d4b110e012c1ca866b04b62ea441786710ff60f6471081071b7a2e2c444802505da131419f8bcb0b76086c1d085fb05c50c8e004802d143a2164483877702e61c1c50e8859120e1ddc387877085c715945ae401b8d7e006c51042ad8f462c845f64107860e041a0b9c173143d089e24f84050d0505ce51187e702e5074656d887d03a105ce156800914321e643c5802d02e628744e7863f044d0ab6510826f1442288c20284fd108d09be57a83d8844f1f2442c87ef125e1d0c57e83811046230428a897912e609bc4b28610838b151c64b800914322a446258cc317962f8c56a8889187607120e8c53903a103ae5128a1b053201e43aa402d944a00b450f8227144e002450c8a23093e286c377803509161a0c3cd8409080e1db41e183ab06620c92016ca1f005a089c51388790012))) (q (ReplayFast.packedGroup 6 0x36e50e87c9023a000c50f832f01b6075457b88e505a5026e001825d00122ddc50f828b018e026c3438151005e07040ab81e30eba0b020abc7a10fd21cfc0d188070b4d03ce5108b61034e110420e409b9436287c50e832f01b61f7c11488e50c6e16cc2bb82f480db000c0fa802706d2003c51181cf029a0974063892305722ddc14a8991143e28741b5828b02ae12c437d8aa700da28843e486bf144a110c04d83b501e61fc4115406d86d2009c0078a23039e00245bb80c712460a5450f8a1d06d60d9c0fa815516c223a434587e90e7e21ec5ab806d0fa60c741e283aa81e728743e481f5029a097449182b9052a2ddc50f828b01e62afc308822b15c2077219dc9f512f604da04dc6fb00121d9439d85b901361f1211ac843108208d40a184ef1236173a09bc9e30b7d00fe50e8a1b0f9214ec6a5800f039e28946b0800903ea053412e8c8312460ae45d8880b16ee325c15d82ab052a287c2a28db31b3a0a2c45980f304561f5435c8383065e10cc49d8bcb121213443dd86750d0a20bc19d8e21075e2c7c26f84d5125a075457b843d075a2ed401f813704722d1c5d643af943a287c1978229124a2dec4a48311088d0cee004828b09b2253c57b833a8707320c6258bb1101629c44088ab51176221c4b58c3b179610ec33a8bf7121238844248b93121e2f9a115ca1f0486283c2dc884f01b503ce2b1816916a1036e50e8a1f065e16e41148b1f09be10f44dc831080db003c00481f5051613640aa833b095e021454f878d10f61c82013ca23018e0ccc013806d0012248c15c8b77052a264450f8a1d06d20dac1b381f505162894221890d080a12341da86ff053222b40148a1b0c9e159c0798971102a20fc06d86870306061c3ae87e881b72874197895516120e0a036c36906ce289447783331442288c512836906ce110c4868405089e0ed424b83b10912031c013824916ee248c15d82ab05720a544c88a1f143a0dac0fa84f31462133c1a88b1f13761bec553806d0b721b7436189a10ece2afc1d7858d0756042445c406d8012133c0fa828b04521c9411582690806036c03e806d0fa10ec61dc85dd16990ebe461832f113e228c222862a870728742ff84d70a7a288420c842886df289c1a98518826f2e9c09b836e86f713444eb4361944e26ec4348a4e86bf289c37d835310ca27e417f435d89161bc21acca5317ad0d4e4ef8a1e8687277c50f433b9032262c120433195da2862194ce431c8a19dc4b78b2d08621bf2191c2cd09a225ac40b8b2c85df20ec59d42b3943a241c15942dd94e2224a159ca2114361f2432842679ac2099a127c2cf059a1e7c64182f7049e0aca16ac53f0cda151c64182cc856716545da428d95aa099a135c11d005e0a6c4a5890307922412133cd4b0d0a2f1212bc6a70a5508fe46c88db1675080e24184e884031a1c420894712ea25340a185de838b288c24e8a2107ea0714177897702c507165118a2107ea0bbc0e280e283a3288c51083f50bde02fc1a18873038b2c1448241bd8536286c01a848b12be00cc0de416d806a10340df415793be287a032ca19155a01920a9c4d902d9021e5858087112901d656e84f7178201d2093c00915222862077c4d9163900e658981d0801736cc50f802d0a7635840b98ddf001228645488c4b1986002c50a8bc9127629644848931144638d42028127192e03bc44089590a8e297c2dd868517522ed40278039076e055c6a58a1d1b3a151441780b715aa2da460384d9157208044c6403980122864548802d02e6287c0058127009e297c5da8cc318962f244988959175214ec6b08a5912122204342854701de325c50a8e35144636cc6ef8a211c4228746ce80390a8a19c46a5882f0ff628b4522822716262b543508b690d5611a4101404f942a159437285f712761e5c00d85af009d049e0048a191522312c0058bc912122ebc50f802d142a38d451189311b6614ec6b081731bbe330c0a98811040a071461d8a1d1b3a085457a8bf70a8a352c1ec866b072a38845d486850ce2049a0a9ca1f0016288c0a989e7143e002c0048a19152200b450a8a23143a10143cb8a21139e071457a8176824f20bc3fd8a2d148a049a0abc00914322a4450a85650dca02fc0b9802d0d1a055c2fc41c5880a002450c8a91142a15940b9802d0a521a0c0abc23f067a27920a9c0091432285454885650dca17dc471893b0f2e00b400d8051009e1a2451a87fe824f2884710888702a500e650e89cf0012286450a8a91005a288c202856512761e5c0b983c30072049c0ab8b4b017e0dac1d44127848e1f4c5408aa0807310145568a150f2e029410a868307520cf405f86908017288c0048a191522312c2a38257192e002c50f80391c46288450e8545038a36cc016853b1ac205cc6ef8cc304ce352c1ca868504d636744178a2d051a29143fd8671175225644988127172d09ae133802d0a7635840048a191522312c2a38257192e002c6618d4b072a1a1450f80ef0072388c5108a1d0a8a07143718db302e6377c6ce882f145a0a3452287fb0ce22ea44ac8931172e2f2c5da893b0aca27142d0891d0c9a21143c681cd06c5099e0b9821a84af288c01c8a21038a279a093c26b176900e650f8a1d0a8a07140048a190dc6151c4598db3005a14ec6b081731bbe330c5118405024e2d2401c8127038a) (q (ReplayFast.packedGroup 6 0x24bc3c881b3141e21343d5855d02921b2436c822882931e442dc83850d8904ce45888c70b6608a2053c141144e004400a84e5028e2864341833d002e000450d8a1f143a241c42c80a70282289c008801509ca1a0c24f8a22814f24bc3f7833301fa22c409987c90112288c46a84fd0fca1e443ef80a70d0e06cc50787e313020fc2099c011002a289c2728017066603f458584371445041645887e1065e16cc45f40d9820a1b1c09980d8828f050401f8a26828327e450c819114d627e450c8135144228744dd83430282102c2088345017a2f6a0a0ca2313f2286400a8ac514362bbc09a8a21143a241c5bc8683067a050450a8343032200441ac88d50fde159405e879d091e20dc5ed81870ea505064fc8a19068604d45108a1d13760a3c0c88aef13e627b40578a6317b60d14511840b122628a450d87ef120e1f242898a6d0286260a09ac3fd112104be40d8ad505ba190205ac00d002a02d2095c2950f2e09da070c80d01c1043e01b80351591041e042861f05a5037614580bd06260372079ca15143e16ec3da8a0f0fc5020604f808081b71f544a8400f801e289206bc32f026900fe512800f943a1e1c50f8a21020e07d40a0830103ea036c5108107001e00fc06b80f3021e04bc0a08191025626420a0c405144504be0078a150b7607d409788ab067e288a097c00f142a159449d803f01ae0cbc31a84db0776091c16b892d1006081a087ca15127615942dd8a23080a12fc4138171131a091a083c0f3001e285449d8a2101b6159406b803f03ea0d9c1b58369126a26440838141021e13f4511410f9442003c0fa80d701b60da41b38935020e043c1b5800f142a24ec55c410f93220dac01f812f017a0da41b3893512460ad40fa8271001e285406b80db1442041c4c8836b1276159401f83b9013629a4087832f156a0604028873705ca13d4270412f83ca04ba0a0c5bb0f522ae43f18765163e137c0a0832f0aa204ba0a0c6870e5206a4367412f942a24ec2b2812b048e09845a581bc8257285449d8a210aca026c55a818100a228a43e08140821f15442c684df0e79041e2028a2281e7003c3d4875f061d036e0cc84391445035e50f800f01ae129c50a818512761efa06bc00f142a156406b893f13221d9450f893b0521035e06b87e71445035e187819101ae003c50a8559014200fc079812b0dbe04cc0978125065621b450d8147143a288c20280db11ca026c28d40f3801e28542ac803f0d92288c19e84050d05036e581871281b304ac2ea40d7801e285449d8a1e807f02f4007803f1429031e30686190782178c58b406b87aa243202dc20301ae212a01fc2950f2e0d1a019cdbd1c42041a007ca251446003c01981f513f606440638285080a0a0415d854f09c211cc26a83c7052500ce50f87e703ea101400784bf018e0a0415d8191050a0c3c0198a1b007e28843f7805b01b20ee41cf87b9143a01ac1d38b57170e0bf415440d983ea031c14082bb03220a141878033143600fc510800f07660f6c07c806b111e2d6c517406b880a130438a84d516a500ce00781f50516031c1e1838b0766287c0c88281061e00d424581bb00d614ac07c83ed157a28e45118033043a223c261406d923a1c0201fc1f509b200fc00781f5144a0fec2f6806d00121bfc595406d801e00240fa8a2507f617b414584831096287429e88ab134e24141e28a64807f286c004828b031606e4465818f14ee0902007c36706d2003c49a8a24804f05fc212400f804e003c1ae8a24801f0da4013800f1446073c5148009051628740138a2306d2003c0e78a1b007e036c063892300da358429d8d4b19062ec44058b77192e287c2a28db31b3a22cc06c83c5123a15dc4838bb5021e03e46ef89bd17c62f2c07084d1047219d440e86850ce220bc3fd8a45063203cc25884d9042e32b45e3822681e7009c0a8800903ea2ddc1b48027001e288c0e78a1f163e287450d828b007e036c06c89071bbe031c2bb83db0c6e248c04d8d4b05760aac14a899106d60524257868b01e605343ae8737144a1fa4244826908e50536004814d04ba0ae45bb8c97052a287c50e85451b66367414581690ac6157411587df0fda2b045128e35070503ce00486ff1449036e3b587c91442136419a815509d5036600480c712460ae41b48027001e288c0e7809b14362ddc14a8991143e28741b5839901b600dc00481f5029a097449182b916ee0aec14a8a1f143a0a2c47287ed01b229d437c85b9144a06741da849701e61d942a1898717de0392079c22b0aba2d0a06dc5e901b61d743a7876712b6289419e8b510dfe04dc34582350fd1036e09685e907320da400781cf132228741b58a1f16a20544345816915260b0441488250dae2cda04dc33d083901b62218a22807f0da4013800f1446073c0fa8a1b00da03cc50d806d03ea009c1b4800f1446073c063892305720a544c8828b007e2d840d3868b0882256c10982c0807f0da41b38027001e288c0e78a1b14d228743e481f5029a0974063892305722ddc14a8991143e0dac145809b163e137c06d800903ea2ddc1b48027001e288c0e78a1f163e137c71a8367143629a450e87c900da000c6a5825d018e248c15c8c97052a26442a28db31b3a0dac3b0875d0df21d7c51288e507260ed46ef83830886237c01f40db81b61a1c0cb87a50fd1) (ReplayFast.packedGroup 6 0x286a02bc4e50e6a19f40008a1d0486207c42c8083118e288c0c2832f0aae2a1c50d83c3006a2c6c19283ed0c6e09d450b888d0d05010e50a80c70b0e24cc2af89c308921df42f5800104ca070c39a876d120201bc03b86b700ae038402141858f221a1c38681fb0352068c36687890b4d03c605883c301e21d6a0c0c169021e2bd40c9860302fe06042ed8a0e830305a40878af502ce23e434485db135105fe45886eb0256287a0b4c0ef1442043c5018791007e27e437d8353152e119435786010d8626cc4dd8a1c81df043c0c6819302e600fc0a987350002029c0778a97144626a44d2816881df043c0b981530e6a029c00083fb15ea1e442f680ef01fa07dc458874905ce23e20b4c68902fd043e0c0810f1446122c486410f94362874483881f021e115c05881690f220a6c51187ef080a1e3c4868a2900d611f424486cb030a233408383a10772047c09a4185943e288c4978a1d120e216437a84d713961a6c19787e30d0e278c59f418187b2288209ac4f301f9043e22b80b102d2287c14d81f70dee1be45118a17080a1c5450e8859021e1014245846c821f286c483890d14521a0c0358489021e058c08381350dea0e8426f8903163e176c28e4169943e060450e83d902d1060622b8a1f030206144478b5b01620a6c4c78a1d120e01ac51141859436122c3c18739143906061ec8a2082ff1bec1a988f882e311244318900822b23ec3f984488177064c05d88ac81a727e442c817303da0a6c01f83c30d6e0e7c50d899d02d2120c42384d9161a226416c8737046608dc0698905069604520b4c3c31436267435b89f910b228845bc8683067a174400d867b05fa0a1a0b3c1ed067e288a0abc79111e626a41cd817b0e4e05841bc82c082ab250c5c0408f811e287a0a7c489053904d618086f48257293425f4113814e2e62070ca15126624044838a1c811f06240478a2309421d2c56984390e16072c2058a27143621bc3f78a1d13760aca047ca210826288a041ca9514b61dd2031ca1d00c623242a880e080ff288408e811b02c6138c45a403d816228841fa883913f201fc24183c30d6e0e8450e83f7007a1dac2da8a1f0ef500f63f789f908c6044c2b38a2107ea12842418737093e0cf40ae829b143e022440a883f115200f41228261064e023a03fca21090620e414d82a1003a00840418a2307ea05ac4f38455104222d450e876b00fe0b7c26f84e3120e222c3d3890508961db450a816302560e845428a1f0482223c515412b9072020c5108a2313ce120c50e801d004220843b583f511161e9c50a82a108aa01fc225816b05be1db448381c5111e287a05ac90713f218dc1cf81d113f901b6510848302ba109c418406190ba287a02eca1f00ba2cec0958a1b143a1f0c5ce807d007e289c05e881110aa0a2c004885d065e02d40f88151044a08b426f806100da10f205ac0b510aa2874408832f007e289c42e805d167604ac50d87c3144a06445ce807d00120f142c6843d1442137c44c8645090607cc2498240816b287405a803f144e217402e8b3b017a0eac31b8ab880bb28940a7865900ba00fc513819102ae08244fa89ef0ed21d5c09a84df18be317436d86e10256286c50e857302aa287442e8a1e82ab24b40b2816708b9053e02e8191017a2f6c0aa8a21026a137c0958a1b143a1f240a7415783ce017405e8bdb03220554510813509be04ac50d8a1d0f92053a0aaca250322120c4868a22826b098409a8a2514420a2c00481910c8a01041fe840f1032232a09aca250256286c50e87c9026a02d401f8a27017a317c62e86db0dc201740c88bdb029e19641ef87570ed227bc4fa857315fe18dc1fc86791259053e01f8a27017a0a2c1a18377029e26ac50f4135807e289c4dd8a1c816b017405a89f9007e289a05cc23f02d2237459440b5816a00fc51340b5943a02e45128191016a1914241840f08d902e601f812b1436241c02e8a2503222bbc4f989ed1022215451089bb0f9202e451185dd0e8e286c62f8c5d0db60e045148512817328844dd8a25032202d420581350172294c511413580ba28945ed8343068904ae0958a1e816b004c05a412b944a04ac008800d171a288a095c1350322017401f812b144e050440c4135832200d424584e91442215462f8c5d035a0a2c58c803f017a289c43c8a1d065e207c151877482570a2c02e803f017a1a6451340dd8ad2088c26f81f70b490176512803f144e04d40b881911022215402e8155142a04ac2b28a610ebe1c0c38280dd11ca287c50a893b0d59037609a8a150aca06440958a1b010600d41e181db00fa037420b8a1e82ab02bc13c405d82fe055c5138a21026a002442a8a1d1022287c197815d05120d0c0aa82bd00ba2e720bfc157144e0bfc1a94157944e287442e8a1e826b28740fa8a2705a207cc0f88157144204d44774171832228740b881f5144e19e40ab8a2112d2288a0b8c03f143a05c40bf819114c2060451088a71445060651389bb16de0f820bfca1d007e19e4513417186a600fc5134169847e23820abc1f5144e07dc1a982fe82ab287c2d983430451051e42e887e826716f41b7827c814f004400a8141144e13940a38a190d0627dc4f880a70266127c5114133943e289c1b38011002a289c272857509161cdc341833d000203f44588a1d10b204cc31a814d90b2)))) (q (q (ReplayFast.packedGroup 6 0x9e51180270086286c2458033144e27e40178a150f2e17ec02b874911a6102c1b74027944601ac021849f0066289c4fc802f142a17ec013806d1442120c453803708e2052c50e84a5143d01b60198a270df600cc51389f900ae0bfc1a9406b8066015c51389f908160dba021c04300ae00cc51389f908160dba021c02f142a009c02185b7143d010e047802f142a1e5c2fd80e9126e010c0d98033144e27e40358043005e285404785650f2e060c351873b0ff20d5450f406b891e286c03587f7158a0e42035ca150aca24dc41b883303b204c2021c33d0d0500de38186528067023c0178a150f2e17ec013803f006e03a40198405144500ce019803d0aca24dc3cb85fb00861594351873b0ff20d5450f40438e26290c47d87f902f2116a01ec33d0d0500de3f38a22806716dc50f402f943a00bc51380b1004e00cc26f8043006e287c2dc803d0e7601ac45680ad0ace2be4511840510e101ae513836706662b5c5cc81c7098a1a0c2208a22807b00bc5138037143e0e840a783670746010c01984df004e0d9404785bb1446101401e856700d60924056809b15f20522035c02f144e00cc26f803706ce288c20283331732071c26284410d0501960c9802914fa22b201eca27080a02c405d811702222e6408f8121098a0d4416d808b09c211da01bc02f144e00dc2028a22806f00bc513802706ca02c403780370066137c1808b350a4a19f401e802f144e07e402180b100022e6440488ad0ace026c57c8a1e807b00f439d85b9143d00f60478791005e289c0218037103e00fc032808f0f2200bc51381f9008600fc058868902c201ac047879102c200bc5138033006e272c47f803c80d7116c47888fb014e044c3418809115a0cf42b38a4080cb26a422d88eb11f6029c089868314520a64124833d025a032c5c84043806600dc4e584df005e289c01f80b1004e0d940478a0303262bd4037873509ca00040538b350a4a19f43c88a8f13521a240b0803d94461a0c3f3833d143e04dc0a640378066137c0178a2702e600fc510848302a60fec39b803715ea1cd459a85250cfa00040538791151e28043b889a904621a24393822f036217d44ea84950f0900de0178a2707b22882019c02f144e00cc51083d9006600bc513817314420fec44a876b09b201b4241873702ba054c14d803f0162015c013819315ea1cd42008b350002029c53b81f702ca1ad448389a712fe1e4409d804304462b3c1748262806700bc51380b1004e0d9401980a7006e2bd40378734806f288c0178a27006610143418497004e0d9402b88eb11f6029c01e881f120a0a6c058806b121a28a42448037023e048427980fd0742233435a4037806e039c083856c807b02c450d8a23042a01bc5c64033853602c402b803d005e289c51187e7005e288c6d98a27080a38d4032805702e6207c4d38907143e15140478c4b1906202c14d803f198602c445980271ac224bc1c9853b0d2e1fbc2fd86030bde2f2c5da826b10ae242434188bd0606352c26889d7067a22245d480890902164c45b886b0ff6020c451832d0066023c351825d013e0cf43f7892f144e101402b832d01760ccc07e88b109fa041434481570bb100ce05d824300022e646ce884b171600ca041c29b0162015c041403d94360f0c01e811f0242288c0178a2707ae101410a847b026901960178a2702e6015c40f89a7053607dc42580270296241c50f80b1011e1e4437b8719095216cc511840501061d0c451889f1202180c3ac8b070fce1a0c1cd833d05820d0431682010335010e09d804305c216a416485c30bf618ec24d811502e1010e2f786210af500be0218a21143a00bc1af403d94362cc401a803d0c250156128807d01b9010e241802f143a27e405880570df60d4c28c835f0b4a102c26f85b500da1dac5118acd0642243451184830d82102c37d808f0f2227e402b802706ca06445ac87490796010c47988fd016a045c34189b70ace0cf438985b3143d011602988ca805f00bc25c8369074228740758045097212c425e836906ce05cc14d80271376207c26e8b5b14d204ec112898702be0ccc12486c2808b09bc510402f943e00fc4fc80b1004e023c0328a21090613641fd87370df6031c0328a2107f602c450e8173010e057415284d9053607b4069815b108e01544d1832109f600bc06f888f0089031e3c885b308b6280447988fd14461f9c3418acd067a17040214065807e28740588057004e207c37d829b1376020c44f88a3114a27e40aa87ad1446102c4a287e70d0626a419e891f1552286c0324057943a216450f4027804e115a021ca1b078626b201ec29701cd009e5118a1f125e010c5138a1f10de27e41b783530b92072452b8a2109061dec26f840b095601b4418832108da0a6c0218a2713f20dbc2058a2106a61bec3c880b103222a5c5ac89a90c2621cc0138a1b073e00f43414043811e043c501819314f22bd40b4804311ee23ac47889f113ee029c089873508ae05fc5428a1f1446101426187e708ea137c50e81ff0bb60532021c181021e2bd401f8a8f03ee010c0958a1e8087043c01f8181151e1be437b8a030f22118457a818d0536287c0218a1f021e023c01f8181151e1be437b8a030f2211840b480ef14422bd453c818d03260a6c058816700ae02c450f801500de01dc0788a1d0726) (q (ReplayFast.packedGroup 6 0x10ac14641659446289403d849f0d05047e5118a2500f6047c24f8682823f287c50e801506ce05241f4815b0002029c2e38a550b7216940af83c302ae034c46388c51182047c03d8a2500f205940b3816f00f62b120b7ca1911061e44035848b166211d430881698d0e2dca0b3ca1d02c601e403d8aad0d0614d40da416586ce05240ad85a502be0f0c0ab8a1d01a601ec0b18a1f00f220b44158165155a1a0c29a81b482cb05242d280eb158a2862075c8830f2201ac36481830f9500565128079002a1fc459840158ac6005403d8079143a058c0b28a25143e0d9c0758015144a25841e1856300f601e450e816302ca0d9c50f815f02b6295c49383ef02ae03f4520833d0d0503ae50d843f0d061e4419e8a230306127c075401580f601e450e816302ca0d9c00a8167002a1fc450d41678ac6286c14a8a25143e1a0c19e81b5030608ec07541658d4a1a0c29a81b481d7205407e8340802b025404b807b002a0f0c0b288e501d50596512836702c6052450f815b02ca0f0c14a816306ce287450f807b02be055c0b3807b1589059e50c8a570d4a0fbc07e85630e260cf43414165924e0bfc0878a1882c7058c50e807900f6289434188390369058e50a879300f600040b18a83144a05940be817b1446166c341416582b60d9c50a8163144a28742f98a1f0bee1bb40a4807907c2137c27641638f52287a0afc0bf143e02c43d44159989606540ac4007800e0bca0adc36b0c61055e31b88f10755055619e85d6829f286449a8a60829b28640c88208800f1994003858a804f001c013407580ea289a037c06f144d052e19d8a268087010c513406180c2289a0a3c147144d00e6003803882930d4c513414184b6289a09dc007044d02de00380b6827308145134137800e1aaa09ac00715b504c60f08a26825b0c6c513412b8b5e289a08fca89144d045e003890a80e301c45134115939a289a089c6bf144d04461cb8a26821f2d54513410785fa289a082c999144d03f65538a2681e3001c4b140ef913a289a074c679144d03862da8a2681bf001c4f3403b8076289a06ec007036d035e1ba8a2681a728f451340cb90d2289a063c2b7144d02d62c68a26815b001c07e40ab86ae289a053c387144d023e1c78a268117250c513408985a2289a043c877144d020e4cd8a2680db2514513406b93de289a032c9f5144d013e56c8a26806f001c19f4027944e0f0c01f8a19143e288c013821b144e00fc50c80270f5202fc10a83a88037006c50f4007800e289200dcdb30a8a2e0a007ca1513c2287a003c007144610143a54007800e003c50c4007807e01944fc899f131227bc4fa8a23143e00dc3c886fb003628841fd835309061f9c152800b02a60a6c44a8b0b00da1dac0df845308a223bc50d8a1d15461cdc2eb8475009e14a4532806b093a21341ed83c90fbe28c421e855d000e2ac2032ca230fce019203ac5af150501ae31b892f0a51019600d800b1ac2330c01b87910df601d45008bb5172e26f428b8ba90b5a0a7c03280bf1c6a288c51083fb1876255c2418153112a20040df806d11de00045518a1d1b3a250402184591796006c51082a5143e151450d853b1a960fec0058087090613fc09c8b0b08a2114c6418d61076e388c01b8c970d0600bc24e8ddf0a9e077c297806a80db288426c83fb066a01b203ac01b1442280c1ec406d831a0102019ca030371006e01f802f0036286c50c8a23080a086c341833d0085006e017801b007e286450f803714461f9c10d804e803700fc50c802f143a26740368683067a00dc64b8c3b059e0b546618d4b072a358429d8685049e207c4dd88ab1b3a377c3c88c4b06a6287c6d9800b00862a9c00d8545144620bc64180b1054e145c5d486710ff6291418c807504b227442dc8a751c6a1a2c3438229176a09ac0e3806f1186012c4ab8855172622245c58dbd14262edc3508033062a196c0f78b0f0c8e02ac2188e2111de09bc17d4075954e287c19e87910df61cec55f834100de157440a88530d122392037ca1f06a6035c3ef406d8fce288a01bc0371445010614d804080d72964166866d072a1a1462589090f762b54444886b07ca28b434e8b8b0c360c14522821880cb286437d879108b500de3f3803680af02b4199403780ae02c401b8a1c80af287401b800b143a00bc10d8a1b0c9628843e489bb053605ac16188ab03da13f4202806507b6015c26489fb09aa1a0c1d4849705b6058c3688253055e0b2c482822d034206bc2364065915607b429484b115ea11b41d5857708fa12241dc89051799015e14d8a1d11560ccc1ce80290176019407a8085139a2af201bc64b080a1d2c455868303ae0cf401b8a21137600fc50c8a15080a1d2c3cb856511561a0c0eb876b067a123432f8a1f1276015c03585110b7500de51089bb007e286450a87970aca1dac2028a1f127600dc50f893b144226ec45580c9014a07f44ca887e806f00dc50a893b00ad00de0358aad006e0142035ca1512761e5c2b28b110b0a16ea02bc2d71355010e50a8a1f063602a201bc6bf143500ce3508074805f288c0138a19007e289c017886f143d00be0138a19032200fc513883906a602f413c8961052a244c4868a1b091a120c51082ff11d623ec0a083310492287426e823d16f2207c4dd816f034a209c09d86c2804f009c0198a270df5) (ReplayFast.packedGroup 6 0x1a745898ba1000d047e6418101001503fe06d803f1432008407987cf003a2e9c66180ff1c42145c71a8ba9020200fc6618d4b175e0e5441e8d9d005e377c02c80231ac219c45808693145a36cc34e87fb148a2c4c5d0800682031f9c51140ff94461f9c511800b00420074241815317460b7c39a83d881e730ec1678c4b137a2cb44848509176902b620284fd015a0da41b38a6881c7325c625851712d62e7c59640db9446128420286828193057412b40a381b6287a042c07d17a101ce2a2895280df285450f85bb00e61e4404085fd063e0724079405187ba2774559402d989614c41778646803f104c510400b944a00b400f800b024e002450c8042805b00b400f8a15143a20ac50f800b147601c2016c051003e28540048a19143e28740168565013e0264330837d081600f2028c00b003e00240938a1d142a15940168a1f112e28643cb8911127601440918bbb147604f4389897b143e28ec50a893b1572238c2dd8139030a0afa00fc00b003d01364448b8b1b7a284c31c8bb7016e1a845758bab026d007e50e801f1476287a00fc01f0916288c0048a19121a280c0178a1f143a2eec09e80b10bf218dc1c583c3006a049c0b1806f081605545c6868304b201342b8815b01fe1bb4510829b054201fc073401f803e287a03cca450201007e71a8a23143a2eec0cb88b30012286409385450146007c051802d143a2eec09e8009143202c42a28e351a96065c4598d9d198614ec0938c4b01321fc41588563026a2ed45d787cf072a01e4016853b0012330c6a5812718962ebc1ca87cf14320ac45da85630d4a1fc40cb88b31b3a21542a685f7179622f43358ba918760bb46d9826680f30cbc0a58363168a0f2449d8085179622f4071811b173a19ac5d48db304ce30ec176401f803e096404e816f02ca271409a855d179601e450e80c90326026c205816281930cf4529868280f303240048cc31a96049c6258baf072a215450e8d9d143200b429d8079176a30ec29682ed1b662ea413340c99442120c1fa873701d5007e00f8c3b023d007e01680c90fda04d43e780a3143a00240588bbb027a330c0b38ba90cd6007c42a82e30281059e016853b1ac200246618d4b01921fb409a8baf072a1a1450e8a190a8a24440cb8d9d0ce22acc0a487dd14aa388c516817f148a36cc3fd41018c7205fa064c14901922adc051802d143a2eec09e8545001228646a58911032e3674661853b1ac21f7452a8e2302ce00b450e80091432028c488812717761694035897b0162352c6ce8cc30a76312c6b0893b12522f2c484893102e219c45d4829b020219ac61d811e82e300246618127179624245d783950d0a28644888a1d0fba29547118545032e36745598a2d02fe29146d987fa82cf0d8c42a8199175e1f3c1ca868502ce30ec08f41678cd62ea43388ab3145a05fc5228db30ff5040609e802d003e215418889c88193028c0168a1d177604f41a08009143202c42a28d4b1222065c6ce8cc30a76049c6258d61020220545e5855d121224c4197814b02e22ebc5a283c9176a0e5404288bd0d0a038c08d8b9d0cd62ea43388ab302921f7452a8e23145a05fc5228db30ff5028e0048cc301922ea4051411f801228644888a1d024e312c0168bf700962f2c5da89c5023e1ef40b340c9824e312c40881990f9e19ac09c8bcb11cd028e051802d0a7635840048cc31a9620440cc8baf072a1a1450e8a190a8a288c0cb8d9d0ce22acc3c881630d0e102c34180c9001228643528b5e819329547118a2d02fe29146d987fa814728745dd813d0192028c0048a19122205243c885b90e5506660938c4b165a30ec1674197805e377a0bfce231442288c71a83b702fd06566cf8db307b9063e025821f17ed06363c88ace83172b545e38cc300ba2e4a0c2ca1f118a27641144151853605444d7418398760b3a0c0c545143d05f6516817c82ff1a740bf417d8d3a05f20bfcbb3026d05f65dc813681d728ec075877a8283195450e413580120502005ca250015001e00381350ccd04de00381370d2905e64838a0482e7030c05280c90c6e1eaa099c14902650406105802c81ff03fc0804033806628920a3c147143d052e1f5802c812f1e540a54081812e02020b8c02d0a66289a0b7ca470059059e004884482ab102c0aa416590be00b2087c03f021d058e0a4861c82b70024607413d953200b2091c009074a289a08fc02d05f2289a03dc3370b6101e62c7802c802b0054510896700df005451083670292287450f807900f6057c0ad8a77144a22443418483005e286419e81b50e6e03843c8877b00de0d9c50f815b0ef601ac3c8814b02c6052450e815f0d0e2ad40c182c10ace1b540d486d303560bc41418b450702300c2938085125209b40918615027901be037855d0d8a03ac38d406f81fa091c3e1806e802b287400a816306ce287c5128657085e152200aca1d06ce0fa40a48a1f00f600040ad8015014e171c52a85b9023e286c4dc822902ca230c2dc83e902921694004822114321e443b1872b0aba1a0c19e80ea82cb05942cb811482cb01ec341811f1a96312c5da8adf137a2e5c64184d10cea287c00a8367029228741f4815b0002029c2e38a55143626e42dc81650452230c59d853b1ac238d451281630a8a36746d98079005e377c61d81b50096196412a88491986))) (q (q (ReplayFast.packedGroup 6 0x45464b805300d62872029c08711a202e45118e350bae2e4c0868497093a02440f74045825a0ea40228cc318760b3c5da82f70f3e145c5d48c9705aa0c34025806d006602cc512829b025a377c00a80e11a9604d403b8053143a367450f8db3082a15140558e35179e044209aca25002a120c39a88ef07fe11b2022c135143a01b45128015011e011450c8a2500c6045426f88d11b3a02ac053857905310116256804511dd04d609683a881c305442bc88ee8157120c4e38a22814f04b46ef8cc318760b3c5da82f70f3e145c5d48c9705aa0c34025806d006602cc6a5863d00a2286c6b0853b11122e2c2a08078805b287450c8063005a015c0708a1e805b36740168a228067320c61d82f71986255c0e984f8805b01b45108a2509060a6c64b8c3b059e0b546618bb505ee1e7c28b8ba9061a28640968ddf003e0fd44ab80b3014e1924019849f1436352c6b0893d090214ec444802d1716150403c40a7943a286403181351432007c031812d140e330c61d82cf176a0bdc3cf85171752325c16a830d00da255c0598a21144a0fd42418ddf014e02ac6a5863d00a2007403c413581c2287a055c3c302d9009e6418bb5142a22cc5e58239004d01b65128a1d143202ac036800b00c60454027840b0d06127c5114007943e03bc00387a882671e4c0318115143e24ec57d85bb0c9a03c2098c56b143504b60178a2482572f2c4844127803a01e203acd9d127a014401b8078805b21ac0164007800e01d2075c00701d501560038054812f001c04b4043800e010a030c00700c1048e0038146823f001c1b04117800e04ca08ac0070291044e00382668223001c552410d800e1972085c0070fd5041e0038b24820b001c5e14103800e0f8c5134101800e0bfa07fc0070a9103f60038af081e3001c09840ef800e04b2074c007025503860038b3881bf001c3764071800e01c206ec0070229036e003811281b3001c0884031800e00c206bc00707ce289a069c007020d032e0038104818f001c07e40c5800e0db2061c0070a0d02de00383e0816b001c07740ad800e1dea055c00701d1029e00380e08077001c01d40a3800e035a050c00701a5023e00386308117001c0654089800e031a043c0070169021600380aa8107001c0534081800e023a039c007011501b60038bba80d7001c0444069800e021a032c0070105018e003837280b7001c51d4059800e01b202bc00707d1013e00385c6809b001c035403f800e019201ec007009d00e60fb81e70e3d00de50e8d9d0c7a0072016c68f0329009e01380c30059009e5da8bcb189614c45998b9c8033320c3dd818b09f232b4657801910aa1332003c0071449008652c82cd137a134200ec073143d001e01081ed000e288c57a8036800f288c21c802700ae02c40178a1d1446008406f8a21009a1f2401f8a19007a1e5c20284fd01ba137c50f81ed05d6001c14d816b003a045c12480c5017600a42b2809b0976040c08587751542092c19787d51142228c345818710e9009e02b80270162288c01080df144201340568a1d0f9200fc50c803d0f2e101427e81ed000e000c25d816b022e02ec04d81030216043412581790071015e5118021009a287401f8a19007a1e5c20280dd09be287c01f8a19088605da026c027143500f60268a23004205ac511802101be288450e87c9142a02c406e84df143e10140f682eb000e045c062803d04ca091403e8a0d0536018a01eca15004207b45118117018a101401f8cc3007a320c625880b179624242688ba91166037c7108a2101ba137c50f8a1d05d638d42a28d9d1b66015c2218a2280af3584013837b0ce2026c29d8d4b105e1fec18380570142215433d8ddf027613e461d8bf680af28743e48c83101624242688ba90a8a367419788b703aa2bf45da8ddf02b202da026c027143500f65118443001500e634580d88043288c010849f080a1a0a010c021031210e45114025943e28543d4808101462a0a010ca1f0046288c01083c3005e08541d44023817e1672010ca230042065c01183b7009a287c01f800b143a286c2a28d9d1b66358429d8cc31906312c5d88d4b072a1a144178e35192e001c61d8025059e0c8c5d480b68043002c02681f7143e28742a28d9d1b66358450d853b007e330c6418c4b1762352c1ca8685105e008451184051c6a28643c88c97000e288471183b7032e00f45168abf0d3a30ec01282cf11120c8c5c58ba9003636f4337831700710136511804d144610140058007032e008c078836906ce0a6c0ae8483010a2bd403488ee809b2884078840509062bd42364023943a367401f8e35000e287c2a28db31ac2286c29d8cc30016320c6258bb11a960e54342882f1c4228b464b8c3b059e0c8c5d486710ff6291458986a1192e002c64183231752358450d853b1762352c1ca8685105e3884516813b026e0ca45d040218016320c6258bb11446101471a8a1f143a15146ce8d611b66325c003803f198628645018aad1876286c6a5819705360b3c29d839506461a145d4882f0ce21fec522831902fe0134194802512ae1a745da813700b62db2003c007143d007602b87da800f009c01f8cc31a96036c50c802101e62ebc1ca87cf005e03fc08f84d1175220f45118d9d003a2e9c6ef8059004638d40808d610ce22c0434980df1b6638843fd8a2d148a) (ReplayFast.packedGroup 6 0xd6c077879d180e003c0f485830ab6158404180f0801f325c0028bc914b20b54003800919062ed40108027198a2ea41868af30072001450a8a1f0b76009c00c811512760d6c01880ef000e004c6628e351bbe1e740048c83179229641668c9702f600ec0328827001e05d448c82470a46049409487cd0ab62ed42be89bd004207a43dd8339175228746ce8545006e044c61d812e8077102c013803b03ee053201dc019022a04040038891144100e60098e351bbe287c05e8019022a00dc50e8d9d0ce21514417801d022601e40ac8057022e2f6c0274037800e02f402983c3008d00c60038005142a1e7408a80390299009e50f8007000a28543ce8019022a018c065893b01de003c3b485f7150605ec0184005800e28940028027008a10b2013c0071446244c512803b143900160038a25033e00143228a20800b287400c8011144a0164006801b022a0404003819f0492287c6ef800504ca02bc02b8033009e288c71a809d009216e420587b3065e2c8c20e855d004e0cf401b80f904f61d9c0754037800e289402c840b0f6602bc2fc803680b300bc5124005800a2892029c007002a2c62024c019022a2d3c50f4005800a001c4898a22808f0d241204005800a001c02380450859011e01d8a1c808b001c5ba8a228077001c08781910032045401d8057009e288c71a840b164600da01dc007032228842418a2307ea11b201bca1b1876287c0398059006e14ec00380091906312c405805d059e2cb428b8bb11a9619d464b87bb0712102c2a28db3032e06446ce882f0ce2044c00e8a450076312c00c804b17ee2ed45e580dd0a46185424c403b90b6041c710848308d900de00380091906312c405805d059e2cb428b8c970f762ea44878cc500960f4c5da40179b66005a014cad5195a24ac10788b4802f367401b882f00f1001600b802f0009005e02380ba800b02ec003819f001a004400d8ddf0012320c625880b1762005c19080291a96001408d834f023a048450e801900ba045464b804901ea03dc6b0850d17960f1c06a8a59121229fc07187bb121e19d441e8b01144638d4486803b000e067c322403b9442388402b8ba70216013c444840b0d0611f40c5849d0a5d00a600380af0ce603d409685f8802f287c003819f002209240068a1d002e006c5118029000e067c511800d0032045404e8a51164500a601983bf1441005e008800d0036287400c8115007608a446180c7002e001c0cf800d015e0a2c1bb8a23010a209c3448247008a286c01487d50cc21fb40ee840b013500a65288027013619ec6ef4027800e067c057828b06ee288c08a8827018e006411488c3048e021434480451436243448c8e3513fe36cc0048c83101615140068c9714a2107424e849700a62ed433489bd1b3a038c3dd805f005225c4013405f800e00246418bb11a9619d41458cc514c22ea40898ad5195a1224106825e80a7286c48e855307a90116003819f00220924057801905160454339802b04220f0c2e489030faa140c121827f014604242fc403b8b72001c0cf80110492003450e801b0066191451040338032045402b811f00b2013a013c0070492006414580c11442015c40f80fd120a039200bca1d008e001c15c800d015e006408a8017069a1f545118a510ee5005e00c8115002d006e0fb8063029d005e03881188027004c00b81f1029d00660308a1c800f001c0138a1b0fe2286400c801b143a03f450f4027943200640318115004e00cc04f8099023e2872013ca1900760f0c0138019144a001c00d80630f2200cc39d802d008a023c06b86090c421602022c12d0786017c1c580bf00ce02d201dca1f0032286403181150202006c00381cd00d216aa013c15f02ad001e50c801b0032009c01d8007142900ee50c8a25091604b41e1879100c602c450f8a23075224340478a03005a287406b80fd0c12187c06740338032006c04a8a1f143203f450e40279432006400d80631436040c1588033013a179c50f809700d226fc01381430c46187c09840339436006401980db143d00ce50c87911436006400d8063022a147439d868901a6058401685e50c4a182c040402d8c1e189c2c040278f22018c08a87250b72063200cca21003226dc5114019803215940168a210536006c51284831432288c1fa80270032159450c801b0bc228943c8806314060c2c30c8273143d009e0dc856f14360cf41588b7d0265006661d82cf0016320c1668027025a377c6618c97179603b45fb851706f61eec2158019143a367449e8051024d00b600f8a228037286400d8c4b004e287c21780ff1439009e625801f1445006e00d80bf0162287c3d4401b943a38d40228a191442014c5da8c3b009601b40198cc3059e0bdc3cf85171752045450c8a25144200ec6b088011c42325c16a830d016604b46ef8d9d00362864096802d1b3a10bc6b08bb51876012c03680330536330c08a8c9700f6009c54583c30c2617e40ab80fb00dd006e15680510a8228b4522801b0209014e07f8a1e8077015c01d80b71446102c24f8682808b01144db8a22808b011450e8d9d0786029c6618c3b059e2ed417b879f0a2e2ea402283c31a96012c03680331b3a18f450d853b1ac222245c58a1d192e0b5418680b300a228940168c83143204b450e805707860ee41508483007e01346ef80631986)) (q (ReplayFast.packedGroup 5 0x19b46a583950d0a36742418a1f1b660094417864900f2288c250801d01e62c52000ca1f053600345108001067a006c07f840b0d0500360008a23067a0fd434140099b3a13e45d481128003006c0008a23003e10bc07f40018036000c0008cc30ed219643d440019446003c00c801b001a202c0008a750b722ed44de837b09a22ea400d805b0f22045401f804d045206144608e350012015c075855d02d20cba000c003025a005c00780050032006c006816b18962ec4405805b022a009c000800b0036000c096802300ee07ac021801114420a8424183f5119615a42eb84e3049a051416d40018482000400a80a90a520e2c0b98a1b1a96031c0088b3b0a760e5434280751752004c2684009802e20045108e23076e367400440118036000c02d879100ae037c2b186c501d61c72006c00b0032006c00780031896202c0118791007a003400d800300b61e4401f804d172a159455a86c90f961c72006ca15179622cc46781590cb20dec2688bb5175200340168a23000a003c096805b1b6615146ce80d7105e288403c80110542007403f8671078600d41c580e7002a01dc5c640278036092406080df144100961fa8a22804316ec050401b800620e451240199906002e007800a802f3584007401383062cb2007c0131432003a009c003017a079c5128633001d00461fa8682801f003c50f80111442102c07f8a1c8023289400783f51445003e5128a23093e1a0a003c7a3000d00363108609010100261568007800a014400e817c800b04b46ef4003944a36cc0018a1d000a04540124003801e0084007800d0022053c0038009019a331400d802f1bbe001450a879d022a287c2dd8827033e320c5e48a59059a325c052800314de005c00780131439005e48480e30ab21eec19c8ba9144638d450e8d9d0a8a005c2a2800517922964003800919060b340718ba912120ce450a8c07049202f400c811500ae00cc02780d908162ed459181590226238c1e1802b1681005e51080290166009c1e18d4b002d009e50f8005142a001c05e828b0f3a006c0448a2307ea2874017868b022a16ec41383ab0752299c04680c50bfa0e342c183710fae07a41638309146e0b1403e809309ce030c0684021943e001450a879d001a004400d81150b76209c0918a1c80270034008801b000e067c0098a21000e067c1a684228027006408a8057144610d4027400f805e288c013800f093e004c20386828027001c40c814c801f287c0138005142a16ec00c8115045224ec01886870f3a03a428f8919000a28543ce8115143e24ec2dd8019004e00c4343837f01de148c00c8005142a287c2dd81151276) (ReplayFast.packedGroup 4 0x5128a1d0036000c50f805b000202b2001c00300ae2872001ca1f1442000c51280251121000e51280170032001450e800f1b3a330c005880b000600341bd800909a22ea43d18051003a01e2001c00f0032005c50e80051b3a0024661800b000623240038ba90f4600746d9854517622e6c2c98078800f006440584d1002204aa001c0030032002c5d8880b001236746618e23144228345e4890909a2288c71a83b7001e005c50e8ba91736001a005c01f1445002650e80030016006400d8a2100122f2c009800102ba0a6c61d87971896288c1fa893b1986016c08a8063018e2ae402a82bd1676003402084f9031e1d22009c01f1445004650e893b00410036079801a8013006c510811500c6288c006800900022f845ef8a0b057a04fc45a40098036000c0058a1d00c60454510815d0536330c2a2805b001100362098a20801305640008791176a01540068a008003287400580030036000450187671986004400d8019001e00140008c3b059e0b34336876719861a94351808b022a00f401f804d00ae047c0278e3508162ab450d8d4b085e14ec1ca8c4b143e36cc2a280fd0b722ed411489bd009602e426880088023288432284830926143c47a8181001b005c002801b001e006451080c9143614ec61d82cf059a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x44000008000008090000000000004000000085004000020200020000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x44000008000008090000000000004000000085004000020200020000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x44000008000008090000000000004000000085004000020200020000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 45, 53, 74, 84, 86, 91, 122, 172, 175, 183, 207, 230, 234] 0x44000008000008090000000000004000000085004000020200020000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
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
    exact (j13.mp hpred)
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j10.mp hpred)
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
